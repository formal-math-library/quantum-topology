import Canon.Lemmas.CassonGordon.ZeroSurgery.BranchSet
import Canon.Lemmas.CassonGordon.ZeroSurgery.ChartCircle
import Canon.Lemmas.Knot.ComplementCircleMap

/-!
# The degree on a cyclic branched cover off the branch knot

The classes of the complement of a knot in the sphere have a degree which is `± 1` on the circles
about the knot; on the preimage of the complement in the `n`-fold cyclic cover it is divisible by
`n`, and one `n`-th of it is `1` on the meridian of a tube around the lift whose parallel is null.

## Main results

* `Knot.Link.exists_complementDegree`: the degree on the complement of a knot.
* `Knot.IsSmoothCyclicBranchedCover.exists_degree`: the degree on the cover.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology Metric Set Filter Topology
open SingularHomology CassonGordon

noncomputable section

namespace FundamentalGroup

/-- Two loops with the same values have the same winding number, however their base points are
written. -/
theorem winding_eq_of_apply_eq {a b : Circle} (h : a = b) (q : Path a a) (q' : Path b b)
    (hq : ∀ t, q t = q' t) :
    Circle.fundamentalGroupEquiv a (fromPath (Path.Homotopic.Quotient.mk q)) =
      Circle.fundamentalGroupEquiv b (fromPath (Path.Homotopic.Quotient.mk q')) := by
  subst h
  rw [show q = q' from Path.ext (funext hq)]

end FundamentalGroup

namespace Knot

/-- The classes of a knot complement in the sphere have a degree that is a unit on each small
circle about the knot in a chart that straightens it. -/
theorem Link.exists_complementDegree (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ D : integralH1 ↥K.carrierᶜ →ₗ[ℤ] ℤ, Function.Injective D ∧
      ∀ (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ))
        (ht : e.target = branchingCylinder) (hB : ∀ y ∈ e.source, (y ∈ K.carrier ↔ (e y).1 = 0)),
        ∀ y ∈ K.carrier, y ∈ e.source → ∀ r,
          IsUnit (D (integralH1.map (chartCircle e ht hB r) integralH1.circleGenerator)) := by
  obtain ⟨u, -, hu⟩ := K.exists_circle_map_complement
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  let uK : C(↥K.carrierᶜ, Circle) := ⟨fun x => u ⟨x.1, x.2⟩, u.continuous.comp (by fun_prop)⟩
  let D : integralH1 ↥K.carrierᶜ →ₗ[ℤ] ℤ :=
    (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.comp (integralH1.map uK)
  -- the meridian of the tube has degree one
  let m₁ : C(Circle, ↥K.carrierᶜ) := ⟨fun v => ⟨T 0 (0, (v : ℂ)),
    T.mem_complement 0 _ (Circle.coe_ne_zero v)⟩,
    ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hm₁ : D (integralH1.map m₁ integralH1.circleGenerator) = 1 := by
    have h1 := hu (T.basePoint 0) (T.meridianClass 0)
      ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
    change Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
      (integralH1.map uK (integralH1.map m₁ integralH1.circleGenerator)) = 1
    rw [← integralH1.map_comp_apply, integralH1.map_circleGenerator]
    refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ)
      ((uK.comp m₁) 1) _).trans ?_
    have h2 : Circle.fundamentalGroupEquiv ((uK.comp m₁) 1)
        (FundamentalGroup.circleClass (uK.comp m₁)) = Multiplicative.ofAdd 1 := by
      refine Eq.trans ?_ h1
      refine FundamentalGroup.winding_eq_of_apply_eq ?_ _
        ((T.torusLoop 0 1 0).map u.continuous) fun t => ?_
      · exact congrArg u (Subtype.ext (by simp [Tube.basePoint, m₁]))
      · refine congrArg u (Subtype.ext ?_)
        simp [m₁, Tube.torusLoop, Circle.coe_exp]
    rw [h2]
    rfl
  refine ⟨D, ?_, fun e ht hB y hy hye r => ?_⟩
  · -- a map of an infinite cyclic group onto the integers is injective
    let x₀ : ↥K.carrierᶜ := m₁ 1
    have : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
    obtain ⟨φ⟩ := K.nonempty_mulEquiv_abelianization x₀
    let l : integralH1 ↥K.carrierᶜ ≃+ ℤ :=
      (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x₀).symm.trans φ.toAdditive
    have hmul : ∀ k : ℤ, D (l.symm k) = k * D (l.symm 1) := fun k => by
      conv_lhs => rw [← mul_one k, ← smul_eq_mul, map_zsmul, map_zsmul, smul_eq_mul]
    have hne : D (l.symm 1) ≠ 0 := fun h0 => by
      have h := hmul (l (integralH1.map m₁ integralH1.circleGenerator))
      rw [l.symm_apply_apply, hm₁, h0, mul_zero] at h
      exact one_ne_zero h
    refine (injective_iff_map_eq_zero D).2 fun c hc => ?_
    rw [← l.symm_apply_apply c, hmul, mul_eq_zero] at hc
    rw [← l.symm_apply_apply c, hc.resolve_right hne, map_zero]
  -- move it into the chart
  obtain ⟨s, rfl⟩ : y ∈ range (K 0) := K.carrier_fin_one ▸ hy
  have hc : ContinuousAt (fun w : ℂ => T 0 (s, w)) 0 :=
    ((T.contMDiff 0).continuous.comp (by fun_prop)).continuousAt
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (hc.preimage_mem_nhds (t := e.source) ((T.core 0 s).symm ▸ e.open_source.mem_nhds hye))
  let m : C(Circle, ↥K.carrierᶜ) := ⟨fun v => ⟨T 0 (s, (ρ / 2 : ℝ) • (v : ℂ)),
    T.mem_complement 0 _ (smul_ne_zero (by positivity) (Circle.coe_ne_zero v))⟩,
    ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  have hhom : m.Homotopic m₁ := by
    have hne : ∀ p : unitInterval × Circle,
        ((1 - (p.1 : ℝ)) * (ρ / 2) + p.1) • (p.2 : ℂ) ≠ 0 := fun p => by
      refine smul_ne_zero (ne_of_gt ?_) (Circle.coe_ne_zero p.2)
      rcases p.1.2.1.eq_or_lt with h | h
      · rw [← h]; simpa using hρ
      · have : 0 ≤ (1 - (p.1 : ℝ)) * (ρ / 2) :=
          mul_nonneg (sub_nonneg.2 p.1.2.2) (half_pos hρ).le
        linarith
    refine ⟨⟨⟨fun p => ⟨T 0 ((1 - (p.1 : ℝ)) * s, _), T.mem_complement 0 _ (hne p)⟩,
      ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩, fun v => ?_, fun v => ?_⟩⟩
    · exact Subtype.ext (by simp [m])
    · exact Subtype.ext (by simp [m₁])
  have hme : ∀ v, (m v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ e.source := fun v => hball (by
    simpa [abs_of_pos hρ, Circle.norm_coe] using half_lt_self hρ)
  obtain ⟨k, hk⟩ := exists_eq_zsmul_map_chartCircle e ht hB m hme r
  rw [← integralH1.map_eq_of_homotopic hhom, hk, map_zsmul, smul_eq_mul] at hm₁
  exact IsUnit.of_mul_eq_one _ (mul_comm k _ ▸ hm₁)

namespace IsSmoothCyclicBranchedCover

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The preimage of the complement of the knot is path connected. -/
theorem pathConnectedSpace_preimage_compl (h : IsSmoothCyclicBranchedCover n K o p) :
    PathConnectedSpace ↥((p ⁻¹' K.carrier)ᶜ) := by
  have ho : IsOpen (p ⁻¹' K.carrier)ᶜ :=
    (K.isClosed_carrier.preimage h.1.continuous).isOpen_compl
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : LocallyPathConnectedSpace ↥((p ⁻¹' K.carrier)ᶜ) := ho.locallyPathConnectedSpace
  have : ConnectedSpace ↥((p ⁻¹' K.carrier)ᶜ) :=
    isConnected_iff_connectedSpace.1 h.1.isConnected_preimage_compl
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- The covering of the complement of the knot. -/
def coverMap (h : IsSmoothCyclicBranchedCover n K o p) :
    C(↥((p ⁻¹' K.carrier)ᶜ), ↥K.carrierᶜ) :=
  ⟨K.carrierᶜ.restrictPreimage p, h.1.continuous.restrictPreimage⟩

/-- The degree downstairs of a class of the cover is divisible by the number of sheets. -/
theorem dvd_map_coverMap (h : IsSmoothCyclicBranchedCover n K o p)
    (D : integralH1 ↥K.carrierᶜ →ₗ[ℤ] ℤ) (c : integralH1 ↥((p ⁻¹' K.carrier)ᶜ)) :
    (n : ℤ) ∣ D (integralH1.map h.coverMap c) := by
  have := h.pathConnectedSpace_preimage_compl
  let x : ↥(p ⁻¹' K.carrierᶜ) := Classical.arbitrary ↥((p ⁻¹' K.carrier)ᶜ)
  obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ)
    (show ↥((p ⁻¹' K.carrier)ᶜ) from x) c
  induction g using Additive.rec with | ofMul g =>
  have h1 : FundamentalGroup.map h.coverMap x g ∈ Abelianization.kerModPow _ n :=
    (h.1.range_map x).le ⟨g, rfl⟩
  obtain ⟨a, ha⟩ := h1
  let w : FundamentalGroup ↥K.carrierᶜ (h.coverMap x) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicativeRight
      (D.toAddMonoidHom.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) (h.coverMap x)))
  have h2 : D (integralH1.map h.coverMap (Hurewicz.loopClass (coeffEquiv.{0} ℤ) _
      (Additive.ofMul g))) = (w (FundamentalGroup.map h.coverMap x g)).toAdd := by
    exact congrArg D (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) h.coverMap _ _)
  refine ⟨(Abelianization.lift w a).toAdd, h2.trans ?_⟩
  rw [← Abelianization.lift_apply_of w, ← ha, powMonoidHom_apply, map_pow, toAdd_pow, nsmul_eq_mul]

/-- **The degree on the cover.**  For an open tube around the preimage of the knot whose parallel
is null in the complement, the classes of the complement have a degree that is `1` on the
meridian. -/
theorem exists_degree (h : IsSmoothCyclicBranchedCover n K o p) {τ : C(Circle × ℂ, M)}
    (hτ : IsOpenEmbedding τ) (hrel : ∀ q, τ q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0)
    (hpar : integralH1.map (parallelCurve hrel) integralH1.circleGenerator = 0) :
    ∃ δ : integralH1 ↥((p ⁻¹' K.carrier)ᶜ) →ₗ[ℤ] ℤ,
      δ (integralH1.map (meridianCurve hrel) integralH1.circleGenerator) = 1 ∧
        ∀ c, δ c = 0 ↔ integralH1.map h.coverMap c = 0 := by
  obtain ⟨D, hinj, hD⟩ := K.exists_complementDegree
  let f : integralH1 ↥((p ⁻¹' K.carrier)ᶜ) →ₗ[ℤ] ℤ := D.comp (integralH1.map h.coverMap)
  let δ : integralH1 ↥((p ⁻¹' K.carrier)ᶜ) →ₗ[ℤ] ℤ :=
    { toFun := fun c => f c / (n : ℤ)
      map_add' := fun a b => by
        rw [map_add]
        exact Int.add_ediv_of_dvd_left (h.dvd_map_coverMap D a)
      map_smul' := fun k a => (congrArg (· / (n : ℤ)) (f.map_smul k a)).trans
        (Int.mul_ediv_assoc k (h.dvd_map_coverMap D a)) }
  -- a small circle in a branching chart
  set x := τ (1, 0)
  have hx : p x ∈ K.carrier := not_not.1 fun hne => (hrel (1, 0)).1 hne rfl
  obtain ⟨hn, e, e', hxe, he, he', hmaps, he0, hform, hB⟩ := h.2.2.1 x hx
  let ch := e.toOpenPartialHomeomorph
  let ch' := e'.toOpenPartialHomeomorph
  have hB' : ∀ y ∈ ch'.source, (y ∈ K.carrier ↔ (ch' y).1 = 0) := hB
  have hB0 : ∀ y ∈ ch.source, (y ∈ p ⁻¹' K.carrier ↔ (ch y).1 = 0) := fun y hy =>
    (hB _ (hmaps hy)).trans (by rw [hform y hy]; exact pow_eq_zero_iff hn.ne')
  have h0 : (ch.symm (0, 0) : M) = x := by
    have := e.left_inv' hxe
    rwa [show e.toFun x = (0, 0) from he0] at this
  have hcont : ContinuousAt ch.symm ((0 : ℂ), (0 : ℝ)) :=
    ch.continuousAt_symm (he0 ▸ e.map_source' hxe)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hcont.preimage_mem_nhds (t := range τ)
    (h0.symm ▸ hτ.isOpen_range.mem_nhds ⟨(1, 0), rfl⟩))
  obtain ⟨r₀, hr₀, hr₀'⟩ := exists_between (lt_min hε one_pos)
  let r : Ioo (0 : ℝ) 1 := ⟨r₀, hr₀, hr₀'.trans_le (min_le_right _ _)⟩
  let ℓ := chartCircle ch he hB0 r
  have hℓ : ∀ v, (ℓ v : M) ∈ range τ := fun v => hball (by
    show dist ((r₀ : ℝ) • (v : ℂ), (0 : ℝ)) ((0 : ℂ), (0 : ℝ)) < ε
    simp [Prod.dist_eq, abs_of_pos hr₀, Circle.norm_coe,
      hr₀'.trans_le (min_le_left _ _), hε])
  let lift : C(Circle, Circle × ℂ) :=
    ⟨fun v => hτ.isEmbedding.toHomeomorph.symm ⟨(ℓ v : M), hℓ v⟩,
      hτ.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp ℓ.continuous).subtype_mk hℓ)⟩
  have hlift : ∀ v, (lift v).2 ≠ 0 := fun v => (hrel _).1 (by
    rw [show τ (lift v) = (ℓ v : M) from
      congrArg Subtype.val (hτ.isEmbedding.toHomeomorph.apply_symm_apply _)]
    exact (ℓ v).2)
  let ℓ' : C(Circle, PuncturedTube) :=
    ⟨fun v => ⟨lift v, hlift v⟩, lift.continuous.subtype_mk hlift⟩
  have hℓℓ : ℓ = (punctureMap hrel).comp ℓ' := ContinuousMap.ext fun v => Subtype.ext
    (congrArg Subtype.val (hτ.isEmbedding.toHomeomorph.apply_symm_apply ⟨(ℓ v : M), hℓ v⟩)).symm
  obtain ⟨a, b, hab⟩ := exists_eq_zsmul_add_zsmul hrel
    (integralH1.map ℓ' integralH1.circleGenerator)
  rw [hpar, zsmul_zero, add_zero, ← integralH1.map_comp_apply, ← hℓℓ] at hab
  -- it covers a small circle downstairs `n` times
  let r' : Ioo (0 : ℝ) 1 := ⟨(r : ℝ) ^ n, pow_pos r.2.1 n, pow_lt_one₀ r.2.1.le r.2.2 hn.ne'⟩
  have hpℓ : h.coverMap.comp ℓ = (chartCircle ch' he' hB' r').comp (Circle.zpowMap n) := by
    refine ContinuousMap.ext fun v => Subtype.ext ?_
    change p (ch.symm ((r : ℝ) • (v : ℂ), (0 : ℝ))) =
      ch'.symm (((r : ℝ) ^ n) • ((v ^ (n : ℤ) : Circle) : ℂ), (0 : ℝ))
    have hmem : ((r : ℝ) • (v : ℂ), (0 : ℝ)) ∈ ch.target := by
      rw [show ch.target = branchingCylinder from he]
      exact (cylinderCircle r v).2.1
    have h1 := hform _ (ch.map_target hmem)
    have h2 := ch.right_inv hmem
    have h3 : ch' (p (ch.symm ((r : ℝ) • (v : ℂ), (0 : ℝ)))) =
        (((r : ℝ) ^ n) • ((v ^ (n : ℤ) : Circle) : ℂ), (0 : ℝ)) := by
      refine h1.trans ?_
      change ((ch (ch.symm _)).1 ^ n, (ch (ch.symm _)).2) = _
      rw [h2]
      simp [mul_pow, zpow_natCast]
    rw [← h3]
    exact (ch'.left_inv (hmaps (ch.map_target hmem))).symm
  have hℓ1 : IsUnit (δ (integralH1.map ℓ integralH1.circleGenerator)) := by
    have hval : f (integralH1.map ℓ integralH1.circleGenerator) =
        n * D (integralH1.map (chartCircle ch' he' hB' r') integralH1.circleGenerator) := by
      change D (integralH1.map h.coverMap (integralH1.map ℓ integralH1.circleGenerator)) = _
      rw [← integralH1.map_comp_apply, hpℓ, integralH1.map_comp_apply,
        integralH1.map_zpowMap_circleGenerator, map_zsmul, map_zsmul, smul_eq_mul]
    change IsUnit (f _ / (n : ℤ))
    rw [hval, Int.mul_ediv_cancel_left _ (by exact_mod_cast hn.ne')]
    exact hD ch' he' hB' (p x) hx (hmaps hxe) r'
  rw [hab, map_zsmul, smul_eq_mul] at hℓ1
  have hμ := (IsUnit.mul_iff.1 hℓ1).2
  obtain ⟨v, hv⟩ := hμ
  refine ⟨(↑v⁻¹ : ℤ) • δ, ?_, fun c => ?_⟩
  · rw [LinearMap.smul_apply, ← hv, smul_eq_mul, Units.inv_mul]
  · rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right (v⁻¹).ne_zero,
      ← map_eq_zero_iff D hinj]
    change f c / (n : ℤ) = 0 ↔ f c = 0
    exact ⟨fun h0 => (Int.ediv_mul_cancel (h.dvd_map_coverMap D c)).symm.trans
        ((congrArg (· * (n : ℤ)) h0).trans (zero_mul _)),
      fun h0 => by rw [h0, Int.zero_ediv]⟩

end IsSmoothCyclicBranchedCover

end Knot
