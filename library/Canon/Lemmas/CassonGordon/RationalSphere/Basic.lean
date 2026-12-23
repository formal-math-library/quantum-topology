/-
Cyclic branched covers of prime power order are rational homology spheres.
-/
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower
import Canon.Lemmas.CassonGordon.ZeroSurgery.Degree
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.BranchedCover.FlatRemoval
import Canon.Lemmas.Topology.BranchedCover.Simple
import Canon.Lemmas.Alexander.TameKnotModule
import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Manifold3.RationalHomologySphere

/-!
# Cyclic branched covers of prime power order are rational homology spheres

Let `M` be the `n`-fold smooth cyclic branched cover along a knot and `S` the part off the knot.
The group of `S` is the preimage of `n ℤ` in the group of the knot, so its abelianisation is, up
to the class of the lift of `t ^ n`, the Alexander module modulo `T ^ n - 1`, a finite group when
`n` is a prime power.  A small circle around the branch curve has degree `± n` and dies in `M`,
onto whose first homology that of `S` surjects.

* `Knot.IsSmoothCyclicBranchedCover.surjective_map_inclusion_compl`: surjectivity.
* `Knot.IsSmoothCyclicBranchedCover.exists_circle_degree`: the small circle.
* `Knot.IsSmoothCyclicBranchedCover.isRationalHomologySphere`: the theorem.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open Set Metric AlgebraicTopology SingularHomology CassonGordon

noncomputable section

namespace Knot.IsSmoothCyclicBranchedCover

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The cover is connected. -/
theorem connectedSpace (h : IsSmoothCyclicBranchedCover n K o p) : ConnectedSpace M := by
  have hc := h.1.isConnected_preimage_compl.closure
  rw [h.1.dense_preimage_compl.closure_eq] at hc
  exact connectedSpace_iff_univ.2 hc

/-- The first homology of the part off the knot surjects onto that of the cover. -/
theorem surjective_map_inclusion_compl (h : IsSmoothCyclicBranchedCover n K o p) :
    Function.Surjective (integralH1.map (inclusion ((p ⁻¹' K.carrier)ᶜ))) := by
  have := h.pathConnectedSpace_preimage_compl
  have := h.1.compactSpace
  have := h.connectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hC : IsClosed (p ⁻¹' K.carrier) := K.isClosed_carrier.preimage h.1.continuous
  -- a flat chart at each point over the knot
  have hchart : ∀ x : ↥(p ⁻¹' K.carrier), ∃ c : BranchedCover.FlatChart M (p ⁻¹' K.carrier),
      (x : M) ∈ c.source := by
    rintro ⟨x, hx⟩
    obtain ⟨hn, e, e', hxe, he, he', hmaps, he0, hform, hB⟩ := h.2.2.1 x hx
    let Φ : OpenPartialHomeomorph (ℂ × ℝ) (ℂ × ℝ) :=
      ((OpenPartialHomeomorph.univUnitBall (E := ℂ)).prod
        (OpenPartialHomeomorph.univUnitBall (E := ℝ))).symm
    let E := e.toOpenPartialHomeomorph.trans Φ
    have hsrc : e.target = Φ.source := by
      rw [he]
      simp [Φ, branchingCylinder, OpenPartialHomeomorph.univUnitBall_target, Real.ball_eq_Ioo]
    have hEs : E.source = e.source := by
      refine inter_eq_left.2 fun y hy => ?_
      exact hsrc ▸ e.map_source' hy
    have hEt : E.target = univ := by
      refine eq_univ_of_forall fun q =>
        ⟨by simp [Φ, OpenPartialHomeomorph.univUnitBall_source], ?_⟩
      show Φ.symm q ∈ e.target
      rw [hsrc]
      exact Φ.map_target (by simp [Φ, OpenPartialHomeomorph.univUnitBall_source])
    refine ⟨E.toFlatChart hEt fun y hy => ?_, show x ∈ E.source by rw [hEs]; exact hxe⟩
    rw [hEs] at hy
    rw [mem_preimage, hB _ (hmaps hy), hform y hy, pow_eq_zero_iff hn.ne']
    show _ ↔ OpenPartialHomeomorph.univUnitBall.symm (e y).1 = 0
    have hy1 : (e y).1 ∈ ball (0 : ℂ) 1 := (he ▸ e.map_source' hy).1
    constructor
    · intro h0
      rw [h0, OpenPartialHomeomorph.univUnitBall_symm_apply_zero]
    · intro h0
      have := OpenPartialHomeomorph.univUnitBall.right_inv (x := (e y).1)
        (by simpa [OpenPartialHomeomorph.univUnitBall_target] using hy1)
      rw [← this, h0, OpenPartialHomeomorph.univUnitBall_apply_zero]
  choose c hc using hchart
  obtain ⟨t, ht⟩ := hC.isCompact.elim_finite_subcover (fun x => (c x).source)
    (fun x => (c x).isOpen_source) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hc ⟨x, hx⟩⟩
  let y₀ : ↥(p ⁻¹' K.carrier)ᶜ := Classical.arbitrary _
  have hπ := (BranchedCover.FlatChart.surjective_map_and_ker_map hC (fun j : t => c j.1)
    (fun y hy => by
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (ht hy)
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hyj⟩) y₀ fun j => PathConnectedSpace.somePath _ _).1
  intro z
  obtain ⟨g, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (y₀ : M) z
  obtain ⟨g', hg'⟩ := hπ g.toMul
  refine ⟨Hurewicz.loopClass (coeffEquiv.{0} ℤ) y₀ (Additive.ofMul g'), ?_⟩
  refine (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) (inclusion _) y₀ _).trans ?_
  exact congrArg (fun a => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (y₀ : M) a)
    (congrArg Additive.ofMul hg')

/-- **A small circle around the branch curve**: it dies in the cover and goes to `n` times an
element of unit degree downstairs. -/
theorem exists_circle_degree (h : IsSmoothCyclicBranchedCover n K o p)
    {D : integralH1 ↥K.carrierᶜ →ₗ[ℤ] ℤ}
    (hD : ∀ (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ))
      (ht : e.target = branchingCylinder) (hB : ∀ y ∈ e.source, (y ∈ K.carrier ↔ (e y).1 = 0)),
      ∀ y ∈ K.carrier, y ∈ e.source → ∀ r,
        IsUnit (D (integralH1.map (chartCircle e ht hB r) integralH1.circleGenerator))) :
    ∃ (m : integralH1 ↥((p ⁻¹' K.carrier)ᶜ)) (b : integralH1 ↥K.carrierᶜ),
      IsUnit (D b) ∧ integralH1.map h.coverMap m = (n : ℤ) • b ∧
        integralH1.map (inclusion ((p ⁻¹' K.carrier)ᶜ)) m = 0 := by
  obtain ⟨x, hx⟩ : (p ⁻¹' K.carrier).Nonempty := by
    have := h.1.compactSpace
    by_contra hne
    -- otherwise the cover would be a covering of the whole sphere minus the knot
    have hK : K.carrier.Nonempty := ⟨K 0 0, mem_iUnion.2 ⟨0, 0, rfl⟩⟩
    have hcl : IsClosed (range p) := (isCompact_range h.1.continuous).isClosed
    have hpc : IsPathConnected (K.carrierᶜ) :=
      isPathConnected_iff_pathConnectedSpace.2 K.pathConnectedSpace_complement_sphere
    obtain ⟨y, hy⟩ := hK
    have hdense : y ∈ closure K.carrierᶜ := by
      obtain ⟨C⟩ := CutOut.nonempty K
      obtain ⟨t, rfl⟩ := C.exists_eq_core hy
      have hc : Continuous fun w : ℂ => C.T 0 (t, w) :=
        (C.T.continuous 0).comp (by fun_prop)
      refine map_mem_closure (f := fun w : ℂ => C.T 0 (t, w)) (x := (0 : ℂ)) hc
        (dense_compl_singleton (0 : ℂ) (0 : ℂ)) fun w hw hmem =>
          hw ((C.apply_mem_carrier_iff t w).1 hmem)
    have hsub : K.carrierᶜ ⊆ range p := fun z hz => by
      obtain ⟨q, hq⟩ := h.1.isConnected_preimage_compl.nonempty
      have hcov := h.1.isCoveringMapOn.isCoveringMap_restrictPreimage
      have hjoin : Joined (⟨p q, hq⟩ : ↥K.carrierᶜ) ⟨z, hz⟩ :=
        K.pathConnectedSpace_complement_sphere.joined _ _
      obtain ⟨γ⟩ := hjoin
      obtain ⟨Γ, hΓ, -⟩ := hcov.exists_path_lifts γ.toContinuousMap ⟨q, hq⟩ (by simp)
      exact ⟨(Γ 1).1, congrArg Subtype.val ((congrFun hΓ 1).trans γ.target)⟩
    obtain ⟨q, rfl⟩ := hcl.closure_subset_iff.2 hsub hdense
    exact hne ⟨q, hy⟩
  obtain ⟨hn, e, e', hxe, he, he', hmaps, he0, hform, hB⟩ := h.2.2.1 x hx
  let ch := e.toOpenPartialHomeomorph
  let ch' := e'.toOpenPartialHomeomorph
  have hB' : ∀ y ∈ ch'.source, (y ∈ K.carrier ↔ (ch' y).1 = 0) := hB
  have hB0 : ∀ y ∈ ch.source, (y ∈ p ⁻¹' K.carrier ↔ (ch y).1 = 0) := fun y hy =>
    (hB _ (hmaps hy)).trans (by rw [hform y hy]; exact pow_eq_zero_iff hn.ne')
  let r : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let r' : Ioo (0 : ℝ) 1 := ⟨(r : ℝ) ^ n, pow_pos r.2.1 n, pow_lt_one₀ r.2.1.le r.2.2 hn.ne'⟩
  let ℓ := chartCircle ch he hB0 r
  have hmem : ∀ (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ v : Circle,
      ((s * (r : ℝ)) • (v : ℂ), (0 : ℝ)) ∈ branchingCylinder := fun s hs v => by
    refine ⟨mem_ball_zero_iff.2 ?_, by norm_num⟩
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (mul_nonneg hs.1 r.2.1.le)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left r.2.1.le hs.2) r.2.2
  have hpℓ : h.coverMap.comp ℓ = (chartCircle ch' he' hB' r').comp (Circle.zpowMap n) := by
    refine ContinuousMap.ext fun v => Subtype.ext ?_
    change p (ch.symm ((r : ℝ) • (v : ℂ), (0 : ℝ))) =
      ch'.symm (((r : ℝ) ^ n) • ((v ^ (n : ℤ) : Circle) : ℂ), (0 : ℝ))
    have hq : ((r : ℝ) • (v : ℂ), (0 : ℝ)) ∈ ch.target := by
      rw [show ch.target = branchingCylinder from he]
      simpa using hmem 1 (by norm_num) v
    have h2 := ch.right_inv hq
    have h3 : ch' (p (ch.symm ((r : ℝ) • (v : ℂ), (0 : ℝ)))) =
        (((r : ℝ) ^ n) • ((v ^ (n : ℤ) : Circle) : ℂ), (0 : ℝ)) := by
      refine (hform _ (ch.map_target hq)).trans ?_
      change ((ch (ch.symm _)).1 ^ n, (ch (ch.symm _)).2) = _
      rw [h2]
      simp [mul_pow, zpow_natCast]
    rw [← h3]
    exact (ch'.left_inv (hmaps (ch.map_target hq))).symm
  refine ⟨integralH1.map ℓ integralH1.circleGenerator,
    integralH1.map (chartCircle ch' he' hB' r') integralH1.circleGenerator,
    hD ch' he' hB' (p x) hx (hmaps hxe) r', ?_, ?_⟩
  · rw [← integralH1.map_comp_apply, hpℓ, integralH1.map_comp_apply,
      integralH1.map_zpowMap_circleGenerator, map_zsmul]
  · -- the circle shrinks to the centre of the chart
    have hhom : ((inclusion ((p ⁻¹' K.carrier)ᶜ)).comp ℓ).Homotopic
        ((ContinuousMap.const Unit (ch.symm (0, 0))).comp (ContinuousMap.const Circle ())) := by
      refine ⟨{ toFun := fun q => ch.symm (((1 - (q.1 : ℝ)) * (r : ℝ)) • (q.2 : ℂ), (0 : ℝ))
                continuous_toFun := ?_
                map_zero_left := fun v => ?_
                map_one_left := fun v => ?_ }⟩
      · refine ch.continuousOn_symm.comp_continuous (by fun_prop) fun q => ?_
        rw [show ch.target = branchingCylinder from he]
        exact hmem _ ⟨sub_nonneg.2 q.1.2.2, by linarith [q.1.2.1]⟩ q.2
      · show ch.symm (((1 - (0 : ℝ)) * (r : ℝ)) • (v : ℂ), (0 : ℝ)) = _
        rw [sub_zero, one_mul]
        rfl
      · simp
    rw [← integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hhom,
      integralH1.map_comp_apply]
    have hU : integralH1.map (ContinuousMap.const Circle ()) integralH1.circleGenerator = 0 := by
      rw [integralH1.map_circleGenerator]
      have : FundamentalGroup.circleClass (ContinuousMap.const Circle ()) = 1 :=
        Subsingleton.elim _ _
      rw [this]
      exact map_zero _
    rw [hU, map_zero]

/-- **Cyclic branched covers of prime power order are rational homology spheres.** -/
theorem isRationalHomologySphere (h : IsSmoothCyclicBranchedCover n K o p) (hn : IsPrimePow n) :
    Manifold3.IsRationalHomologySphere (𝓡 3) M := by
  refine ⟨finrank_euclideanSpace_fin, h.1.t2Space, h.1.compactSpace, inferInstance,
    h.connectedSpace, ?_⟩
  have := h.pathConnectedSpace_preimage_compl
  obtain ⟨D, -, hD⟩ := K.exists_complementDegree
  obtain ⟨m, b, hb, hmb, hm0⟩ := h.exists_circle_degree hD
  let x : ↥(p ⁻¹' K.carrierᶜ) := Classical.arbitrary ↥((p ⁻¹' K.carrier)ᶜ)
  let y : ↥K.carrierᶜ := h.coverMap x
  let φ : FundamentalGroup ↥K.carrierᶜ y →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicativeRight
      (D.toAddMonoidHom.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y))
  have hpcK : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  obtain ⟨g, hg⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) y b
  obtain ⟨v, hv⟩ := hb
  have hφt : φ (g.toMul ^ (v⁻¹ : ℤˣ).val) = Multiplicative.ofAdd 1 := by
    have : φ g.toMul = Multiplicative.ofAdd (v : ℤ) := by
      show Multiplicative.ofAdd (D (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y g)) = _
      rw [hg, hv]
    rw [map_zpow, this, ← ofAdd_zsmul, smul_eq_mul, Units.inv_mul]
  set t := g.toMul ^ (v⁻¹ : ℤˣ).val
  have hφ : Function.Surjective φ := fun k =>
    ⟨t ^ k.toAdd, by rw [map_zpow, hφt, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hcyc : IsCyclic (Abelianization (FundamentalGroup ↥K.carrierᶜ y)) :=
    K.isCyclic_abelianization_fundamentalGroup_complement y
  have hker : φ.ker = commutator _ := φ.ker_eq_commutator_of_isCyclic_abelianization hφ
  obtain ⟨_, P, ⟨E⟩, -⟩ :=
    Alexander.Module.exists_square_presentation_of_knot K y (MulEquiv.refl _) φ hφ
  have : Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) := Module.Finite.equiv E.symm
  have hsurj : ∀ a : Alexander.Module φ hφ, ∃ c, (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹]) • c = a :=
    fun a => by
      obtain ⟨c, hc⟩ := Alexander.Module.surjective_T_smul_sub φ hφ hker a
      exact ⟨c, by rw [sub_smul, one_smul]; exact hc⟩
  have hQ := finite_quotient_T_pow_sub_one hsurj hn
  obtain ⟨f, -⟩ := Alexander.Module.exists_addEquiv_quotient_comap_zpowers φ hφ hφt n
  have hfin := Finite.of_equiv _ f.toEquiv
  set G := (Subgroup.zpowers (Multiplicative.ofAdd (n : ℤ))).comap φ
  -- the group of the cover is the preimage of the multiples of `n`
  have hG : Abelianization.kerModPow (FundamentalGroup ↥K.carrierᶜ y) n = G := by
    ext a
    constructor
    · rintro ⟨c, hc⟩
      have hc' := congrArg (Abelianization.lift φ) hc
      simp only [powMonoidHom_apply, map_pow, Abelianization.lift_apply_of] at hc'
      exact Subgroup.mem_zpowers_iff.2 ⟨(Abelianization.lift φ c).toAdd, by
        rw [← hc']
        apply Multiplicative.toAdd.injective
        simp [mul_comm]⟩
    · intro ha
      obtain ⟨j, hj⟩ := Alexander.exists_toAdd_eq_mul φ ha
      refine ⟨Abelianization.of (t ^ j), ?_⟩
      rw [powMonoidHom_apply, ← map_pow]
      refine QuotientGroup.eq.2 ?_
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_zpow, hφt]
      apply Multiplicative.toAdd.injective
      simp [hj]
  have hrange : (FundamentalGroup.map h.coverMap x).range = G := (h.1.range_map x).trans hG
  have hcov : IsCoveringMap (K.carrierᶜ.restrictPreimage p) :=
    h.1.isCoveringMapOn.isCoveringMap_restrictPreimage
  have hinj : Function.Injective (FundamentalGroup.map h.coverMap x) :=
    injective_fundamentalGroup_map_of_isCoveringMap hcov x
  let eG : G ≃* FundamentalGroup _ x :=
    (MulEquiv.subgroupCongr hrange.symm).trans (MonoidHom.ofInjective hinj).symm
  have heG : ∀ a : G, FundamentalGroup.map h.coverMap x (eG a) = a := fun a =>
    congrArg Subtype.val ((MonoidHom.ofInjective hinj).apply_symm_apply _)
  let hom : G →* Multiplicative (integralH1 ↥((p ⁻¹' K.carrier)ᶜ)) :=
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x)).comp
      eG.toMonoidHom
  let Ψ : Additive (Abelianization G) →+ integralH1 ↥((p ⁻¹' K.carrier)ᶜ) :=
    MonoidHom.toAdditiveLeft (Abelianization.lift hom)
  have hΨs : Function.Surjective Ψ := fun z => by
    obtain ⟨c, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ)
      (show ↥((p ⁻¹' K.carrier)ᶜ) from x) z
    refine ⟨Additive.ofMul (Abelianization.of (eG.symm c.toMul)), ?_⟩
    show (Abelianization.lift hom (Abelianization.of (eG.symm c.toMul))).toAdd = _
    rw [Abelianization.lift_apply_of]
    show Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul (eG (eG.symm c.toMul))) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hfm : D (integralH1.map h.coverMap m) ≠ 0 := by
    rw [hmb, map_zsmul, smul_eq_mul, ← hv]
    exact mul_ne_zero (by exact_mod_cast hn.ne_zero) v.ne_zero
  exact finite_of_finite_quotient_zmultiples (hQ := hfin) Ψ hΨs
    (D.toAddMonoidHom.comp (integralH1.map h.coverMap).toAddMonoidHom)
    (integralH1.map (inclusion ((p ⁻¹' K.carrier)ᶜ))).toAddMonoidHom
    h.surjective_map_inclusion_compl hm0 hfm

end Knot.IsSmoothCyclicBranchedCover
