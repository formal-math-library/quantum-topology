/-
The parallel of a tube of the lift of a knot is a multiple of the meridian.
-/
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftedKnot
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Knot.TubeTransfer
import Mathlib.RingTheory.FiniteType

/-!
# The parallel of a tube of the lift of a knot

Near the knot the covering sends a tube of the lift into a tube of the knot, whose group is
commutative and contains an element `t` of degree one.  An element of the group of the knot in the
kernel of the degree which commutes with `t` gives a class of the Alexander module fixed by the
variable, hence zero as the variable less one is a surjective, so injective, endomorphism.
Therefore the classes of the tube of the lift are multiples of one class, that of the meridian:
the knot lifts to a null-homologous curve of the cover.

## Main results

* `CassonGordon.toAdd_apply_eq_zsmul_of_commute`: the algebra.
* `Knot.IsSmoothCyclicBranchedCover.exists_parallel_eq_zsmul_meridian`: the theorem.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open Set Metric AlgebraicTopology SingularHomology Topology

noncomputable section

namespace CassonGordon

/-- Let `G` contain the kernel of a surjection `φ` onto the integers on whose Alexander module
the variable less one is injective.  A homomorphism of `G` to an abelian group sends an element
of degree `i n` which commutes with an element `t` of degree one to `i` times the image of
`t ^ n`. -/
theorem toAdd_apply_eq_zsmul_of_commute {P H : Type*} [Group P] [AddCommGroup H]
    (φ : P →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hinj : Function.Injective fun a : Alexander.Module φ hφ =>
      (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹]) • a)
    {G : Subgroup P} (hG : φ.ker ≤ G) (Ψ : G →* Multiplicative H) {t : P}
    (ht : φ t = Multiplicative.ofAdd 1) (n : ℕ) (htn : t ^ (n : ℤ) ∈ G) {g : P} (hg : g ∈ G)
    (hcomm : Commute g t) {i : ℤ} (hi : (φ g).toAdd = i * n) :
    (Ψ ⟨g, hg⟩).toAdd = i • (Ψ ⟨t ^ (n : ℤ), htn⟩).toAdd := by
  set k : P := g * (t ^ ((n : ℤ) * i))⁻¹ with hk
  have hkmem : k ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht]
    apply Multiplicative.toAdd.injective
    simp [hi, mul_comm]
  have hfix : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • Alexander.Module.mk φ hφ ⟨k, hkmem⟩ =
      Alexander.Module.mk φ hφ ⟨k, hkmem⟩ := by
    rw [Alexander.T_one_smul_mk φ hφ t ht]
    refine congrArg _ (Subtype.ext ?_)
    have hc : Commute k t := hcomm.mul_left (((Commute.refl t).zpow_left _).inv_left)
    show t * k * t⁻¹ = k
    rw [← hc.eq, mul_inv_cancel_right]
  have h0 : Alexander.Module.mk φ hφ ⟨k, hkmem⟩ = 0 := hinj (by
    simp only [sub_smul, one_smul, hfix, sub_self, smul_zero])
  have hΨ : Ψ ⟨k, hG hkmem⟩ = 1 := by
    have h1 := Alexander.Module.lift_mk φ hφ (Ψ.comp (Subgroup.inclusion hG)) ⟨k, hkmem⟩
    rw [h0, map_zero] at h1
    exact Multiplicative.toAdd.injective h1.symm
  have hgk : (⟨g, hg⟩ : G) = ⟨k, hG hkmem⟩ * ⟨t ^ (n : ℤ), htn⟩ ^ i := Subtype.ext (by
    show g = k * (t ^ (n : ℤ)) ^ i
    rw [← zpow_mul, hk, inv_mul_cancel_right])
  rw [hgk, map_mul, map_zpow, hΨ, one_mul, toAdd_zpow]

/-- The class of the image of a loop is the image of its class, the base point rewritten. -/
theorem loopClass_mapOfEq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (hy : f x = y) (a : FundamentalGroup X x) :
    Hurewicz.loopClass (coeffEquiv.{0} ℤ) y (Additive.ofMul (FundamentalGroup.mapOfEq f hy a)) =
      integralH1.map f (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul a)) := by
  subst hy
  refine Eq.trans ?_ (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) f x (Additive.ofMul a)).symm
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- The punctured tube is the product of the circle and the group of nonzero complex numbers. -/
def circleTubeMapUnitsHomeomorph : PuncturedTube ≃ₜ Circle × ℂˣ :=
  ({ toFun := fun q => (q.1.1, ⟨q.1.2, q.2⟩)
     invFun := fun v => ⟨(v.1, v.2.1), v.2.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
       ((continuous_snd.comp continuous_subtype_val).subtype_mk fun q => q.2)
     continuous_invFun := (continuous_fst.prodMk
       (continuous_subtype_val.comp continuous_snd)).subtype_mk fun v => v.2.2 } :
    PuncturedTube ≃ₜ Circle × {w : ℂ // w ≠ 0}).trans
    ((Homeomorph.refl Circle).prodCongr (unitsHomeomorphNeZero (G₀ := ℂ)).symm)

/-- The fundamental group of the punctured tube is commutative. -/
theorem mul_comm_puncturedTube (x : PuncturedTube) (a b : FundamentalGroup PuncturedTube x) :
    a * b = b * a :=
  FundamentalGroup.mul_comm_of_homeomorph circleTubeMapUnitsHomeomorph
    (fun y => FundamentalGroup.mul_comm_of_isTopologicalGroup y) x a b

/-- The punctured tube is path connected. -/
theorem pathConnectedSpace_puncturedTube : PathConnectedSpace PuncturedTube := by
  suffices IsPathConnected {q : Circle × ℂ | q.2 ≠ 0} from
    isPathConnected_iff_pathConnectedSpace.1 this
  have h : {q : Circle × ℂ | q.2 ≠ 0} = (univ : Set Circle) ×ˢ ({0}ᶜ : Set ℂ) := by
    ext q
    simp
  rw [h]
  exact isPathConnected_univ.prod (isPathConnected_compl_singleton_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num) 0)

/-- The squeeze of the punctured tube towards its core, to radius `r`. -/
def squeezePunctured {r : ℝ} (hr : 0 < r) : C(PuncturedTube, PuncturedTube) :=
  ⟨fun q => ⟨(q.1.1, (r / (1 + ‖q.1.2‖)) • q.1.2),
      smul_ne_zero (div_pos hr (by positivity)).ne' q.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_const.div (continuous_const.add (continuous_norm.comp
        (continuous_snd.comp continuous_subtype_val)))
          fun (q : PuncturedTube) =>
            (add_pos_of_pos_of_nonneg one_pos (norm_nonneg q.1.2)).ne').smul
          (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩

/-- The squeezed points are within the radius. -/
theorem norm_squeezePunctured_le {r : ℝ} (hr : 0 < r) (q : PuncturedTube) :
    ‖(squeezePunctured hr q).1.2‖ ≤ r := by
  show ‖(r / (1 + ‖q.1.2‖)) • q.1.2‖ ≤ r
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity)), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg q.1.2]

/-- The squeeze is homotopic to the identity. -/
theorem homotopic_squeezePunctured {r : ℝ} (hr : 0 < r) :
    (squeezePunctured hr).Homotopic (ContinuousMap.id PuncturedTube) := by
  have hne : ∀ z : unitInterval × PuncturedTube,
      ((1 - (z.1 : ℝ)) * (r / (1 + ‖z.2.1.2‖)) + z.1) • z.2.1.2 ≠ 0 := fun z => by
    refine smul_ne_zero (ne_of_gt ?_) z.2.2
    have h3 : 0 < r / (1 + ‖z.2.1.2‖) := div_pos hr (by positivity)
    rcases z.1.2.1.eq_or_lt with h | h
    · rw [← h]; simpa using h3
    · have : 0 ≤ (1 - (z.1 : ℝ)) * (r / (1 + ‖z.2.1.2‖)) :=
        mul_nonneg (sub_nonneg.2 z.1.2.2) h3.le
      linarith
  have hc : Continuous fun z : unitInterval × PuncturedTube =>
      ((1 - (z.1 : ℝ)) * (r / (1 + ‖z.2.1.2‖)) + z.1) • z.2.1.2 := by
    refine Continuous.smul (Continuous.add (Continuous.mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ?_)
      (continuous_subtype_val.comp continuous_fst))
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact continuous_const.div (continuous_const.add (continuous_norm.comp
      (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
      fun z => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg z.2.1.2)).ne'
  refine ⟨⟨⟨fun z => ⟨(z.2.1.1, _), hne z⟩,
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk hc).subtype_mk _⟩,
    fun q => ?_, fun q => ?_⟩⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp [squeezePunctured]
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp

end CassonGordon

namespace Knot.IsSmoothCyclicBranchedCover

open CassonGordon

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The parallel of a tube of the lift is a multiple of the meridian.** -/
theorem exists_parallel_eq_zsmul_meridian (h : IsSmoothCyclicBranchedCover n K o p)
    {τ : C(Circle × ℂ, M)} (hτ : IsOpenEmbedding τ)
    (hrel : ∀ q, τ q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0)
    (hcov : ∀ x, x ∉ (p ⁻¹' K.carrier)ᶜ → x ∈ range τ) :
    ∃ k : ℤ, integralH1.map (parallelCurve hrel) integralH1.circleGenerator =
      k • integralH1.map (meridianCurve hrel) integralH1.circleGenerator := by
  have := h.pathConnectedSpace_preimage_compl
  have := pathConnectedSpace_puncturedTube
  have hpcK : PathConnectedSpace ↥K.carrierᶜ := K.pathConnectedSpace_complement_sphere
  obtain ⟨D, -, hD⟩ := K.exists_complementDegree
  obtain ⟨m₀, b, hb, hmb, hm₀⟩ := h.exists_circle_degree hD
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := h.surjective (K 0 0)
    exact (h.2.2.1 x (hx ▸ K.carrier_fin_one ▸ mem_range_self 0)).1
  -- a tube of the knot and its meridian
  obtain ⟨TK⟩ := Tube.nonempty_sphere K
  set τK := TK.circleTubeMap
  have hrelK : ∀ q, τK q ∈ K.carrierᶜ ↔ q.2 ≠ 0 := TK.circleTubeMap_notMem_carrier_iff
  set pK := punctureMap hrelK
  have hunit : IsUnit (D (integralH1.map (meridianCurve hrelK) integralH1.circleGenerator)) := by
    have h0 : integralH1.map (inclusion K.carrierᶜ) b = 0 := by
      have hsc : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
      let y₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := K 0 0
      obtain ⟨c, hc⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) y₀
        (integralH1.map (inclusion K.carrierᶜ) b)
      rw [← hc, Subsingleton.elim c 0, map_zero]
    obtain ⟨k, hk⟩ := exists_eq_zsmul_of_map_inclusion_eq_zero TK.isOpenEmbedding_circleTubeMap
      K.isClosed_carrier.isOpen_compl hrelK
      (fun x hx => TK.carrier_subset_range_circleTubeMap (not_not.1 hx)) h0
    rw [hk, map_zsmul, smul_eq_mul] at hb
    exact (IsUnit.mul_iff.1 hb).2
  -- a squeeze of the tube of the lift, carried into the tube of the knot
  obtain ⟨r, hr, hrT⟩ : ∃ r > 0, ∀ q : Circle × ℂ, ‖q.2‖ ≤ r → p (τ q) ∈ range τK := by
    have hO : IsOpen ((fun q => p (τ q)) ⁻¹' range τK) :=
      TK.isOpenEmbedding_circleTubeMap.isOpen_range.preimage (h.1.continuous.comp τ.continuous)
    have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ (fun q => p (τ q)) ⁻¹' range τK := by
      rintro q ⟨-, hq⟩
      exact TK.carrier_subset_range_circleTubeMap
        (not_not.1 fun hne => (hrel q).1 hne hq)
    obtain ⟨u, v, -, hv, hu0, hv0, huv⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hO hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    exact ⟨ε / 2, by positivity, fun q hq => huv ⟨hu0 (mem_univ _),
      hball (mem_ball_zero_iff.2 (by linarith))⟩⟩
  let e : C(PuncturedTube, ↥((p ⁻¹' K.carrier)ᶜ)) :=
    (punctureMap hrel).comp (squeezePunctured hr)
  have hmemK : ∀ q, p (e q).1 ∈ range τK := fun q =>
    hrT (squeezePunctured hr q).1 (norm_squeezePunctured_le hr q)
  let lift : C(PuncturedTube, Circle × ℂ) :=
    ⟨fun q => TK.isOpenEmbedding_circleTubeMap.isEmbedding.toHomeomorph.symm ⟨p (e q).1, hmemK q⟩,
      TK.isOpenEmbedding_circleTubeMap.isEmbedding.toHomeomorph.symm.continuous.comp
        ((h.1.continuous.comp (continuous_subtype_val.comp e.continuous)).subtype_mk hmemK)⟩
  have hlift : ∀ q, τK (lift q) = p (e q).1 := fun q => congrArg Subtype.val
    (TK.isOpenEmbedding_circleTubeMap.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmemK q⟩)
  let Φ : C(PuncturedTube, PuncturedTube) :=
    ⟨fun q => ⟨lift q, (hrelK _).1 (by rw [hlift]; exact (e q).2)⟩,
      lift.continuous.subtype_mk _⟩
  have hΦ : ∀ q, pK (Φ q) = h.coverMap (e q) := fun q => Subtype.ext (hlift q)
  let q₀ : PuncturedTube := ⟨(1, 1), one_ne_zero⟩
  let x : ↥(p ⁻¹' K.carrierᶜ) := e q₀
  let y : ↥K.carrierᶜ := h.coverMap x
  have hy : pK (Φ q₀) = y := hΦ q₀
  -- the degree and an element of degree one in the tube
  let φ : FundamentalGroup ↥K.carrierᶜ y →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicativeRight
      (D.toAddMonoidHom.comp (Hurewicz.loopClass (coeffEquiv.{0} ℤ) y))
  obtain ⟨aT, haT⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) (Φ q₀)
    (integralH1.map (torusIn.comp (FundamentalGroup.sliceRight 1)) integralH1.circleGenerator)
  obtain ⟨v, hv⟩ := hunit
  set t₀ := FundamentalGroup.mapOfEq pK hy aT.toMul
  have ht₀ : φ t₀ = Multiplicative.ofAdd (v : ℤ) := by
    show Multiplicative.ofAdd (D (Hurewicz.loopClass _ y (Additive.ofMul t₀))) = _
    rw [loopClass_mapOfEq pK hy, hv]
    refine congrArg (fun c => Multiplicative.ofAdd (D c)) ?_
    rw [show Additive.ofMul aT.toMul = aT from rfl, haT, ← integralH1.map_comp_apply]
    rfl
  set t := t₀ ^ (v⁻¹ : ℤˣ).val
  have hφt : φ t = Multiplicative.ofAdd 1 := by
    rw [map_zpow, ht₀, ← ofAdd_zsmul, smul_eq_mul, Units.inv_mul]
  have hφ : Function.Surjective φ := fun k =>
    ⟨t ^ k.toAdd, by rw [map_zpow, hφt, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hcyc : IsCyclic (Abelianization (FundamentalGroup ↥K.carrierᶜ y)) :=
    K.isCyclic_abelianization_fundamentalGroup_complement y
  have hker : φ.ker = commutator _ := φ.ker_eq_commutator_of_isCyclic_abelianization hφ
  obtain ⟨_, P, ⟨E⟩, -⟩ :=
    Alexander.Module.exists_square_presentation_of_knot K y (MulEquiv.refl _) φ hφ
  have : Module.Finite ℤ[T;T⁻¹] (Alexander.Module φ hφ) := Module.Finite.equiv E.symm
  have hinjA : Function.Injective fun a : Alexander.Module φ hφ =>
      (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹]) • a :=
    OrzechProperty.injective_of_surjective_endomorphism
      (DistribSMul.toLinearMap ℤ[T;T⁻¹] (Alexander.Module φ hφ)
        (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹])) fun a => by
      obtain ⟨c, hc⟩ := Alexander.Module.surjective_T_smul_sub φ hφ hker a
      exact ⟨c, by
        show (LaurentPolynomial.T 1 - 1 : ℤ[T;T⁻¹]) • c = a
        rw [sub_smul, one_smul]
        exact hc⟩
  -- the group of the cover inside the group of the knot
  set G := (FundamentalGroup.map h.coverMap x).range
  have hGk : G = Abelianization.kerModPow _ n := h.1.range_map x
  have hkerG : φ.ker ≤ G := fun a ha => by
    rw [hGk]
    refine ⟨1, ?_⟩
    rw [map_one]
    exact ((QuotientGroup.eq_one_iff a).2 (hker ▸ ha)).symm
  have htn : t ^ (n : ℤ) ∈ G := by
    rw [hGk]
    refine ⟨Abelianization.of t, ?_⟩
    rw [powMonoidHom_apply, zpow_natCast, map_pow]
  have hinj : Function.Injective (FundamentalGroup.map h.coverMap x) :=
    injective_fundamentalGroup_map_of_isCoveringMap
      h.1.isCoveringMapOn.isCoveringMap_restrictPreimage x
  let Ψ : G →* Multiplicative (integralH1 ↥((p ⁻¹' K.carrier)ᶜ)) :=
    (AddMonoidHom.toMultiplicativeRight (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x)).comp
      (MonoidHom.ofInjective hinj).symm.toMonoidHom
  set c₀ := (Ψ ⟨t ^ (n : ℤ), htn⟩).toAdd
  let f : integralH1 ↥((p ⁻¹' K.carrier)ᶜ) →ₗ[ℤ] ℤ := D.comp (integralH1.map h.coverMap)
  -- the classes of the tube are multiples of one class
  have key : ∀ z : integralH1 PuncturedTube, ∃ i : ℤ,
      f (integralH1.map (punctureMap hrel) z) = i * n ∧
        integralH1.map (punctureMap hrel) z = i • c₀ := by
    intro z
    obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) q₀ z
    induction a using Additive.rec with | ofMul a =>
    have he : integralH1.map (punctureMap hrel)
        (Hurewicz.loopClass (coeffEquiv.{0} ℤ) q₀ (Additive.ofMul a)) =
        Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
          (Additive.ofMul (FundamentalGroup.map e q₀ a)) := by
      have h1 : integralH1.map e = integralH1.map (punctureMap hrel) := by
        rw [integralH1.map_comp, integralH1.map_eq_of_homotopic (homotopic_squeezePunctured hr),
          integralH1.map_id]
        rfl
      rw [← h1]
      exact Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) e q₀ (Additive.ofMul a)
    set g := FundamentalGroup.map h.coverMap x (FundamentalGroup.map e q₀ a)
    have hg : g = FundamentalGroup.mapOfEq pK hy (FundamentalGroup.map Φ q₀ a) := by
      induction a using Path.Homotopic.Quotient.ind with
      | mk γ =>
        rw [FundamentalGroup.mapOfEq_apply]
        change Path.Homotopic.Quotient.mk ((γ.map e.continuous).map h.coverMap.continuous) =
          (Path.Homotopic.Quotient.mk ((γ.map Φ.continuous).map pK.continuous)).cast _ _
        rw [← Path.Homotopic.Quotient.mk_cast]
        exact congrArg Path.Homotopic.Quotient.mk
          (Path.ext (funext fun s => (hΦ (γ s)).symm))
    have hcomm : Commute g t := by
      rw [hg]
      have hc : Commute (FundamentalGroup.map Φ q₀ a) aT.toMul := mul_comm_puncturedTube _ _ _
      exact (hc.map (FundamentalGroup.mapOfEq pK hy)).zpow_right _
    have hval : f (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
        (Additive.ofMul (FundamentalGroup.map e q₀ a))) = (φ g).toAdd :=
      congrArg D (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) h.coverMap x _)
    obtain ⟨i, hi⟩ := h.dvd_map_coverMap D (Hurewicz.loopClass (coeffEquiv.{0} ℤ) x
      (Additive.ofMul (FundamentalGroup.map e q₀ a)))
    have hi' : (φ g).toAdd = i * n := by
      rw [← hval, mul_comm]
      exact hi
    refine ⟨i, by rw [he, hval, hi'], ?_⟩
    have h2 := toAdd_apply_eq_zsmul_of_commute φ hφ hinjA hkerG Ψ hφt n htn
      (g := g) ⟨_, rfl⟩ hcomm hi'
    rw [he, ← h2]
    refine congrArg (fun c => Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul c)) ?_
    exact ((MonoidHom.ofInjective hinj).symm_apply_eq.2 (Subtype.ext rfl)).symm
  obtain ⟨i, hi, hiμ⟩ := key
    (integralH1.map (torusIn.comp (FundamentalGroup.sliceRight 1)) integralH1.circleGenerator)
  obtain ⟨j, -, hjπ⟩ := key
    (integralH1.map (torusIn.comp (FundamentalGroup.sliceLeft 1)) integralH1.circleGenerator)
  rw [← integralH1.map_comp_apply] at hi hiμ hjπ
  -- the meridian has degree `± n`
  obtain ⟨k, hk⟩ := exists_eq_zsmul_of_map_inclusion_eq_zero hτ
    (K.isClosed_carrier.preimage h.1.continuous).isOpen_compl hrel hcov hm₀
  have hfm : f m₀ = n * D b := by
    show D (integralH1.map h.coverMap m₀) = _
    rw [hmb, map_zsmul, smul_eq_mul]
  have hμ : IsUnit i := by
    have h1 : f m₀ = k * (i * n) := by
      rw [hk, map_zsmul, smul_eq_mul]
      exact congrArg (k * ·) hi
    have h2 : D b = k * i := by
      have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      refine mul_left_cancel₀ hn' ?_
      rw [← hfm, h1]
      ring
    rw [h2] at hb
    exact (IsUnit.mul_iff.1 hb).2
  obtain ⟨u, rfl⟩ := hμ
  refine ⟨j * (u⁻¹ : ℤˣ).val, ?_⟩
  refine hjπ.trans ?_
  show j • c₀ = _
  rw [show integralH1.map (meridianCurve hrel) integralH1.circleGenerator = (u : ℤ) • c₀ from hiμ,
    smul_smul, mul_assoc, Units.inv_mul, mul_one]

end Knot.IsSmoothCyclicBranchedCover
