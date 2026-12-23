import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentCone

/-!
# Linear images of straightened submanifolds

A subset of a finite-dimensional space that is straightened near each of its points by local
diffeomorphisms is, after an injective linear map, a submanifold given by local equations, and its
tangent spaces are the images of the spans of the tangent cones.

## Main results

* `HigherBord.isSubmanifold_image_of_isFibrewiseSubmanifold`
* `HigherBord.tangentSpace_image_of_isFibrewiseSubmanifold`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {n : ℕ} {S : Set E}

/-- The image of a straightened submanifold under an injective linear map has a local defining
submersion at each of its points. -/
theorem exists_isLocalEquation_image (hS : IsFibrewiseSubmanifold n (S ×ˢ (univ : Set PUnit.{1})))
    (L : E →L[ℝ] E') (hL : Function.Injective L) {x : E} (hx : x ∈ S) :
    ∃ (c : ℕ) (F : E' → Fin c → ℝ), IsLocalEquation (L '' S) (L x) F := by
  obtain ⟨Φ, W, hpΦ, -, hsnd, hs, hs', hmem⟩ := hS (x, PUnit.unit) ⟨hx, mem_univ _⟩
  obtain ⟨-, hAB⟩ := span_tangentConeAt_eq_map (S := S ×ˢ (univ : Set PUnit.{1}))
    (p := (x, PUnit.unit)) ⟨hx, mem_univ _⟩ hpΦ hsnd hs hs' hmem
  set A := fibreDeriv (fun q ↦ (Φ q).1) (x, PUnit.unit)
  set B := fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ (x, PUnit.unit))
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_leftInverse_of_injective (L : E →ₗ[ℝ] E')
    (LinearMap.ker_eq_bot.2 hL)
  let R : E' →L[ℝ] E := R₀.toContinuousLinearMap
  have hR : ∀ v, R (L v) = v := fun v ↦ DFunLike.congr_fun hR₀ v
  obtain ⟨r₀, hr₀⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  let K : Submodule ℝ E := LinearMap.ker r₀
  have hr : ∀ w : W, r₀ w = w := fun w ↦ DFunLike.congr_fun hr₀ w
  let π : E →L[ℝ] K := LinearMap.toContinuousLinearMap
    ((LinearMap.id - W.subtype.comp r₀).codRestrict K fun y ↦ by simp [K, hr])
  have hπ : ∀ y, (π y : E) = y - r₀ y := fun _ ↦ rfl
  have hπK : ∀ k : K, π k = k := fun k ↦ Subtype.ext (by
    rw [hπ, show r₀ (k : E) = 0 from k.2]
    simp)
  have hπ0 : ∀ y, π y = 0 ↔ y ∈ W := fun y ↦ by
    rw [Subtype.ext_iff, hπ, Submodule.coe_zero, sub_eq_zero]
    exact ⟨fun h ↦ h ▸ (r₀ y).2, fun h ↦ congrArg Subtype.val (hr ⟨y, h⟩).symm⟩
  let N : Submodule ℝ E' := LinearMap.ker (R : E' →ₗ[ℝ] E)
  let P : E' →L[ℝ] N := (ContinuousLinearMap.id ℝ E' - L.comp R).codRestrict N fun y ↦ by
    simp [N, hR]
  have hP : ∀ y, (P y : E') = y - L (R y) := fun _ ↦ rfl
  let ψ : E → E := fun e ↦ (Φ (e, PUnit.unit)).1
  let F : E' → K × N := fun y ↦ (π (ψ (R y)), P y)
  let O : Set E' := {y | (R y, PUnit.unit) ∈ Φ.source}
  have hO : IsOpen O := Φ.open_source.preimage (R.continuous.prodMk continuous_const)
  have hxO : L x ∈ O := show (R (L x), PUnit.unit) ∈ Φ.source by rw [hR]; exact hpΦ
  have hψ : ∀ y ∈ O, ContDiffAt ℝ ∞ (fun y ↦ ψ (R y)) y := fun y hy ↦
    (hs.1 (R y, PUnit.unit) hy).comp y R.contDiff.contDiffAt
  have hsm : ContDiffOn ℝ ∞ F O := fun y hy ↦
    ((π.contDiff.contDiffAt.comp y (hψ y hy)).prodMk P.contDiff.contDiffAt).contDiffWithinAt
  have hd : HasFDerivAt F ((π.comp (A.comp R)).prod P) (L x) := by
    have h₁ : HasFDerivAt ψ A (R (L x)) := by
      rw [hR]
      exact hs.hasFDerivAt (q := (x, PUnit.unit)) hpΦ
    exact (π.hasFDerivAt.comp (L x) (h₁.comp (L x) R.hasFDerivAt)).prodMk P.hasFDerivAt
  have hzero : (L '' S) ∩ O = F ⁻¹' {0} ∩ O := by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
    intro hy
    have hiff : R y ∈ S ↔ π (ψ (R y)) = 0 := by
      rw [hπ0]
      exact ⟨fun h ↦ (hmem _ hy).1 ⟨h, mem_univ _⟩, fun h ↦ ((hmem _ hy).2 h).1⟩
    constructor
    · rintro ⟨e, he, rfl⟩
      refine Prod.ext (hiff.1 (by rwa [hR])) (Subtype.ext ?_)
      change (P (L e) : E') = 0
      rw [hP, hR, sub_self]
    · intro h
      refine ⟨R y, hiff.2 (congrArg Prod.fst h), ?_⟩
      have h₂ : (P y : E') = 0 := congrArg Subtype.val (congrArg Prod.snd h)
      rw [hP, sub_eq_zero] at h₂
      exact h₂.symm
  have hsub : IsLocalDefiningSubmersion (L '' S) (L x) F := by
    refine ⟨O, hO, hxO, hsm, hzero, (L.comp (B.comp K.subtypeL)).coprod N.subtypeL, ?_⟩
    rw [hd.fderiv]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    obtain ⟨k, m⟩ := z
    have hm : R (m : E') = 0 := m.2
    have hAB' : A (B k) = k := DFunLike.congr_fun hAB (k : E)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [hR, hm, hAB', hπK]
    · simp [hP, hR, hm]
  obtain ⟨c, F', hF', -⟩ := hsub.exists_isLocalEquation
  exact ⟨c, F', hF'⟩

/-- The tangent space of the image of a straightened submanifold under an injective linear map is
the image of the span of the tangent cone. -/
theorem tangentSpace_image_of_isFibrewiseSubmanifold
    (hS : IsFibrewiseSubmanifold n (S ×ˢ (univ : Set PUnit.{1})))
    (L : E →L[ℝ] E') (hL : Function.Injective L) {x : E} (hx : x ∈ S) :
    tangentSpace (L '' S) (L x) =
      (Submodule.span ℝ (tangentConeAt ℝ S x)).map (L : E →ₗ[ℝ] E') := by
  obtain ⟨c, F, hF⟩ := exists_isLocalEquation_image hS L hL hx
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_leftInverse_of_injective (L : E →ₗ[ℝ] E')
    (LinearMap.ker_eq_bot.2 hL)
  have hcone : tangentConeAt ℝ (L '' S) (L x) = L '' tangentConeAt ℝ S x :=
    tangentConeAt_image L R₀.toContinuousLinearMap (fun v ↦ DFunLike.congr_fun hR₀ v) S x
  rw [Submodule.map_span, ContinuousLinearMap.coe_coe, ← hcone,
    ← coe_tangentSpace_eq_tangentConeAt hF (mem_image_of_mem _ hx), Submodule.span_eq]

/-- The image of a straightened submanifold under an injective linear map is a submanifold given
by local equations. -/
theorem isSubmanifold_image_of_isFibrewiseSubmanifold
    (hS : IsFibrewiseSubmanifold n (S ×ˢ (univ : Set PUnit.{1})))
    (L : E →L[ℝ] E') (hL : Function.Injective L) : IsSubmanifold n (L '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, F, hF⟩ := exists_isLocalEquation_image hS L hL hx
  refine ⟨c, F, ?_, hF⟩
  have hT : Module.finrank ℝ (tangentSpace (L '' S) (L x)) = n := by
    rw [tangentSpace_image_of_isFibrewiseSubmanifold hS L hL hx]
    refine (Submodule.equivMapOfInjective (L : E →ₗ[ℝ] E') hL _).finrank_eq.symm.trans ?_
    have h := hS.finrank_span_tangentConeAt (p := (x, PUnit.unit)) ⟨hx, mem_univ _⟩
    rwa [show {e | (e, PUnit.unit) ∈ S ×ˢ (univ : Set PUnit.{1})} = S from by ext; simp] at h
  rw [tangentSpace_eq_ker hF (mem_image_of_mem _ hx)] at hT
  have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (L x) : E' →ₗ[ℝ] Fin c → ℝ)
  rw [LinearMap.range_eq_top.2 hF.2.1, finrank_top, Module.finrank_fin_fun] at h
  omega

end HigherBord
