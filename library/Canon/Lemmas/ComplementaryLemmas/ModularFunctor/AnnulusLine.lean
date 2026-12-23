/-
The spaces of labelled annuli are lines, so that coefficients beside them can be read off.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.SliceValue
import Mathlib.RingTheory.PiTensorProduct

/-!
# Coefficients beside labelled annuli

A modular functor sends an annulus with dual labels to a line. So if a vector of the space of a
surface with several annuli is given, and a nonzero vector for every annulus, then there is exactly
one vector for the rest of the surface of which the given one is the tensor product with these.

* `ComplementaryLemmas.bijective_tmul_tprod`: tensoring with a tensor product of nonzero elements of lines
  is bijective.
* `ComplementaryLemmas.bijective_tmul_annulusStackElement`: the case of annuli with dual labels.
* `ComplementaryLemmas.existsUnique_annulusStack_coeff`: the coefficient exists and is unique.
-/

open ModularFunctor ModularFunctor.LabelSet TensorProduct

namespace ComplementaryLemmas

/-- Tensoring with a tensor product of nonzero elements of lines is bijective. -/
theorem bijective_tmul_tprod {k E : Type*} [Field k] [AddCommGroup E] [Module k E] {ι : Type*}
    [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (hW : ∀ i, Module.finrank k (W i) = 1) (w : ∀ i, W i) (hw : ∀ i, w i ≠ 0) :
    Function.Bijective fun u : E => u ⊗ₜ[k] (⨂ₜ[k] i, w i) := by
  classical
  have e (i : ι) : ∃ e : W i ≃ₗ[k] k, e (w i) = 1 := by
    let f := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (W i) (w i))
      ⟨smul_left_injective k (hw i), (finrank_eq_one_iff_of_nonzero' (w i) (hw i)).1 (hW i)⟩
    exact ⟨f.symm, f.symm_apply_eq.2 (one_smul k (w i)).symm⟩
  choose e he using e
  let F : (⨂[k] i, W i) ≃ₗ[k] k :=
    (PiTensorProduct.congr e).trans (PiTensorProduct.constantBaseRingEquiv ι k).toLinearEquiv
  have hF : F (⨂ₜ[k] i, w i) = 1 := by
    simp [F, he]
  have h : (fun u : E => (LinearEquiv.lTensor E F).trans (TensorProduct.rid k E)
      (u ⊗ₜ[k] (⨂ₜ[k] i, w i))) = id := by
    funext u
    simp [hF]
  exact (Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).1 (h ▸ Function.bijective_id)

variable {L : Type} [LabelSet L] [Finite L]

/-- The space of an annulus with dual labels is a line. -/
theorem finrank_annulus (V : ModularFunctor L) {A : StandardSurface 2}
    (hA : A.toExtendedSurface.IsAnnulus) (a : L) :
    Module.finrank ℂ (V.space (A.labeled ![a, dual a])) = 1 := by
  refine (V.annulus (A.labeled ![a, dual a]) hA (A.numbering 1) (A.numbering 0) ?_).1 ?_
  · exact fun h => one_ne_zero (A.numbering.injective h)
  · simp [StandardSurface.labeled]

/-- Tensoring with nonzero vectors of annuli with dual labels is bijective. -/
theorem bijective_tmul_annulusStackElement (V : ModularFunctor L) {A : StandardSurface 2}
    (hA : A.toExtendedSurface.IsAnnulus) {β : ∀ a : L, V.space (A.labeled ![a, dual a])}
    (hβ : ∀ a, β a ≠ 0) {ι : Type} [Fintype ι] (l : ι → L) {E : Type*} [AddCommGroup E]
    [Module ℂ E] : Function.Bijective fun u : E => u ⊗ₜ[ℂ] V.annulusStackElement A β l :=
  bijective_tmul_tprod (fun i => finrank_annulus V hA (l i)) _ fun i => hβ (l i)

/-- A vector beside annuli with dual labels has exactly one coefficient for given nonzero vectors of
these annuli. -/
theorem existsUnique_annulusStack_coeff (V : ModularFunctor L) {A : StandardSurface 2}
    (hA : A.toExtendedSurface.IsAnnulus) {β : ∀ a : L, V.space (A.labeled ![a, dual a])}
    (hβ : ∀ a, β a ≠ 0) {ι : Type} [Fintype ι] (l : ι → L) {E : Type*} [AddCommGroup E]
    [Module ℂ E] (z : E ⊗[ℂ] V.annulusStackSpace A l) :
    ∃! u : E, u ⊗ₜ[ℂ] V.annulusStackElement A β l = z :=
  (bijective_tmul_annulusStackElement V hA hβ l).existsUnique z

end ComplementaryLemmas
