/-
The label of an upper half disc at a cut with a non-zero cell.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SelectedAdjoint
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleConjugates

/-!
# The upper half at a cut with a non-zero cell

Let `t` be right adjoint to the label `s` of a disc and let `t'` be any label into the vector
spaces, both with only scalar transformations of themselves.  A non-zero cell between the cut
`t' ≫ s` and the identity, in either direction, gives a non-zero transformation from `t'` to `t`,
so `t'` is isomorphic to `t` and is again right adjoint to `s`.  In particular, when the upper half
of a cut is known as `t` only up to an equivalence `u` of its slice, a non-zero cell of the step
removes `u`.

## Main results

* `FusionFieldTheory.Handles.nonempty_adjunction_of_cut_ne_zero`: a non-zero cell out of a cut.
* `FusionFieldTheory.Handles.nonempty_adjunction_of_into_cut_ne_zero`: one into a cut.
* `FusionFieldTheory.Handles.eq_smul_id_of_isInvertible`: scalar transformations after an
  equivalence.
-/

open CategoryTheory Module TensorCat TensorCat.FinBimodCat
open CobordismLow.DimensionTwo.DualPart (IsInvertible)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}

/-- After an equivalence a label still has only scalar transformations of itself. -/
theorem eq_smul_id_of_isInvertible {M : FinBimodCat k (vect k) (vect k)} {u : M ⟶ Q}
    (hu : IsInvertible u) {t : Q ⟶ regular (vect k)} (hend : ∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t)
    (x : u ≫ t ⟶ u ≫ t) : ∃ r : k, x = r • 𝟙 (u ≫ t) := by
  obtain ⟨u', ⟨i⟩, ⟨j⟩⟩ := hu
  let e : u' ≫ u ≫ t ≅ t :=
    (α_ u' u t).symm ≪≫ Bicategory.whiskerRightIso j t ≪≫ λ_ t
  obtain ⟨r, hr⟩ := hend (e.inv ≫ u' ◁ x ≫ e.hom)
  refine ⟨r, Boundary.whiskerLeft_injective (D := u') ⟨u, ⟨j.symm⟩, ⟨i.symm⟩⟩ ?_⟩
  have h : u' ◁ (r • 𝟙 (u ≫ t)) = r • 𝟙 (u' ≫ u ≫ t) :=
    ((Bicategory.precomp (regular (vect k)) u').map_smul (f := 𝟙 (u ≫ t)) (r := r)).trans
      (congrArg (r • ·) (Bicategory.whiskerLeft_id _ _))
  rw [h]
  rw [← cancel_epi e.inv, ← cancel_mono e.hom, Category.assoc, hr]
  simp

variable [PerfectField k] [IsSemisimple Q.carrier] {s : regular (vect k) ⟶ Q}
  {t t' : Q ⟶ regular (vect k)}

/-- **A non-zero cell out of a cut.** -/
theorem nonempty_adjunction_of_cut_ne_zero (a : Bicategory.Adjunction s t)
    (hend : ∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t) (hend' : ∀ x : t' ⟶ t', ∃ r : k, x = r • 𝟙 t')
    {η : t' ≫ s ⟶ 𝟙 Q} (hη : η ≠ 0) :
    Nonempty (t' ≅ t) ∧ Nonempty (Bicategory.Adjunction s t') := by
  have : IsSemisimple (regular (vect k)).carrier :=
    (FinTensorCat.isSeparable_vect (k := k)).2.1.toIsSemisimple
  let x : t' ⟶ t := a.homEquiv₂ η ≫ (λ_ t).hom
  have hx : x ≠ 0 := fun h => hη (by
    have h₀ : a.homEquiv₂ η = 0 := (cancel_mono (λ_ t).hom).1 (h.trans Limits.zero_comp.symm)
    have h₁ : (0 : t' ⟶ 𝟙 Q ≫ t) ▷ s = 0 := (Bicategory.postcomp Q s).map_zero _ _
    rw [← a.homEquiv₂.symm_apply_apply η, h₀, Bicategory.Adjunction.homEquiv₂_symm_apply, h₁,
      Limits.zero_comp])
  obtain ⟨g, hg⟩ := Dualizable.exists_bimodule_regular FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect x
  obtain ⟨α, hα⟩ := hend' (x ≫ g)
  obtain ⟨β, hβ⟩ := hend (g ≫ x)
  have hα₁ : α = 1 := smul_left_injective k hx (show α • x = (1 : k) • x by
    calc α • x = (α • 𝟙 t') ≫ x := by rw [Linear.smul_comp, Category.id_comp]
      _ = x := by rw [← hα, Category.assoc, hg]
      _ = (1 : k) • x := (one_smul k x).symm)
  have hβ₁ : β = 1 := smul_left_injective k hx (show β • x = (1 : k) • x by
    calc β • x = x ≫ (β • 𝟙 t) := by rw [Linear.comp_smul, Category.comp_id]
      _ = x := by rw [← hβ, hg]
      _ = (1 : k) • x := (one_smul k x).symm)
  let j : t' ≅ t := ⟨x, g, by rw [hα, hα₁, one_smul], by rw [hβ, hβ₁, one_smul]⟩
  exact ⟨⟨j⟩, ⟨Canon.BicatAdjunction.ofIsoRight a j.symm⟩⟩

/-- **A non-zero cell into a cut.** -/
theorem nonempty_adjunction_of_into_cut_ne_zero (a : Bicategory.Adjunction s t)
    (hend : ∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t) (hend' : ∀ x : t' ⟶ t', ∃ r : k, x = r • 𝟙 t')
    {η : 𝟙 Q ⟶ t' ≫ s} (hη : η ≠ 0) :
    Nonempty (t' ≅ t) ∧ Nonempty (Bicategory.Adjunction s t') := by
  obtain ⟨g, hg⟩ := Dualizable.exists_bimodule_regular FinTensorCat.isSeparable_vect
    FinTensorCat.isSeparable_vect η
  exact nonempty_adjunction_of_cut_ne_zero a hend hend' (η := g) fun h => hη (by
    rw [← hg, h, Limits.zero_comp, Limits.comp_zero])

end FusionFieldTheory.Handles
