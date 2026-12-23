/-
Arrows into a semisimple loop category with a simple unit have sections.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.SectionReflects
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Simple

/-!
# Sections from a simple unit

Let an arrow into an object `o` have a right adjoint and more than one endomorphism, and let the
endomorphisms of `o` form a semisimple abelian category in which the identity is simple. A
non-zero map from the composite with the adjoint to the identity then splits, so the identity is
a retract of that composite.

* `HigherFusion.exists_retract_idHom`: the retract.
* `HigherFusion.hasSection_of_isAdjointPair`: an arrow has a section when its evaluation is
  non-zero and the loops at its target are semisimple with simple unit.
-/

universe v u' v'

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {B : Type u'} [Category.{v'} B] [Abelian B] [TensorCat.IsSemisimple B]

/-- An identity is a retract of the composite of a right adjoint with its arrow when the latter has
more than one endomorphism and the identity is simple in a semisimple abelian model. -/
theorem exists_retract_idHom {n : ℕ} {Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hY : IsCompleteNFoldSegal Y) {o c : Y.Obj} {e : (Y.homSpace c o).Obj}
    {ψ : hoCat.mk o ⟶ hoCat.mk c} (h : IsAdjointPair hY (hoCat.homMk e) ψ)
    (hnt : Nontrivial (hoCat.mk e ⟶ hoCat.mk e)) (R : hoCat (Y.homSpace o o) ⥤ B)
    [R.IsEquivalence] [Simple (R.obj (hoCat.mk (Y.idHom o)))] :
    ∃ (a : hoCat (Y.homSpace o c)) (b : hoCat (Y.homSpace c o)),
      Nonempty (Retract (hoCat.mk (Y.idHom o)) ((compFunctor hY o c o).obj (a, b))) := by
  obtain ⟨p, q, hp, -, ⟨A⟩⟩ := h
  have := full_markedHom hY o o
  have := faithful_markedHom hY o o
  have := full_markedHom hY c o
  have := faithful_markedHom hY c o
  obtain ⟨ie⟩ := nonempty_iso_of_homMk_eq hY hp.symm
  obtain ⟨k⟩ := nonempty_markedHom_comp_iso hY (a := q) (b := p)
    (c := ((compFunctor hY o c o).obj (hoCat.mk q, hoCat.mk p)).as)
    (homMk_compFunctor_obj hY (hoCat.mk q) (hoCat.mk p)).symm
  obtain ⟨k₀⟩ := nonempty_iso_id_markedHom_idHom hY o
  -- maps from the composite to the identity are the endomorphisms of the arrow
  let eq : (hoCat.mk e ⟶ hoCat.mk e) ≃
      ((compFunctor hY o c o).obj (hoCat.mk q, hoCat.mk p) ⟶ hoCat.mk (Y.idHom o)) :=
    (Iso.homCongr ie ie).trans <| (Functor.FullyFaithful.ofFullyFaithful _).homEquiv.trans <|
      (Iso.homCongr (Iso.refl _) (ρ_ _).symm).trans <| A.homEquiv₁.trans <|
        (Iso.homCongr k k₀.symm).trans
          (Functor.FullyFaithful.ofFullyFaithful (markedHom hY o o)).homEquiv.symm
  refine ⟨hoCat.mk q, hoCat.mk p, ?_⟩
  let eR := (Functor.FullyFaithful.ofFullyFaithful R).homEquiv
    (X := (compFunctor hY o c o).obj (hoCat.mk q, hoCat.mk p)) (Y := hoCat.mk (Y.idHom o))
  have := (eq.trans eR).symm.nontrivial
  obtain ⟨t, ht⟩ := exists_ne (0 : R.obj ((compFunctor hY o c o).obj (hoCat.mk q, hoCat.mk p)) ⟶
    R.obj (hoCat.mk (Y.idHom o)))
  have := epi_of_nonzero_to_simple ht
  have := TensorCat.IsSemisimple.isSplitEpi_of_epi t
  exact ⟨{
    i := R.preimage (section_ t)
    r := R.preimage t
    retract := R.map_injective (by simp) }⟩

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x : X.Obj}

/-- **An arrow has a section with a partner** when some 2-morphism from their composite to the
identity has a right adjoint and is non-zero, and the loops at the target are semisimple abelian
with simple unit. -/
theorem hasSection_of_isAdjointPair {f f₀ : (X.homSpace u x).Obj} {g g₀ : (X.homSpace x u).Obj}
    {c : (X.homSpace x x).Obj} (τ : (arrowSpan hX x u x).Point g₀ f₀ c)
    (ig : hoCat.mk g₀ ≅ hoCat.mk g) (if₀ : hoCat.mk f₀ ≅ hoCat.mk f)
    {e : ((X.homSpace x x).homSpace c (X.idHom x)).Obj}
    {ψ : hoCat.mk (X.idHom x) ⟶ hoCat.mk c}
    (h : IsAdjointPair (isCompleteNFoldSegal_homSpace hX x x) (hoCat.homMk e) ψ)
    (hnt : Nontrivial (hoCat.mk e ⟶ hoCat.mk e))
    (R : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B) [R.IsEquivalence]
    [Simple (R.obj (hoCat.mk ((X.homSpace x x).idHom (X.idHom x))))] : HasSection hX f g := by
  obtain ⟨a, b, hab⟩ := exists_retract_idHom _ h hnt R
  exact ⟨g₀, f₀, c, τ, a, b, ⟨ig⟩, ⟨if₀⟩, hab⟩

end HigherFusion

end
