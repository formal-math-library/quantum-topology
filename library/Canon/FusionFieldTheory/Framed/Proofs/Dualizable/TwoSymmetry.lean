/-
Two different 3-morphisms in one direction give two in the other.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.LevelTwo
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Symmetric
import Canon.Lemmas.FusionFieldTheory.Extension.CyclicHom

/-!
# Different 3-morphisms go both ways

Between labels of semisimple bimodule categories over separable tensor categories, two
2-morphisms have two different classes of 3-morphisms one way exactly when they have two the
other way, and so the cyclic permutation of a composite of two 2-morphisms is harmless.

* `FusionFieldTheory.Dualizable.nontrivial_twoHom_symm`, `nontrivial_twoPt_hom_symm`: the symmetry.
* `FusionFieldTheory.Dualizable.nontrivial_twoPt_comp_id_iff`: the cyclic permutation.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DimensionTwo.DualPart

namespace FusionFieldTheory.Dualizable

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- Two different classes of 3-morphisms one way give two different ones back. -/
theorem nontrivial_twoHom_symm (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier)
    {M N : FinBimodCat k C D} [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    (p q : hoCat (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N))) (h : Nontrivial (p ⟶ q)) :
    Nontrivial (q ⟶ p) := by
  let T := threeFunctor P M N
  have := isEquivalence_threeFunctor P M N
  obtain ⟨f, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := T) p
  obtain ⟨g, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := T) q
  have e₁ := (Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := f) (Y := g) |>.trans
    (i.homCongr j)
  have e₂ := ((Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := g) (Y := f)).trans
    (j.homCongr i)
  have : Nontrivial (f ⟶ g) := e₁.nontrivial
  have := nontrivial_bimodule_hom_symm hC hD this
  exact e₂.symm.nontrivial

section Cyclic

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k} (hC : IsSeparable k C.carrier)
  (hD : IsSeparable k D.carrier) {M N : FinBimodCat k C D} [IsSemisimple M.carrier]
  [IsSemisimple N.carrier]

include hC hD

/-- In the homotopy bicategory of 1-morphisms, two different cells one way between 1-morphisms of
semisimple labels give two different ones back. -/
theorem nontrivial_twoPt_hom_symm (p q : twoPt P M ⟶ twoPt P N) (h : Nontrivial (p ⟶ q)) :
    Nontrivial (q ⟶ p) := by
  let T := twoLabelFunctor P M N
  obtain ⟨f, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := T) p
  obtain ⟨g, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := T) q
  have e₁ := (Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := f) (Y := g) |>.trans
    (i.homCongr j)
  have e₂ := (Functor.FullyFaithful.ofFullyFaithful T).homEquiv (X := g) (Y := f) |>.trans
    (j.homCongr i)
  have := nontrivial_bimodule_hom_symm hC hD e₁.nontrivial
  exact e₂.symm.nontrivial

/-- **Cyclic permutation.** Two different cells from `g ≫ h` to the identity exist exactly when
two from `h ≫ g` to the identity do. -/
theorem nontrivial_twoPt_comp_id_iff (g : twoPt P M ⟶ twoPt P N) (h : twoPt P N ⟶ twoPt P M) :
    Nontrivial (g ≫ h ⟶ 𝟙 (twoPt P M)) ↔ Nontrivial (h ≫ g ⟶ 𝟙 (twoPt P N)) := by
  obtain ⟨f, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := twoLabelFunctor P M N) g
  obtain ⟨r, ⟨adj⟩⟩ := FinBimodCat.exists_rightAdjoint_of_isSemisimple f
  obtain ⟨a⟩ := nonempty_adjunction_twoLabel P hC hD adj
  refine ((whiskerRightIso i h).homCongr (Iso.refl _)).nontrivial_congr.symm.trans (Iff.trans ?_
    ((whiskerLeftIso h i).homCongr (Iso.refl _)).nontrivial_congr)
  constructor <;> intro H
  · have := (Extension.idHomCompEquiv a h).nontrivial_congr.1
      (nontrivial_twoPt_hom_symm P hC hD _ _ H)
    exact (Extension.compHomIdEquiv a h).nontrivial_congr.2
      (nontrivial_twoPt_hom_symm P hC hD _ _ this)
  · have := (Extension.compHomIdEquiv a h).nontrivial_congr.1 H
    exact nontrivial_twoPt_hom_symm P hC hD _ _ ((Extension.idHomCompEquiv a h).nontrivial_congr.2
      (nontrivial_twoPt_hom_symm P hC hD _ _ this))

end Cyclic

end FusionFieldTheory.Dualizable
