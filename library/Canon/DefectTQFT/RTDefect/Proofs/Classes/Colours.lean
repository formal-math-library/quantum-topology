/-
The classes of regions and the colours of essential walls in them.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Clauses.Essential
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels

/-!
# Classes of regions and colours of walls

Regions whose categories are ribbon equivalent form a class, with one of them as representative.
An essential wall `A ⊠ 𝟙` is coloured, in every category equivalent to that of its regions, by
the image of `A` under a chosen ribbon equivalence.

## Main definitions and results

* `FieldTheoryResults.RTDefect.classRep`, `FieldTheoryResults.RTDefect.classRep_eq_iff`: the representatives.
* `FieldTheoryResults.RTDefect.equivFunctor`: the chosen ribbon equivalence.
* `FieldTheoryResults.RTDefect.essentialAlgebra`, `FieldTheoryResults.RTDefect.essentialAlgebra_iso`: the algebra of
  an essential wall, unique up to isomorphism of Frobenius objects.
* `FieldTheoryResults.RTDefect.wallColour`, `FieldTheoryResults.RTDefect.wallColour_iso`: the colour in a category
  of the class.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open scoped ComonObj

noncomputable section

universe w v u u'

namespace FieldTheoryResults.RTDefect

section Functor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {C' : Type u'} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [RightRigidCategory C'] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'}

/-- A chosen functor of a ribbon equivalence. -/
def equivFunctor (h : IsRibbonEquivalent k θ θ') : C ⥤ C' :=
  h.2.2.choose

/-- The chosen functor of a ribbon equivalence is braided. -/
instance equivFunctorBraided (h : IsRibbonEquivalent k θ θ') : (equivFunctor h).Braided :=
  h.2.2.choose_spec.choose

instance (h : IsRibbonEquivalent k θ θ') : (equivFunctor h).IsEquivalence :=
  h.2.2.choose_spec.choose_spec.2.1

instance (h : IsRibbonEquivalent k θ θ') : (equivFunctor h).Additive :=
  h.2.2.choose_spec.choose_spec.1.1

instance (h : IsRibbonEquivalent k θ θ') : (equivFunctor h).Linear k :=
  h.2.2.choose_spec.choose_spec.1.2.1

/-- The chosen functor of a ribbon equivalence carries the twist to the twist. -/
theorem preservesTwist_equivFunctor (h : IsRibbonEquivalent k θ θ') :
    PreservesTwist (equivFunctor h) θ θ' :=
  h.2.2.choose_spec.choose_spec.2.2

end Functor

section Algebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A Δ-separable symmetric algebra of a ribbon category is symmetric for the twist. -/
theorem isSymmetricAlgebra_of_isDeltaSeparableSymmetric (hθ : IsRibbon θ) (A : C)
    [FrobeniusObj A] (h : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) :
    IsSymmetricAlgebra A θ ε[A] := by
  let := twistPivotal θ hθ.1
  refine h.symmetric.trans ?_
  simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
    SymmetricFrobeniusModels.coevaluation_twistPivotal hθ]

/-- A Δ-separable symmetric algebra as the colour of a wall. -/
def wallAlgebraOf (hθ : IsRibbon θ) (A : C) [FrobeniusObj A]
    (h : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) : WallAlgebra θ where
  obj := A
  symmetric := isSymmetricAlgebra_of_isDeltaSeparableSymmetric hθ A h
  separable := letI := twistPivotal θ hθ.1; h.comul_mul

omit [BraidedCategory C] [RightRigidCategory C] in
open scoped MonObj in
attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj in
/-- A monoidal functor carries homomorphisms of Frobenius objects to such homomorphisms. -/
theorem isFrobeniusHom_map {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] (F : C ⥤ C')
    [F.Monoidal] {M N : C} [FrobeniusObj M] [FrobeniusObj N] (f : M ⟶ N) [IsFrobeniusHom f] :
    IsFrobeniusHom (F.map f) where
  one_hom := by simp [← Functor.map_comp]
  mul_hom := by simp [← Functor.map_comp]
  hom_counit := by
    simp only [Functor.obj.ε_def, ← Category.assoc, ← Functor.map_comp, IsComonHom.hom_counit]
  hom_comul := by
    rw [Functor.obj.Δ_def, Functor.obj.Δ_def, ← Category.assoc, ← F.map_comp,
      IsComonHom.hom_comul, F.map_comp, Category.assoc, Category.assoc,
      Functor.OplaxMonoidal.δ_natural]

end Algebra

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))

/-- Regions are related when their categories are ribbon equivalent. -/
def classSetoid : Setoid ι where
  r i j := IsRibbonEquivalent k (θ i) (θ j)
  iseqv := ⟨fun i => IsRibbonEquivalent.refl k (hθ i).1.2, fun h => h.symm,
    fun h h' => h.trans h'⟩

/-- The representative of the class of a region. -/
def classRep (i : ι) : ι :=
  (Quotient.mk (classSetoid hθ) i).out

/-- A region is equivalent to its representative. -/
theorem isRibbonEquivalent_classRep (i : ι) :
    IsRibbonEquivalent k (θ i) (θ (classRep hθ i)) :=
  (Quotient.mk_out (s := classSetoid hθ) i).symm

/-- Two regions have one representative exactly when their categories are equivalent. -/
theorem classRep_eq_iff {i j : ι} :
    classRep hθ i = classRep hθ j ↔ IsRibbonEquivalent k (θ i) (θ j) :=
  Quotient.out_inj.trans Quotient.eq

/-- The roots of the dimensions with one central charge agree on a class. -/
theorem root_eq_of_isRibbonEquivalent {D : ι → k}
    (hD : ∀ i j, gaussSum k (θ i) 1 / D i = gaussSum k (θ j) 1 / D j) {i j : ι}
    (hg : gaussSum k (θ i) 1 ≠ 0) (h : IsRibbonEquivalent k (θ i) (θ j)) : D i = D j := by
  have e := hD i j
  rw [← h.gaussSum_eq 1, div_eq_mul_inv, div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ hg e)

variable (P : ∀ i j, FoldedProduct k (θ i) (θ j))

/-- The algebra of a category is that of the side label of a wall. -/
def IsSideAlgebra (W : WallLabel P) (A : WallAlgebra (θ W.source)) : Prop :=
  ∃ (i : ι) (B : C i) (_ : FrobeniusObj B)
    (hB : letI := twistPivotal (θ i) (hθ i).1.2.1; IsDeltaSeparableSymmetric B),
    (⟨W, A⟩ : Σ W : WallLabel P, WallAlgebra (θ W.source)) =
      ⟨⟨i, i, sideLabel P i (hθ i).1.2.1 B hB⟩, wallAlgebraOf (hθ i).1.2 B hB⟩

/-- An essential wall is the side label of some algebra. -/
theorem exists_isSideAlgebra {W : WallLabel P} (h : IsEssentialWall P W) :
    ∃ A, IsSideAlgebra hθ P W A := by
  obtain ⟨i, -, B, _, hB, rfl, -⟩ := h
  exact ⟨_, i, B, _, hB, rfl⟩

/-- The algebra of an essential wall. -/
def essentialAlgebra (W : WallLabel P) (h : IsEssentialWall P W) : WallAlgebra (θ W.source) :=
  (exists_isSideAlgebra hθ P h).choose

/-- The algebra of the wall `A ⊠ 𝟙` is `A`, up to an isomorphism of Frobenius objects. -/
theorem essentialAlgebra_iso (i : ι) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) (hθ i).1.2.1; IsDeltaSeparableSymmetric A)
    (h : IsEssentialWall P ⟨i, i, sideLabel P i (hθ i).1.2.1 A hA⟩) :
    ∃ φ : (essentialAlgebra hθ P _ h).obj ≅ A, IsFrobeniusHom φ.hom := by
  obtain ⟨j, B, iB, hB, e⟩ := (exists_isSideAlgebra hθ P h).choose_spec
  obtain rfl : i = j := congrArg (fun p => p.1.source) e
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
  have e₃ := eq_of_wallLabel_eq P e₁
  change essentialAlgebra hθ P _ h ≍ _ at e₂
  have e₄ : essentialAlgebra hθ P _ h = wallAlgebraOf (hθ i).1.2 B hB := eq_of_heq e₂
  rw [e₄]
  exact exists_iso_of_sideLabel_eq (hθ i) e₃.symm

/-- The algebra of an essential wall is Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_essentialAlgebra (W : WallLabel P) (h : IsEssentialWall P W) :
    letI := twistPivotal (θ W.source) (hθ W.source).1.2.1
    IsDeltaSeparableSymmetric (essentialAlgebra hθ P W h).obj := by
  obtain ⟨j, B, _, hB, e⟩ := (exists_isSideAlgebra hθ P h).choose_spec
  unfold essentialAlgebra
  generalize (exists_isSideAlgebra hθ P h).choose = A at e ⊢
  obtain ⟨rfl, e₂⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq e₂
  exact hB

variable {P}

/-- The colour of an essential wall in the category of a region of its class. -/
def wallColour (q : ι) (W : WallLabel P) (h : IsEssentialWall P W)
    (hq : IsRibbonEquivalent k (θ W.source) (θ q)) : WallAlgebra (θ q) :=
  letI := FrobeniusObj.map (equivFunctor hq) (essentialAlgebra hθ P W h).obj
  wallAlgebraOf (hθ q).1.2 ((equivFunctor hq).obj (essentialAlgebra hθ P W h).obj)
    (IsDeltaSeparableSymmetric.image (hθ W.source).1.2.1 (hθ q).1.2.1 (equivFunctor hq)
      (preservesTwist_equivFunctor hq) (isDeltaSeparableSymmetric_essentialAlgebra hθ P W h))

/-- The colour of the wall `A ⊠ 𝟙` is the image of `A`, up to an isomorphism of Frobenius
objects. -/
theorem wallColour_iso (q i : ι) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) (hθ i).1.2.1; IsDeltaSeparableSymmetric A)
    (h : IsEssentialWall P ⟨i, i, sideLabel P i (hθ i).1.2.1 A hA⟩)
    (hq : IsRibbonEquivalent k (θ i) (θ q)) :
    letI := FrobeniusObj.map (equivFunctor hq) A
    ∃ φ : (wallColour hθ q _ h hq).obj ≅ (equivFunctor hq).obj A, IsFrobeniusHom φ.hom := by
  obtain ⟨φ, hφ⟩ := essentialAlgebra_iso hθ P i A hA h
  exact ⟨(equivFunctor hq).mapIso φ, isFrobeniusHom_map (equivFunctor hq) φ.hom⟩

end FieldTheoryResults.RTDefect

end
