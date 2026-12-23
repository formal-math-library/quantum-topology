import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfSquare
import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# The projection formula for a left adjoint of a monoidal functor

Let `Φ : C ⥤ D` be strong monoidal and `u : A ⟶ Φ R` a universal arrow, so that `R` is the value
at `A` of the left adjoint.  The projection formula at `A` and `B` says that the arrow
`A ⊗ Φ B ⟶ Φ (R ⊗ B)` given by `u` is universal again.  It holds when `B` is invertible, hence
for all `B` in a triangulated setting in which invertible compact objects generate; and it can be
tested after a jointly conservative family of monoidal functors that keep universal arrows.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.whiskerLeft_of_invertible`: invertible `B`.
* `CategoryTheory.Functor.IsUniversalArrowTo.whiskerLeft_of_compact_generators`: all `B`.
* `CategoryTheory.Functor.IsUniversalArrowTo.whiskerRight_of_pointwise`: reduction to a
  conservative family.
-/

universe w

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Category Limits MonoidalCategory LaxMonoidal OplaxMonoidal Pretriangulated Triangulated

variable {C D : Type*} [Category* C] [Category* D] {Φ : C ⥤ D}

/-- A map between two universal arrows out of one object is invertible. -/
theorem isIso_of_comp {A : D} {R R' : C} {u : A ⟶ Φ.obj R} (hu : Φ.IsUniversalArrowTo u)
    {d : R ⟶ R'} (hd : Φ.IsUniversalArrowTo (u ≫ Φ.map d)) : IsIso d := by
  refine isIso_of_coyoneda_map_bijective _ fun W => ?_
  refine (Function.Bijective.of_comp_iff' (hu W) _).1 ?_
  convert hd W using 1
  exact funext fun φ => by simp

variable [MonoidalCategory C] [MonoidalCategory D] [Φ.Monoidal]

/-- Tensoring on the left with an object with inverses is an equivalence. -/
theorem isEquivalence_tensorLeft {B B' : C} (i : B' ⊗ B ≅ 𝟙_ C) (j : B ⊗ B' ≅ 𝟙_ C) :
    (tensorLeft B).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (tensorLeft B) (tensorLeft B')
    ((leftUnitorNatIso C).symm ≪≫ (curriedTensor C).mapIso i.symm ≪≫ tensorLeftTensor B' B)
    ((tensorLeftTensor B B').symm ≪≫ (curriedTensor C).mapIso j ≪≫ leftUnitorNatIso C)
      ).isEquivalence_functor

/-- The projection formula at an invertible object. -/
theorem whiskerLeft_of_invertible {A : D} {R : C} {u : A ⟶ Φ.obj R}
    (hu : Φ.IsUniversalArrowTo u) {B B' : C} (i : B' ⊗ B ≅ 𝟙_ C) (j : B ⊗ B' ≅ 𝟙_ C) :
    Φ.IsUniversalArrowTo (Φ.obj B ◁ u ≫ μ Φ B R) := by
  have := isEquivalence_tensorLeft i j
  have := isEquivalence_tensorLeft (C := D)
    (Functor.Monoidal.μIso Φ B' B ≪≫ Φ.mapIso i ≪≫ (Functor.Monoidal.εIso Φ).symm)
    (Functor.Monoidal.μIso Φ B B' ≪≫ Φ.mapIso j ≪≫ (Functor.Monoidal.εIso Φ).symm)
  exact (map_equivalence_iff (K := tensorLeft (Φ.obj B)) (U := tensorLeft B)
    (NatIso.ofComponents (fun X => Functor.Monoidal.μIso Φ B X)
      fun f => μ_natural_right (F := Φ) B f) u).2 hu

/-- In a braided setting the factors may be exchanged. -/
theorem whiskerRight_iff [BraidedCategory C] [BraidedCategory D] {Φ : C ⥤ D} [Φ.Braided]
    {A : D} {R : C} (u : A ⟶ Φ.obj R) (B : C) :
    Φ.IsUniversalArrowTo (u ▷ Φ.obj B ≫ μ Φ R B) ↔
      Φ.IsUniversalArrowTo (Φ.obj B ◁ u ≫ μ Φ B R) := by
  have h : u ▷ Φ.obj B ≫ μ Φ R B =
      (β_ A (Φ.obj B)).hom ≫ (Φ.obj B ◁ u ≫ μ Φ B R) ≫ Φ.map (β_ R B).inv := by
    rw [assoc, ← BraidedCategory.braiding_naturality_left_assoc,
      ← Functor.LaxBraided.braided_assoc, ← Φ.map_comp, Iso.hom_inv_id, Φ.map_id, comp_id]
  rw [h, precomp_iff, postcomp_iff]

/-- The projection formula can be tested after a jointly conservative family of monoidal
functors, each in a square of monoidal functors that keeps universal arrows. -/
theorem whiskerRight_of_pointwise {ι : Type*} {C' D' : ι → Type*} [∀ i, Category (C' i)]
    [∀ i, Category (D' i)] [∀ i, MonoidalCategory (C' i)] [∀ i, MonoidalCategory (D' i)]
    {Q : ∀ i, C ⥤ C' i} {Q' : ∀ i, D ⥤ D' i} {Φ' : ∀ i, C' i ⥤ D' i} [∀ i, (Q i).Monoidal]
    [∀ i, (Q' i).Monoidal] [∀ i, (Φ' i).Monoidal] (e : ∀ i, Q i ⋙ Φ' i ≅ Φ ⋙ Q' i)
    [∀ i, NatTrans.IsMonoidal (e i).hom]
    (hcons : ∀ {X Y : C} (d : X ⟶ Y), (∀ i, IsIso ((Q i).map d)) → IsIso d)
    (hpush : ∀ i {A : D} {R : C} (u : A ⟶ Φ.obj R), Φ.IsUniversalArrowTo u →
      (Φ' i).IsUniversalArrowTo ((Q' i).map u ≫ (e i).inv.app R))
    (hloc : ∀ i {A : D' i} {R : C' i} (u : A ⟶ (Φ' i).obj R),
      (Φ' i).IsUniversalArrowTo u → ∀ B : C' i,
        (Φ' i).IsUniversalArrowTo (u ▷ (Φ' i).obj B ≫ μ (Φ' i) R B))
    {A : D} {R : C} {u : A ⟶ Φ.obj R} (hu : Φ.IsUniversalArrowTo u) {B R' : C}
    {u' : A ⊗ Φ.obj B ⟶ Φ.obj R'} (hu' : Φ.IsUniversalArrowTo u') :
    Φ.IsUniversalArrowTo (u ▷ Φ.obj B ≫ μ Φ R B) := by
  obtain ⟨d, hd⟩ := (hu' (R ⊗ B)).2 (u ▷ Φ.obj B ≫ μ Φ R B)
  dsimp only at hd
  suffices IsIso d by
    rw [← hd]
    exact (postcomp_iff d u').2 hu'
  refine hcons d fun i => (hpush i u' hu').isIso_of_comp ?_
  have he := (e i).inv.naturality d
  dsimp only [Functor.comp_obj, Functor.comp_map] at he
  have hsq := map_μ_comp_square (e i) R B
  have key : ((Q' i).map u' ≫ (e i).inv.app R') ≫ (Φ' i).map ((Q i).map d) =
      (δ (Q' i) A (Φ.obj B) ≫ (Q' i).obj A ◁ (e i).inv.app B) ≫
        (((Q' i).map u ≫ (e i).inv.app R) ▷ (Φ' i).obj ((Q i).obj B) ≫
          μ (Φ' i) ((Q i).obj R) ((Q i).obj B)) ≫ (Φ' i).map (μ (Q i) R B) := by
    rw [assoc, ← he, ← Functor.map_comp_assoc, hd]
    rw [← cancel_mono ((e i).hom.app (R ⊗ B))]
    simp only [Functor.comp_obj, assoc, Iso.inv_hom_id_app, comp_id, hsq,
      Functor.Monoidal.μ_δ_assoc, tensorHom_def]
    have hR : ((Q' i).map u ≫ (e i).inv.app R) ≫ (e i).hom.app R = (Q' i).map u := by simp
    have hB : (e i).inv.app B ≫ (e i).hom.app B = 𝟙 _ := Iso.inv_hom_id_app _ _
    dsimp only [Functor.comp_obj] at hR hB
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hR, ← whisker_exchange_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hB, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Functor.map_comp, δ_natural_left_assoc,
      Functor.Monoidal.δ_μ_assoc]
  rw [key, precomp_iff, postcomp_iff]
  exact hloc i _ (hpush i u hu) _

section Triangulated

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [CategoryTheory.IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [Φ.CommShift ℤ] [Φ.IsTriangulated] [Φ.IsRightAdjoint]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]

/-- **The projection formula in a triangulated setting.**  If invertible compact objects generate
and both tensor products are exact and preserve coproducts, it holds at all objects. -/
theorem whiskerLeft_of_compact_generators {A : D} {R : C}
    [(tensorRight A).CommShift ℤ] [(tensorRight A).IsTriangulated]
    [(tensorRight R).CommShift ℤ] [(tensorRight R).IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight A)]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (tensorRight R)]
    {u : A ⟶ Φ.obj R} (hu : Φ.IsUniversalArrowTo u) {ι : Type w} (S : ι → C)
    (hinv : ∀ (i : ι) (n : ℤ), ∃ S' : C, Nonempty (S' ⊗ (S i)⟦n⟧ ≅ 𝟙_ C) ∧
      Nonempty ((S i)⟦n⟧ ⊗ S' ≅ 𝟙_ C))
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X) (B : C) :
    Φ.IsUniversalArrowTo (Φ.obj B ◁ u ≫ μ Φ B R) := by
  let adj := Adjunction.ofIsRightAdjoint Φ
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have := adj.isLeftAdjoint
  let τ : Φ ⋙ tensorRight A ⋙ Φ.leftAdjoint ⟶ tensorRight R :=
    { app := fun X => (adj.homEquiv _ _).symm (Φ.obj X ◁ u ≫ μ Φ X R)
      naturality := fun X Y f => by
        dsimp
        rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
          ← whisker_exchange_assoc, μ_natural_left, assoc] }
  exact (adj.isUniversalArrowTo_iff _).2 (NatTrans.isIso_app_of_compact_generators τ S hc hgen
    (fun i n => (adj.isUniversalArrowTo_iff _).1 (by
      obtain ⟨S', ⟨a⟩, ⟨b⟩⟩ := hinv i n
      exact hu.whiskerLeft_of_invertible a b)) B)

end Triangulated

end CategoryTheory.Functor.IsUniversalArrowTo
