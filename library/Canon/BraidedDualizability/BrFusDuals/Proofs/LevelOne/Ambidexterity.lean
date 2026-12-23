/-
Adjunctions of labelled 1-morphisms reverse when 2-morphisms have adjoints.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.LoopCalculus
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.LabelLevels
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Adjoints

/-!
# Reversed adjunctions

In a presented `BrFus` every 2-morphism between labelled 1-morphisms has a partner in the other
direction, the class of the right adjoint of a representative. Partners are unique and respect
composites and whiskering, and an invertible 2-morphism has its inverse. So the partners of the
unit and the counit of an adjunction are the counit and the unit of the reversed one.

* `BraidedDualizability.LevelOne.nonempty_adjunction_swap`: the reversed adjunction.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open BraidedDualizability.Reading

namespace BraidedDualizability

namespace Reading

variable {n : ℕ} {V : NUpleSimplicialSpace.{v} (n + 3)} {hV : IsCompleteNFoldSegal V}
  {B : Type u'} [Bicategory.{w, w'} B] {I : Type*} {L : Labels hV I} {C : Comparison hV B}

/-- Horizontal composites of two pairs of cells of labels form a pair. -/
theorem Labels.isAdjointPair_cellHom_hcomp {i j l : L.Bicat C} {f g : i ⟶ j} {f' g' : j ⟶ l}
    {φ : f ⟶ g} {ψ : g ⟶ f} {φ' : f' ⟶ g'} {ψ' : g' ⟶ f'}
    (a : IsAdjointPair (isCompleteNFoldSegal_homSpace hV _ _) (L.cellHom C φ) (L.cellHom C ψ))
    (a' : IsAdjointPair (isCompleteNFoldSegal_homSpace hV _ _) (L.cellHom C φ')
      (L.cellHom C ψ')) :
    IsAdjointPair (isCompleteNFoldSegal_homSpace hV _ _) (L.cellHom C (φ ▷ f' ≫ g ◁ φ'))
      (L.cellHom C (ψ ▷ g' ≫ f ◁ ψ')) :=
  isAdjointPair_congr (L.cellHom_hcomp C φ φ') (L.cellHom_hcomp C ψ ψ')
    (IsAdjointPair.compFunctor hV (L.compIso (L.label C f) (L.label C f'))
      (L.compIso (L.label C g) (L.label C g')) a a')

end Reading

namespace LevelOne

variable {k : Type u} [Field k] {S : SubBrTens k}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} {P : BrTensPresentation S A}
  {B : Type u'} [Bicategory.{w, w'} B] {C₀ : Comparison P.complete B}
  {i j l : (oneLabels P).Bicat C₀}

/-- Two 2-morphisms in opposite directions whose classes form an adjoint pair. -/
def AreAdjointCells {f g : i ⟶ j} (φ : f ⟶ g) (ψ : g ⟶ f) : Prop :=
  IsAdjointPair (isComplete_oneHom P i.val j.val) ((oneLabels P).cellHom C₀ φ)
    ((oneLabels P).cellHom C₀ ψ)

variable {f g h : i ⟶ j}

/-- Every 2-morphism has a right partner. -/
theorem exists_areAdjointCells (hS : S.IsBrFus) (φ : f ⟶ g) :
    ∃ ψ : g ⟶ f, AreAdjointCells φ ψ := by
  obtain ⟨M, rfl⟩ := exists_twoMor_eq P φ
  let m : (⟨(oneLabels P).label C₀ f⟩ :
      (twoLabels P i.val j.val).Bicat (twoComparison P i.val j.val)) ⟶
      ⟨(oneLabels P).label C₀ g⟩ := M
  obtain ⟨⟨N, adj⟩⟩ := (TwoCells.isLeftAdjoint_and_isRightAdjoint_label hS m).1.nonempty
  exact ⟨twoMor P C₀ N, P.two M, P.two N, rfl, rfl,
    ⟨((twoLabels P i.val j.val).transportData (twoComparison P i.val j.val)).mapAdjunction adj⟩⟩

/-- A 2-morphism has at most one right partner. -/
theorem AreAdjointCells.unique {φ : f ⟶ g} {ψ ψ' : g ⟶ f} (a : AreAdjointCells φ ψ)
    (a' : AreAdjointCells φ ψ') : ψ = ψ' :=
  (oneLabels P).cellHom_injective C₀ (IsAdjointPair.unique a a')

/-- Partners of composable 2-morphisms compose. -/
theorem AreAdjointCells.comp {φ : f ⟶ g} {ψ : g ⟶ f} {φ' : g ⟶ h} {ψ' : h ⟶ g}
    (a : AreAdjointCells φ ψ) (a' : AreAdjointCells φ' ψ') :
    AreAdjointCells (φ ≫ φ') (ψ' ≫ ψ) :=
  IsAdjointPair.comp a a'

/-- An invertible 2-morphism has its inverse as partner. -/
theorem areAdjointCells_iso (e : f ≅ g) : AreAdjointCells e.hom e.inv := by
  let d : hoCat.mk (P.one ((oneLabels P).label C₀ f)) ≅
      hoCat.mk (P.one ((oneLabels P).label C₀ g)) :=
    ⟨(oneLabels P).cellHom C₀ e.hom, (oneLabels P).cellHom C₀ e.inv,
      congrArg ((oneLabels P).cellHom C₀) e.hom_inv_id,
      congrArg ((oneLabels P).cellHom C₀) e.inv_hom_id⟩
  have hd : IsIso d.hom := d.isIso_hom
  exact isAdjointPair_congr rfl (IsIso.Iso.inv_hom d).symm
    (isAdjointPair_of_isIso (isComplete_oneHom P i.val j.val) (φ := d.hom))

/-- Horizontal composites of partners are partners. -/
theorem AreAdjointCells.hcomp {f' g' : j ⟶ l} {φ : f ⟶ g} {ψ : g ⟶ f} {φ' : f' ⟶ g'}
    {ψ' : g' ⟶ f'} (a : AreAdjointCells φ ψ) (a' : AreAdjointCells φ' ψ') :
    AreAdjointCells (φ ▷ f' ≫ g ◁ φ') (ψ ▷ g' ≫ f ◁ ψ') :=
  Labels.isAdjointPair_cellHom_hcomp (L := oneLabels P) (C := C₀) a a'

/-- Whiskering on the right keeps partners. -/
theorem AreAdjointCells.whiskerRight {φ : f ⟶ g} {ψ : g ⟶ f} (a : AreAdjointCells φ ψ)
    (f' : j ⟶ l) : AreAdjointCells (φ ▷ f') (ψ ▷ f') := by
  simpa using a.hcomp (areAdjointCells_iso (Iso.refl f'))

/-- Whiskering on the left keeps partners. -/
theorem AreAdjointCells.whiskerLeft {f' g' : j ⟶ l} {φ : f' ⟶ g'} {ψ : g' ⟶ f'}
    (a : AreAdjointCells φ ψ) (f : i ⟶ j) : AreAdjointCells (f ◁ φ) (f ◁ ψ) := by
  simpa using (areAdjointCells_iso (Iso.refl f)).hcomp a

/-- **Ambidexterity.** An adjunction of labelled 1-morphisms can be reversed. -/
theorem nonempty_adjunction_swap (hS : S.IsBrFus) {f : i ⟶ j} {g : j ⟶ i}
    (adj : Bicategory.Adjunction f g) : Nonempty (Bicategory.Adjunction g f) := by
  obtain ⟨η, hη⟩ := exists_areAdjointCells hS adj.unit
  obtain ⟨ε, hε⟩ := exists_areAdjointCells hS adj.counit
  refine ⟨⟨ε, η, ?_, ?_⟩⟩
  · have a := (hη.whiskerLeft g).comp
      ((areAdjointCells_iso (α_ g f g).symm).comp (hε.whiskerRight g))
    have b := (areAdjointCells_iso (ρ_ g)).comp (areAdjointCells_iso (λ_ g).symm)
    have e : g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
      simpa [rightZigzag, bicategoricalComp] using adj.right_triangle
    simp only [Iso.symm_hom, Iso.symm_inv] at a b
    rw [e] at a
    simpa [leftZigzag, bicategoricalComp] using a.unique b
  · have a := (hη.whiskerRight f).comp
      ((areAdjointCells_iso (α_ f g f)).comp (hε.whiskerLeft f))
    have b := (areAdjointCells_iso (λ_ f)).comp (areAdjointCells_iso (ρ_ f).symm)
    have e : adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
      simpa [leftZigzag, bicategoricalComp] using adj.left_triangle
    simp only [Iso.symm_hom, Iso.symm_inv] at a b
    rw [e] at a
    simpa [rightZigzag, bicategoricalComp] using a.unique b

end LevelOne

end BraidedDualizability

end
