import Canon.AlgebraicTopology.SteenrodAlgebra.CupOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Localization
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.GradedObject.Single
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Data.ZMod.Defs

universe u v

open CategoryTheory Simplicial Opposite

namespace SSet

variable {R : Type*} [CommRing R] (X : SSet.{u})

/-- On 1-cochains the cup-one product is the pointwise product, `(f ∪₁ g)(x) = f(x) g(x)` (the
single term `i = 0`, sign `+1`, both faces the identity). -/
theorem cupOne_zero_zero_apply (f g : X _⦋1⦌ → R) (x : X _⦋1⦌) :
    cupOne R X 0 0 f g x = f x * g x := by
  have ho : cupOneOuterFace 0 0 0 = 𝟙 _ := by ext j; fin_cases j <;> rfl
  have hi : cupOneInnerFace 0 0 0 = 𝟙 _ := by ext j; fin_cases j <;> rfl
  simp only [cupOne, LinearMap.mk₂_apply, Fin.sum_univ_one, ho, hi, op_id, Functor.map_id_apply,
    Fin.val_zero, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  ring

/-- Sq⁰ at cochain level: for a mod-2 1-cochain `f`, `f ∪₁ f = f` (`[f ∪₁ f] = Sq⁰[f] = [f]`). -/
theorem cupOne_self_zmod_two (f : X _⦋1⦌ → ZMod 2) : cupOne (ZMod 2) X 0 0 f f = f := by
  funext x
  rw [cupOne_zero_zero_apply]
  generalize f x = a
  revert a
  decide

/-- The coboundary formula in bidegree `(1, 1)`:
`δ(f ∪₁ g) = δf ∪₁ g - f ∪₁ δg - f ∪ g - g ∪ f` (Alexander–Whitney cup products, alternating
face-sum coboundary), for 1-cochains `f`, `g` over any commutative ring. -/
theorem cupOne_coboundary_one_one (f g : X _⦋1⦌ → R) (x : X _⦋2⦌) :
    ∑ j : Fin 3, (-1) ^ j.1 * cupOne R X 0 0 f g (X.map (SimplexCategory.δ j).op x) =
      cupOne R X 1 0 (fun y => ∑ j : Fin 3, (-1) ^ j.1 * f (X.map (SimplexCategory.δ j).op y))
          g x -
        cupOne R X 0 1 f
          (fun y => ∑ j : Fin 3, (-1) ^ j.1 * g (X.map (SimplexCategory.δ j).op y)) x -
        f (X.map (SimplexCategory.δ 2).op x) * g (X.map (SimplexCategory.δ 0).op x) -
        g (X.map (SimplexCategory.δ 2).op x) * f (X.map (SimplexCategory.δ 0).op x) := by
  have o10 : ∀ i, cupOneOuterFace 1 0 i = 𝟙 _ := by
    intro i; ext j; fin_cases i <;> fin_cases j <;> rfl
  have i10a : cupOneInnerFace 1 0 0 = SimplexCategory.δ (n := 1) 2 := by
    ext j; fin_cases j <;> rfl
  have i10b : cupOneInnerFace 1 0 1 = SimplexCategory.δ (n := 1) 0 := by
    ext j; fin_cases j <;> rfl
  have o01 : cupOneOuterFace 0 1 0 = SimplexCategory.δ (n := 1) 1 := by
    ext j; fin_cases j <;> rfl
  have i01 : cupOneInnerFace 0 1 0 = 𝟙 _ := by ext j; fin_cases j <;> rfl
  simp only [cupOne_zero_zero_apply]
  simp only [cupOne, LinearMap.mk₂_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    o10, i10a, i10b, o01, i01, op_id, Functor.map_id_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
  ring

end SSet

namespace CategoryTheory.Pretriangulated

open Limits MonoidalCategory

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

/-- The attaching map dies in the two-cell spectrum: `Sⁿ → 𝕊 → Cα` is zero. -/
theorem TwoCellSpectrum.comp_incl {n : ℤ} {α : (𝟙_ D)⟦n⟧ ⟶ 𝟙_ D} (C : TwoCellSpectrum n α) :
    α ≫ C.incl = 0 :=
  comp_distTriang_mor_zero₁₂ _ C.distinguished

/-- The bottom cell maps trivially to the top cell: `𝕊 → Cα → S^{n+1}` is zero. -/
theorem TwoCellSpectrum.incl_pinch {n : ℤ} {α : (𝟙_ D)⟦n⟧ ⟶ 𝟙_ D} (C : TwoCellSpectrum n α) :
    C.incl ≫ C.pinch = 0 := by
  have h : C.incl ≫ C.pinch ≫ (shiftFunctorAdd D n 1).hom.app (𝟙_ D) = 0 :=
    comp_distTriang_mor_zero₂₃ _ C.distinguished
  rw [← cancel_mono ((shiftFunctorAdd D n 1).hom.app (𝟙_ D)), Category.assoc, h, zero_comp]

namespace ThreeCellSpectrum

variable {σ : (𝟙_ D)⟦(7 : ℤ)⟧ ⟶ 𝟙_ D} (X : ThreeCellSpectrum σ)

/-- The two top-cell degrees of `φ` are opposite: swapping the factors of `S⁸ ∧ Cσ`, the `e⁸ ∧ e⁰`
component of `φ` is minus its `e⁰ ∧ e⁸` component. -/
theorem attach_pinch_left_braiding [BraidedCategory D] :
    (X.attach ≫ X.twoCell.pinch ▷ X.twoCell.obj) ≫ (β_ _ _).hom =
      -(X.attach ≫ X.twoCell.obj ◁ X.twoCell.pinch) := by
  rw [X.attach_pinch_left, X.attach_pinch_right, neg_neg, Category.assoc,
    BraidedCategory.braiding_naturality_right, ← Category.assoc, rightUnitor_inv_braiding]

/-- The 9-cell of `Cσ ∧ Cσ ∪_φ e⁹` is attached away from the top cell: `(pinch ∧ pinch) ∘ φ = 0`. -/
theorem attach_pinch_pinch [MonoidalPreadditive D] :
    X.attach ≫ (X.twoCell.pinch ⊗ₘ X.twoCell.pinch) = 0 := by
  rw [tensorHom_def, reassoc_of% X.attach_pinch_left, ← whiskerLeft_comp,
    X.twoCell.incl_pinch, MonoidalPreadditive.whiskerLeft_zero, comp_zero]

/-- `σ` dies in `Cσ ∪_{2σ} e¹⁶`: `S⁷ → 𝕊 → Cσ ∪_{2σ} e¹⁶` is zero. -/
theorem comp_inclBottom : σ ≫ X.inclBottom = 0 := by
  rw [inclBottom, ← Category.assoc, X.twoCell.comp_incl, zero_comp]

/-- The bottom cell dies in the quotient: `𝕊 → Cσ ∪_{2σ} e¹⁶ → Σ⁸C(2σ)` is zero. -/
theorem inclBottom_quotient : X.inclBottom ≫ X.quotient = 0 :=
  comp_distTriang_mor_zero₁₂ _ X.quotient_distinguished

/-- Two consecutive maps of the quotient's cofibre sequence compose to zero:
`Cσ ∪_{2σ} e¹⁶ → Σ⁸C(2σ) → S¹` is zero. -/
theorem quotient_quotientBoundary : X.quotient ≫ X.quotientBoundary = 0 :=
  comp_distTriang_mor_zero₂₃ _ X.quotient_distinguished

end ThreeCellSpectrum

end CategoryTheory.Pretriangulated

noncomputable section

namespace CategoryTheory.CupOneModels

open Limits MonoidalCategory CategoryTheory.Pretriangulated

/-- Cochain complexes of abelian groups (Mathlib's monoidal structure and shift). -/
abbrev Ch : Type 1 := CochainComplex (ModuleCat.{0} ℤ) ℤ

/-- The quotient functor `Ch(Ab) → K(Ab)`. -/
abbrev Q : Ch ⥤ HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) :=
  HomotopyCategory.quotient _ _

/-- Homotopy equivalences of complexes of abelian groups. -/
abbrev hEq : MorphismProperty Ch := HomologicalComplex.homotopyEquivalences _ _
/-- Left whiskering by a complex preserves homotopies. -/
def whiskerLeftHomotopy (K : Ch) {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) :
    Homotopy (K ◁ f) (K ◁ g) :=
  HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K) h _ _

/-- Right whiskering by a complex preserves homotopies. -/
def whiskerRightHomotopy {L L' : Ch} {f g : L ⟶ L'} (h : Homotopy f g) (K : Ch) :
    Homotopy (f ▷ K) (g ▷ K) :=
  HomologicalComplex.mapBifunctorMapHomotopy₁ h (𝟙 K) _ _

/-- Homotopy equivalences are stable under tensoring with a complex. -/
scoped instance : hEq.IsMonoidal where
  whiskerLeft K _ _ g := by
    rintro ⟨e, rfl⟩
    exact ⟨{ hom := K ◁ e.hom
             inv := K ◁ e.inv
             homotopyHomInvId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyHomInvId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _)))
             homotopyInvHomId := (Homotopy.ofEq (whiskerLeft_comp _ _ _).symm).trans
               ((whiskerLeftHomotopy K e.homotopyInvHomId).trans
                 (Homotopy.ofEq (whiskerLeft_id _ _))) }, rfl⟩
  whiskerRight _ := by
    rintro ⟨e, rfl⟩ K
    exact ⟨{ hom := e.hom ▷ K
             inv := e.inv ▷ K
             homotopyHomInvId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyHomInvId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _)))
             homotopyInvHomId := (Homotopy.ofEq (comp_whiskerRight _ _ _).symm).trans
               ((whiskerRightHomotopy e.homotopyInvHomId K).trans
                 (Homotopy.ofEq (id_whiskerRight _ _))) }, rfl⟩

/-- `K(Ab)` with the tensor product of complexes descended from `Ch(Ab)`, unit `ℤ[0]`. -/
abbrev KAb : Type 1 := LocalizedMonoidal Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

scoped instance : HasZeroObject KAb :=
  inferInstanceAs (HasZeroObject (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : Preadditive KAb :=
  inferInstanceAs (Preadditive (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : HasShift KAb ℤ :=
  inferInstanceAs (HasShift (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ)

scoped instance (n : ℤ) : (shiftFunctor KAb n).Additive :=
  inferInstanceAs
    (shiftFunctor (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) n).Additive

scoped instance : Pretriangulated KAb :=
  inferInstanceAs (Pretriangulated (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

theorem zero_whiskerRight_ch (X Y Z : Ch) : (0 : X ⟶ Y) ▷ Z = 0 := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp

theorem whiskerLeft_zero_ch (X Y Z : Ch) : Z ◁ (0 : X ⟶ Y) = 0 := by
  ext n : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  erw [HomologicalComplex.ι_mapBifunctorMap]
  simp

/-- The localization `Ch(Ab) → K(Ab)` as a functor to the monoidal category `KAb`. -/
abbrev L : Ch ⥤ KAb := Localization.Monoidal.toMonoidalCategory Q hEq (Iso.refl (Q.obj (𝟙_ Ch)))

/-- Every object of `K(Ab)` is a complex. -/
theorem L_obj_surjective (X : KAb) : ∃ X' : Ch, L.obj X' = X :=
  ⟨(show HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) from X).as, rfl⟩

/-- In `K(Ab)`, right whiskering of the zero map is zero. -/
theorem zero_whiskerRight_kab (X Y Z : KAb) : (0 : X ⟶ Y) ▷ Z = 0 := by
  obtain ⟨X, rfl⟩ := L_obj_surjective X
  obtain ⟨Y, rfl⟩ := L_obj_surjective Y
  obtain ⟨Z, rfl⟩ := L_obj_surjective Z
  have h : (0 : L.obj X ⟶ L.obj Y) = L.map (0 : X ⟶ Y) := (Q.map_zero _ _).symm
  rw [h, ← cancel_mono (Localization.Monoidal.μ Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) Y Z).hom]
  erw [Localization.Monoidal.μ_natural_left]
  rw [zero_whiskerRight_ch, zero_comp]
  exact (congrArg _ (Q.map_zero _ _)).trans comp_zero

/-- In `K(Ab)`, left whiskering of the zero map is zero. -/
theorem whiskerLeft_zero_kab (X Y Z : KAb) : Z ◁ (0 : X ⟶ Y) = 0 := by
  obtain ⟨X, rfl⟩ := L_obj_surjective X
  obtain ⟨Y, rfl⟩ := L_obj_surjective Y
  obtain ⟨Z, rfl⟩ := L_obj_surjective Z
  have h : (0 : L.obj X ⟶ L.obj Y) = L.map (0 : X ⟶ Y) := (Q.map_zero _ _).symm
  rw [h, ← cancel_mono (Localization.Monoidal.μ Q hEq (Iso.refl (Q.obj (𝟙_ Ch))) Z Y).hom]
  erw [Localization.Monoidal.μ_natural_right]
  rw [whiskerLeft_zero_ch, zero_comp]
  exact (congrArg _ (Q.map_zero _ _)).trans comp_zero

section Cofibre

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

/-- The cofibre of `α : 𝟙⟦n⟧ → 𝟙`, completed to a distinguished triangle (TR1), with the
pinch map read back along `𝟙⟦n⟧⟦1⟧ ≅ 𝟙⟦n + 1⟧`. -/
def cofibre (n : ℤ) (α : (𝟙_ D)⟦n⟧ ⟶ 𝟙_ D) : TwoCellSpectrum n α :=
  have h := distinguished_cocone_triangle α
  { obj := h.choose
    incl := h.choose_spec.choose
    pinch := h.choose_spec.choose_spec.choose ≫ (shiftFunctorAdd D n 1).inv.app _
    distinguished := by
      simpa using h.choose_spec.choose_spec.choose_spec }

end Cofibre

/-- `Cσ = 𝟙 ∪_σ e⁸` of `K(Ab)` at `σ = 0`, the only map `𝟙⟦7⟧ → 𝟙` in `K(Ab)`. -/
def cSigmaZero : TwoCellSpectrum (D := KAb) 7 0 := cofibre 7 0

/-- The shift of the zero map is zero. -/
theorem shift_one_map_zero : (shiftFunctor KAb (1 : ℤ)).map
    (0 : (𝟙_ KAb)⟦(7 : ℤ)⟧ ⟶ 𝟙_ KAb) = 0 := Functor.map_zero _ _ _

/-- At `σ = 0` the pinch map of `Cσ` has a section (the cofibre sequence splits). -/
theorem exists_section_pinch : ∃ s : (𝟙_ KAb)⟦(7 : ℤ) + 1⟧ ⟶ cSigmaZero.obj,
    s ≫ cSigmaZero.pinch = 𝟙 _ := by
  obtain ⟨g, hg⟩ : ∃ g : (𝟙_ KAb)⟦(7 : ℤ) + 1⟧ ⟶ cSigmaZero.obj,
      (shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb) =
        g ≫ cSigmaZero.pinch ≫ (shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb) :=
    Triangle.coyoneda_exact₃ _ (rot_of_distTriang _ cSigmaZero.distinguished)
      ((shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb))
      (by
        change _ ≫ (-(shiftFunctor KAb (1 : ℤ)).map (0 : (𝟙_ KAb)⟦(7 : ℤ)⟧ ⟶ 𝟙_ KAb)) = 0
        rw [shift_one_map_zero, neg_zero, comp_zero])
  refine ⟨g, ?_⟩
  rw [← cancel_mono ((shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb)), Category.assoc, ← hg,
    Category.id_comp]

/-- The section of the pinch map of `cSigmaZero`. -/
def sec : (𝟙_ KAb)⟦(7 : ℤ) + 1⟧ ⟶ cSigmaZero.obj := exists_section_pinch.choose

/-- `sec` splits the pinch map. -/
theorem sec_pinch : sec ≫ cSigmaZero.pinch = 𝟙 _ := exists_section_pinch.choose_spec

/-- The bottom cell maps trivially to the top cell. -/
theorem incl_pinch_zero : cSigmaZero.incl ≫ cSigmaZero.pinch = 0 := by
  have h : cSigmaZero.incl ≫ cSigmaZero.pinch ≫ (shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb) = 0 :=
    comp_distTriang_mor_zero₂₃ _ cSigmaZero.distinguished
  rw [← cancel_mono ((shiftFunctorAdd KAb 7 1).hom.app (𝟙_ KAb)), Category.assoc, h, zero_comp]

/-- The attaching map `φ = s ∧ incl - incl ∧ s : S⁸ → Cσ ∧ Cσ` of degree `+1` on `e⁸ ∧ e⁰` and `-1`
on `e⁰ ∧ e⁸`. -/
def attachZero : (𝟙_ KAb)⟦(7 : ℤ) + 1⟧ ⟶ cSigmaZero.obj ⊗ cSigmaZero.obj :=
  (ρ_ _).inv ≫ (sec ⊗ₘ cSigmaZero.incl) - (λ_ _).inv ≫ (cSigmaZero.incl ⊗ₘ sec)

/-- `attachZero` has degree `+1` on `e⁸ ∧ e⁰`. -/
theorem attachZero_pinch_left : attachZero ≫ cSigmaZero.pinch ▷ cSigmaZero.obj =
    (ρ_ _).inv ≫ _ ◁ cSigmaZero.incl := by
  simp only [attachZero, Preadditive.sub_comp, Category.assoc, tensorHom_def',
    ← comp_whiskerRight, sec_pinch, incl_pinch_zero, zero_whiskerRight_kab, id_whiskerRight,
    Category.comp_id, comp_zero, sub_zero]

/-- `attachZero` has degree `-1` on `e⁰ ∧ e⁸`. -/
theorem attachZero_pinch_right : attachZero ≫ cSigmaZero.obj ◁ cSigmaZero.pinch =
    -((λ_ _).inv ≫ cSigmaZero.incl ▷ _) := by
  simp only [attachZero, Preadditive.sub_comp, Category.assoc, tensorHom_def,
    ← whiskerLeft_comp, sec_pinch, incl_pinch_zero, whiskerLeft_zero_kab, whiskerLeft_id,
    Category.comp_id, comp_zero, zero_sub]

section ZeroUnit

open ZeroObject

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

omit [MonoidalCategory D] in
/-- A triangle of zero objects is distinguished. -/
theorem distinguished_of_isZero (T : Triangle D) (h₁ : IsZero T.obj₁) (h₂ : IsZero T.obj₂)
    (h₃ : IsZero T.obj₃) : T ∈ distTriang D :=
  isomorphic_distinguished _ (contractible_distinguished (0 : D)) _
    (Triangle.isoMk _ _ (h₁.iso (isZero_zero D)) (h₂.iso (isZero_zero D)) (h₃.iso (isZero_zero D))
      (h₁.eq_of_src _ _) (h₂.eq_of_src _ _) (h₃.eq_of_src _ _))

variable (hD : IsZero (𝟙_ D))
include hD

/-- The two-cell spectrum of any `α` when the unit is a zero object (all maps zero). -/
def twoCellOfIsZero (n : ℤ) (α : (𝟙_ D)⟦n⟧ ⟶ 𝟙_ D) : TwoCellSpectrum n α where
  obj := 𝟙_ D
  incl := 0
  pinch := 0
  distinguished := distinguished_of_isZero _ (Functor.map_isZero _ hD) hD hD

/-- The 3-cell spectrum of any `σ` when the unit is a zero object (all maps zero). -/
def threeCellOfIsZero (σ : (𝟙_ D)⟦(7 : ℤ)⟧ ⟶ 𝟙_ D) : ThreeCellSpectrum σ where
  twoCell := twoCellOfIsZero hD 7 σ
  attach := 0
  attach_pinch_left := (Functor.map_isZero _ hD).eq_of_src _ _
  attach_pinch_right := (Functor.map_isZero _ hD).eq_of_src _ _
  obj := 𝟙_ D
  proj := 0
  boundary := 0
  distinguished := distinguished_of_isZero _ (Functor.map_isZero _ hD)
    (hD.of_iso (λ_ _)) hD
  twoCellTwo := twoCellOfIsZero hD 7 (2 • σ)
  quotient := 0
  quotientBoundary := 0
  quotient_distinguished := distinguished_of_isZero _ hD hD (Functor.map_isZero _ hD)

end ZeroUnit

/-- `K(Ab)` with its cartesian monoidal structure (`⊗` the product, unit a zero object). -/
def KAbCart : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

scoped instance : Category KAbCart :=
  inferInstanceAs (Category (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : HasZeroObject KAbCart :=
  inferInstanceAs (HasZeroObject (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : Preadditive KAbCart :=
  inferInstanceAs (Preadditive (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : HasShift KAbCart ℤ :=
  inferInstanceAs (HasShift (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) ℤ)

scoped instance (n : ℤ) : (shiftFunctor KAbCart n).Additive :=
  inferInstanceAs
    (shiftFunctor (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)) n).Additive

scoped instance : Pretriangulated KAbCart :=
  inferInstanceAs (Pretriangulated (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : HasFiniteProducts KAbCart :=
  inferInstanceAs (HasFiniteProducts (HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)))

scoped instance : CartesianMonoidalCategory KAbCart := .ofHasFiniteProducts

/-- The unit of `KAbCart`, a terminal object, is a zero object. -/
theorem isZero_unit_kabCart : IsZero (𝟙_ KAbCart) :=
  (isZero_zero KAbCart).of_iso
    (IsTerminal.uniqueUpToIso SemiCartesianMonoidalCategory.isTerminalTensorUnit
      (isZero_zero KAbCart).isTerminal)

/-- `Cσ ∪_{2σ} e¹⁶` of `K(Ab)` at `σ = 0`, the only map `𝟙⟦7⟧ → 𝟙` there, for the cartesian
monoidal structure. Degenerate: the unit is a zero object, so every object and map in it is zero;
it shows only that the fields (including the quotient to `Σ⁸C(2σ)`) can be filled together. -/
def threeCellZero : ThreeCellSpectrum (D := KAbCart) 0 :=
  threeCellOfIsZero isZero_unit_kabCart 0

end CategoryTheory.CupOneModels

end

