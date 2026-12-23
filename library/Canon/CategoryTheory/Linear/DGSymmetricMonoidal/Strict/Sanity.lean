/-
Tests for strictly monoidal dg symmetric monoidal categories.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Strict
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal.Sanity
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.CategoryTheory.Linear.SemigroupDG
import Canon.Lemmas.FurtherTheory.Costello.ProductExamples
import Mathlib.Data.PNat.Basic

/-!
# Tests for strict structures

* The graded lines are strict, the exchange being `-1` on two odd lines all the same; so is the
  Koszul category, whose differential is not zero, and so are the lines indexed by positive
  integers, which have no unit.
* Lines indexed by natural numbers with a twisted product of morphisms are not strict.
* The lines of degree zero and the object of the Koszul category are strict units, and so is the
  empty word among lines indexed by words, whose product does not commute.  Units are unique,
  endomorphisms of degree zero of a unit commute, and the exchange with a unit is forced.
* An object that is a unit on one side, up to isomorphism or for the product of objects alone is no
  strict unit.
* The open–closed surfaces are strict under disjoint union, with the empty boundary type as unit.
* In every strict category products of three morphisms associate and have the differential with
  Koszul signs, and the exchanges of neighbours satisfy the relations of the symmetric groups.
-/

noncomputable section

namespace CategoryTheory.StrictDGSanity

open ChainDGCategory DGSymmetricMonoidalCategory LinearDGSanity

universe w v u

section General

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [StrictDGSymmetricMonoidalCategory R C]

/-- The identification of the two bracketings of three objects. -/
theorem tensor_assoc' (X Y Z : C) :
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z) :=
  StrictDGSymmetricMonoidalCategory.tensor_assoc X Y Z

/-- The two ways of tensoring three morphisms are one morphism, in every degree. -/
theorem tensorHom_assoc {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ eqToHom (tensor_assoc' X' Y' Z') =
      eqToHom (tensor_assoc' X Y Z) ≫ tensorHom f (tensorHom g h) := by
  have e := associator_naturality f g h
  rwa [StrictDGSymmetricMonoidalCategory.associator_eq,
    StrictDGSymmetricMonoidalCategory.associator_eq] at e

/-- The differential of a product of three morphisms has the Koszul signs of the degrees before
the differentiated factor. -/
theorem d_tensorHom_three {X X' Y Y' Z Z' : C} {p q : ℤ} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : Z ⟶ Z') (hf : f ∈ homDeg X X' p) (hg : g ∈ homDeg Y Y' q) :
    d _ _ (tensorHom (tensorHom f g) h) =
      tensorHom (tensorHom (d X X' f) g) h +
        p.negOnePow • tensorHom (tensorHom f (d Y Y' g)) h +
        (p + q).negOnePow • tensorHom (tensorHom f g) (d Z Z' h) := by
  rw [d_tensorHom h (tensorHom_mem hf hg), d_tensorHom g hf]
  simp only [map_add, LinearMap.add_apply, Units.smul_def, map_zsmul, LinearMap.smul_apply]

/-- The transpositions of neighbouring factors satisfy the braid relation of the symmetric group:
the two ways of reversing three factors are one isomorphism. -/
theorem braiding_yang_baxter (X Y Z : C) :
    tensorHom (braiding X Y).hom (𝟙 Z) ≫ eqToHom (tensor_assoc' Y X Z) ≫
        tensorHom (𝟙 Y) (braiding X Z).hom ≫ eqToHom (tensor_assoc' Y Z X).symm ≫
        tensorHom (braiding Y Z).hom (𝟙 X) ≫ eqToHom (tensor_assoc' Z Y X) =
      eqToHom (tensor_assoc' X Y Z) ≫ tensorHom (𝟙 X) (braiding Y Z).hom ≫
        eqToHom (tensor_assoc' X Z Y).symm ≫ tensorHom (braiding X Z).hom (𝟙 Y) ≫
        eqToHom (tensor_assoc' Z X Y) ≫ tensorHom (𝟙 Z) (braiding X Y).hom := by
  have h₁ := hexagon X Y Z
  have h₂ := hexagon X Z Y
  simp only [StrictDGSymmetricMonoidalCategory.associator_eq] at h₁ h₂
  have n := braiding_naturality (id_mem X) (braiding_mem (R := R) Y Z).1
  rw [mul_zero, Int.negOnePow_zero, one_smul] at n
  calc
    _ = (eqToHom (tensor_assoc' X Y Z) ≫ (braiding X (tensorObj Y Z)).hom ≫
          eqToHom (tensor_assoc' Y Z X)) ≫ eqToHom (tensor_assoc' Y Z X).symm ≫
          tensorHom (braiding Y Z).hom (𝟙 X) ≫ eqToHom (tensor_assoc' Z Y X) := by
      rw [h₁]; simp only [Category.assoc]
    _ = eqToHom (tensor_assoc' X Y Z) ≫ tensorHom (𝟙 X) (braiding Y Z).hom ≫
          ((braiding X (tensorObj Z Y)).hom ≫ eqToHom (tensor_assoc' Z Y X)) := by
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc _ _ (eqToHom _), ← n, Category.assoc]
    _ = _ := by
      have h₂' := congrArg (eqToHom (tensor_assoc' X Z Y).symm ≫ ·) h₂
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h₂'
      rw [h₂']

/-- Exchanging a pair twice is the identity, also inside a product of three. -/
theorem braiding_involutive (X Y Z : C) :
    tensorHom (braiding X Y).hom (𝟙 Z) ≫ tensorHom (braiding Y X).hom (𝟙 Z) = 𝟙 _ := by
  rw [tensorHom_comp _ _ (braiding_mem (R := R) X Y).1 (id_mem Z), mul_zero,
    Int.negOnePow_zero, one_smul, symmetry, Category.comp_id, tensorHom_id]

/-- Exchanges of disjoint pairs commute. -/
theorem braiding_far_comm (W X Y Z : C) :
    tensorHom (braiding W X).hom (𝟙 (tensorObj Y Z)) ≫
        tensorHom (𝟙 (tensorObj X W)) (braiding Y Z).hom =
      tensorHom (𝟙 (tensorObj W X)) (braiding Y Z).hom ≫
        tensorHom (braiding W X).hom (𝟙 (tensorObj Z Y)) := by
  rw [tensorHom_comp _ _ (braiding_mem (R := R) W X).1 (braiding_mem (R := R) Y Z).1,
    tensorHom_comp _ _ (id_mem (tensorObj W X)) (id_mem (tensorObj Z Y))]
  simp

end General

section Unital

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- Two strict structures on one product have the same unit. -/
theorem unit_unique (S T : StrictUnitalDGSymmetricMonoidalCategory R C)
    (h : S.toDGSymmetricMonoidalCategory = T.toDGSymmetricMonoidalCategory) :
    S.unit = T.unit := by
  have e : S.toDGSymmetricMonoidalCategory.tensorObj S.unit T.unit =
      T.toDGSymmetricMonoidalCategory.tensorObj S.unit T.unit := by rw [h]
  rw [S.unit_tensor, T.tensor_unit] at e
  exact e.symm

/-- The exchange with a strict unit is forced by naturality and the hexagon: a strictly monoidal
category has a strict unit as soon as an object leaves all objects and morphisms as they are. -/
theorem exists_unital_iff (T : StrictDGSymmetricMonoidalCategory R C) :
    (∃ S : StrictUnitalDGSymmetricMonoidalCategory R C,
        S.toStrictDGSymmetricMonoidalCategory = T) ↔
      ∃ (e : C) (hl : ∀ X : C, tensorObj e X = X) (hr : ∀ X : C, tensorObj X e = X),
        (∀ {X Y : C} (f : X ⟶ Y),
          tensorHom (𝟙 e) f ≫ eqToHom (hl Y) = eqToHom (hl X) ≫ f) ∧
        ∀ {X Y : C} (f : X ⟶ Y),
          tensorHom f (𝟙 e) ≫ eqToHom (hr Y) = eqToHom (hr X) ≫ f := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.unit, S.unit_tensor, S.tensor_unit, S.unit_tensorHom, S.tensorHom_unit⟩
  · rintro ⟨e, hl, hr, hl', hr'⟩
    refine ⟨{ toStrictDGSymmetricMonoidalCategory := T
              unit := e
              unit_tensor := hl
              tensor_unit := hr
              unit_tensorHom := hl'
              tensorHom_unit := hr'
              braiding_unit := fun X => ?_ }, rfl⟩
    have h := hexagon X e e
    simp only [StrictDGSymmetricMonoidalCategory.associator_eq] at h
    have l : tensorHom (𝟙 e) (braiding X e).hom =
        eqToHom (hl _) ≫ (braiding X e).hom ≫ eqToHom (hl _).symm := by
      rw [← Category.assoc, ← hl']; simp
    have r : tensorHom (braiding X e).hom (𝟙 e) =
        eqToHom (hr _) ≫ (braiding X e).hom ≫ eqToHom (hr _).symm := by
      rw [← Category.assoc, ← hr']; simp
    have c : ∀ {Y Y' : C} (e' : Y = Y'), (braiding X Y).hom =
        eqToHom (congrArg (tensorObj X) e') ≫ (braiding X Y').hom ≫
          eqToHom (congrArg (fun Z => tensorObj Z X) e').symm := by
      rintro Y _ rfl
      simp
    rw [l, r, c (hl e)] at h
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h
    have h' := (cancel_epi (braiding X e).hom).1 ((cancel_epi (eqToHom (hr _))).1 h)
    have h'' := congrArg (fun k => eqToHom ((hr X).trans (hl X).symm) ≫ k ≫ eqToHom (hl _)) h'
    simpa using h''.symm

variable [StrictUnitalDGSymmetricMonoidalCategory R C]

/-- The exchange of the unit with itself is an identity. -/
theorem braiding_unit_unit :
    (braiding (StrictUnitalDGSymmetricMonoidalCategory.unit : C)
        StrictUnitalDGSymmetricMonoidalCategory.unit).hom = 𝟙 _ := by
  rw [StrictUnitalDGSymmetricMonoidalCategory.braiding_unit, eqToHom_refl]

/-- Composites of endomorphisms of degree zero of the unit commute. -/
theorem unit_end_comm {f g : (StrictUnitalDGSymmetricMonoidalCategory.unit : C) ⟶
      StrictUnitalDGSymmetricMonoidalCategory.unit}
    (hf : f ∈ homDeg _ _ 0) (hg : g ∈ homDeg _ _ 0) : f ≫ g = g ≫ f := by
  let u : C := StrictUnitalDGSymmetricMonoidalCategory.unit
  let h : tensorObj u u = u := StrictUnitalDGSymmetricMonoidalCategory.unit_tensor u
  have l : ∀ k : u ⟶ u, tensorHom (𝟙 u) k = eqToHom h ≫ k ≫ eqToHom h.symm := fun k => by
    rw [← Category.assoc, ← StrictUnitalDGSymmetricMonoidalCategory.unit_tensorHom k]
    simp [u]
  have r : ∀ k : u ⟶ u, tensorHom k (𝟙 u) = eqToHom h ≫ k ≫ eqToHom h.symm := fun k => by
    rw [← Category.assoc, ← StrictUnitalDGSymmetricMonoidalCategory.tensorHom_unit k]
    simp [u]
  have e₁ : tensorHom f (𝟙 u) ≫ tensorHom (𝟙 u) g = tensorHom f g := by
    rw [tensorHom_comp (𝟙 u) (𝟙 u) hf hg, mul_zero, Int.negOnePow_zero, one_smul,
      Category.comp_id, Category.id_comp]
  have e₂ : tensorHom (𝟙 u) g ≫ tensorHom f (𝟙 u) = tensorHom f g := by
    rw [tensorHom_comp f g (id_mem u) (id_mem u), mul_zero, Int.negOnePow_zero, one_smul,
      Category.id_comp, Category.comp_id]
  have e := e₁.trans e₂.symm
  rw [l, r] at e
  have e' := congrArg (fun k => eqToHom h.symm ≫ k ≫ eqToHom h) e
  simpa [u] using e'

end Unital

/-- The graded lines are strictly monoidal with unit `ℚ[0]`. -/
@[implicit_reducible]
def lineStrict : StrictDGSymmetricMonoidalCategory ℚ Line where
  toDGSymmetricMonoidalCategory := inferInstance
  tensor_assoc X Y Z := congrArg Line.mk (add_assoc X.deg Y.deg Z.deg)
  associator_eq X Y Z := Line.scalar_injective (by
    have : ∀ {A B : Line} (h : A = B), Line.scalar (eqToHom h) = 1 := by rintro A B rfl; rfl
    rw [this]; rfl)

/-- The graded lines are strict, although the exchange of two lines of degree one is `-1`. -/
theorem exists_strict_line :
    ∃ S : StrictDGSymmetricMonoidalCategory ℚ Line,
      (∀ X Y : Line, (S.toDGSymmetricMonoidalCategory.tensorObj X Y).deg = X.deg + Y.deg) ∧
        Line.scalar (S.toDGSymmetricMonoidalCategory.braiding ⟨1⟩ ⟨1⟩).hom = -1 :=
  ⟨lineStrict, fun _ _ => rfl, koszulSign_one⟩

/-- The line of degree zero is a strict unit of the graded lines. -/
@[implicit_reducible]
def lineUnital : StrictUnitalDGSymmetricMonoidalCategory ℚ Line where
  toStrictDGSymmetricMonoidalCategory := lineStrict
  unit := ⟨0⟩
  unit_tensor X := congrArg Line.mk (zero_add X.deg)
  tensor_unit X := congrArg Line.mk (add_zero X.deg)
  unit_tensorHom {X Y} f := Line.scalar_injective (by
    have : ∀ {A B : Line} (h : A = B), Line.scalar (eqToHom h) = 1 := by rintro A B rfl; rfl
    rw [Line.scalar_comp, Line.scalar_comp]; erw [this]
    show koszulSign ((Y.deg - X.deg) * 0) * (1 * Line.scalar f) * 1 = 1 * Line.scalar f
    rw [mul_zero, koszulSign_zero]; ring)
  tensorHom_unit {X Y} f := Line.scalar_injective (by
    have : ∀ {A B : Line} (h : A = B), Line.scalar (eqToHom h) = 1 := by rintro A B rfl; rfl
    rw [Line.scalar_comp, Line.scalar_comp]; erw [this]
    show koszulSign ((0 - 0) * X.deg) * (Line.scalar f * 1) * 1 = 1 * Line.scalar f
    rw [sub_zero, zero_mul, koszulSign_zero]; ring)
  braiding_unit X := Line.scalar_injective (by
    have : ∀ {A B : Line} (h : A = B), Line.scalar (eqToHom h) = 1 := by rintro A B rfl; rfl
    rw [this]
    show koszulSign (X.deg * 0) = 1
    rw [mul_zero, koszulSign_zero])

/-- The graded lines have a strict unit of degree zero. -/
theorem exists_unital_line :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ Line, S.unit.deg = 0 ∧
      ∀ X Y : Line, (S.toDGSymmetricMonoidalCategory.tensorObj X Y).deg = X.deg + Y.deg :=
  ⟨lineUnital, rfl, fun _ _ => rfl⟩

/-- Any strict unit of the graded lines is the line of degree zero. -/
theorem line_unit_deg (S : StrictUnitalDGSymmetricMonoidalCategory ℚ Line)
    (hS : ∀ X Y : Line, (S.toDGSymmetricMonoidalCategory.tensorObj X Y).deg = X.deg + Y.deg) :
    S.unit.deg = 0 := by
  have h := congrArg Line.deg (S.unit_tensor ⟨0⟩)
  rw [hS] at h
  simpa using h

/-- The Koszul category of `1`, whose differential is not zero, is strictly monoidal. -/
@[implicit_reducible]
def koszulStrict : StrictDGSymmetricMonoidalCategory ℚ (Koszul (1 : ℚ)) where
  toDGSymmetricMonoidalCategory := inferInstance
  tensor_assoc _ _ _ := rfl
  associator_eq _ _ _ := rfl

/-- A strict structure with a nonzero differential: on the Koszul category of `1` one has
`d ε = 1`, `d ε ⊗ ε = ε` and `d (ε ⊗ ε) = 0`, which is `d ε ⊗ ε - ε ⊗ d ε`; with a plus for the
minus it would be `2 ε`. -/
theorem exists_strict_nonzero_d :
    ∃ S : StrictDGSymmetricMonoidalCategory ℚ (Koszul (1 : ℚ)),
      let e : Koszul.pt (1 : ℚ) ⟶ Koszul.pt 1 := Koszul.hom DualNumber.eps
      d _ _ e = 𝟙 _ ∧
        Koszul.val (S.toDGSymmetricMonoidalCategory.tensorHom (d _ _ e) e) = DualNumber.eps ∧
        d _ _ (S.toDGSymmetricMonoidalCategory.tensorHom e e) = 0 ∧
        Koszul.val (S.toDGSymmetricMonoidalCategory.tensorHom (d _ _ e) e) +
          Koszul.val (S.toDGSymmetricMonoidalCategory.tensorHom e (d _ _ e)) ≠ 0 := by
  refine ⟨koszulStrict, ?_⟩
  intro e
  have he : d (Koszul.pt (1 : ℚ)) (Koszul.pt 1) e = 𝟙 _ :=
    (koszul_d_eps (1 : ℚ) _ _).2.trans (TrivSqZeroExt.inl_one ℚ)
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [he]; exact one_mul DualNumber.eps
  · have h : (DualNumber.eps : DualNumber ℚ) * DualNumber.eps = 0 := DualNumber.eps_mul_eps
    show koszulDiff (1 : ℚ) (DualNumber.eps * DualNumber.eps) = 0
    rw [h, map_zero]
  · rw [he]
    show (1 : DualNumber ℚ) * DualNumber.eps + DualNumber.eps * 1 ≠ 0
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this

/-- The one object of the Koszul category of `1` is a strict unit. -/
@[implicit_reducible]
def koszulUnital : StrictUnitalDGSymmetricMonoidalCategory ℚ (Koszul (1 : ℚ)) where
  toStrictDGSymmetricMonoidalCategory := koszulStrict
  unit := Koszul.pt 1
  unit_tensor _ := rfl
  tensor_unit _ := rfl
  unit_tensorHom f := by
    show (1 : DualNumber ℚ) * Koszul.val f * 1 = 1 * Koszul.val f
    ring
  tensorHom_unit f := by
    show Koszul.val f * 1 * 1 = 1 * Koszul.val f
    ring
  braiding_unit _ := rfl

/-- A strictly monoidal category with a unit whose endomorphism `ε` of degree one has `d ε = 1`. -/
theorem exists_unital_nonzero_d :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ (Koszul (1 : ℚ)),
      ∃ e : S.unit ⟶ S.unit, e ∈ homDeg S.unit S.unit 1 ∧ d _ _ e = 𝟙 S.unit :=
  ⟨koszulUnital, Koszul.hom DualNumber.eps, (koszul_d_eps (1 : ℚ) _ _).1,
    (koszul_d_eps (1 : ℚ) _ _).2.trans (TrivSqZeroExt.inl_one ℚ)⟩

section Semigroups

open SemigroupLine

/-- A sign which is `-1` on two lines of index one and `1` otherwise. -/
def twist (a b : ℕ) : ℚ := if a = 1 ∧ b = 1 then -1 else 1

/-- The square of the twist is one. -/
theorem twist_mul_self (a b : ℕ) : twist a b * twist a b = 1 := by
  unfold twist; split_ifs <;> norm_num

/-- The twist is symmetric. -/
theorem twist_comm (a b : ℕ) : twist a b = twist b a := by
  unfold twist; simp only [and_comm]

/-- Equal bracketings are not enough: the lines indexed by the natural numbers with the twisted
product of morphisms are not strict, the associator of the lines `1`, `1` and `5` being `-1`. -/
theorem twisted_not_strict :
    ¬ ∃ S : StrictDGSymmetricMonoidalCategory ℚ (DG ℕ),
      S.toDGSymmetricMonoidalCategory = twistedProduct twist_mul_self twist_comm := by
  rintro ⟨S, hS⟩
  let T : DGSymmetricMonoidalCategory ℚ (DG ℕ) := twistedProduct twist_mul_self twist_comm
  obtain ⟨t, ht⟩ : ∃ h : T.tensorObj (T.tensorObj (at' 1) (at' 1)) (at' 5) =
      T.tensorObj (at' 1) (T.tensorObj (at' 1) (at' 5)),
      (T.associator (at' 1) (at' 1) (at' 5)).hom = eqToHom h := by
    have hT : S.toDGSymmetricMonoidalCategory = T := hS
    rw [← hT]
    exact ⟨S.tensor_assoc _ _ _, S.associator_eq _ _ _⟩
  have h := congrArg val ht
  rw [val_eqToHom] at h
  change defect twist 1 1 5 = 1 at h
  norm_num [defect, twist] at h

/-- The lines indexed by the positive integers are strictly monoidal, although no object is a
unit: no line tensored with itself is itself. -/
theorem exists_strict_without_unit :
    ∃ S : StrictDGSymmetricMonoidalCategory ℚ (DG ℕ+),
      S.toDGSymmetricMonoidalCategory =
          twistedProduct (μ := fun _ _ => 1) (fun _ _ => one_mul 1) (fun _ _ => rfl) ∧
        ∀ E : DG ℕ+, S.toDGSymmetricMonoidalCategory.tensorObj E E ≠ E := by
  refine ⟨{
      toDGSymmetricMonoidalCategory :=
        twistedProduct (μ := fun _ _ => 1) (fun _ _ => one_mul 1) (fun _ _ => rfl)
      tensor_assoc := fun X Y Z => congrArg at' (add_assoc X.idx Y.idx Z.idx)
      associator_eq := fun X Y Z => val_injective ?_ }, rfl, fun E h => ?_⟩
  · erw [val_eqToHom]
    change (1 : ℚ) * 1 * 1 * 1 = 1
    norm_num
  · have h' := congrArg (fun X : DG ℕ+ => ((X.idx : ℕ+) : ℕ)) h
    change ((E.idx + E.idx : ℕ+) : ℕ) = (E.idx : ℕ) at h'
    have hp : 0 < (E.idx : ℕ) := E.idx.pos
    rw [PNat.add_coe] at h'
    omega

/-- The lines indexed by the positive integers, a dgsm category, are not strictly monoidal with a
unit, although their product is strictly associative. -/
theorem positive_not_unital :
    ¬ ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ (DG ℕ+),
      S.toDGSymmetricMonoidalCategory =
        twistedProduct (μ := fun _ _ => 1) (fun _ _ => one_mul 1) (fun _ _ => rfl) := by
  rintro ⟨S, hS⟩
  let e := S.unit
  have h := S.unit_tensor e
  rw [hS] at h
  have h' := congrArg (fun X : DG ℕ+ => ((X.idx : ℕ+) : ℕ)) h
  change ((e.idx + e.idx : ℕ+) : ℕ) = (e.idx : ℕ) at h'
  have hp : 0 < (e.idx : ℕ) := e.idx.pos
  rw [PNat.add_coe] at h'
  omega

/-- A unit on one side is not enough: on the lines at two points, with the second factor as the
product of two lines, tensoring with any line on the left changes nothing, and no line is a strict
unit. -/
theorem secondFactor_not_unital :
    ¬ ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ (DG Bool),
      S.toDGSymmetricMonoidalCategory = lineProduct fun _ b => b := by
  rintro ⟨S, hS⟩
  have h : ∀ b : Bool, S.unit.idx = b := fun b => by
    have e := S.tensor_unit (at' b)
    rw [hS] at e
    exact congrArg (fun X : DG Bool => X.idx) e
  exact Bool.noConfusion ((h true).symm.trans (h false))

/-- Products need not commute: the lines indexed by words in two letters, with the juxtaposition of
words as product, are strict with the line of the empty word as unit. -/
theorem exists_unital_words :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ (DG (List Bool)),
      S.toDGSymmetricMonoidalCategory = lineProduct (fun a b => a ++ b) ∧ S.unit = at' [] ∧
        ¬ ∀ X Y : DG (List Bool), S.toDGSymmetricMonoidalCategory.tensorObj X Y =
          S.toDGSymmetricMonoidalCategory.tensorObj Y X := by
  refine ⟨{
      toDGSymmetricMonoidalCategory := lineProduct (fun a b => a ++ b)
      tensor_assoc := fun X Y Z => congrArg at' (List.append_assoc X.idx Y.idx Z.idx)
      associator_eq := fun X Y Z => val_injective (val_eqToHom _).symm
      unit := at' []
      unit_tensor := fun X => congrArg at' (List.nil_append X.idx)
      tensor_unit := fun X => congrArg at' (List.append_nil X.idx)
      unit_tensorHom := fun f => val_injective ?_
      tensorHom_unit := fun f => val_injective ?_
      braiding_unit := fun X => val_injective (val_eqToHom _).symm }, rfl, rfl, fun h => ?_⟩
  · show 1 * val f * val (eqToHom _) = val (eqToHom _) * val f
    erw [val_eqToHom]
    ring
  · show val f * 1 * val (eqToHom _) = val (eqToHom _) * val f
    erw [val_eqToHom]
    ring
  · have h' := congrArg (fun X : DG (List Bool) => X.idx) (h (at' [true]) (at' [false]))
    exact Bool.noConfusion (List.cons.inj h').1

end Semigroups

/-- The source's category `OC^d_Λ` of open–closed surfaces is strictly monoidal under disjoint
union, with the empty boundary type as unit. -/
theorem exists_unital_openClosed (K : Type) [Field K] [CharZero K] (d : ℤ) (L : Type) :
    ∃ S : StrictUnitalDGSymmetricMonoidalCategory K (ChainFactorization.OpenClosed K d L),
      (S.unit.boundary.numClosed = 0 ∧ S.unit.boundary.numOpen = 0) ∧ ∀ X Y,
        (S.toDGSymmetricMonoidalCategory.tensorObj X Y).boundary = X.boundary.union Y.boundary :=
  ⟨inferInstance, ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- A unit for the product of objects is not enough: on one object with endomorphisms `ℚ × ℚ` and
the product that remembers the first coordinates alone, no strict unit exists. -/
theorem augmented_not_unital :
    ¬ ∃ S : StrictUnitalDGSymmetricMonoidalCategory ℚ (AlgebraPoint.DG ℚ (ℚ × ℚ)),
      S.toDGSymmetricMonoidalCategory = AlgebraPoint.augmentedProduct (AlgHom.fst ℚ ℚ ℚ) := by
  rintro ⟨S, hS⟩
  have key : ∀ (T : DGSymmetricMonoidalCategory ℚ (AlgebraPoint.DG ℚ (ℚ × ℚ)))
      (_ : T = AlgebraPoint.augmentedProduct (AlgHom.fst ℚ ℚ ℚ)) (e : AlgebraPoint.DG ℚ (ℚ × ℚ))
      (hl : ∀ X, T.tensorObj e X = X),
      ¬ ∀ {X Y : AlgebraPoint.DG ℚ (ℚ × ℚ)} (f : X ⟶ Y),
        T.tensorHom (𝟙 e) f ≫ eqToHom (hl Y) = eqToHom (hl X) ≫ f := by
    rintro _ rfl e hl h
    have h' := h (X := AlgebraPoint.point ℚ (ℚ × ℚ)) (Y := AlgebraPoint.point ℚ (ℚ × ℚ))
      (show ℚ × ℚ from (0, 1))
    have one : ∀ {A B : AlgebraPoint.DG ℚ (ℚ × ℚ)} (h : A = B),
        AlgebraPoint.val (eqToHom h) = 1 := by rintro A _ rfl; rfl
    have h'' : (algebraMap ℚ (ℚ × ℚ) (1 * 0) : ℚ × ℚ) * AlgebraPoint.val (eqToHom (hl _)) =
      AlgebraPoint.val (eqToHom (hl _)) * (0, 1) := congrArg AlgebraPoint.val h'
    rw [one] at h''
    simpa using congrArg (fun x : ℚ × ℚ => x.2) h''
  exact key _ hS S.unit S.unit_tensor S.unit_tensorHom

end CategoryTheory.StrictDGSanity

end
