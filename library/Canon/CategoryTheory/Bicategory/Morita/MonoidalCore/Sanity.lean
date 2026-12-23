import Canon.CategoryTheory.Bicategory.Morita.MonoidalCore
import Canon.Lemmas.CategoryTheory.Bicategory.OrderedLineModel
import Canon.Models.GradedIntBicat

universe w v u

namespace CategoryTheory.MoritaMonoidalCoreSanity

open CategoryTheory Bicategory

section Core

variable {B : Type u} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

/-- The fully dualizable objects of `D` with all 1-cells and 2-cells of `D` between
them. -/
abbrev FullyDualizableObjects : Type u :=
  InducedBicategory B (Subtype.val : {x : B // M.IsFullyDualizableObject x} → B)

/-- An object of `K(D)` read in the bicategory that `K(D)` is made of. -/
def cast₀ (x : M.CoreOfFullyDualizable) : UnderlyingTwoGroupoid (FullyDualizableObjects M) := x

/-- A 1-cell of `K(D)` read in the bicategory that `K(D)` is made of. -/
def cast₁ {x y : M.CoreOfFullyDualizable} (f : x ⟶ y) : cast₀ M x ⟶ cast₀ M y := f

/-- A 2-cell of `K(D)` read in the bicategory that `K(D)` is made of. -/
def cast₂ {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y} (η : f ⟶ g) : cast₁ M f ⟶ cast₁ M g := η

/-- The object of `K(D)` given by a fully dualizable object of `D`. -/
def ofObj (x : B) (hx : M.IsFullyDualizableObject x) : M.CoreOfFullyDualizable :=
  (⟨⟨(⟨x, hx⟩ : {x : B // M.IsFullyDualizableObject x})⟩⟩ :
    UnderlyingTwoGroupoid (FullyDualizableObjects M))

/-- The object of `D` under an object of `K(D)`. -/
def obj (x : M.CoreOfFullyDualizable) : B :=
  ((cast₀ M x).as.as : {x : B // M.IsFullyDualizableObject x}).1

/-- The 1-cell of `D` under a 1-cell of `K(D)`. -/
def hom {x y : M.CoreOfFullyDualizable} (f : x ⟶ y) : obj M x ⟶ obj M y :=
  (cast₁ M f).of.1.hom

/-- The 2-cell of `D` under a 2-cell of `K(D)`. -/
def hom₂ {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y} (η : f ⟶ g) : hom M f ⟶ hom M g :=
  (cast₂ M η).iso.hom.hom

/-- Every object of `K(D)` is a fully dualizable object of `D`. -/
theorem isFullyDualizable_obj (x : M.CoreOfFullyDualizable) : M.IsFullyDualizableObject (obj M x) :=
  ((cast₀ M x).as.as : {x : B // M.IsFullyDualizableObject x}).2

/-- Every fully dualizable object of `D` is an object of `K(D)`. -/
theorem exists_obj_eq {x : B} (hx : M.IsFullyDualizableObject x) :
    ∃ y : M.CoreOfFullyDualizable, obj M y = x :=
  ⟨ofObj M x hx, rfl⟩

/-- An object of `K(D)` is determined by its object of `D`. -/
theorem obj_injective : Function.Injective (obj M) := by
  rintro ⟨⟨⟨x, hx⟩⟩⟩ ⟨⟨⟨y, hy⟩⟩⟩ (h : x = y)
  subst h
  rfl

/-- Every 1-cell of `K(D)` is an equivalence of `D`: it has a quasi-inverse `g` in `D` with
invertible 2-cells `𝟙 ≅ f ≫ g` and `g ≫ f ≅ 𝟙`. -/
theorem hom_isEquivalence {x y : M.CoreOfFullyDualizable} (f : x ⟶ y) :
    ∃ g : obj M y ⟶ obj M x, Nonempty (𝟙 _ ≅ hom M f ≫ g) ∧ Nonempty (g ≫ hom M f ≅ 𝟙 _) := by
  obtain ⟨g, ⟨e₁⟩, ⟨e₂⟩⟩ := (cast₁ M f).of.2
  exact ⟨g.hom,
    ⟨⟨e₁.hom.hom, e₁.inv.hom, (congrArg InducedBicategory.Hom₂.hom e₁.hom_inv_id :),
      (congrArg InducedBicategory.Hom₂.hom e₁.inv_hom_id :)⟩⟩,
    ⟨⟨e₂.hom.hom, e₂.inv.hom, (congrArg InducedBicategory.Hom₂.hom e₂.hom_inv_id :),
      (congrArg InducedBicategory.Hom₂.hom e₂.inv_hom_id :)⟩⟩⟩

/-- Conversely every equivalence of `D` between fully dualizable objects is the 1-cell of `D`
under a 1-cell of `K(D)`. -/
theorem exists_hom_eq {x y : M.CoreOfFullyDualizable}
    (E : Bicategory.Equivalence (obj M x) (obj M y)) : ∃ F : x ⟶ y, hom M F = E.hom :=
  ⟨(⟨⟨InducedBicategory.mkHom E.hom, InducedBicategory.mkHom E.inv,
    ⟨InducedBicategory.isoMk E.unit⟩, ⟨InducedBicategory.isoMk E.counit⟩⟩⟩ :
      cast₀ M x ⟶ cast₀ M y), rfl⟩

/-- A 1-cell of `K(D)` is determined by its 1-cell of `D`: it carries no chosen quasi-inverse. -/
theorem hom_injective {x y : M.CoreOfFullyDualizable} :
    Function.Injective (hom M (x := x) (y := y)) := fun f g h => by
  rcases hf : cast₁ M f with ⟨⟨⟨a⟩, ha⟩⟩
  rcases hg : cast₁ M g with ⟨⟨⟨b⟩, hb⟩⟩
  have hab : (cast₁ M f).of.1.hom = (cast₁ M g).of.1.hom := h
  rw [hf, hg] at hab
  cases hab
  exact hf.trans hg.symm

/-- Every 2-cell of `K(D)` is an invertible 2-cell of `D`. -/
theorem isIso_hom₂ {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y} (η : f ⟶ g) :
    IsIso (hom₂ M η) :=
  ⟨(cast₂ M η).iso.inv.hom,
    congrArg InducedBicategory.Hom₂.hom (cast₂ M η).iso.hom_inv_id,
    congrArg InducedBicategory.Hom₂.hom (cast₂ M η).iso.inv_hom_id⟩

/-- Conversely every invertible 2-cell of `D` between the 1-cells of `D` under two 1-cells of
`K(D)` is the 2-cell of `D` under a 2-cell of `K(D)`. -/
theorem exists_hom₂_eq {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y}
    (e : hom M f ≅ hom M g) : ∃ η : f ⟶ g, hom₂ M η = e.hom :=
  ⟨(CoreHom.mk (PredicateSubbicategory.isoMk (InducedBicategory.isoMk e)) :
    cast₁ M f ⟶ cast₁ M g), rfl⟩

/-- A 2-cell of `K(D)` is determined by its 2-cell of `D`. -/
theorem hom₂_injective {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y} :
    Function.Injective (hom₂ M (f := f) (g := g)) := fun η θ h =>
  Pith.hom₂_ext _ (a := cast₀ M x) (b := cast₀ M y) (f := cast₂ M η) (g := cast₂ M θ)
    (InducedBicategory.Hom₂.ext h)

/-- `K(D)` is a bigroupoid, first half: every 1-cell of `K(D)` has a quasi-inverse in `K(D)`. -/
theorem exists_quasiInverse {x y : M.CoreOfFullyDualizable} (f : x ⟶ y) :
    ∃ g : y ⟶ x, Nonempty (𝟙 x ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 y) := by
  obtain ⟨g, ⟨e₁⟩, ⟨e₂⟩⟩ := (cast₁ M f).of.2
  exact ⟨(⟨⟨g, (cast₁ M f).of.1, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩⟩ : cast₀ M y ⟶ cast₀ M x),
    ⟨Core.isoMk (PredicateSubbicategory.isoMk e₁)⟩, ⟨Core.isoMk (PredicateSubbicategory.isoMk e₂)⟩⟩

/-- `K(D)` is a bigroupoid, second half: every 2-cell of `K(D)` is invertible in `K(D)`. -/
theorem isIso_of_hom₂ {x y : M.CoreOfFullyDualizable} {f g : x ⟶ y} (η : f ⟶ g) : IsIso η :=
  (inferInstance : IsIso (cast₂ M η))

end Core

section OrderedLine

open Canon.OrderedLineModel

/-- In the ordered-line model of `ℕ` the unit object `0` is the only fully dualizable object:
`K(D)` has exactly one object, although `D` has infinitely many. -/
theorem subsingleton_core_nat : Subsingleton (monoidal ℕ).CoreOfFullyDualizable :=
  ⟨fun x y => obj_injective _ (by
    obtain ⟨b, hb⟩ := exists_add_eq_zero_of_isFullyDualizable (isFullyDualizable_obj _ x)
    obtain ⟨c, hc⟩ := exists_add_eq_zero_of_isFullyDualizable (isFullyDualizable_obj _ y)
    exact Pt.ext ((Nat.add_eq_zero_iff.1 hb).1.trans (Nat.add_eq_zero_iff.1 hc).1.symm))⟩

/-- In the ordered-line model of `ℕ` the unit object `0` is an object of `K(D)`. -/
theorem exists_obj_eq_zero_nat : ∃ x : (monoidal ℕ).CoreOfFullyDualizable, obj _ x = ⟨0⟩ :=
  exists_obj_eq _ isFullyDualizable_zero

/-- In the ordered-line model of `ℕ` the object `1` of `D` is not an object of `K(D)`. -/
theorem obj_ne_one_nat (x : (monoidal ℕ).CoreOfFullyDualizable) : obj _ x ≠ ⟨1⟩ := fun h => by
  obtain ⟨b, hb⟩ := exists_add_eq_zero_of_isFullyDualizable (isFullyDualizable_obj _ x)
  rw [h] at hb
  exact absurd (Nat.add_eq_zero_iff.1 hb).1 Nat.one_ne_zero

/-- In the ordered-line model of `ℤ` every object is fully dualizable, so every integer is an
object of `K(D)`. -/
theorem obj_surjective_int : Function.Surjective (obj (monoidal ℤ)) := fun a =>
  exists_obj_eq _ (isFullyDualizable_of_add_eq_zero (add_neg_cancel a.deg))

/-- The ordered-line model of `ℤ` has a 1-cell `0 ⟶ 1`, which is not an equivalence; `K(D)`
has no 1-cell between objects over different integers. -/
theorem isEmpty_hom_int {x y : (monoidal ℤ).CoreOfFullyDualizable} (h : obj _ x ≠ obj _ y) :
    IsEmpty (x ⟶ y) :=
  ⟨fun f => h (by
    obtain ⟨g, -, -⟩ := hom_isEquivalence _ f
    exact Pt.ext (le_antisymm (hom _ f).deg_le g.deg_le))⟩

/-- The ordered-line model of `ℤ` has the two 2-cells `0` and `1` between any two parallel
1-cells; the 2-cell of `D` under a 2-cell of `K(D)` is always the invertible one, `1`. -/
theorem hom₂_eq_one_int {x y : (monoidal ℤ).CoreOfFullyDualizable} {f g : x ⟶ y} (η : f ⟶ g) :
    val (hom₂ _ η) = 1 := by
  obtain ⟨i, hi, -⟩ := isIso_hom₂ _ η
  exact (show ∀ a b : K, a * b = 1 → a = 1 by decide) _ _ hi

/-- In the ordered-line model of `ℤ`, `K(D)` has at most one 2-cell between two parallel
1-cells. -/
theorem subsingleton_hom₂_int {x y : (monoidal ℤ).CoreOfFullyDualizable} (f g : x ⟶ y) :
    Subsingleton (f ⟶ g) :=
  ⟨fun η θ => Pith.hom₂_ext _ (a := cast₀ _ x) (b := cast₀ _ y) (f := cast₂ _ η)
    (g := cast₂ _ θ)
    (InducedBicategory.Hom₂.ext ((hom₂_eq_one_int η).trans (hom₂_eq_one_int θ).symm))⟩

end OrderedLine

section Graded

open Canon.Models.GradedIntBicat

/-- The monoidal bicategory structure of the twice graded model of `ℤ`
(`Canon.Models.GradedIntBicat`), with all structure cells of value `0`. -/
def gradedMonoidal : MonoidalBicategory GModel.{0} :=
  { toTensorAssociator := gS
    pentagonator := gπ
    associahedron := gπ_associahedron
    tensorUnit := gU
    twoUnitors := gν
    unitPrism₂ := fun _ _ _ => rfl
    unitPrism₃ := fun _ _ _ => rfl }

/-- In the graded model, two 1-cells `f : a ⟶ b`, `g : b ⟶ a` of degree `0` are
adjoint, with unit and counit of value `0`. -/
def gradedAdj {a b : GModel.{0}} (f : a ⟶ b) (g : b ⟶ a) (hf : deg f = 0) (hg : deg g = 0) :
    f ⊣ g :=
  { unit := cell (show (0 : ℤ) = deg f + deg g by rw [hf, hg]; rfl) 0
    counit := cell (show deg g + deg f = (0 : ℤ) by rw [hf, hg]; rfl) 0
    left_triangle := hom₂_ext rfl
    right_triangle := hom₂_ext rfl }

/-- In the graded model every 1-cell of degree `0` has all adjoints. -/
theorem gradedAdjointChain {a b : GModel.{0}} (f : a ⟶ b) (hf : deg f = 0) :
    HasAllAdjoints f :=
  ⟨fun _ _ g => deg g = 0, fun x y g hg =>
    ⟨⟨(GCell₁.mk (GCell₁.eq g).symm 0 : y ⟶ x), rfl, ⟨gradedAdj _ _ rfl hg⟩⟩,
      (GCell₁.mk (GCell₁.eq g).symm 0 : y ⟶ x), rfl, ⟨gradedAdj _ _ hg rfl⟩⟩, hf⟩

/-- In the graded model every object `⟨n⟩` is fully dualizable, with dual `⟨-n⟩`. -/
theorem gradedMonoidal_isFullyDualizable (n : ℤ) :
    gradedMonoidal.IsFullyDualizableObject (⟨n⟩ : GModel.{0}) :=
  ⟨{  left := ⟨n⟩
      right := ⟨-n⟩
      ev := (GCell₁.mk (add_neg_cancel n) 0 : _)
      coev := (GCell₁.mk (neg_add_cancel n).symm 0 : _)
      cuspLeft := iso₀ rfl
      cuspRight := iso₀ rfl }, rfl, gradedAdjointChain _ rfl, gradedAdjointChain _ rfl⟩

end Graded

section GradedRows

open Canon.Models.GradedIntBicat

/-- `K(D)` on the twice graded symmetric monoidal bicategory of `ℤ` holds the object `1` and a
1-cell of degree `1` on it that is not isomorphic to the identity 1-cell (of degree `0`): the
1-cells of `K(D)` are not identities only. -/
theorem exists_hom_deg_one_graded :
    ∃ (x : gradedMonoidal.CoreOfFullyDualizable) (f : x ⟶ x),
      (obj _ x).n = 1 ∧ deg (hom _ f) = 1 ∧ ¬ Nonempty (f ≅ 𝟙 x) := by
  refine ⟨ofObj _ ⟨1⟩ (gradedMonoidal_isFullyDualizable 1),
    (⟨⟨InducedBicategory.mkHom (oneCell _ 1), InducedBicategory.mkHom (oneCell _ (-1)),
      ⟨InducedBicategory.isoMk (iso₀ rfl)⟩, ⟨InducedBicategory.isoMk (iso₀ rfl)⟩⟩⟩ :
        cast₀ _ (ofObj _ ⟨1⟩ (gradedMonoidal_isFullyDualizable 1)) ⟶ cast₀ _ _),
    rfl, rfl, ?_⟩
  rintro ⟨e⟩
  exact absurd (GCell₂.eq (cast₂ _ e.hom).iso.hom.hom) (by decide)

/-- `K(D)` on the twice graded model holds invertible 2-cells that are not identities: over the
identity 1-cell of the object `1`, the 2-cell of value `1` of `D`, which is invertible with
inverse of value `-1`, is the 2-cell under a 2-cell of `K(D)`, and this is not the identity
2-cell, whose value is `0`. -/
theorem exists_hom₂_val_one_graded :
    ∃ (x : gradedMonoidal.CoreOfFullyDualizable) (η : 𝟙 x ⟶ 𝟙 x),
      (obj _ x).n = 1 ∧ val (hom₂ _ η) = 1 ∧ η ≠ 𝟙 (𝟙 x) := by
  obtain ⟨η, hη⟩ := exists_hom₂_eq gradedMonoidal
    (x := ofObj _ ⟨1⟩ (gradedMonoidal_isFullyDualizable 1)) (f := 𝟙 _) (g := 𝟙 _)
    ⟨cell rfl 1, cell rfl (-1), hom₂_ext rfl, hom₂_ext rfl⟩
  refine ⟨_, η, rfl, by rw [hη]; rfl, ?_⟩
  rintro rfl
  exact absurd (congrArg val hη) (by decide)

end GradedRows

end CategoryTheory.MoritaMonoidalCoreSanity
