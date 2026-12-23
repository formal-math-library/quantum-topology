/-
2-morphisms of graded lines are determined by their scalars.
-/
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.LineScalar
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.LineNerveKMonoidal

/-!
# 2-morphisms of graded lines

Between two given lines there are at most two maps, the zero map and, for lines of one degree, the
identity: a 2-morphism of the homotopy 2-category of graded lines is determined by its scalar.

## Main results

* `CobordismLurie.lineScalar_injective`
* `CobordismLurie.exists_face_lineScalar`: cells with either scalar over a degree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace CobordismLurie

open LabelledSimplex

variable {A : Type u} [Monoid A] {hX : IsNFoldSegal (lineNerveSpace A)}
  {a b : HomotopyBicategory (lineNerveSpace A) hX}

/-- A 2-morphism of graded lines is determined by its scalar. -/
theorem lineScalar_injective {f g : a ⟶ b} :
    Function.Injective fun u : f ⟶ g => lineScalar (s := pair a.obj b.obj) u := by
  intro u v h
  obtain ⟨hu₀, hu₁⟩ := lineCellOf_ends (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) u
  obtain ⟨hv₀, hv₁⟩ := lineCellOf_ends (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) v
  let c : LineCell A 1 1 := lineCellOf (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) u
  let c' : LineCell A 1 1 := lineCellOf (hX := hX) (s := pair a.obj b.obj) (p := f) (q := g) v
  have h₀ := congrArg LineCell.obj (hu₀.trans hv₀.symm)
  have h₁ := congrArg LineCell.obj (hu₁.trans hv₁.symm)
  have e : c = c' := by
    refine LineCell.ext_steps_right ?_ fun p q m => ?_
    · funext p q i
      fin_cases i
      · exact congrFun (congrFun (congrFun h₀ p) q) 0
      · exact congrFun (congrFun (congrFun h₁ p) q) 0
    · obtain rfl : m = 0 := Subsingleton.elim _ _
      fin_cases p <;> fin_cases q
      · exact (c.coeff_of_le_left _ _ _ _ le_rfl).trans (c'.coeff_of_le_left _ _ _ _ le_rfl).symm
      · exact h
      · exact (c.coeff_of_le_left _ _ _ _ (by decide)).trans
          (c'.coeff_of_le_left _ _ _ _ (by decide)).symm
      · exact (c.coeff_of_le_left _ _ _ _ le_rfl).trans (c'.coeff_of_le_left _ _ _ _ le_rfl).symm
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨z', rfl⟩ := SSet.π₀.mk_surjective v
  refine congrArg SSet.π₀.mk ?_
  have hW : ∀ K, HasConstantPaths ((lineNerveSpace A).obj K) := fun _ => hasConstantPaths_discrete _
  have hS : ∀ K, HasConstantPaths ((lineHom A a.obj b.obj).obj K) :=
    hasConstantPaths_homSpace (lineNerveSpace A) hW a.obj b.obj
  refine hoPullback.fst_app_injective ((hS _).tensor (hS _)) _ _ ?_
  refine hoPullback.fst_app_injective ((hW _).tensor (hW _)) _ _ ?_
  exact e

/-- Over a 1-morphism there are endomorphisms with the scalar `1` and, when there are two degrees,
with the scalar `0`. -/
theorem exists_face_lineScalar [Nontrivial A] (f : a ⟶ b) (s : Bool) :
    ∃ p : ((lineHom A a.obj b.obj).homSpace (HomotopyBicategory.Hom.arrow f)
        (HomotopyBicategory.Hom.arrow f)).Obj,
      lineScalar (s := pair a.obj b.obj) (show f ⟶ f from SSet.π₀.mk p) = s := by
  have key : ∃ u : f ⟶ f, lineScalar (s := pair a.obj b.obj) u = s := by
    cases s
    · obtain ⟨y, hy⟩ := exists_ne (lineDegree (HomotopyBicategory.Hom.arrow f))
      obtain ⟨g, hg⟩ := lineDegree_surjective a.obj b.obj y
      obtain ⟨u⟩ := nonempty_hom_lineNerveSpace f
        (HomotopyBicategory.homMk (a := a) (b := b) g)
      obtain ⟨v⟩ := nonempty_hom_lineNerveSpace (HomotopyBicategory.homMk (a := a) (b := b) g) f
      exact ⟨u ≫ v, (lineScalar_comp u v).trans (by
        rw [lineScalar_eq_false_of_lineDegree_ne u fun e => hy (hg.symm.trans e.symm),
          Bool.false_and])⟩
    · exact ⟨𝟙 f, lineScalar_id _⟩
  obtain ⟨u, hu⟩ := key
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  exact ⟨p, hu⟩

/-- The double nerve of graded lines as a 2-uple simplicial space. -/
abbrev lineSpace (A : Type) [Monoid A] : NUpleSimplicialSpace.{0} 2 := lineNerveSpace A

/-- The object of graded lines: the empty tuple. -/
def lineObj (A : Type) [Monoid A] : (lineSpace A).Obj where
  obj _ _ _ := 1
  coeff _ _ _ _ := true
  obj_of_le _ _ _ _ := rfl
  obj_mul_obj _ _ _ _ _ _ := one_mul 1
  coeff_of_le_left _ _ _ _ _ := rfl
  coeff_of_le_right _ _ _ _ _ := rfl
  coeff_and_left _ _ _ _ _ _ _ := rfl
  coeff_and_right _ _ _ _ _ _ _ := rfl
  obj_eq_of_coeff _ _ _ _ _ _ := rfl

/-- The scalar of a 2-morphism of the homotopy 2-category of graded lines. -/
def twoScalar {A : Type} [Monoid A] {hX : IsNFoldSegal (lineSpace A)}
    {a b : HomotopyBicategory (n := 0) (lineSpace A) hX} {f g : a ⟶ b} (u : f ⟶ g) : Bool :=
  lineScalar (hX := hX) (s := pair a.obj b.obj) u

section LineSpace

open Bicategory

variable {A : Type} [Monoid A] {hX : IsNFoldSegal (lineSpace A)}
  {a b c : HomotopyBicategory (n := 0) (lineSpace A) hX} {f g k : a ⟶ b}

/-- A 2-morphism is determined by its scalar. -/
theorem twoScalar_injective : Function.Injective fun u : f ⟶ g => twoScalar u :=
  lineScalar_injective

/-- Vertical composition multiplies scalars. -/
theorem twoScalar_comp (u : f ⟶ g) (v : g ⟶ k) :
    twoScalar (u ≫ v) = (twoScalar u && twoScalar v) := lineScalar_comp u v

/-- Whiskering on the left keeps the scalar. -/
theorem twoScalar_whiskerLeft (l : c ⟶ a) (u : f ⟶ g) :
    twoScalar (f := l ≫ f) (g := l ≫ g)
      (Bicategory.whiskerLeft (B := HomotopyBicategory (n := 0) (lineSpace A) hX) (a := c) (b := a)
        (c := b) l u) = twoScalar u :=
  lineScalar_whiskerLeft (A := A) (hX := hX) (a := c) (b := a) (c := b) l (g := f) (g' := g) u

/-- Whiskering on the right keeps the scalar. -/
theorem twoScalar_whiskerRight (u : f ⟶ g) (l : b ⟶ c) : twoScalar (u ▷ l) = twoScalar u :=
  lineScalar_whiskerRight u l

/-- An isomorphism has the scalar `1`. -/
theorem twoScalar_hom (i : f ≅ g) : twoScalar i.hom = true := lineScalar_of_isIso i.hom

set_option maxHeartbeats 1000000 in
/-- Over an arrow there are cells with the scalar `1` and, when there are two degrees, with the
scalar `0`. -/
theorem exists_face_twoScalar [Nontrivial A] (a b : (lineSpace A).Obj)
    (f : ((lineSpace A).homSpace a b).Obj) (s : Bool) :
    ∃ p : (((lineSpace A).homSpace a b).homSpace f f).Obj,
      twoScalar (hX := hX) (a := ⟨a⟩) (b := ⟨b⟩) (f := HomotopyBicategory.homMk f)
        (g := HomotopyBicategory.homMk f)
        (SSet.π₀.mk (X := mapSpace ((lineSpace A).homSpace a b).zeroSlice
          (((lineSpace A).homSpace a b).objZero f) (((lineSpace A).homSpace a b).objZero f)) p :
          FirstHoCat.Hom (h := isSegalSpace_zeroSlice (hX.homSpace a b)) ⟨f⟩ ⟨f⟩) = s := by
  let F : (⟨a⟩ : HomotopyBicategory (n := 0) (lineSpace A) hX) ⟶ ⟨b⟩ := HomotopyBicategory.homMk f
  have key : ∃ u : F ⟶ F, twoScalar u = s := by
    cases s
    · obtain ⟨y, hy⟩ := exists_ne (lineDegree (HomotopyBicategory.Hom.arrow F))
      obtain ⟨g, hg⟩ := lineDegree_surjective (A := A) a b y
      obtain ⟨u⟩ := nonempty_hom_lineNerveSpace F
        (HomotopyBicategory.homMk (a := ⟨a⟩) (b := ⟨b⟩) g)
      obtain ⟨v⟩ := nonempty_hom_lineNerveSpace (HomotopyBicategory.homMk (a := ⟨a⟩) (b := ⟨b⟩) g) F
      exact ⟨u ≫ v, (lineScalar_comp u v).trans (by
        rw [lineScalar_eq_false_of_lineDegree_ne u fun e => hy (hg.symm.trans e.symm),
          Bool.false_and])⟩
    · exact ⟨𝟙 F, lineScalar_id _⟩
  obtain ⟨u, hu⟩ := key
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective u
  exact ⟨p, hu⟩

/-- A composite of two 1-morphisms of one degree `d` with `d * d = d` is that 1-morphism. -/
theorem comp_self_eq {a : HomotopyBicategory (n := 0) (lineNerveSpace A) hX} (f : a ⟶ a)
    (hf : lineDegree (HomotopyBicategory.Hom.arrow f) *
      lineDegree (HomotopyBicategory.Hom.arrow f) = lineDegree (HomotopyBicategory.Hom.arrow f)) :
    f ≫ f = f :=
  eq_of_lineDegree_eq ((lineDegree_comp f f).trans hf)

end LineSpace

end CobordismLurie
