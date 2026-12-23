/-
Symmetries of graded bicategories that reverse the 2-morphisms.
-/
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.CategoryTheory.ContravariantCompletion

/-!
# Symmetries reversing the 2-morphisms

A symmetry of a graded bicategory fixes objects and 1-morphisms, reverses the 2-morphisms, keeps
their degrees and commutes with whiskering. It negates grading shifts on the completed categories
of shifted 1-morphisms, and on the split Grothendieck category it is multiplicative and
semilinear for `T ↦ T⁻¹`.

* `CategoryTheory.Bicategory.Grading.Symmetry`: the data.
* `CategoryTheory.Bicategory.Grading.Symmetry.completed`: the functor on the completed categories.
* `CategoryTheory.Bicategory.Grading.Symmetry.k0`: the map on classes.
-/

universe w v u

open CategoryTheory.Idempotents Opposite KTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- Objects of the completed categories of shifted 1-morphisms with the same 1-morphisms, shifts
and matrices are equal. -/
theorem Shifted.karoubi_ext {a b : Shifted B} {ι : Type} [Fintype ι] {f : ι → (a.as ⟶ b.as)}
    {s t : ι → ℤ} (hst : s = t)
    {p : Mat_.mk (C := Shifted.Hom a b) ι (fun x => Shifted.Hom.mk (f x) (s x)) ⟶
      Mat_.mk ι fun x => Shifted.Hom.mk (f x) (s x)} {hp : p ≫ p = p}
    {q : Mat_.mk (C := Shifted.Hom a b) ι (fun x => Shifted.Hom.mk (f x) (t x)) ⟶
      Mat_.mk ι fun x => Shifted.Hom.mk (f x) (t x)} {hq : q ≫ q = q}
    (hpq : ∀ i j, (p i j).1 = (q i j).1) :
    (⟨_, p, hp⟩ : Karoubi (Mat_ (Shifted.Hom a b))) = ⟨_, q, hq⟩ := by
  subst hst
  congr 1
  exact funext fun i => funext fun j => Subtype.ext (hpq i j)

/-- A symmetry of a graded bicategory that reverses the 2-morphisms. -/
structure Grading.Symmetry (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] where
  /-- The map on the 2-morphisms. -/
  dual : ∀ {a b : B} {f g : a ⟶ b}, (f ⟶ g) →+ (g ⟶ f)
  /-- Identities are fixed. -/
  dual_id : ∀ {a b : B} (f : a ⟶ b), dual (𝟙 f) = 𝟙 f
  /-- Vertical composition is reversed. -/
  dual_comp : ∀ {a b : B} {f g h : a ⟶ b} (x : f ⟶ g) (y : g ⟶ h),
    dual (x ≫ y) = dual y ≫ dual x
  /-- The map is an involution. -/
  dual_dual : ∀ {a b : B} {f g : a ⟶ b} (x : f ⟶ g), dual (dual x) = x
  /-- Left whiskering is kept. -/
  dual_whiskerLeft : ∀ {a b c : B} (p : a ⟶ b) {f g : b ⟶ c} (x : f ⟶ g),
    dual (p ◁ x) = p ◁ dual x
  /-- Right whiskering is kept. -/
  dual_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (x : f ⟶ g) (p : b ⟶ c),
    dual (x ▷ p) = dual x ▷ p
  /-- Degrees are kept. -/
  dual_mem : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} {x : f ⟶ g},
    x ∈ deg f g n → dual x ∈ deg g f n

namespace Grading.Symmetry

variable (S : Grading.Symmetry B)

/-- Horizontal composites go to horizontal composites. -/
theorem dual_hcomp {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (x : f ⟶ f') (y : g ⟶ g') :
    S.dual (hcomp₂B x y) = hcomp₂B (S.dual x) (S.dual y) := by
  simp only [hcomp₂B, S.dual_comp, S.dual_whiskerLeft, S.dual_whiskerRight, whisker_exchange]

/-- The functor on the shifted 1-morphisms: it negates shifts. -/
noncomputable def shifted (a b : Shifted B) : (a ⟶ b)ᵒᵖ ⥤ (a ⟶ b) where
  obj f := Shifted.Hom.mk f.unop.hom (-f.unop.shift)
  map {f g} x := ⟨S.dual x.unop.1, Grading.mem_of_eq (by
    show g.unop.shift - f.unop.shift = -f.unop.shift - -g.unop.shift
    omega) (S.dual_mem x.unop.2)⟩
  map_id f := Subtype.ext (S.dual_id _)
  map_comp x y := Subtype.ext (S.dual_comp _ _)

instance shifted_additive (a b : Shifted B) : (S.shifted a b).Additive where
  map_add := Subtype.ext (map_add S.dual _ _)

/-- The functor on the completed category of shifted 1-morphisms. -/
noncomputable def completed (a b : Shifted B) :
    (Karoubi (Mat_ (a ⟶ b)))ᵒᵖ ⥤ Karoubi (Mat_ (a ⟶ b)) :=
  Karoubi.mapOp (Mat_.mapTranspose (S.shifted a b))

instance completed_additive (a b : Shifted B) : (S.completed a b).Additive :=
  inferInstanceAs (Karoubi.mapOp (Mat_.mapTranspose (S.shifted a b))).Additive

/-- The symmetry commutes with horizontal composition. -/
theorem completed_karComp {a b c : Shifted B} (P : Karoubi (Mat_ (a ⟶ b)))
    (P' : Karoubi (Mat_ (b ⟶ c))) :
    (S.completed a c).obj (op (karComp P P')) =
      karComp ((S.completed a b).obj (op P)) ((S.completed b c).obj (op P')) :=
  Shifted.karoubi_ext (ι := P.X.ι × P'.X.ι)
    (f := fun x => (P.X.X x.1).hom ≫ (P'.X.X x.2).hom)
    (s := fun x => -((P.X.X x.1).shift + (P'.X.X x.2).shift))
    (t := fun x => -(P.X.X x.1).shift + -(P'.X.X x.2).shift) (funext fun _ => neg_add _ _)
    fun _ _ => S.dual_hcomp _ _

/-- The map on the classes between two objects. -/
noncomputable def k0 (a b : SplitGrothendieck (Shifted B)) : (a ⟶ b) →+ (a ⟶ b) :=
  SplitK0.mapOp (S.completed a.as b.as)

theorem k0_of (a b : SplitGrothendieck (Shifted B)) (P : Karoubi (Mat_ (a.as ⟶ b.as))) :
    S.k0 a b (SplitK0.of P) = SplitK0.of ((S.completed a.as b.as).obj (op P)) :=
  SplitK0.mapOp_of _ P

/-- The map is multiplicative. -/
theorem k0_comp {a b c : SplitGrothendieck (Shifted B)} (x : a ⟶ b) (y : b ⟶ c) :
    S.k0 a c (x ≫ y) = S.k0 a b x ≫ S.k0 b c y := by
  show S.k0 a c (splitK0Comp _ _ _ x y) = splitK0Comp _ _ _ (S.k0 a b x) (S.k0 b c y)
  induction x using SplitK0.induction_on with
  | h0 => simp
  | hneg x hx => simp [hx]
  | hadd x x' hx hx' => simp [hx, hx']
  | hof P =>
    induction y using SplitK0.induction_on with
    | h0 => simp
    | hneg y hy => simp [hy]
    | hadd y y' hy hy' => simp [hy, hy']
    | hof P' =>
      rw [splitK0Comp_of_of, k0_of, k0_of, k0_of, splitK0Comp_of_of, completed_karComp]

/-- The class of a shifted idempotent goes to that of its image with the opposite shift. -/
theorem k0_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hd : e ∈ deg f f 0) :
    S.k0 _ _ (SplitGrothendieck.classOfShiftedIdem f t e he hd) =
      SplitGrothendieck.classOfShiftedIdem f (-t) (S.dual e) (by rw [← S.dual_comp, he])
        (S.dual_mem hd) :=
  S.k0_of _ _ _

/-- The map is semilinear for the involution `T ↦ T⁻¹`. -/
theorem k0_T_smul {a b : SplitGrothendieck (Shifted B)} (n : ℤ) (x : a ⟶ b) :
    S.k0 a b ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) • S.k0 a b x := by
  show S.k0 a b ((SplitGrothendieck.laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ x) =
    (SplitGrothendieck.laurentToCenter B (LaurentPolynomial.T (-n))).app _ ≫ S.k0 a b x
  rw [k0_comp]
  congr 1
  rw [SplitGrothendieck.laurentToCenter_T, SplitGrothendieck.laurentToCenter_T]
  refine (S.k0_of _ _ _).trans (congrArg SplitK0.of ?_)
  exact Shifted.karoubi_ext (f := fun _ => 𝟙 a.as.as) (s := fun _ => -n) (t := fun _ => -n) rfl
    fun _ _ => S.dual_id _

end Grading.Symmetry

end CategoryTheory.Bicategory
