import Canon.CategoryTheory.Dagger.Basic
import Canon.CategoryTheory.Monoidal.SemistrictDuals
import Canon.TensorCat.DeltaCategory.Sanity
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests of semistrict k-tuply monoidal n-categories with duals

* The column `n = 0`: the two-element set `{x, x*}` is `C_{0,0}`, the words in `x` and `x*` are
  `C_{0,1}`, and the products `x^p (x*)^q` are `C_{0,k}` for `k ≥ 2` but not `C_{0,1}`. The
  one-element set is none of them, and neither are two copies of `{x, x*}`.
* The corner `n = 1`, `k = 0`: the discrete category on `x` and `x*` is `C_{1,0}`.
* For `k ≥ 1` the categories `C_G(A)` of an abelian group `G` of objects and an abelian group `A`
  of scalars, with a bicharacter as braiding, give examples: the dual of an object is its inverse
  and the balancing of `g` is `u(g)^2 c(g, g)`. The unitarity of the braiding and that of the
  balancing are independent of each other. Homomorphisms of the two groups that carry one
  bicharacter to the other give morphisms; the identity is a morphism and morphisms compose, so
  two free objects on one object are isomorphic.
* Words in a letter and its dual, with relations between strings of bits as morphisms, give an
  example whose tensor product is not commutative on objects and whose morphisms need not be
  invertible: the dual of a tensor product reverses the factors, and the unit of a tensor product
  is nested, the first factor outside.
-/

namespace CategoryTheory.SemistrictDualsSanity

open MonoidalCategory TensorCat TensorCat.DeltaCategory TensorCat.DeltaCategorySanity

/-! ### General properties -/

/-- The dual of an identity is an identity. -/
theorem dagger_id {C : Type*} [Category C] (D : CategoryWithDuals C) (x : C) :
    D.dagger (𝟙 x) = 𝟙 x := by
  have h := D.dagger_comp (D.dagger (𝟙 x)) (𝟙 x)
  rw [Category.comp_id, D.dagger_dagger, Category.comp_id] at h
  exact h.symm

/-- The dual of the morphism of an equality of objects is that of the reverse equality. -/
theorem dagger_eqToHom {C : Type*} [Category C] (D : CategoryWithDuals C) {x y : C}
    (h : x = y) : D.dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id D x

/-- The morphism part of duals is a dagger structure in the sense of `DaggerCategory`. -/
theorem exists_daggerCategory {C : Type*} [Category C] (D : CategoryWithDuals C) :
    ∃ I : DaggerCategory C, ∀ {x y : C} (f : x ⟶ y), I.dagger f = D.dagger f :=
  ⟨⟨fun f => D.dagger f, dagger_id D, D.dagger_comp, D.dagger_dagger⟩, fun _ => rfl⟩

/-- Unitary morphisms are those of that dagger structure. -/
theorem isUnitary_iff {C : Type*} [Category C] [MonoidalCategory C]
    (D : MonoidalCategoryWithDuals C) {x y : C} (f : x ⟶ y) :
    D.IsUnitary f ↔
      @CategoryTheory.IsUnitary C _
        ⟨fun g => D.dagger g, dagger_id _, D.dagger_comp, D.dagger_dagger⟩ _ _ f :=
  letI : DaggerCategory C :=
    ⟨fun g => D.dagger g, dagger_id _, D.dagger_comp, D.dagger_dagger⟩
  ⟨fun h => { hom_dagger_id := h.1, dagger_hom_id := h.2 },
    fun h => ⟨h.hom_dagger_id, h.dagger_hom_id⟩⟩

/-- The dual object is a right dual in Mathlib's sense, with the given unit and counit. -/
theorem exists_exactPairing {C : Type*} [Category C] [MonoidalCategory C]
    (D : MonoidalCategoryWithDuals C) (x : C) :
    ∃ P : ExactPairing x (D.star x),
      P.coevaluation' = D.unit x ∧ P.evaluation' = D.counit x := by
  refine ⟨{ coevaluation' := D.unit x, evaluation' := D.counit x
            coevaluation_evaluation' := ?_, evaluation_coevaluation' := ?_ }, rfl, rfl⟩
  · have h := D.triangle_right x
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    calc _ = (D.star x ◁ D.unit x ≫ (α_ _ _ _).inv ≫ D.counit x ▷ D.star x ≫
        (λ_ (D.star x)).hom) ≫ (λ_ (D.star x)).inv := by simp
      _ = _ := by rw [h]
  · have h := D.triangle_left x
    rw [Iso.inv_comp_eq, Category.comp_id] at h
    calc _ = (D.unit x ▷ x ≫ (α_ _ _ _).hom ≫ x ◁ D.counit x ≫ (ρ_ x).hom) ≫ (ρ_ x).inv := by
          simp
      _ = _ := by rw [h]

/-- Since `e_x† = i_{x*}` and `f†† = f`, the dual of a unit is a counit: `i_x† = e_{x*}`. -/
theorem dagger_unit {C : Type*} [Category C] [MonoidalCategory C]
    (D : MonoidalCategoryWithDuals C) (x : C) :
    D.dagger (D.unit x) =
      eqToHom (by rw [D.star_star]) ≫ D.counit (D.star x) := by
  have h := congrArg (fun f => D.dagger f) (D.dagger_counit (D.star x))
  simp only [D.dagger_dagger, D.dagger_comp, dagger_eqToHom] at h
  have key : ∀ (z : C) (hz : z = x),
      D.dagger (D.unit z) = eqToHom (by rw [hz]) ≫ D.dagger (D.unit x) ≫ eqToHom rfl := by
    rintro z rfl
    simp
  rw [key _ (D.star_star x)] at h
  rw [h]
  simp

/-- The dual `f*` with which `f` can be exchanged next to the units can also be exchanged with it
next to the counits. -/
theorem counit_natural {C : Type*} [Category C] [MonoidalCategory C]
    (D : MonoidalCategoryWithDuals C) {x y : C} (f : x ⟶ y) (g : D.star y ⟶ D.star x)
    (h : D.unit x ≫ f ▷ D.star x = D.unit y ≫ y ◁ g) :
    D.star y ◁ f ≫ D.counit y = g ▷ x ≫ D.counit x := by
  obtain ⟨P, hP, hP'⟩ := exists_exactPairing D x
  obtain ⟨Q, hQ, hQ'⟩ := exists_exactPairing D y
  let _ : HasRightDual x := { rightDual := D.star x }
  let _ : HasRightDual y := { rightDual := D.star y }
  have hg : g = fᘁ := by
    have ht := D.triangle_right y
    calc g = ((ρ_ (D.star y)).inv ≫ D.star y ◁ D.unit y ≫ (α_ (D.star y) y (D.star y)).inv ≫
          D.counit y ▷ D.star y ≫ (λ_ (D.star y)).hom) ≫ g := by rw [ht, Category.id_comp]
      _ = (ρ_ (D.star y)).inv ≫ D.star y ◁ (D.unit y ≫ y ◁ g) ≫
          (α_ (D.star y) y (D.star x)).inv ≫ D.counit y ▷ D.star x ≫ (λ_ (D.star x)).hom := by
        simp only [Category.assoc, whiskerLeft_comp, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, leftUnitor_naturality]
      _ = fᘁ := by
        rw [← h, ← hP, ← hQ']
        simp only [rightAdjointMate, whiskerLeft_comp, Category.assoc]
        rfl
  have := rightAdjointMate_comp_evaluation f
  rw [hg, ← hP', ← hQ']
  exact this.symm

/-- The balancing commutes with all morphisms, so that isomorphic objects have the same one up to
the isomorphism. -/
theorem balancing_naturality {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (D : MonoidalCategoryWithDuals C) {x y : C} (f : x ⟶ y) :
    D.balancing x ≫ f = f ≫ D.balancing y := by
  obtain ⟨g, h₁, h₂⟩ := D.unit_natural f
  symm
  calc f ≫ D.balancing y
      = (ρ_ x).inv ≫ x ◁ D.unit y ≫ (α_ x y (D.star y)).inv ≫
          (f ▷ y ≫ (β_ y y).hom) ▷ D.star y ≫ (α_ y y (D.star y)).hom ≫
            y ◁ D.dagger (D.unit y) ≫ (ρ_ y).hom := by
        simp only [MonoidalCategoryWithDuals.balancing, comp_whiskerRight, Category.assoc,
          rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc]
    _ = (ρ_ x).inv ≫ x ◁ D.unit y ≫ (α_ x y (D.star y)).inv ≫ (β_ x y).hom ▷ D.star y ≫
          (α_ y x (D.star y)).hom ≫ y ◁ (f ▷ D.star y ≫ D.dagger (D.unit y)) ≫ (ρ_ y).hom := by
        rw [BraidedCategory.braiding_naturality_left]
        simp
    _ = (ρ_ x).inv ≫ x ◁ (D.unit y ≫ y ◁ g) ≫ (α_ x y (D.star x)).inv ≫
          (β_ x y).hom ▷ D.star x ≫ (α_ y x (D.star x)).hom ≫ y ◁ D.dagger (D.unit x) ≫
            (ρ_ y).hom := by
        rw [h₂]
        simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right_assoc]
    _ = (ρ_ x).inv ≫ x ◁ D.unit x ≫ (α_ x x (D.star x)).inv ≫
          (x ◁ f ≫ (β_ x y).hom) ▷ D.star x ≫ (α_ y x (D.star x)).hom ≫
            y ◁ D.dagger (D.unit x) ≫ (ρ_ y).hom := by
        rw [← h₁]
        simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
          associator_inv_naturality_middle_assoc]
    _ = D.balancing x ≫ f := by
        rw [BraidedCategory.braiding_naturality_right]
        simp only [MonoidalCategoryWithDuals.balancing, comp_whiskerRight, Category.assoc,
          associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-! ### The column `n = 0` -/

section Sets

/-- The set `{x, x*}`. -/
@[reducible] def boolStar : InvolutiveStar Bool where
  star b := !b
  star_involutive b := by cases b <;> rfl

/-- The set `{x, x*}` is `C_{0,0}`. -/
theorem isFreeOnObject_bool :
    SemistrictWithDuals.IsFreeOnObject
      (letI := boolStar; SemistrictWithDuals.set Bool) true := by
  intro Y
  match Y with
  | @SemistrictWithDuals.set α iα =>
    intro (y : α)
    refine ⟨⟨fun b => bif b then y else iα.star y, fun b => ?_⟩, rfl, ?_⟩
    · cases b
      · exact (iα.star_involutive y).symm
      · rfl
    · rintro ⟨f, hf⟩ (hy : f true = y)
      refine Subtype.ext (funext fun b => ?_)
      cases b
      · exact (hf true).trans (congrArg _ hy)
      · exact hy

/-- A single point is not `C_{0,0}`: it cannot go to a point moved by the involution. -/
theorem not_isFreeOnObject_unit :
    ¬ SemistrictWithDuals.IsFreeOnObject
      (letI : InvolutiveStar Unit := { star := id, star_involutive := fun _ => rfl }; SemistrictWithDuals.set Unit) () := by
  intro h
  obtain ⟨⟨f, hf⟩, hy : f () = true, -⟩ :=
    h (letI := boolStar; SemistrictWithDuals.set Bool) true
  have h' : f () = !(f ()) := hf ()
  rw [hy] at h'
  cases h'

/-- Two copies of the set `{x, x*}`. -/
@[reducible] def doubleStar : InvolutiveStar (Bool × Bool) where
  star p := (!p.1, p.2)
  star_involutive p := by obtain ⟨_ | _, b⟩ := p <;> rfl

/-- Two copies of `{x, x*}` are not generated by `x`, so they are not `C_{0,0}`: the second copy
can go to `y` and `y*` in two ways. -/
theorem not_isFreeOnObject_double :
    ¬ SemistrictWithDuals.IsFreeOnObject
      (letI := doubleStar; SemistrictWithDuals.set (Bool × Bool)) (true, true) := by
  intro h
  obtain ⟨F, -, hu⟩ := h (letI := boolStar; SemistrictWithDuals.set Bool) true
  have h1 := hu ⟨fun p => p.1, fun _ => rfl⟩ rfl
  have h2 := hu ⟨fun p => bif p.2 then p.1 else !p.1, fun p => by
    obtain ⟨_ | _, _ | _⟩ := p <;> rfl⟩ rfl
  have h3 : (true : Bool) = false :=
    congrFun (congrArg Subtype.val (h1.trans h2.symm)) (true, false)
  cases h3

end Sets

section Monoids

/-- Words in `x` and `x*`. -/
def Words : Type := FreeMonoid Bool

instance : Monoid Words := inferInstanceAs (Monoid (FreeMonoid Bool))

/-- A letter: `true` for `x`, `false` for `x*`. -/
def letter (b : Bool) : Words := FreeMonoid.of b

/-- The dual of a word: the duals of its letters in the opposite order. -/
def wordStar (w : FreeMonoid Bool) : FreeMonoid Bool :=
  FreeMonoid.ofList ((FreeMonoid.toList w).map not).reverse

theorem wordStar_mul (a b : FreeMonoid Bool) : wordStar (a * b) = wordStar b * wordStar a :=
  FreeMonoid.toList.injective (by simp [wordStar, FreeMonoid.toList_mul])

instance : StarMul Words where
  star := wordStar
  star_involutive w := FreeMonoid.toList.injective (by
    simp [wordStar, List.map_reverse, Function.comp_def])
  star_mul := wordStar_mul

theorem star_letter (b : Bool) : star (letter b) = letter (!b) :=
  FreeMonoid.toList.injective rfl

/-- Words in `x` and `x*` are `C_{0,1}`. -/
theorem isFreeOnObject_words :
    SemistrictWithDuals.IsFreeOnObject (SemistrictWithDuals.monoid Words) (letter true) := by
  intro Y
  match Y with
  | @SemistrictWithDuals.monoid M iM iS =>
    intro (y : M)
    change ∃! φ : Words →⋆* M, φ (letter true) = y
    let φ : Words →* M := FreeMonoid.lift fun b => bif b then y else star y
    have hof (b : Bool) : φ (letter b) = bif b then y else star y := FreeMonoid.lift_eval_of _ _
    have hstar (w : Words) : φ (star w) = star (φ w) := by
      induction w using FreeMonoid.recOn with
      | one =>
        change φ (star (1 : Words)) = star (φ (1 : Words))
        rw [star_one, map_one, star_one]
      | of_mul b w ih =>
        let v : Words := w
        have ih' : φ (star v) = star (φ v) := ih
        change φ (star (letter b * v)) = star (φ (letter b * v))
        rw [star_mul, map_mul, map_mul, star_mul, ih', star_letter, hof, hof]
        cases b <;> simp
    refine ⟨⟨φ, hstar⟩, hof true, fun ψ (hψ : ψ (letter true) = y) => ?_⟩
    have he : ψ.toMonoidHom = φ := by
      refine FreeMonoid.hom_eq fun b => ?_
      cases b
      · calc ψ.toMonoidHom (FreeMonoid.of false) = ψ (star (letter true)) := by
              rw [star_letter]; rfl
          _ = star y := by rw [map_star ψ, hψ]
          _ = φ (letter false) := (hof false).symm
      · exact hψ.trans (hof true).symm
    exact StarMonoidHom.ext fun w => DFunLike.congr_fun he w

/-- The products `x^p (x*)^q`. -/
def Powers : Type := Multiplicative (ℕ × ℕ)

instance : CommMonoid Powers := inferInstanceAs (CommMonoid (Multiplicative (ℕ × ℕ)))

/-- The product `x^p (x*)^q`. -/
def powers (p q : ℕ) : Powers := Multiplicative.ofAdd (p, q)

instance : StarMul Powers where
  star a := Multiplicative.ofAdd (Multiplicative.toAdd (a : Multiplicative (ℕ × ℕ))).swap
  star_involutive _ := rfl
  star_mul _ _ := Multiplicative.toAdd.injective (Prod.ext (Nat.add_comm _ _) (Nat.add_comm _ _))

theorem powers_eq (p q : ℕ) : powers p q = powers 1 0 ^ p * star (powers 1 0) ^ q := by
  change Multiplicative.ofAdd (p, q) =
    Multiplicative.ofAdd ((1 : ℕ), (0 : ℕ)) ^ p * Multiplicative.ofAdd ((0 : ℕ), (1 : ℕ)) ^ q
  rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
  congr 1
  ext <;> simp

/-- The products `x^p (x*)^q` are `C_{0,k}` for every `k ≥ 2`. -/
theorem isFreeOnObject_powers (k : ℕ) :
    SemistrictWithDuals.IsFreeOnObject (SemistrictWithDuals.commMonoid k Powers)
      (powers 1 0) := by
  intro Y
  match Y with
  | @SemistrictWithDuals.commMonoid _ M iM iS =>
    intro (y : M)
    change ∃! φ : Powers →⋆* M, φ (powers 1 0) = y
    let e (a : Powers) : ℕ × ℕ := Multiplicative.toAdd (a : Multiplicative (ℕ × ℕ))
    let φ : Powers →⋆* M :=
      { toFun := fun a => y ^ (e a).1 * star y ^ (e a).2
        map_one' := by
          change y ^ 0 * star y ^ 0 = 1
          simp
        map_mul' := fun a b => by
          change y ^ (e a + e b).1 * star y ^ (e a + e b).2 = _
          simp only [Prod.fst_add, Prod.snd_add, pow_add]
          exact mul_mul_mul_comm _ _ _ _
        map_star' := fun a => by
          change y ^ (e a).2 * star y ^ (e a).1 = star (y ^ (e a).1 * star y ^ (e a).2)
          rw [star_mul, star_pow, star_pow, star_star] }
    refine ⟨φ, ?_, fun ψ (hψ : ψ (powers 1 0) = y) => ?_⟩
    · change y ^ 1 * star y ^ 0 = y
      simp
    · refine StarMonoidHom.ext fun a => ?_
      have ha : a = powers 1 0 ^ (e a).1 * star (powers 1 0) ^ (e a).2 := powers_eq _ _
      change ψ a = y ^ (e a).1 * star y ^ (e a).2
      conv_lhs => rw [ha]
      rw [map_mul, map_pow, map_pow, map_star ψ, hψ]

/-- The products `x^p (x*)^q` are not `C_{0,1}`: in a monoid `x` and `x*` need not commute. -/
theorem not_isFreeOnObject_powers :
    ¬ SemistrictWithDuals.IsFreeOnObject (SemistrictWithDuals.monoid Powers) (powers 1 0) := by
  intro h
  obtain ⟨φ₀, hφ₀, -⟩ := h (SemistrictWithDuals.monoid Words) (letter true)
  let φ : Powers →⋆* Words := φ₀
  have hφ : φ (powers 1 0) = letter true := hφ₀
  have h' := congrArg φ (mul_comm (powers 1 0) (star (powers 1 0)))
  simp only [map_mul, map_star, hφ, star_letter] at h'
  have h'' : [true, false] = [false, true] := congrArg FreeMonoid.toList h'
  simp at h''

end Monoids

/-! ### The corner `n = 1`, `k = 0` -/

section Categories

/-- The discrete category on `x` and `x*`. -/
def boolDuals : CategoryWithDuals (Discrete Bool) where
  star b := ⟨!b.as⟩
  star_star b := by cases b; simp
  dagger f := Discrete.eqToHom (Discrete.eq_of_hom f).symm
  dagger_dagger _ := Subsingleton.elim _ _
  dagger_comp _ _ := Subsingleton.elim _ _

/-- The discrete category on `x` and `x*` is `C_{1,0}`. -/
theorem isFreeOnObject_boolDuals :
    SemistrictWithDuals.IsFreeOnObject (SemistrictWithDuals.category (Discrete Bool) boolDuals)
      (⟨true⟩ : Discrete Bool) := by
  intro Y
  match Y with
  | @SemistrictWithDuals.category C iC E =>
    intro (y : C)
    change ∃! F : CategoryWithDuals.Hom boolDuals E, F.obj ⟨true⟩ = y
    let F : Discrete Bool ⥤ C := Discrete.functor fun b => bif b then y else E.star y
    refine ⟨⟨F, ?_, ?_⟩, rfl, ?_⟩
    · rintro ⟨_ | _⟩
      exacts [(E.star_star y).symm, rfl]
    · rintro ⟨a⟩ ⟨b⟩ f
      obtain rfl : a = b := Discrete.eq_of_hom f
      rw [Subsingleton.elim f (𝟙 _), Subsingleton.elim (boolDuals.dagger (𝟙 _)) (𝟙 _),
        Functor.map_id, dagger_id]
    · rintro ⟨G, hGs, hGd⟩ (hG : G.obj ⟨true⟩ = y)
      have hobj : ∀ b : Discrete Bool, G.obj b = F.obj b := by
        rintro ⟨_ | _⟩
        exacts [(hGs ⟨true⟩).trans (congrArg E.star hG), hG]
      obtain rfl : G = F := Functor.ext hobj fun a b f => by
        obtain ⟨a⟩ := a
        obtain ⟨b⟩ := b
        obtain rfl : a = b := Discrete.eq_of_hom f
        rw [Subsingleton.elim f (𝟙 _), Functor.map_id, Functor.map_id]
        simp
      rfl

/-- The walking arrow is no category with duals: its arrow cannot be reversed. -/
theorem isEmpty_walkingArrow : IsEmpty (CategoryWithDuals (Fin 2)) :=
  ⟨fun D => absurd (leOfHom (D.dagger (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))) (by decide)⟩

/-- A groupoid is a category with duals: `x* = x` and `f† = f⁻¹`. -/
theorem exists_duals_of_groupoid (G : Type*) [Groupoid G] :
    ∃ D : CategoryWithDuals G, (∀ x, D.star x = x) ∧
      ∀ {x y : G} (f : x ⟶ y), D.dagger f = Groupoid.inv f :=
  ⟨⟨id, fun _ => rfl, fun f => Groupoid.inv f, fun _ => by simp, fun _ _ => by simp⟩,
    fun _ => rfl, fun _ => rfl⟩

end Categories

/-! ### Monoidal examples -/

section Delta

variable {G A : Type} [CommGroup G] [CommGroup A]

instance : IsStrictMonoidal (DeltaCategory G A) where
  tensor_assoc X Y Z := (tensorObj_assoc X Y Z).1
  tensor_unit X := (tensorObj_assoc X X X).2.2
  unit_tensor X := (tensorObj_assoc X X X).2.1
  associator_eq := DeltaCategorySanity.associator_hom
  unitor_tensor_unit_eq := DeltaCategorySanity.rightUnitor_hom
  unitor_unit_tensor_eq := DeltaCategorySanity.leftUnitor_hom

/-- The duals on `C_G(A)` given by an involution `φ` of the scalars and a character `u` fixed by
it: the dual of an object is its inverse, that of a scalar `a` is `φ a`, the unit of `g` is
`u g` and its counit is `(u g)⁻¹`. -/
def deltaDuals (φ : A →* A) (hφ : ∀ a, φ (φ a) = a) (u : G →* A) (hu : ∀ g, φ (u g) = u g) :
    MonoidalCategoryWithDuals (DeltaCategory G A) where
  star X := DeltaCategory.of X.as⁻¹
  star_star X := inv_inv X.as
  dagger f := ⟨φ f.1, f.2.symm⟩
  dagger_dagger f := Subtype.ext (hφ f.1)
  dagger_comp f g := Subtype.ext ((map_mul φ f.1 g.1).trans (mul_comm _ _))
  star_tensor X Y := mul_inv_rev X.as Y.as
  dagger_tensor f g := Subtype.ext (map_mul φ f.1 g.1)
  unit X := ⟨u X.as, (congrArg DeltaCategory.of (mul_inv_cancel X.as)).symm⟩
  counit X := ⟨(u X.as)⁻¹, congrArg DeltaCategory.of (inv_mul_cancel X.as)⟩
  triangle_left X := hom_ext (by
    change 1 * (u X.as * (1 * ((u X.as)⁻¹ * 1))) = 1
    simp)
  triangle_right X := hom_ext (by
    change 1 * (u X.as * (1 * ((u X.as)⁻¹ * 1))) = 1
    simp)
  dagger_counit X := hom_ext (((map_inv φ (u X.as)).trans (by rw [hu, map_inv u])).trans
    ((mul_one (u X.as⁻¹)).symm.trans (congrArg (u X.as⁻¹ * ·) (scalar_eqToHom _).symm)))
  unit_natural {X _} f := by
    obtain ⟨a, rfl⟩ := f
    exact ⟨⟨a, rfl⟩, hom_ext rfl, hom_ext rfl⟩
  unit_tensor X Y := hom_ext <|
    (show u (X.as * Y.as) = u X.as * (1 * (u Y.as * 1) * (1 * 1)) by simp [map_mul]).trans
      (congrArg (fun a => u X.as * (1 * (u Y.as * 1) * (1 * a))) (scalar_eqToHom _).symm)

/-- The braiding of `C_G(A)` by a bicharacter `c`. -/
@[reducible] def deltaBraiding (c : G →* G →* A) : BraidedCategory (DeltaCategory G A) where
  braiding X Y :=
    { hom := ⟨c X.as Y.as, congrArg DeltaCategory.of (mul_comm X.as Y.as)⟩
      inv := ⟨(c X.as Y.as)⁻¹, congrArg DeltaCategory.of (mul_comm Y.as X.as)⟩
      hom_inv_id := hom_ext (mul_inv_cancel _)
      inv_hom_id := hom_ext (inv_mul_cancel _) }
  braiding_naturality_right X {Y Z} f := by
    obtain ⟨a, rfl⟩ := f
    exact hom_ext (mul_comm _ _)
  braiding_naturality_left {X Y} f Z := by
    obtain ⟨a, rfl⟩ := f
    exact hom_ext (mul_comm _ _)
  hexagon_forward X Y Z := hom_ext (by
    change 1 * (c X.as (Y.as * Z.as) * 1) = c X.as Y.as * (1 * c X.as Z.as)
    simp [map_mul])
  hexagon_reverse X Y Z := hom_ext (by
    change 1 * (c (X.as * Y.as) Z.as * 1) = c Y.as Z.as * (1 * c X.as Z.as)
    simp [map_mul, mul_comm])

/-- Inversion as an involution of the scalars. -/
def invHom : A →* A := MulEquiv.inv A |>.toMonoidHom

/-- The duals with the inverse as dual scalar and trivial units. -/
def inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G A) :=
  deltaDuals invHom inv_inv 1 fun _ => inv_one

/-- The duals with the identity as dual on scalars and units `u`. -/
def identityDuals (u : G →* A) : MonoidalCategoryWithDuals (DeltaCategory G A) :=
  deltaDuals (MonoidHom.id A) (fun _ => rfl) u fun _ => rfl

/-- The balancing of an object `g` is `u(g) c(g, g) φ(u(g))`. -/
theorem scalar_balancing (φ : A →* A) (hφ : ∀ a, φ (φ a) = a) (u : G →* A)
    (hu : ∀ g, φ (u g) = u g) (c : G →* G →* A) (X : DeltaCategory G A) :
    scalar (letI := deltaBraiding c; (deltaDuals φ hφ u hu).balancing X) =
      u X.as * c X.as X.as * u X.as := by
  change 1 * (u X.as * (1 * (c X.as X.as * (1 * (φ (u X.as) * 1))))) = _
  simp [hu, mul_assoc]

/-- Every bicharacter gives a braided monoidal category with duals, the dual of a scalar being
its inverse. -/
theorem isBraidedWithDuals_inverseDuals (c : G →* G →* A) :
    letI := deltaBraiding c
    (inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G A)).IsBraidedWithDuals := by
  let := deltaBraiding c
  refine ⟨fun X Y => ⟨hom_ext (mul_inv_cancel (c X.as Y.as)),
    hom_ext (inv_mul_cancel (c X.as Y.as))⟩, fun X => ⟨hom_ext ?_, hom_ext ?_⟩⟩
  · exact mul_inv_cancel (scalar (inverseDuals.balancing X))
  · exact inv_mul_cancel (scalar (inverseDuals.balancing X))

/-- In every monoidal category with duals on `C_G(A)` the unit of the unit object is trivial. -/
theorem scalar_unit_one (D : MonoidalCategoryWithDuals (DeltaCategory G A)) :
    scalar (D.unit (𝟙_ (DeltaCategory G A))) = 1 := by
  have key : ∀ Z : DeltaCategory G A, Z = 𝟙_ _ →
      scalar (D.unit Z) = scalar (D.unit (𝟙_ (DeltaCategory G A))) := by
    rintro Z rfl
    rfl
  have h := congrArg scalar (D.unit_tensor (𝟙_ (DeltaCategory G A)) (𝟙_ (DeltaCategory G A)))
  let a := scalar (D.unit (𝟙_ (DeltaCategory G A)))
  have h' : a = a * (1 * (a * 1) * (1 * 1)) :=
    ((key _ (congrArg DeltaCategory.of (one_mul (1 : G)))).symm.trans h).trans
      (congrArg (fun b => a * (1 * (a * 1) * (1 * b))) (scalar_eqToHom _))
  simpa using h'

/-- In every monoidal category with duals on `C_G(A)` the dual operation is the same on the
endomorphisms of every object. -/
theorem scalar_dagger_eq (D : MonoidalCategoryWithDuals (DeltaCategory G A))
    (X : DeltaCategory G A) (a : A) :
    scalar (D.dagger (⟨a, rfl⟩ : X ⟶ X)) =
      scalar (D.dagger (⟨a, rfl⟩ : 𝟙_ (DeltaCategory G A) ⟶ 𝟙_ _)) := by
  have key : ∀ Z : DeltaCategory G A, Z = X →
      scalar (D.dagger (⟨a, rfl⟩ : Z ⟶ Z)) = scalar (D.dagger (⟨a, rfl⟩ : X ⟶ X)) := by
    rintro Z rfl
    rfl
  let e : 𝟙_ (DeltaCategory G A) ⟶ 𝟙_ (DeltaCategory G A) := ⟨a, rfl⟩
  have h₁ : 𝟙 X ⊗ₘ e = (⟨a, rfl⟩ : X ⊗ 𝟙_ _ ⟶ X ⊗ 𝟙_ _) := hom_ext (one_mul a)
  calc scalar (D.dagger (⟨a, rfl⟩ : X ⟶ X))
      = scalar (D.dagger (⟨a, rfl⟩ : X ⊗ 𝟙_ (DeltaCategory G A) ⟶ X ⊗ 𝟙_ _)) :=
        (key _ (tensorObj_assoc X X X).2.2).symm
    _ = scalar (D.dagger (𝟙 X ⊗ₘ e)) := by rw [h₁]
    _ = scalar (D.dagger (𝟙 X)) * scalar (D.dagger e) := congrArg scalar (D.dagger_tensor _ _)
    _ = scalar (D.dagger e) := by
        rw [dagger_id D.toCategoryWithDuals]
        exact one_mul _

/-- For natural numbers there is no monoidal category with duals: `1 + y = 0` has no solution. -/
theorem isEmpty_duals_nat :
    IsEmpty (MonoidalCategoryWithDuals (DeltaCategory (Multiplicative ℕ) A)) := by
  refine ⟨fun D => ?_⟩
  let x : DeltaCategory (Multiplicative ℕ) A := DeltaCategory.of (Multiplicative.ofAdd 1)
  have h : (D.star x).as * x.as = 1 := congrArg DeltaCategory.as (D.counit x).2
  have h' : Multiplicative.toAdd (D.star x).as + 1 = 0 :=
    congrArg Multiplicative.toAdd h
  omega

end Delta

section Integers

/-- The bicharacter `(m, n) ↦ m n` of the integers. -/
def mulForm : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ where
  toFun m := (AddMonoidHom.mulLeft (Multiplicative.toAdd m)).toMultiplicative
  map_one' := MonoidHom.ext fun _ => Multiplicative.toAdd.injective (zero_mul _)
  map_mul' _ _ := MonoidHom.ext fun _ => Multiplicative.toAdd.injective (add_mul _ _ _)

/-- The alternating bicharacter of pairs of integers. -/
def altForm : Multiplicative (ℤ × ℤ) →* Multiplicative (ℤ × ℤ) →* Multiplicative ℤ where
  toFun a :=
    ((Multiplicative.toAdd a).1 • AddMonoidHom.snd ℤ ℤ -
      (Multiplicative.toAdd a).2 • AddMonoidHom.fst ℤ ℤ).toMultiplicative
  map_one' := MonoidHom.ext fun b => Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := MonoidHom.ext fun b => Multiplicative.toAdd.injective (by simp [add_mul]; ring)

/-- The balancing of the object `n` for the braiding `(m, n) ↦ m n` is `n²`. -/
theorem balancing_mulForm (n : ℤ) :
    letI := deltaBraiding mulForm
    scalar ((inverseDuals : MonoidalCategoryWithDuals
        (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))).balancing
      (DeltaCategory.of (Multiplicative.ofAdd n))) = Multiplicative.ofAdd (n * n) := by
  refine (scalar_balancing _ _ _ _ mulForm _).trans ?_
  change 1 * _ * 1 = _
  simp only [one_mul, mul_one]
  rfl

/-- A braided monoidal category with duals that is not symmetric. -/
theorem exists_not_symmetric :
    letI := deltaBraiding mulForm
    (inverseDuals : MonoidalCategoryWithDuals
        (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))).IsBraidedWithDuals ∧
      ∃ X : DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ),
        (β_ X X).hom ≫ (β_ X X).hom ≠ 𝟙 _ := by
  refine ⟨isBraidedWithDuals_inverseDuals mulForm,
    DeltaCategory.of (Multiplicative.ofAdd 1), fun h => ?_⟩
  have h' : (1 * 1 + 1 * 1 : ℤ) = 0 := congrArg (fun f => Multiplicative.toAdd (scalar f)) h
  norm_num at h'

/-- With the identity as dual on scalars the alternating braiding has trivial, hence unitary,
balancing, but is not itself unitary, so it does not give duals. -/
theorem not_isBraidedWithDuals_altForm :
    letI := deltaBraiding altForm
    (∀ X : DeltaCategory (Multiplicative (ℤ × ℤ)) (Multiplicative ℤ),
      (identityDuals 1).IsUnitary ((identityDuals 1).balancing X)) ∧
    ¬ (identityDuals (1 : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ)).IsBraidedWithDuals := by
  let := deltaBraiding altForm
  refine ⟨fun X => ?_, fun h => ?_⟩
  · have hb : scalar ((identityDuals 1).balancing X) = 1 := by
      refine (scalar_balancing _ _ _ _ altForm X).trans ?_
      refine Multiplicative.toAdd.injective ?_
      change (0 : ℤ) + ((Multiplicative.toAdd X.as).1 * (Multiplicative.toAdd X.as).2 -
        (Multiplicative.toAdd X.as).2 * (Multiplicative.toAdd X.as).1) + 0 = 0
      ring
    exact ⟨hom_ext ((congrArg (fun a => a * a) hb).trans (one_mul 1)),
      hom_ext ((congrArg (fun a => a * a) hb).trans (one_mul 1))⟩
  · have h' := congrArg (fun f => Multiplicative.toAdd (scalar f))
      (h.1 (DeltaCategory.of (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))
        (DeltaCategory.of (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))).1
    have h'' : ((1 * 1 - 0 * 0) + (1 * 1 - 0 * 0) : ℤ) = 0 := h'
    norm_num at h''

/-- With units `u(n) = n`, trivial braiding and the identity as dual on scalars the braiding is
unitary and the balancing `2 n` is not, so this does not give duals. -/
theorem not_isBraidedWithDuals_units :
    letI := deltaBraiding (1 : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ)
    (∀ X Y, (identityDuals (MonoidHom.id (Multiplicative ℤ))).IsUnitary (β_ X Y).hom) ∧
      ¬ (identityDuals (MonoidHom.id (Multiplicative ℤ))).IsBraidedWithDuals := by
  let := deltaBraiding (1 : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ)
  refine ⟨fun X Y => ⟨hom_ext (one_mul 1), hom_ext (one_mul 1)⟩, fun h => ?_⟩
  let x : DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ) :=
    DeltaCategory.of (Multiplicative.ofAdd 1)
  have hb : scalar ((identityDuals (MonoidHom.id (Multiplicative ℤ))).balancing x) =
      Multiplicative.ofAdd (2 : ℤ) :=
    (scalar_balancing _ _ _ _ 1 x).trans rfl
  have h' := ((congrArg (fun a => a * a) hb).symm).trans (congrArg scalar (h.2 x).1)
  have h'' : (2 + 2 : ℤ) = 0 := congrArg Multiplicative.toAdd h'
  norm_num at h''

/-- A one-object symmetric monoidal category with only the identity is not free: its object is
its own dual, and that need not hold in another one. -/
theorem not_isFreeOnObject_trivial (k : ℕ) :
    letI := deltaBraiding (1 : Unit →* Unit →* Unit)
    letI : SymmetricCategory (DeltaCategory Unit Unit) := { symmetry := fun _ _ => hom_ext rfl }
    ¬ SemistrictWithDuals.IsFreeOnObject
      (SemistrictWithDuals.symmetric k (DeltaCategory Unit Unit) inverseDuals
        (isBraidedWithDuals_inverseDuals 1)) (DeltaCategory.of () : DeltaCategory Unit Unit) := by
  intro h
  let Z := DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ)
  let := deltaBraiding (1 : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ)
  let : SymmetricCategory Z := { symmetry := fun _ _ => hom_ext (one_mul 1) }
  obtain ⟨F, hF, -⟩ := h
    (SemistrictWithDuals.symmetric k Z inverseDuals (isBraidedWithDuals_inverseDuals 1))
    (DeltaCategory.of (Multiplicative.ofAdd 1) : Z)
  have hF' : F.obj (DeltaCategory.of ()) = (DeltaCategory.of (Multiplicative.ofAdd 1) : Z) := hF
  have hs := F.map_star (DeltaCategory.of ())
  rw [show inverseDuals.star (DeltaCategory.of () : DeltaCategory Unit Unit) =
    DeltaCategory.of () from rfl, hF'] at hs
  have h' : (1 : ℤ) = -1 := congrArg (fun Y : Z => Multiplicative.toAdd Y.as) hs
  omega

/-- Morphisms preserve the duals of morphisms: the identity functor is none from the inverse to
the identity as dual on scalars. -/
theorem not_exists_hom_identity :
    ¬ ∃ F : CategoryWithDuals.Hom
        (inverseDuals : MonoidalCategoryWithDuals
          (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))).toCategoryWithDuals
        (identityDuals (1 : Multiplicative ℤ →* Multiplicative ℤ)).toCategoryWithDuals,
      F.toFunctor = 𝟭 _ := by
  rintro ⟨⟨F, hs, hd⟩, rfl : F = 𝟭 _⟩
  let x : DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ) :=
    DeltaCategory.of (Multiplicative.ofAdd 1)
  have h : (-1 : ℤ) = 1 := congrArg (fun f => Multiplicative.toAdd (scalar f))
    (hd (⟨Multiplicative.ofAdd 1, rfl⟩ : x ⟶ x))
  omega

/-- Morphisms preserve units: the identity functor is none from trivial units to the units
`u(n) = n`. -/
theorem not_exists_hom_units :
    ¬ ∃ F : MonoidalCategoryWithDuals.Hom
        (identityDuals (1 : Multiplicative ℤ →* Multiplicative ℤ))
        (identityDuals (MonoidHom.id (Multiplicative ℤ))),
      F.toFunctor = 𝟭 _ := by
  rintro ⟨⟨⟨F, hs, hd⟩, h1, ht, hm, hu, hc⟩, rfl : F = 𝟭 _⟩
  let x : DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ) :=
    DeltaCategory.of (Multiplicative.ofAdd 1)
  have h := congrArg scalar (hu x)
  simp only [scalar_comp, scalar_eqToHom, mul_one, one_mul] at h
  have h' : (0 : ℤ) = 1 := congrArg Multiplicative.toAdd h
  omega

/-- Morphisms preserve the tensor product of morphisms: a functor that inverts the scalars at
the object of odd degree and fixes those at the even one commutes with both dualities and keeps
units and the tensor product of objects, but is no morphism. -/
theorem not_exists_hom_twist :
    ¬ ∃ F : MonoidalCategoryWithDuals.Hom
        (identityDuals (1 : Multiplicative (ZMod 2) →* Multiplicative ℤ))
        (identityDuals (1 : Multiplicative (ZMod 2) →* Multiplicative ℤ)),
      ∀ (X : DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative ℤ)) (f : X ⟶ X),
        scalar (F.map f) = if X.as = 1 then scalar f else (scalar f)⁻¹ := by
  rintro ⟨F, hF⟩
  let x : DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative ℤ) :=
    DeltaCategory.of (Multiplicative.ofAdd 1)
  let t : x ⟶ x := ⟨Multiplicative.ofAdd 1, rfl⟩
  have h := congrArg scalar (F.map_tensor t (𝟙 x))
  simp only [scalar_comp, scalar_eqToHom, mul_one, one_mul] at h
  have h1 : scalar (F.map t ⊗ₘ F.map (𝟙 x)) = scalar (F.map t) * scalar (F.map (𝟙 x)) := rfl
  rw [hF, h1, hF, hF, if_pos (by decide : (x ⊗ x).as = 1), if_neg (by decide : x.as ≠ 1),
    if_neg (by decide : x.as ≠ 1)] at h
  have h' : (1 : ℤ) + 0 = -1 + -0 := congrArg Multiplicative.toAdd h
  omega

/-- Morphisms at `k = 2` preserve braidings: none carries the trivial braiding to the braiding
`(m, n) ↦ m n` and the generator `1` to `1`. -/
theorem not_exists_hom_trivialBraiding :
    ¬ ∃ F : @MonoidalCategoryWithDuals.BraidedHom
        (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))
        (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ)) _ _ _ (deltaBraiding 1) _ _ _
        (deltaBraiding mulForm) inverseDuals inverseDuals,
      F.obj (DeltaCategory.of (Multiplicative.ofAdd 1)) =
        DeltaCategory.of (Multiplicative.ofAdd 1) := by
  rintro ⟨⟨F, hbr⟩, hF⟩
  let x : DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ) :=
    DeltaCategory.of (Multiplicative.ofAdd 1)
  have hx : F.obj x = x := hF
  have hid : (letI := deltaBraiding (1 : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ)
      (β_ x x).hom) = 𝟙 (x ⊗ x) := hom_ext rfl
  have h := (congrArg (fun f => scalar (F.map f)) hid).symm.trans (congrArg scalar (hbr x x))
  simp only [scalar_comp, scalar_eqToHom, mul_one, one_mul] at h
  have h₁ : (1 : Multiplicative ℤ) = mulForm (F.obj x).as (F.obj x).as :=
    (congrArg scalar (F.toFunctor.map_id (x ⊗ x))).symm.trans h
  rw [hx] at h₁
  have h' : (0 : ℤ) = 1 * 1 := congrArg Multiplicative.toAdd h₁
  norm_num at h'

/-- In every case in which the axioms are known there is a semistrict k-tuply monoidal
n-category with duals, for instance one element with itself as dual. -/
theorem nonempty_semistrict (n : Fin 2) (k : ℕ) : Nonempty (SemistrictWithDuals.{0} n k) := by
  let b := deltaBraiding (1 : Unit →* Unit →* Unit)
  let sy : SymmetricCategory (DeltaCategory Unit Unit) := { symmetry := fun _ _ => hom_ext rfl }
  let iU : StarMul Unit :=
    { star := id, star_involutive := fun _ => rfl, star_mul := fun _ _ => rfl }
  fin_cases n
  · match k with
    | 0 => exact ⟨.set Unit⟩
    | 1 => exact ⟨.monoid Unit⟩
    | k + 2 => exact ⟨.commMonoid k Unit⟩
  · match k with
    | 0 => exact ⟨.category (DeltaCategory Unit Unit) inverseDuals.toCategoryWithDuals⟩
    | 1 => exact ⟨.monoidal (DeltaCategory Unit Unit) inverseDuals⟩
    | 2 => exact ⟨.braided (DeltaCategory Unit Unit) inverseDuals
        (isBraidedWithDuals_inverseDuals 1)⟩
    | k + 3 => exact ⟨.symmetric k (DeltaCategory Unit Unit) inverseDuals
        (isBraidedWithDuals_inverseDuals 1)⟩

end Integers

section WordRelations

/-- A word in a letter and its dual. -/
structure Word where
  /-- The letters, `true` for the letter and `false` for its dual. -/
  letters : List Bool

/-- The length of a word. -/
def Word.len (v : Word) : ℕ :=
  v.letters.length

/-- Relations between strings of bits as long as the two words. -/
structure WordRel (v w : Word) where
  /-- The pairs in the relation. -/
  rel : Set (List Bool × List Bool)
  supported : ∀ p ∈ rel, p.1.length = v.len ∧ p.2.length = w.len

theorem WordRel.ext {v w : Word} {R S : WordRel v w}
    (h : ∀ a b, (a, b) ∈ R.rel ↔ (a, b) ∈ S.rel) : R = S := by
  obtain ⟨R, hR⟩ := R
  obtain ⟨S, hS⟩ := S
  obtain rfl : R = S := Set.ext fun p => h p.1 p.2
  rfl

/-- The equality relation between two words of one length. -/
def lenEq {v w : Word} (h : v.len = w.len) : WordRel v w where
  rel := {p | p.1 = p.2 ∧ p.1.length = v.len}
  supported p hp := ⟨hp.2, by rw [← hp.1, hp.2, h]⟩

instance : Category Word where
  Hom := WordRel
  id v := lenEq (v := v) rfl
  comp R S :=
    { rel := {p | ∃ b, (p.1, b) ∈ R.rel ∧ (b, p.2) ∈ S.rel}
      supported := fun p ⟨b, hR, hS⟩ =>
        ⟨(R.supported _ hR).1, (S.supported _ hS).2⟩ }
  id_comp R := WordRel.ext fun a b =>
    ⟨fun ⟨c, ⟨(h : a = c), _⟩, hR⟩ => h ▸ hR, fun h => ⟨a, ⟨rfl, (R.supported _ h).1⟩, h⟩⟩
  comp_id R := WordRel.ext fun a b =>
    ⟨fun ⟨c, hR, ⟨(h : c = b), _⟩⟩ => h ▸ hR, fun h => ⟨b, h, rfl, (R.supported _ h).2⟩⟩
  assoc R S T := WordRel.ext fun a b =>
    ⟨fun ⟨d, ⟨c, hR, hS⟩, hT⟩ => ⟨c, hR, d, hS, hT⟩,
      fun ⟨c, hR, d, hS, hT⟩ => ⟨d, ⟨c, hR, hS⟩, hT⟩⟩

theorem mem_comp {u v w : Word} (R : u ⟶ v) (S : v ⟶ w) (a c : List Bool) :
    (a, c) ∈ (R ≫ S).rel ↔ ∃ b, (a, b) ∈ R.rel ∧ (b, c) ∈ S.rel :=
  Iff.rfl

theorem mem_lenEq {v w : Word} (h : v.len = w.len) (a b : List Bool) :
    (a, b) ∈ (lenEq h).rel ↔ a = b ∧ a.length = v.len :=
  Iff.rfl

theorem mem_id {v : Word} (a b : List Bool) :
    (a, b) ∈ (𝟙 v : v ⟶ v).rel ↔ a = b ∧ a.length = v.len :=
  Iff.rfl

theorem mem_lenEq_comp {u v w : Word} (h : u.len = v.len) (R : v ⟶ w) (a c : List Bool) :
    (a, c) ∈ ((lenEq h : u ⟶ v) ≫ R).rel ↔ (a, c) ∈ R.rel :=
  ⟨fun ⟨b, ⟨(e : a = b), _⟩, hR⟩ => e ▸ hR,
    fun hR => ⟨a, ⟨rfl, h ▸ (R.supported _ hR).1⟩, hR⟩⟩

theorem mem_comp_lenEq {u v w : Word} (h : v.len = w.len) (R : u ⟶ v) (a c : List Bool) :
    (a, c) ∈ (R ≫ (lenEq h : v ⟶ w)).rel ↔ (a, c) ∈ R.rel :=
  ⟨fun ⟨b, hR, ⟨(e : b = c), _⟩⟩ => e ▸ hR, fun hR => ⟨c, hR, rfl, (R.supported _ hR).2⟩⟩

theorem eqToHom_word {v w : Word} (h : v = w) :
    (eqToHom h : v ⟶ w) = lenEq (congrArg Word.len h) := by
  subst h
  rfl

theorem lenEq_comp_lenEq {u v w : Word} (h : u.len = v.len) (h' : v.len = w.len) :
    (lenEq h : u ⟶ v) ≫ (lenEq h' : v ⟶ w) = (show u ⟶ w from lenEq (h.trans h')) :=
  WordRel.ext fun a b => by rw [mem_lenEq_comp, mem_lenEq, mem_lenEq, h]

theorem id_eq_lenEq (v : Word) : 𝟙 v = (lenEq rfl : v ⟶ v) :=
  rfl

/-- Relations on concatenated words, made from relations on the two parts. -/
def wordTensor {v v' w w' : Word} (R : WordRel v v') (S : WordRel w w') :
    WordRel ⟨v.letters ++ w.letters⟩ ⟨v'.letters ++ w'.letters⟩ where
  rel := {p | ∃ a b, a ∈ R.rel ∧ b ∈ S.rel ∧ p = (a.1 ++ b.1, a.2 ++ b.2)}
  supported := by
    rintro p ⟨a, b, ha, hb, rfl⟩
    constructor <;>
      simp [Word.len, (R.supported a ha).1, (R.supported a ha).2, (S.supported b hb).1,
        (S.supported b hb).2]

instance : MonoidalCategoryStruct Word where
  tensorObj v w := ⟨v.letters ++ w.letters⟩
  tensorUnit := ⟨[]⟩
  tensorHom := wordTensor
  whiskerLeft v _ _ S := wordTensor (𝟙 v) S
  whiskerRight R w := wordTensor R (𝟙 w)
  associator u v w :=
    { hom := lenEq (by simp [Word.len, List.append_assoc])
      inv := lenEq (by simp [Word.len, List.append_assoc])
      hom_inv_id := lenEq_comp_lenEq _ _
      inv_hom_id := lenEq_comp_lenEq _ _ }
  leftUnitor v := Iso.refl v
  rightUnitor v :=
    { hom := lenEq (by simp [Word.len])
      inv := lenEq (by simp [Word.len])
      hom_inv_id := lenEq_comp_lenEq _ _
      inv_hom_id := lenEq_comp_lenEq _ _ }

theorem len_tensor (v w : Word) : (v ⊗ w).len = v.len + w.len :=
  List.length_append

theorem letters_tensor (v w : Word) : (v ⊗ w).letters = v.letters ++ w.letters :=
  rfl

theorem letters_unit : (𝟙_ Word).letters = [] :=
  rfl

theorem len_unit : (𝟙_ Word).len = 0 :=
  rfl

theorem mem_tensor {v v' w w' : Word} (R : v ⟶ v') (S : w ⟶ w') (x y : List Bool) :
    (x, y) ∈ (R ⊗ₘ S).rel ↔
      ∃ a a' b b', (a, a') ∈ R.rel ∧ (b, b') ∈ S.rel ∧ x = a ++ b ∧ y = a' ++ b' :=
  ⟨fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ha, hb, e⟩ =>
      ⟨a, a', b, b', ha, hb, (Prod.ext_iff.1 e).1, (Prod.ext_iff.1 e).2⟩,
    fun ⟨a, a', b, b', ha, hb, hx, hy⟩ => ⟨(a, a'), (b, b'), ha, hb, Prod.ext hx hy⟩⟩

theorem exists_split {a : List Bool} {m n : ℕ} (h : a.length = m + n) :
    ∃ b c : List Bool, b.length = m ∧ c.length = n ∧ a = b ++ c :=
  ⟨a.take m, a.drop m, by simp; omega, by simp; omega, (List.take_append_drop m a).symm⟩

theorem wordTensor_id (v w : Word) : (𝟙 v ⊗ₘ 𝟙 w) = 𝟙 (v ⊗ w) := by
  refine WordRel.ext fun x y => ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, a', b, b', ⟨(rfl : a = a'), ha⟩, ⟨(rfl : b = b'), hb⟩, rfl, rfl⟩ :=
      (mem_tensor _ _ _ _).1 h
    exact ⟨rfl, by simp [len_tensor, ha, hb]⟩
  · rintro ⟨(rfl : x = y), hx⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_split (hx.trans (len_tensor v w))
    exact (mem_tensor _ _ _ _).2 ⟨a, a, b, b, ⟨rfl, ha⟩, ⟨rfl, hb⟩, rfl, rfl⟩

theorem wordTensor_comp {u₁ v₁ w₁ u₂ v₂ w₂ : Word} (f₁ : u₁ ⟶ v₁) (f₂ : u₂ ⟶ v₂)
    (g₁ : v₁ ⟶ w₁) (g₂ : v₂ ⟶ w₂) :
    (f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂) := by
  refine WordRel.ext fun x z => ?_
  simp only [mem_comp, mem_tensor]
  constructor
  · rintro ⟨y, ⟨a, a', b, b', ha, hb, rfl, rfl⟩, ⟨c, c', d, d', hc, hd, e, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := List.append_inj e ((f₁.supported _ ha).2.trans (g₁.supported _ hc).1.symm)
    exact ⟨a, c', b, d', ⟨_, ha, hc⟩, ⟨_, hb, hd⟩, rfl, rfl⟩
  · rintro ⟨a, c', b, d', ⟨a', ha, hc⟩, ⟨b', hb, hd⟩, rfl, rfl⟩
    exact ⟨a' ++ b', ⟨a, a', b, b', ha, hb, rfl, rfl⟩, a', c', b', d', hc, hd, rfl, rfl⟩

instance : MonoidalCategory Word :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := wordTensor_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => wordTensor_comp f₁ f₂ g₁ g₂)
    (associator_naturality := fun f₁ f₂ f₃ => WordRel.ext fun x z => by
      refine (mem_comp_lenEq (by simp [len_tensor, Nat.add_assoc]) _ _ _).trans
        (Iff.trans ?_ (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).symm)
      simp only [mem_tensor]
      constructor
      · rintro ⟨_, _, c, c', ⟨a, a', b, b', ha, hb, rfl, rfl⟩, hc, rfl, rfl⟩
        exact ⟨a, a', _, _, ha, ⟨b, b', c, c', hb, hc, rfl, rfl⟩, List.append_assoc _ _ _,
          List.append_assoc _ _ _⟩
      · rintro ⟨a, a', _, _, ha, ⟨b, b', c, c', hb, hc, rfl, rfl⟩, rfl, rfl⟩
        exact ⟨_, _, c, c', ⟨a, a', b, b', ha, hb, rfl, rfl⟩, hc, (List.append_assoc _ _ _).symm,
          (List.append_assoc _ _ _).symm⟩)
    (leftUnitor_naturality := fun f => WordRel.ext fun x z => by
      refine (mem_comp_lenEq rfl _ _ _).trans (Iff.trans ?_ (mem_lenEq_comp rfl _ _ _).symm)
      refine (mem_tensor _ _ _ _).trans ⟨?_, fun h => ⟨[], [], x, z, ⟨rfl, rfl⟩, h, rfl, rfl⟩⟩
      rintro ⟨a, a', b, b', ⟨(rfl : a = a'), ha⟩, hb, rfl, rfl⟩
      obtain rfl : a = [] := List.length_eq_zero_iff.1 ha
      exact hb)
    (rightUnitor_naturality := fun f => WordRel.ext fun x z => by
      refine (mem_comp_lenEq (by simp [len_tensor, len_unit]) _ _ _).trans
        (Iff.trans ?_ (mem_lenEq_comp (by simp [len_tensor, len_unit]) _ _ _).symm)
      refine (mem_tensor _ _ _ _).trans
        ⟨?_, fun h => ⟨x, z, [], [], h, ⟨rfl, rfl⟩, (List.append_nil _).symm,
          (List.append_nil _).symm⟩⟩
      rintro ⟨a, a', b, b', ha, ⟨(rfl : b = b'), hb⟩, rfl, rfl⟩
      obtain rfl : b = [] := List.length_eq_zero_iff.1 hb
      simpa using ha)
    (pentagon := fun w x y z => WordRel.ext fun a b => by
      constructor
      · rintro ⟨c, hc, d, ⟨(rfl : c = d), -⟩, he⟩
        obtain ⟨p, p', q, q', ⟨(rfl : p = p'), hp⟩, ⟨(rfl : q = q'), hq⟩, rfl, rfl⟩ :=
          (mem_tensor _ _ _ _).1 hc
        obtain ⟨r, r', t, t', ⟨(rfl : r = r'), hr⟩, ⟨(rfl : t = t'), ht⟩, e, rfl⟩ :=
          (mem_tensor _ _ _ _).1 he
        refine (mem_lenEq_comp (by simp [Word.len, letters_tensor]) _ _ _).2 ⟨e, ?_⟩
        simp [Word.len, letters_tensor] at hp hq ⊢
        omega
      · intro h
        obtain ⟨e, ha⟩ :=
          (mem_lenEq_comp (by simp [Word.len, letters_tensor]) _ _ _).1 h
        obtain rfl : a = b := e
        simp [Word.len, letters_tensor] at ha
        obtain ⟨p, q, hp, hq, rfl⟩ :=
          exists_split (a := a) (m := w.len + x.len + y.len) (n := z.len)
            (by simp [Word.len]; omega)
        obtain ⟨r, t, hr, ht, e'⟩ :=
          exists_split (a := p ++ q) (m := w.len) (n := x.len + y.len + z.len)
            (by simp [hp, hq]; omega)
        refine ⟨p ++ q, (mem_tensor _ _ _ _).2 ⟨p, p, q, q, ⟨rfl, ?_⟩, ⟨rfl, hq⟩, rfl, rfl⟩,
          p ++ q, ⟨rfl, ?_⟩,
          (mem_tensor _ _ _ _).2 ⟨r, r, t, t, ⟨rfl, hr⟩, ⟨rfl, ?_⟩, e', e'⟩⟩ <;>
          simp [Word.len, letters_tensor] at hp hq ht ⊢ <;> omega)
    (triangle := fun x y => WordRel.ext fun a b => by
      refine (mem_lenEq_comp (by simp [len_tensor, len_unit]) _ _ _).trans
        ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨p, p', q, q', ⟨(rfl : p = p'), hp⟩, ⟨(rfl : q = q'), hq⟩, rfl, rfl⟩ :=
          (mem_tensor _ _ _ _).1 h
        exact (mem_tensor _ _ _ _).2 ⟨p, p, q, q, ⟨rfl, by simpa [len_tensor] using hp⟩,
          ⟨rfl, by simpa [len_tensor] using hq⟩, rfl, rfl⟩
      · obtain ⟨p, p', q, q', ⟨(rfl : p = p'), hp⟩, ⟨(rfl : q = q'), hq⟩, rfl, rfl⟩ :=
          (mem_tensor _ _ _ _).1 h
        exact (mem_tensor _ _ _ _).2 ⟨p, p, q, q, ⟨rfl, by simpa [len_tensor] using hp⟩,
          ⟨rfl, by simpa [len_tensor] using hq⟩, rfl, rfl⟩)

theorem mem_whiskerLeft (u : Word) {v w : Word} (S : v ⟶ w) (x y : List Bool) :
    (x, y) ∈ (u ◁ S).rel ↔
      ∃ a b b', a.length = u.len ∧ (b, b') ∈ S.rel ∧ x = a ++ b ∧ y = a ++ b' := by
  refine (mem_tensor _ _ _ _).trans
    ⟨?_, fun ⟨a, b, b', ha, hb, hx, hy⟩ => ⟨a, a, b, b', ⟨rfl, ha⟩, hb, hx, hy⟩⟩
  rintro ⟨a, a', b, b', ⟨(rfl : a = a'), ha⟩, hb, hx, hy⟩
  exact ⟨a, b, b', ha, hb, hx, hy⟩

theorem mem_whiskerRight {v w : Word} (R : v ⟶ w) (u : Word) (x y : List Bool) :
    (x, y) ∈ (R ▷ u).rel ↔
      ∃ a a' b, (a, a') ∈ R.rel ∧ b.length = u.len ∧ x = a ++ b ∧ y = a' ++ b := by
  refine (mem_tensor _ _ _ _).trans
    ⟨?_, fun ⟨a, a', b, ha, hb, hx, hy⟩ => ⟨a, a', b, b, ha, ⟨rfl, hb⟩, hx, hy⟩⟩
  rintro ⟨a, a', b, b', ha, ⟨(rfl : b = b'), hb⟩, hx, hy⟩
  exact ⟨a, a', b, ha, hb, hx, hy⟩

/-- The dual word: the dual letters in the opposite order. -/
def Word.dual (v : Word) : Word :=
  ⟨(v.letters.map not).reverse⟩

theorem len_dual (v : Word) : v.dual.len = v.len := by
  simp [Word.dual, Word.len]

/-- Words and relations are a monoidal category with duals: the dual relation is the converse,
and the unit of a word pairs it with its dual read backwards. -/
def wordDuals : MonoidalCategoryWithDuals Word where
  star := Word.dual
  star_star v := congrArg Word.mk (by simp [Word.dual, List.map_reverse, Function.comp_def])
  dagger R := ⟨{p | (p.2, p.1) ∈ R.rel}, fun p hp => (R.supported _ hp).symm⟩
  dagger_dagger R := rfl
  dagger_comp R S := WordRel.ext fun a c =>
    ⟨fun ⟨b, hR, hS⟩ => ⟨b, hS, hR⟩, fun ⟨b, hS, hR⟩ => ⟨b, hR, hS⟩⟩
  star_tensor v w := congrArg Word.mk (List.map_append.symm ▸ List.reverse_append)
  dagger_tensor R S := WordRel.ext fun x y =>
    ⟨fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ha, hb, e⟩ =>
        ⟨(a', a), (b', b), ha, hb, Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1⟩,
      fun ⟨⟨a, a'⟩, ⟨b, b'⟩, ha, hb, e⟩ =>
        ⟨(a', a), (b', b), ha, hb, Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1⟩⟩
  unit v :=
    { rel := {p | p.1 = [] ∧ ∃ a : List Bool, a.length = v.len ∧ p.2 = a ++ a.reverse}
      supported := by
        rintro ⟨p, q⟩ ⟨rfl, a, ha, rfl⟩
        exact ⟨rfl, by simp [len_tensor, len_dual, ha]⟩ }
  counit v :=
    { rel := {p | p.2 = [] ∧ ∃ a : List Bool, a.length = v.len ∧ p.1 = a.reverse ++ a}
      supported := by
        rintro ⟨p, q⟩ ⟨rfl, a, ha, rfl⟩
        exact ⟨by simp [len_tensor, len_dual, ha], rfl⟩ }
  triangle_left v := WordRel.ext fun x z => by
    refine (mem_lenEq_comp rfl _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, h'⟩ := h
      obtain ⟨_, _, c, ⟨(rfl : _ = []), a, ha, (rfl : _ = a ++ a.reverse)⟩, hc, rfl, rfl⟩ :=
        (mem_whiskerRight _ _ _ _).1 hy
      obtain ⟨z', hz, h''⟩ := (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).1 h'
      obtain ⟨(rfl : z' = z), -⟩ := h''
      obtain ⟨b, _, _, hb, ⟨(rfl : _ = []), d, hd, (rfl : _ = d.reverse ++ d)⟩, e, rfl⟩ :=
        (mem_whiskerLeft _ _ _ _).1 hz
      rw [List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := List.append_inj e (ha.trans hb.symm)
      obtain ⟨e₁, rfl⟩ := List.append_inj e' (by simp [ha, hd])
      exact ⟨by simp [List.reverse_injective e₁], by simpa using hc⟩
    · obtain ⟨(rfl : x = z), hx⟩ := h
      refine ⟨(x ++ x.reverse) ++ x,
        (mem_whiskerRight _ _ _ _).2 ⟨[], _, x, ⟨rfl, x, hx, rfl⟩, hx, rfl, rfl⟩, ?_⟩
      refine (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).2 ⟨x ++ [], ?_, ⟨List.append_nil _, ?_⟩⟩
      · exact (mem_whiskerLeft _ _ _ _).2
          ⟨x, _, [], hx, ⟨rfl, x, hx, rfl⟩, List.append_assoc _ _ _, rfl⟩
      · simp [len_tensor, hx, Word.len]
  triangle_right v := WordRel.ext fun x z => by
    refine (mem_lenEq_comp (by simp [len_tensor, len_unit]) _ _ _).trans
      ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨y, hy, h'⟩ := h
      obtain ⟨c, _, _, hc, ⟨(rfl : _ = []), a, ha, (rfl : _ = a ++ a.reverse)⟩, rfl, rfl⟩ :=
        (mem_whiskerLeft _ _ _ _).1 hy
      obtain ⟨z', hz, h''⟩ := (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).1 h'
      obtain ⟨(rfl : z' = z), -⟩ := h''
      obtain ⟨_, _, b, ⟨(rfl : _ = []), d, hd, (rfl : _ = d.reverse ++ d)⟩, hb, e, rfl⟩ :=
        (mem_whiskerRight _ _ _ _).1 hz
      rw [List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := List.append_inj e (by simp [hc, hd, len_dual])
      obtain ⟨rfl, rfl⟩ := List.append_inj e' (ha.trans hd.symm)
      exact ⟨by simp, by simpa using hc⟩
    · obtain ⟨(rfl : x = z), hx⟩ := h
      have hx' : x.reverse.length = v.len := by simpa [len_dual] using hx
      refine ⟨x ++ (x.reverse ++ x), (mem_whiskerLeft _ _ _ _).2
        ⟨x, [], _, hx, ⟨rfl, x.reverse, hx', by simp⟩, (List.append_nil _).symm, rfl⟩, ?_⟩
      refine (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).2 ⟨x, ?_, ⟨rfl, by simpa [len_tensor] using hx⟩⟩
      exact (mem_whiskerRight _ _ _ _).2
        ⟨_, [], x, ⟨rfl, x.reverse, hx', by simp⟩, hx, (List.append_assoc _ _ _).symm, rfl⟩
  dagger_counit v := WordRel.ext fun x z => by
    rw [eqToHom_word, mem_comp_lenEq]
    constructor
    · rintro ⟨(rfl : x = []), a, ha, (rfl : z = a.reverse ++ a)⟩
      exact ⟨rfl, a.reverse, by simp [len_dual, ha], by simp⟩
    · rintro ⟨(rfl : x = []), a, ha, (rfl : z = a ++ a.reverse)⟩
      exact ⟨rfl, a.reverse, by simpa [len_dual] using ha, by simp⟩
  unit_natural {v w} R := by
    refine ⟨⟨{p | (p.2.reverse, p.1.reverse) ∈ R.rel}, fun p hp => ?_⟩,
      WordRel.ext fun x z => ⟨?_, ?_⟩, WordRel.ext fun x z => ⟨?_, ?_⟩⟩
    · simpa [len_dual, and_comm] using R.supported _ hp
    · rintro ⟨_, ⟨(rfl : x = []), a, ha, (rfl : _ = a ++ a.reverse)⟩, hz⟩
      obtain ⟨b, b', c, hb, -, e, rfl⟩ := (mem_whiskerRight _ _ _ _).1 hz
      obtain ⟨rfl, rfl⟩ := List.append_inj e (ha.trans (R.supported _ hb).1.symm)
      have hb' := (R.supported _ hb).2
      exact ⟨b' ++ b'.reverse, ⟨rfl, b', hb', rfl⟩, (mem_whiskerLeft _ _ _ _).2
        ⟨b', b'.reverse, a.reverse, hb', by simpa using hb, rfl, rfl⟩⟩
    · rintro ⟨_, ⟨(rfl : x = []), b, hb, (rfl : _ = b ++ b.reverse)⟩, hz⟩
      obtain ⟨b', c, d, hb', hc, e, rfl⟩ := (mem_whiskerLeft _ _ _ _).1 hz
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hb.trans hb'.symm)
      have hd : (d.reverse, b) ∈ R.rel := by simpa using hc
      have hd' := (R.supported _ hd).1
      exact ⟨d.reverse ++ d, ⟨rfl, d.reverse, hd', by simp⟩, (mem_whiskerRight _ _ _ _).2
        ⟨d.reverse, b, d, hd, by simpa [len_dual] using hd', rfl, rfl⟩⟩
    · rintro ⟨_, hm, (rfl : z = []), b, hb, (rfl : _ = b ++ b.reverse)⟩
      obtain ⟨a, a', c, ha, -, rfl, e⟩ := (mem_whiskerRight _ _ _ _).1 hm
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hb.trans (R.supported _ ha).2.symm)
      have ha' := (R.supported _ ha).1
      exact ⟨a ++ a.reverse, (mem_whiskerLeft _ _ _ _).2
        ⟨a, b.reverse, a.reverse, ha', by simpa using ha, rfl, rfl⟩, rfl, a, ha', rfl⟩
    · rintro ⟨_, hm, (rfl : z = []), a, ha, (rfl : _ = a ++ a.reverse)⟩
      obtain ⟨a', c, d, ha', hc, rfl, e⟩ := (mem_whiskerLeft _ _ _ _).1 hm
      obtain ⟨rfl, rfl⟩ := List.append_inj e (ha.trans ha'.symm)
      have hc' : (a, c.reverse) ∈ R.rel := by simpa using hc
      have hl := (R.supported _ hc').2
      exact ⟨c.reverse ++ c, (mem_whiskerRight _ _ _ _).2
        ⟨a, c.reverse, c, hc', by simpa [len_dual] using hl, rfl, rfl⟩, rfl, c.reverse, hl,
          by simp⟩
  unit_tensor v w := WordRel.ext fun x z => by
    constructor
    · rintro ⟨(rfl : x = []), c, hc, (rfl : z = c ++ c.reverse)⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_split (hc.trans (len_tensor v w))
      refine ⟨a ++ a.reverse, ⟨rfl, a, ha, rfl⟩, ?_⟩
      refine ⟨a ++ (b ++ (b.reverse ++ a.reverse)), (mem_whiskerLeft _ _ _ _).2
        ⟨a, a.reverse, _, ha, ?_, rfl, rfl⟩, ?_⟩
      · refine (mem_lenEq_comp rfl _ _ _).2 ⟨(b ++ b.reverse) ++ a.reverse,
          (mem_whiskerRight _ _ _ _).2
            ⟨[], _, a.reverse, ⟨rfl, b, hb, rfl⟩, by simp [len_dual, ha], rfl, rfl⟩,
          List.append_assoc _ _ _, by simp [Word.len, letters_tensor, Word.dual] at ha hb ⊢; omega⟩
      · rw [eqToHom_word]
        exact (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).2
          ⟨by simp [List.append_assoc], by simp [len_tensor, len_dual, ha, hb]; omega⟩
    · rintro ⟨_, ⟨(rfl : x = []), a, ha, (rfl : _ = a ++ a.reverse)⟩, y, hy, hz⟩
      rw [eqToHom_word] at hz
      obtain ⟨(rfl : y = z), -⟩ :=
        (mem_lenEq_comp (by simp [len_tensor, Nat.add_assoc]) _ _ _).1 hz
      obtain ⟨a₁, r, r', ha₁, hr, e, rfl⟩ := (mem_whiskerLeft _ _ _ _).1 hy
      obtain ⟨rfl, rfl⟩ := List.append_inj e (ha.trans ha₁.symm)
      obtain ⟨y', h, e'', -⟩ := (mem_lenEq_comp rfl _ _ _).1 hr
      obtain rfl : y' = r' := e''
      obtain ⟨_, _, t, ⟨(rfl : _ = []), b, hb, (rfl : _ = b ++ b.reverse)⟩, -, e', rfl⟩ :=
        (mem_whiskerRight _ _ _ _).1 h
      obtain rfl : a.reverse = t := e'
      exact ⟨rfl, a ++ b, by simp [len_tensor, ha, hb], by simp [List.append_assoc]⟩

/-- In the category of words the dual of `x ⊗ y` is `y* ⊗ x*` and not `x* ⊗ y*`. -/
theorem wordDuals_star_tensor_ne :
    wordDuals.star ((⟨[true]⟩ : Word) ⊗ ⟨[false]⟩) =
        wordDuals.star (⟨[false]⟩ : Word) ⊗ wordDuals.star ⟨[true]⟩ ∧
      wordDuals.star ((⟨[true]⟩ : Word) ⊗ ⟨[false]⟩) ≠
        wordDuals.star (⟨[true]⟩ : Word) ⊗ wordDuals.star ⟨[false]⟩ :=
  ⟨rfl, fun h => absurd (congrArg Word.letters h : ([true, false] : List Bool) = [false, true])
    (by decide)⟩

/-- There is a monoidal category with duals in which the dual of a tensor product is not the
tensor product of the duals in the same order. -/
theorem exists_duals_star_tensor_ne :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C)
      (D : MonoidalCategoryWithDuals C) (x y : C),
      D.star (x ⊗ y) ≠ D.star x ⊗ D.star y :=
  ⟨Word, inferInstance, inferInstance, wordDuals, _, _, wordDuals_star_tensor_ne.2⟩

/-- The unit of a tensor product is nested with the first factor outside: in the category of
words the unit of `x ⊗ y` pairs the bits `10` with `01`, and not with `10`. -/
theorem wordDuals_unit_tensor_mem :
    (([], [true, false, false, true]) : List Bool × List Bool) ∈
        (wordDuals.unit ((⟨[true]⟩ : Word) ⊗ ⟨[false]⟩)).rel ∧
      (([], [true, false, true, false]) : List Bool × List Bool) ∉
        (wordDuals.unit ((⟨[true]⟩ : Word) ⊗ ⟨[false]⟩)).rel := by
  refine ⟨⟨rfl, [true, false], rfl, rfl⟩, ?_⟩
  rintro ⟨-, a, ha, h⟩
  obtain ⟨rfl, h'⟩ := List.append_inj (s₁ := [true, false]) h ha.symm
  exact absurd h' (by decide)

/-- A morphism of the category of words need not be invertible: the empty relation. -/
theorem exists_not_isIso : ∃ f : (⟨[true]⟩ : Word) ⟶ ⟨[true]⟩, ¬ IsIso f := by
  refine ⟨⟨∅, fun _ h => h.elim⟩, fun hf => ?_⟩
  have hm : ([true], [true]) ∈ (𝟙 (⟨[true]⟩ : Word) : WordRel _ _).rel := ⟨rfl, rfl⟩
  rw [← IsIso.hom_inv_id (f := (⟨∅, fun _ h => h.elim⟩ : (⟨[true]⟩ : Word) ⟶ ⟨[true]⟩))] at hm
  obtain ⟨b, hb, -⟩ := hm
  exact hb

end WordRelations

section Morphisms

universe u

/-- Homomorphisms of the groups of objects and of scalars give a functor. -/
@[simps!] def deltaMap {G G' A A' : Type} [CommGroup G] [CommGroup G'] [CommGroup A] [CommGroup A']
    (φ : G →* G') (ψ : A →* A') : DeltaCategory G A ⥤ DeltaCategory G' A' where
  obj X := DeltaCategory.of (φ X.as)
  map f := ⟨ψ f.1, congrArg (fun X : DeltaCategory G A => DeltaCategory.of (φ X.as)) f.2⟩
  map_id _ := hom_ext (map_one ψ)
  map_comp f g := hom_ext (map_mul ψ f.1 g.1)

/-- The functor of a pair of homomorphisms preserves the duals, with inverses as dual scalars. -/
def monoidalMap {G G' A A' : Type} [CommGroup G] [CommGroup G'] [CommGroup A] [CommGroup A']
    (φ : G →* G') (ψ : A →* A') :
    MonoidalCategoryWithDuals.Hom (inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G A))
      (inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G' A')) where
  toFunctor := deltaMap φ ψ
  map_star X := congrArg DeltaCategory.of (map_inv φ X.as)
  map_dagger f := hom_ext (map_inv ψ f.1)
  obj_one := congrArg DeltaCategory.of (map_one φ)
  obj_tensor X Y := congrArg DeltaCategory.of (map_mul φ X.as Y.as)
  map_tensor f g := hom_ext <| by
    simp only [scalar_comp, scalar_eqToHom, mul_one]
    erw [scalar_eqToHom, one_mul]
    exact map_mul ψ f.1 g.1
  map_unit X := hom_ext <| by
    simp only [scalar_comp, scalar_eqToHom, mul_one]
    erw [scalar_eqToHom, one_mul]
    exact map_one ψ
  map_counit X := hom_ext <| by
    simp only [scalar_comp, scalar_eqToHom, one_mul, mul_one]
    exact (congrArg ψ inv_one).trans ((map_one ψ).trans inv_one.symm)

/-- **Morphisms of braided monoidal categories with duals**: homomorphisms `φ` of objects and `ψ`
of scalars with `ψ (c g h) = c' (φ g) (φ h)` give one. -/
theorem exists_braidedHom_map {G G' A A' : Type} [CommGroup G] [CommGroup G'] [CommGroup A]
    [CommGroup A'] (φ : G →* G') (ψ : A →* A') (c : G →* G →* A) (c' : G' →* G' →* A')
    (h : ∀ g g', ψ (c g g') = c' (φ g) (φ g')) :
    letI := deltaBraiding c
    letI := deltaBraiding c'
    ∃ F : MonoidalCategoryWithDuals.BraidedHom
        (inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G A))
        (inverseDuals : MonoidalCategoryWithDuals (DeltaCategory G' A')),
      ∀ g : G, F.obj (DeltaCategory.of g) = DeltaCategory.of (φ g) := by
  let := deltaBraiding c
  let := deltaBraiding c'
  refine ⟨{ toMonoidalHom := monoidalMap φ ψ
            map_braiding := fun X Y => hom_ext ?_ }, fun _ => rfl⟩
  simp only [scalar_comp, scalar_eqToHom, one_mul, mul_one]
  exact h X.as Y.as

/-- Doubling carries the braiding `(m, n) ↦ m n` to itself when scalars are multiplied by four. -/
theorem exists_braidedHom_double :
    letI := deltaBraiding mulForm
    ∃ F : MonoidalCategoryWithDuals.BraidedHom
        (inverseDuals : MonoidalCategoryWithDuals
          (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ)))
        (inverseDuals : MonoidalCategoryWithDuals
          (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))),
      F.obj (DeltaCategory.of (Multiplicative.ofAdd (1 : ℤ))) =
        DeltaCategory.of (Multiplicative.ofAdd (2 : ℤ)) := by
  obtain ⟨F, hF⟩ := exists_braidedHom_map (zpowGroupHom (α := Multiplicative ℤ) 2)
    (zpowGroupHom (α := Multiplicative ℤ) 4) mulForm mulForm
    fun g g' => Multiplicative.toAdd.injective (by
      change (4 : ℤ) * (Multiplicative.toAdd g * Multiplicative.toAdd g') =
        (2 * Multiplicative.toAdd g) * (2 * Multiplicative.toAdd g')
      ring)
  exact ⟨F, hF _⟩

/-- The identity of a monoidal category with duals. -/
def monoidalId {C : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C]
    (D : MonoidalCategoryWithDuals C) : MonoidalCategoryWithDuals.Hom D D where
  toFunctor := 𝟭 C
  map_star _ := rfl
  map_dagger _ := rfl
  obj_one := rfl
  obj_tensor _ _ := rfl
  map_tensor _ _ := by simp
  map_unit _ := by simp
  map_counit _ := by simp

/-- The composite of two morphisms of categories with duals. -/
def categoryComp {C C' C'' : Type u} [Category.{u} C] [Category.{u} C'] [Category.{u} C'']
    {D : CategoryWithDuals C} {D' : CategoryWithDuals C'} {D'' : CategoryWithDuals C''}
    (F : CategoryWithDuals.Hom D D') (H : CategoryWithDuals.Hom D' D'') :
    CategoryWithDuals.Hom D D'' where
  toFunctor := F.toFunctor ⋙ H.toFunctor
  map_star x := (congrArg H.obj (F.map_star x)).trans (H.map_star _)
  map_dagger f := (congrArg (H.map ·) (F.map_dagger f)).trans (H.map_dagger _)

/-- The composite of two morphisms of monoidal categories with duals. -/
def monoidalComp {C C' C'' : Type u} [Category.{u} C] [MonoidalCategory C] [IsStrictMonoidal C]
    [Category.{u} C'] [MonoidalCategory C'] [IsStrictMonoidal C'] [Category.{u} C'']
    [MonoidalCategory C''] [IsStrictMonoidal C''] {D : MonoidalCategoryWithDuals C}
    {D' : MonoidalCategoryWithDuals C'} {D'' : MonoidalCategoryWithDuals C''}
    (F : MonoidalCategoryWithDuals.Hom D D') (H : MonoidalCategoryWithDuals.Hom D' D'') :
    MonoidalCategoryWithDuals.Hom D D'' where
  toHom := categoryComp F.toHom H.toHom
  obj_one := (congrArg H.obj F.obj_one).trans H.obj_one
  obj_tensor x y := (congrArg H.obj (F.obj_tensor x y)).trans (H.obj_tensor _ _)
  map_tensor f g := by
    simp [categoryComp, F.map_tensor, H.map_tensor, eqToHom_map]
  map_unit x := by
    simp [categoryComp, F.map_unit, H.map_unit, eqToHom_map]
  map_counit x := by
    simp [categoryComp, F.map_counit, H.map_counit, eqToHom_map]

/-- The identity morphism of a semistrict k-tuply monoidal n-category with duals. -/
def homId : {n : Fin 2} → {k : ℕ} → (X : SemistrictWithDuals.{u} n k) →
    SemistrictWithDuals.Hom X X
  | _, _, @SemistrictWithDuals.set _ _ => ⟨id, fun _ => rfl⟩
  | _, _, @SemistrictWithDuals.monoid _ _ _ => StarMonoidHom.id _
  | _, _, @SemistrictWithDuals.commMonoid _ _ _ _ => StarMonoidHom.id _
  | _, _, @SemistrictWithDuals.category C _ _ =>
    { toFunctor := 𝟭 C, map_star := fun _ => rfl, map_dagger := fun _ => rfl }
  | _, _, @SemistrictWithDuals.monoidal _ _ _ _ D => monoidalId D
  | _, _, @SemistrictWithDuals.braided _ _ _ _ _ D _ =>
    { toMonoidalHom := monoidalId D
      map_braiding := fun _ _ => by
        simp [monoidalId]
        exact (Category.id_comp _).symm }
  | _, _, @SemistrictWithDuals.symmetric _ _ _ _ _ _ D _ =>
    { toMonoidalHom := monoidalId D
      map_braiding := fun _ _ => by
        simp [monoidalId]
        exact (Category.id_comp _).symm }

/-- The composite of two morphisms of semistrict k-tuply monoidal n-categories with duals. -/
def homComp : {n : Fin 2} → {k : ℕ} → {X Y Z : SemistrictWithDuals.{u} n k} →
    SemistrictWithDuals.Hom X Y → SemistrictWithDuals.Hom Y Z → SemistrictWithDuals.Hom X Z
  | _, _, @SemistrictWithDuals.set _ _, @SemistrictWithDuals.set _ _,
      @SemistrictWithDuals.set _ _, f, g =>
    ⟨g.1 ∘ f.1, fun a => (congrArg g.1 (f.2 a)).trans (g.2 _)⟩
  | _, _, @SemistrictWithDuals.monoid _ _ _, @SemistrictWithDuals.monoid _ _ _,
      @SemistrictWithDuals.monoid _ _ _, f, g => g.comp f
  | _, _, @SemistrictWithDuals.commMonoid _ _ _ _, @SemistrictWithDuals.commMonoid _ _ _ _,
      @SemistrictWithDuals.commMonoid _ _ _ _, f, g => g.comp f
  | _, _, @SemistrictWithDuals.category _ _ _, @SemistrictWithDuals.category _ _ _,
      @SemistrictWithDuals.category _ _ _, F, H => categoryComp F H
  | _, _, @SemistrictWithDuals.monoidal _ _ _ _ _, @SemistrictWithDuals.monoidal _ _ _ _ _,
      @SemistrictWithDuals.monoidal _ _ _ _ _, F, H => monoidalComp F H
  | _, _, @SemistrictWithDuals.braided _ _ _ _ _ _ _,
      @SemistrictWithDuals.braided _ _ _ _ _ _ _,
      @SemistrictWithDuals.braided _ _ _ _ _ _ _, F, H =>
    { toMonoidalHom := monoidalComp F.toMonoidalHom H.toMonoidalHom
      map_braiding := fun _ _ => by
        simp [monoidalComp, categoryComp, F.map_braiding, H.map_braiding, eqToHom_map] }
  | _, _, @SemistrictWithDuals.symmetric _ _ _ _ _ _ _ _,
      @SemistrictWithDuals.symmetric _ _ _ _ _ _ _ _,
      @SemistrictWithDuals.symmetric _ _ _ _ _ _ _ _, F, H =>
    { toMonoidalHom := monoidalComp F.toMonoidalHom H.toMonoidalHom
      map_braiding := fun _ _ => by
        simp [monoidalComp, categoryComp, F.map_braiding, H.map_braiding, eqToHom_map] }

/-- The identity fixes every object. -/
theorem onObj_homId {n : Fin 2} {k : ℕ} (X : SemistrictWithDuals.{u} n k) (x : X.Obj) :
    (SemistrictWithDuals.Hom.onObj (homId X)) x = x := by
  cases X <;> rfl

/-- A composite acts on objects by the composite map. -/
theorem onObj_homComp {n : Fin 2} {k : ℕ} {X Y Z : SemistrictWithDuals.{u} n k}
    (F : SemistrictWithDuals.Hom X Y) (H : SemistrictWithDuals.Hom Y Z) (x : X.Obj) :
    SemistrictWithDuals.Hom.onObj (homComp F H) x =
      SemistrictWithDuals.Hom.onObj H (SemistrictWithDuals.Hom.onObj F x) := by
  cases X <;> cases Y <;> cases Z <;> rfl

/-- **`C_{n,k}` is unique up to isomorphism**: two free objects on one object have mutually
inverse morphisms exchanging the generators. -/
theorem exists_inverse_homs_of_isFreeOnObject {n : Fin 2} {k : ℕ}
    {X Y : SemistrictWithDuals.{u} n k} {x : X.Obj} {y : Y.Obj}
    (hX : SemistrictWithDuals.IsFreeOnObject X x) (hY : SemistrictWithDuals.IsFreeOnObject Y y) :
    ∃ (F : SemistrictWithDuals.Hom X Y) (H : SemistrictWithDuals.Hom Y X),
      SemistrictWithDuals.Hom.onObj F x = y ∧ homComp F H = homId X ∧ homComp H F = homId Y := by
  obtain ⟨F, hF, -⟩ := hX Y y
  obtain ⟨H, hH, -⟩ := hY X x
  exact ⟨F, H, hF, (hX X x).unique (by rw [onObj_homComp, hF, hH]) (onObj_homId X x),
    (hY Y y).unique (by rw [onObj_homComp, hH, hF]) (onObj_homId Y y)⟩

/-- At `k = 1` the morphisms preserve the unit object: none sends the unit of the categories of
`Z/2` to the generator, although that is its own dual. -/
theorem not_exists_hom_monoidal_unit :
    ¬ ∃ F : SemistrictWithDuals.Hom
        (SemistrictWithDuals.monoidal (DeltaCategory (Multiplicative (ZMod 2)) Unit) inverseDuals)
        (SemistrictWithDuals.monoidal (DeltaCategory (Multiplicative (ZMod 2)) Unit) inverseDuals),
      SemistrictWithDuals.Hom.onObj F
          (DeltaCategory.of 1 : DeltaCategory (Multiplicative (ZMod 2)) Unit) =
        (DeltaCategory.of (Multiplicative.ofAdd 1) :
          DeltaCategory (Multiplicative (ZMod 2)) Unit) := by
  rintro ⟨F, hF⟩
  have h : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 :=
    congrArg (fun X : DeltaCategory (Multiplicative (ZMod 2)) Unit => X.as)
      (F.obj_one.symm.trans hF)
  exact absurd h (by decide)

/-- At `k = 2` the morphisms are braided: none carries the trivial braiding to `(m, n) ↦ m n` and
fixes the object `1`. -/
theorem not_exists_hom_braided :
    ¬ ∃ F : SemistrictWithDuals.Hom
        (letI := deltaBraiding (1 : Multiplicative ℤ →* Multiplicative ℤ →* Multiplicative ℤ);
          SemistrictWithDuals.braided (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))
            inverseDuals (isBraidedWithDuals_inverseDuals 1))
        (letI := deltaBraiding mulForm;
          SemistrictWithDuals.braided (DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ))
            inverseDuals (isBraidedWithDuals_inverseDuals mulForm)),
      SemistrictWithDuals.Hom.onObj F
          (DeltaCategory.of (Multiplicative.ofAdd 1) :
            DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ)) =
        (DeltaCategory.of (Multiplicative.ofAdd 1) :
          DeltaCategory (Multiplicative ℤ) (Multiplicative ℤ)) :=
  fun ⟨F, hF⟩ => not_exists_hom_trivialBraiding ⟨F, hF⟩

/-- The bicharacter of `Z/2` whose braiding is the sign of super vector spaces. -/
def signForm :
    Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) where
  toFun g :=
    { toFun h := Multiplicative.ofAdd (Multiplicative.toAdd g * Multiplicative.toAdd h)
      map_one' := congrArg Multiplicative.ofAdd (mul_zero _)
      map_mul' _ _ := congrArg Multiplicative.ofAdd (mul_add _ _ _) }
  map_one' := MonoidHom.ext fun _ => congrArg Multiplicative.ofAdd (zero_mul _)
  map_mul' _ _ := MonoidHom.ext fun _ => congrArg Multiplicative.ofAdd (add_mul _ _ _)

/-- The sign is symmetric. -/
theorem signForm_mul_swap : ∀ a b : Multiplicative (ZMod 2), signForm a b * signForm b a = 1 := by
  decide

/-- For `k ≥ 3` the morphisms are braided too: none carries the trivial symmetry of the lines
graded by `Z/2` to the sign and fixes the odd line. -/
theorem not_exists_hom_symmetric (k : ℕ) :
    ¬ ∃ F : SemistrictWithDuals.Hom
        (letI := deltaBraiding
            (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2) →* Multiplicative (ZMod 2));
          letI : SymmetricCategory (DeltaCategory (Multiplicative (ZMod 2))
              (Multiplicative (ZMod 2))) := { symmetry := fun _ _ => hom_ext (one_mul 1) };
          SemistrictWithDuals.symmetric k
            (DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) inverseDuals
            (isBraidedWithDuals_inverseDuals 1))
        (letI := deltaBraiding signForm;
          letI : SymmetricCategory (DeltaCategory (Multiplicative (ZMod 2))
              (Multiplicative (ZMod 2))) :=
            { symmetry := fun X Y => hom_ext (signForm_mul_swap X.as Y.as) };
          SemistrictWithDuals.symmetric k
            (DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) inverseDuals
            (isBraidedWithDuals_inverseDuals signForm)),
      SemistrictWithDuals.Hom.onObj F
          (DeltaCategory.of (Multiplicative.ofAdd 1) :
            DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) =
        (DeltaCategory.of (Multiplicative.ofAdd 1) :
          DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) := by
  rintro ⟨⟨F, hbr⟩, hF⟩
  let Z := DeltaCategory (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
  let x : Z := DeltaCategory.of (Multiplicative.ofAdd 1)
  have hx : F.obj x = x := hF
  have hid : (@BraidedCategory.braiding Z _ _ (deltaBraiding 1) x x).hom = 𝟙 (x ⊗ x) :=
    hom_ext rfl
  have h := (congrArg (fun f => scalar (F.map f)) hid).symm.trans (congrArg scalar (hbr x x))
  simp only [scalar_comp, scalar_eqToHom, mul_one, one_mul] at h
  have h₁ : (1 : Multiplicative (ZMod 2)) = signForm (F.obj x).as (F.obj x).as :=
    (congrArg scalar (F.toFunctor.map_id (x ⊗ x))).symm.trans h
  rw [hx] at h₁
  exact absurd h₁ (by decide)

end Morphisms

end CategoryTheory.SemistrictDualsSanity
