import Canon.CategoryTheory.Bicategory.Biadjunction
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.PUnit
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic

/-!
# Tests for biadjoint pairs of 1-morphisms

A biadjoint structure is two pairs of 2-morphisms subject to four zig-zag identities; being
biadjoint is symmetric, holds for identities, composites and adjoint equivalences, and the
structure `Biadjoint f` that bundles the second 1-morphism is the same data.  In the bicategory
of categories a pair of functors that is adjoint on one side only is not biadjoint, and the zero
endofunctor of abelian groups is biadjoint to itself without being an equivalence.  In a
bicategory with two objects whose 1-morphisms are lines graded by `ℤ/4` over the field with five
elements, the lines of degrees `1` and `3` are biadjoint, with unit scalars that can be chosen.
-/

namespace CategoryTheory.Bicategory.BiadjunctionSanity

open CategoryTheory Bicategory Limits

universe w v u

section General

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The biadjoint structure with the two adjunctions exchanged: if `f` is biadjoint to `g`, then
`g` is biadjoint to `f`. -/
def symm {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) : Biadjunction g f :=
  ⟨h.rightAdj, h.leftAdj⟩

/-- Exchanging the two adjunctions twice gives the structure back. -/
theorem symm_symm {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) : symm (symm h) = h :=
  rfl

/-- Being biadjoint is a symmetric relation. -/
theorem nonempty_comm {f : a ⟶ b} {g : b ⟶ a} :
    Nonempty (Biadjunction f g) ↔ Nonempty (Biadjunction g f) :=
  ⟨fun ⟨h⟩ => ⟨symm h⟩, fun ⟨h⟩ => ⟨symm h⟩⟩

/-- `f` is biadjoint to `g` exactly when both adjunctions `g ⊣ f` and `f ⊣ g` exist. -/
theorem nonempty_iff {f : a ⟶ b} {g : b ⟶ a} :
    Nonempty (Biadjunction f g) ↔ Nonempty (g ⊣ f) ∧ Nonempty (f ⊣ g) :=
  ⟨fun ⟨h⟩ => ⟨⟨h.leftAdj⟩, ⟨h.rightAdj⟩⟩, fun ⟨⟨h₁⟩, ⟨h₂⟩⟩ => ⟨⟨h₁, h₂⟩⟩⟩

/-- The first zig-zag identity of the adjunction `g ⊣ f`: whiskering the unit with `g`, then
the counit with `g`, is the identity of `g` up to the unitors. -/
theorem leftAdj_zigzag_dual {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) :
    h.leftAdj.unit ▷ g ⊗≫ g ◁ h.leftAdj.counit = (λ_ g).hom ≫ (ρ_ g).inv :=
  h.leftAdj.left_triangle

/-- The second zig-zag identity of the adjunction `g ⊣ f`: whiskering the unit with `f`, then
the counit with `f`, is the identity of `f` up to the unitors. -/
theorem leftAdj_zigzag {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) :
    f ◁ h.leftAdj.unit ⊗≫ h.leftAdj.counit ▷ f = (ρ_ f).hom ≫ (λ_ f).inv :=
  h.leftAdj.right_triangle

/-- The first zig-zag identity of the adjunction `f ⊣ g`. -/
theorem rightAdj_zigzag {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) :
    h.rightAdj.unit ▷ f ⊗≫ f ◁ h.rightAdj.counit = (λ_ f).hom ≫ (ρ_ f).inv :=
  h.rightAdj.left_triangle

/-- The second zig-zag identity of the adjunction `f ⊣ g`. -/
theorem rightAdj_zigzag_dual {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) :
    g ◁ h.rightAdj.unit ⊗≫ h.rightAdj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv :=
  h.rightAdj.right_triangle

/-- A biadjoint structure is exactly two pairs of 2-morphisms, a unit `η : 𝟙 b ⟶ g ≫ f` with a
counit `ε : f ≫ g ⟶ 𝟙 a` and a unit `ε' : 𝟙 a ⟶ f ≫ g` with a counit `η' : g ≫ f ⟶ 𝟙 b`,
subject to the four zig-zag identities. -/
theorem nonempty_iff_exists {f : a ⟶ b} {g : b ⟶ a} :
    Nonempty (Biadjunction f g) ↔
      ∃ (η : 𝟙 b ⟶ g ≫ f) (ε : f ≫ g ⟶ 𝟙 a) (ε' : 𝟙 a ⟶ f ≫ g) (η' : g ≫ f ⟶ 𝟙 b),
        η ▷ g ⊗≫ g ◁ ε = (λ_ g).hom ≫ (ρ_ g).inv ∧
        f ◁ η ⊗≫ ε ▷ f = (ρ_ f).hom ≫ (λ_ f).inv ∧
        ε' ▷ f ⊗≫ f ◁ η' = (λ_ f).hom ≫ (ρ_ f).inv ∧
        g ◁ ε' ⊗≫ η' ▷ g = (ρ_ g).hom ≫ (λ_ g).inv :=
  ⟨fun ⟨h⟩ => ⟨h.leftAdj.unit, h.leftAdj.counit, h.rightAdj.unit, h.rightAdj.counit,
      h.leftAdj.left_triangle, h.leftAdj.right_triangle, h.rightAdj.left_triangle,
      h.rightAdj.right_triangle⟩,
    fun ⟨η, ε, ε', η', h₁, h₂, h₃, h₄⟩ => ⟨⟨⟨η, ε, h₁, h₂⟩, ⟨ε', η', h₃, h₄⟩⟩⟩⟩

/-- The identity 1-morphism is biadjoint to itself. -/
def id (a : B) : Biadjunction (𝟙 a) (𝟙 a) :=
  ⟨Adjunction.id a, Adjunction.id a⟩

/-- Biadjoint structures compose: if `f` is biadjoint to `g` and `f'` to `g'`, then `f ≫ f'` is
biadjoint to `g' ≫ g`. -/
def comp {f : a ⟶ b} {g : b ⟶ a} {f' : b ⟶ c} {g' : c ⟶ b} (h : Biadjunction f g)
    (h' : Biadjunction f' g') : Biadjunction (f ≫ f') (g' ≫ g) :=
  ⟨h'.leftAdj.comp h.leftAdj, h.rightAdj.comp h'.rightAdj⟩

/-- The two 1-morphisms of an adjoint equivalence are biadjoint: the unit and counit of the
equivalence give `hom ⊣ inv`, and their inverses give `inv ⊣ hom`. -/
noncomputable def ofEquivalence (e : a ≌ b) : Biadjunction e.hom e.inv where
  leftAdj :=
    { unit := e.counit.inv
      counit := e.unit.inv
      left_triangle := by
        rw [← rightZigzagIso_inv, e.right_triangle]
        rfl
      right_triangle := by
        rw [← leftZigzagIso_inv, e.left_triangle]
        rfl }
  rightAdj :=
    { unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := e.left_triangle_hom
      right_triangle := e.right_triangle_hom }

/-- A 1-morphism that is biadjoint to some 1-morphism is both a left and a right adjoint. -/
theorem isLeftAdjoint_and_isRightAdjoint {f : a ⟶ b} {g : b ⟶ a} (h : Biadjunction f g) :
    IsLeftAdjoint f ∧ IsRightAdjoint f :=
  ⟨IsLeftAdjoint.mk h.rightAdj, IsRightAdjoint.mk h.leftAdj⟩

end General

section CatExamples

/-- In the bicategory of categories a biadjoint structure is a pair of ordinary adjunctions
`G ⊣ F` and `F ⊣ G` between functors. -/
def catEquiv {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) (G : D ⥤ C) :
    Biadjunction F.toCatHom G.toCatHom ≃ (G ⊣ F) × (F ⊣ G) where
  toFun h := ⟨Adjunction.ofCat h.leftAdj, Adjunction.ofCat h.rightAdj⟩
  invFun p := ⟨p.1.toCat, p.2.toCat⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor picking the least element `0` of the ordered set `{0 < 1}` is left adjoint to
the functor to the one-object category. -/
def fromPUnitAdjStar : Functor.fromPUnit.{0, 0, 0} (0 : Fin 2) ⊣ Functor.star (Fin 2) :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => eqToHom (Subsingleton.elim _ _)
                naturality := fun _ _ _ => Subsingleton.elim _ _ }
      counit := { app := fun Y => homOfLE (Fin.zero_le Y)
                  naturality := fun _ _ _ => Subsingleton.elim _ _ }
      left_triangle := by ext; exact Subsingleton.elim _ _
      right_triangle := by ext; exact Subsingleton.elim _ _ }

/-- The same adjunction, in the bicategory of categories. -/
theorem nonempty_adjunction_fromPUnit_star :
    Nonempty ((Functor.fromPUnit.{0, 0, 0} (0 : Fin 2)).toCatHom ⊣
      (Functor.star (Fin 2)).toCatHom) :=
  ⟨fromPUnitAdjStar.toCat⟩

/-- The functor from `{0 < 1}` to the one-object category is not left adjoint to the functor
picking `0`, since `0` is not the greatest element. -/
theorem isEmpty_adjunction_star_fromPUnit :
    IsEmpty ((Functor.star (Fin 2)).toCatHom ⊣
      (Functor.fromPUnit.{0, 0, 0} (0 : Fin 2)).toCatHom) :=
  ⟨fun h =>
    have u : (1 : Fin 2) ⟶ (0 : Fin 2) := (Adjunction.ofCat h).unit.app (1 : Fin 2)
    absurd (leOfHom u) (by decide)⟩

/-- A pair that is adjoint on one side only is not biadjoint: the functor from `{0 < 1}` to the
one-object category has the functor picking `0` as a left adjoint, but is not biadjoint to
it. -/
theorem isEmpty_biadjunction_star_fromPUnit :
    IsEmpty (Biadjunction (Functor.star (Fin 2)).toCatHom
      (Functor.fromPUnit.{0, 0, 0} (0 : Fin 2)).toCatHom) :=
  ⟨fun h => isEmpty_adjunction_star_fromPUnit.false h.rightAdj⟩

/-- The same pair in the other order is not biadjoint either. -/
theorem isEmpty_biadjunction_fromPUnit_star :
    IsEmpty (Biadjunction (Functor.fromPUnit.{0, 0, 0} (0 : Fin 2)).toCatHom
      (Functor.star (Fin 2)).toCatHom) :=
  ⟨fun h => isEmpty_adjunction_star_fromPUnit.false h.leftAdj⟩

end CatExamples

section ZeroFunctor

/-- The endofunctor of the category of abelian groups that sends every group to the zero
group. -/
def zeroFunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  (Functor.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of PUnit.{1})

theorem isZero_punit : IsZero (AddCommGrpCat.of PUnit.{1}) :=
  AddCommGrpCat.isZero_of_subsingleton _

/-- The zero endofunctor is left adjoint to itself, because the zero group is both initial and
terminal. -/
noncomputable def zeroAdj : zeroFunctor ⊣ zeroFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun X => isZero_punit.from_ X
                naturality := fun _ _ _ => isZero_punit.eq_of_tgt _ _ }
      counit := { app := fun Y => isZero_punit.to_ Y
                  naturality := fun _ _ _ => isZero_punit.eq_of_src _ _ }
      left_triangle := by ext X : 2; exact isZero_punit.eq_of_src _ _
      right_triangle := by ext X : 2; exact isZero_punit.eq_of_tgt _ _ }

/-- The zero endofunctor of the category of abelian groups is biadjoint to itself. -/
noncomputable def biadjunctionZero : Biadjunction zeroFunctor.toCatHom zeroFunctor.toCatHom :=
  ⟨zeroAdj.toCat, zeroAdj.toCat⟩

/-- A biadjoint pair need not be an equivalence: the unit of the adjunction `f ⊣ g` of a
biadjoint structure need not be invertible.  For the zero endofunctor of abelian groups its
component at the group `ℤ` is the map to the zero group. -/
theorem exists_biadjunction_not_isIso_unit :
    ∃ (C D : Cat.{0, 1}) (f : C ⟶ D) (g : D ⟶ C) (h : Biadjunction f g),
      ¬ IsIso h.rightAdj.unit := by
  refine ⟨_, _, _, _, biadjunctionZero, fun hiso => ?_⟩
  let u : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of PUnit.{1} :=
    biadjunctionZero.rightAdj.unit.toNatTrans.app (AddCommGrpCat.of ℤ)
  let v : AddCommGrpCat.of PUnit.{1} ⟶ AddCommGrpCat.of ℤ :=
    (inv biadjunctionZero.rightAdj.unit).toNatTrans.app (AddCommGrpCat.of ℤ)
  have h1 : u ≫ v = 𝟙 (AddCommGrpCat.of ℤ) :=
    congrArg (fun η => η.toNatTrans.app (AddCommGrpCat.of ℤ))
      (IsIso.hom_inv_id biadjunctionZero.rightAdj.unit)
  have h2 : IsZero (AddCommGrpCat.of ℤ) := by
    rw [IsZero.iff_id_eq_zero, ← h1, isZero_punit.eq_of_src v 0, comp_zero]
  have h3 : Subsingleton ℤ := AddCommGrpCat.subsingleton_of_isZero h2
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)

end ZeroFunctor

section GradedLines

/-- The two objects of the example bicategory. -/
inductive Obj : Type
  | A
  | B

/-- A 1-morphism of the example bicategory, between any two objects: a one-dimensional vector
space over the field with five elements placed in a degree in `ℤ/4`. -/
@[ext]
structure Line : Type where
  /-- The degree. -/
  deg : ZMod 4

/-- A 2-morphism of the example bicategory: a scalar in the field with five elements, which is
zero unless the two lines have the same degree. -/
@[ext]
structure LineHom (f g : Line) : Type where
  /-- The scalar. -/
  val : ZMod 5
  eq_zero : f ≠ g → val = 0

/-- Lines and scalars form a category under multiplication of scalars. -/
instance : Category Line where
  Hom := LineHom
  id _ := ⟨1, fun h => absurd rfl h⟩
  comp {f g h} x y := ⟨x.val * y.val, fun hfh => by
    by_cases hfg : f = g
    · subst hfg
      rw [y.eq_zero hfh, mul_zero]
    · rw [x.eq_zero hfg, zero_mul]⟩
  id_comp x := LineHom.ext (one_mul x.val)
  comp_id x := LineHom.ext (mul_one x.val)
  assoc x y z := LineHom.ext (mul_assoc x.val y.val z.val)

/-- The 2-isomorphism with scalar `1` between equal lines. -/
def oneIso {f g : Line} (h : f = g) : f ≅ g where
  hom := ⟨1, fun h' => absurd h h'⟩
  inv := ⟨1, fun h' => absurd h.symm h'⟩
  hom_inv_id := LineHom.ext (mul_one 1)
  inv_hom_id := LineHom.ext (mul_one 1)

theorem eq_one_mul_mul_one (x : ZMod 5) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- Whiskering a scalar on the left with a line keeps the scalar. -/
def whiskerL (f : Line) {g h : Line} (η : g ⟶ h) : (⟨f.deg + g.deg⟩ : Line) ⟶ ⟨f.deg + h.deg⟩ :=
  LineHom.mk (LineHom.val η) fun hne => LineHom.eq_zero η fun e => hne (by rw [e])

/-- Whiskering a scalar on the right with a line keeps the scalar. -/
def whiskerR {f g : Line} (η : f ⟶ g) (h : Line) : (⟨f.deg + h.deg⟩ : Line) ⟶ ⟨g.deg + h.deg⟩ :=
  LineHom.mk (LineHom.val η) fun hne => LineHom.eq_zero η fun e => hne (by rw [e])

/-- The bicategory with two objects whose 1-morphisms are the graded lines, composed by adding
degrees, and whose 2-morphisms are scalars; whiskering keeps the scalar and all coherence
2-isomorphisms are the scalar `1`. -/
instance : Bicategory Obj where
  Hom _ _ := Line
  id _ := ⟨0⟩
  comp f g := ⟨f.deg + g.deg⟩
  whiskerLeft f _ _ η := whiskerL f η
  whiskerRight η h := whiskerR η h
  associator f g h := oneIso (Line.ext (add_assoc f.deg g.deg h.deg))
  leftUnitor f := oneIso (Line.ext (zero_add f.deg))
  rightUnitor f := oneIso (Line.ext (add_zero f.deg))
  whiskerLeft_id _ _ := rfl
  whiskerLeft_comp _ _ _ _ _ _ := rfl
  id_whiskerLeft η := LineHom.ext (eq_one_mul_mul_one (LineHom.val η))
  comp_whiskerLeft _ _ _ _ η := LineHom.ext (eq_one_mul_mul_one (LineHom.val η))
  id_whiskerRight _ _ := rfl
  comp_whiskerRight _ _ _ := rfl
  whiskerRight_id η := LineHom.ext (eq_one_mul_mul_one (LineHom.val η))
  whiskerRight_comp η _ _ := LineHom.ext (eq_one_mul_mul_one (LineHom.val η))
  whisker_assoc _ _ _ η _ := LineHom.ext (eq_one_mul_mul_one (LineHom.val η))
  whisker_exchange η θ := LineHom.ext (mul_comm (LineHom.val θ) (LineHom.val η))
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

variable {p q : Obj}

/-- The scalar of a 2-morphism of the example bicategory. -/
def scalar {f g : p ⟶ q} (η : f ⟶ g) : ZMod 5 :=
  LineHom.val (f := f) (g := g) η

/-- In the example bicategory the first zig-zag composite of a unit and a counit is the product
of their scalars. -/
theorem scalar_leftZigzag {f : p ⟶ q} {g : q ⟶ p} (η : 𝟙 p ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 q) :
    scalar (leftZigzag η ε) = scalar η * scalar ε := by
  unfold leftZigzag bicategoricalComp
  simp only [BicategoricalCoherence.assoc_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.comp_id]
  show scalar η * (1 * scalar ε) = scalar η * scalar ε
  rw [one_mul]

/-- In the example bicategory the second zig-zag composite of a unit and a counit is the product
of their scalars. -/
theorem scalar_rightZigzag {f : p ⟶ q} {g : q ⟶ p} (η : 𝟙 p ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 q) :
    scalar (rightZigzag η ε) = scalar η * scalar ε := by
  unfold rightZigzag bicategoricalComp
  simp only [BicategoricalCoherence.assoc'_iso, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, id_whiskerRight, Category.id_comp]
  show scalar η * (1 * scalar ε) = scalar η * scalar ε
  rw [one_mul]

/-- For 1-morphisms `f` and `g` of the example bicategory whose degrees add up to zero and
scalars `u` and `c` with `u * c = 1`, the adjunction `f ⊣ g` with unit `u` and counit `c`. -/
def adjOfScalars (f : p ⟶ q) (g : q ⟶ p) (hfg : Line.deg f + Line.deg g = 0) (u c : ZMod 5)
    (huc : u * c = 1) : f ⊣ g where
  unit := LineHom.mk u fun h => absurd (Line.ext hfg.symm) h
  counit := LineHom.mk c fun h => absurd (Line.ext ((add_comm _ _).trans hfg)) h
  left_triangle := LineHom.ext ((scalar_leftZigzag _ _).trans huc)
  right_triangle := LineHom.ext ((scalar_rightZigzag _ _).trans huc)

/-- The 1-morphism `F` of degree `1` from the first object to the second. -/
def F : Obj.A ⟶ Obj.B := Line.mk 1

/-- The 1-morphism `F̂` of degree `-1 = 3` from the second object back to the first. -/
def Fhat : Obj.B ⟶ Obj.A := Line.mk 3

/-- The biadjoint structure on `F` and `F̂` in which the unit of `F̂ ⊣ F` and the counit of
`F ⊣ F̂` are both the scalar `2`; the other two 2-morphisms are then `3 = 2⁻¹`. -/
def biadjunctionF : Biadjunction F Fhat where
  leftAdj := adjOfScalars Fhat F (by decide) 2 3 (by decide)
  rightAdj := adjOfScalars F Fhat (by decide) 3 2 (by decide)

/-- The four 2-morphisms of the chosen structure: `η = 2`, `ε = 3`, `ε̂ = 3`, `η̂ = 2`. -/
theorem scalar_biadjunctionF :
    scalar biadjunctionF.leftAdj.unit = 2 ∧ scalar biadjunctionF.leftAdj.counit = 3 ∧
      scalar biadjunctionF.rightAdj.unit = 3 ∧ scalar biadjunctionF.rightAdj.counit = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- In every biadjoint structure on `F` and `F̂` the zig-zag identities say that the counit of
each adjunction is the inverse scalar of its unit. -/
theorem scalar_unit_mul_counit (h : Biadjunction F Fhat) :
    scalar h.leftAdj.unit * scalar h.leftAdj.counit = 1 ∧
      scalar h.rightAdj.unit * scalar h.rightAdj.counit = 1 :=
  ⟨(scalar_leftZigzag _ _).symm.trans (congrArg scalar h.leftAdj.left_triangle),
    (scalar_leftZigzag _ _).symm.trans (congrArg scalar h.rightAdj.left_triangle)⟩

/-- A biadjoint structure is a choice: `F` and `F̂` carry another one, with all four scalars
equal to `1`, and it differs from the chosen one. -/
theorem exists_biadjunction_ne : ∃ h : Biadjunction F Fhat, h ≠ biadjunctionF :=
  ⟨⟨adjOfScalars Fhat F (by decide) 1 1 (by decide),
      adjOfScalars F Fhat (by decide) 1 1 (by decide)⟩,
    fun h => absurd (congrArg (fun x : Biadjunction F Fhat => scalar x.leftAdj.unit) h)
      (by decide)⟩

/-- The 1-morphism of degree `1` from the second object to the first. -/
def G : Obj.B ⟶ Obj.A := Line.mk 1

/-- `F` is not biadjoint to the 1-morphism of degree `1` in the opposite direction: the composite
has degree `2`, so every 2-morphism from an identity to it is zero, and the zig-zag identity
would read `0 = 1`. -/
theorem isEmpty_biadjunction_F_G : IsEmpty (Biadjunction F G) :=
  ⟨fun h => by
    have h1 : scalar h.rightAdj.unit * scalar h.rightAdj.counit = 1 :=
      (scalar_leftZigzag _ _).symm.trans (congrArg scalar h.rightAdj.left_triangle)
    have h0 : scalar h.rightAdj.unit = 0 :=
      LineHom.eq_zero h.rightAdj.unit fun e => absurd (congrArg Line.deg e) (by decide)
    rw [h0, zero_mul] at h1
    exact absurd h1 (by decide)⟩

end GradedLines

end CategoryTheory.Bicategory.BiadjunctionSanity
