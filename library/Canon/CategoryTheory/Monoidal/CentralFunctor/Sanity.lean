import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.Lemmas.GradedLines.Rebraid
import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Tests for `CentralFunctor`

A central functor `F` from `B` to `C` has an underlying monoidal functor `F.functor` from `B`
to `C` and a central structure `F.σ X Y`, an isomorphism from `F X ⊗ Y` to `Y ⊗ F X`.  The
central structure is natural in both objects, at a tensor product in either variable it is the
composite of the central structures at the factors, and the underlying functor sends the
braiding of `X` and `X'` in `B` to the central structure of `X` at `F X'`.

Examples: the identity of the Drinfeld centre of `C` is a central functor from the centre to
`C`, whose central structure consists of the half-braidings; the identity of a braided category
is central, with the braiding as central structure, and so is every braided monoidal functor
between braided categories; the graded lines of a bicharacter `χ` are central over themselves
with the scalars `χ a b` as central structure.

What fails: between the graded lines of two bicharacters that differ on some degree, the
functor to the centre that keeps the degrees is monoidal but belongs to no central functor;
and the values of a central functor to a monoid, seen as a monoidal category with only
identity morphisms, lie in the centre of the monoid, so none is a transposition of the
symmetric group on three letters.

The source's notion, for tensor categories: a linear tensor functor followed by
`Center.ofBraided` is a central functor whose underlying functor is linear, and for the
finite-dimensional vector spaces the underlying functor is linear and exact.

Link: the library's `CategoryTheory.CentralFunctor` asks a functor to the centre to be braided
for the reverse of Mathlib's braiding of the centre; a functor to the centre belongs to a
central functor from `B` in the present sense exactly when it belongs to one in that sense from
`B` with the reverse braiding.
-/

namespace CategoryTheory.BraidedCategory.CentralFunctor

universe v₁ v₂ u₁ u₂

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Laws

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] (F : CentralFunctor B C)

/-- The functor to the centre of a central functor is braided monoidal, by its second field. -/
instance : F.toCenter.Braided :=
  F.braided

/-- The functor from `B` to `C` underlying a central functor: the functor to the centre
followed by the functor that forgets the half-braidings. -/
def functor : B ⥤ C :=
  F.toCenter ⋙ Center.forget C

/-- The functor underlying a central functor is monoidal. -/
noncomputable instance : F.functor.Monoidal :=
  inferInstanceAs (F.toCenter ⋙ Center.forget C).Monoidal

/-- The central structure of a central functor: the isomorphism from `F X ⊗ Y` to `Y ⊗ F X`
given by the half-braiding of the image of `X` in the centre. -/
def σ (X : B) (Y : C) : F.functor.obj X ⊗ Y ≅ Y ⊗ F.functor.obj X :=
  (F.toCenter.obj X).2.β Y

/-- The central structure is natural in the object of `C`. -/
theorem σ_naturality_right (X : B) {Y Y' : C} (g : Y ⟶ Y') :
    F.functor.obj X ◁ g ≫ (F.σ X Y').hom = (F.σ X Y).hom ≫ g ▷ F.functor.obj X :=
  (F.toCenter.obj X).2.naturality g

/-- The central structure is natural in the object of `B`. -/
theorem σ_naturality_left {X X' : B} (f : X ⟶ X') (Y : C) :
    F.functor.map f ▷ Y ≫ (F.σ X' Y).hom = (F.σ X Y).hom ≫ Y ◁ F.functor.map f :=
  (F.toCenter.map f).comm Y

/-- The central structure at a tensor product of objects of `C` is the composite of the
central structures at the two factors. -/
theorem σ_tensor_right (X : B) (Y Z : C) :
    (F.σ X (Y ⊗ Z)).hom = (α_ _ _ _).inv ≫ (F.σ X Y).hom ▷ Z ≫ (α_ _ _ _).hom ≫
      Y ◁ (F.σ X Z).hom ≫ (α_ _ _ _).inv :=
  (F.toCenter.obj X).2.monoidal Y Z

/-- The tensor comparison of the underlying functor is that of the functor to the centre. -/
theorem μ_functor (X X' : B) : μ F.functor X X' = (μ F.toCenter X X').f := by
  change μ (F.toCenter ⋙ Center.forget C) X X' = _
  rw [Functor.LaxMonoidal.comp_μ]
  exact Category.id_comp (μ F.toCenter X X').f

/-- The inverse tensor comparison of the underlying functor is that of the functor to the
centre. -/
theorem δ_functor (X X' : B) : δ F.functor X X' = (δ F.toCenter X X').f := by
  change δ (F.toCenter ⋙ Center.forget C) X X' = _
  rw [Functor.OplaxMonoidal.comp_δ]
  exact Category.comp_id (δ F.toCenter X X').f

/-- **Compatibility with the braiding of `B`.**  The underlying functor sends the braiding of
`X` and `X'` to the central structure of `X` at the image of `X'`, up to the tensor comparisons
of the functor. -/
theorem functor_map_braiding (X X' : B) :
    F.functor.map (β_ X X').hom =
      δ F.functor X X' ≫ (F.σ X (F.functor.obj X')).hom ≫ μ F.functor X' X := by
  rw [μ_functor, δ_functor]
  have h := congrArg Center.Hom.f (Functor.map_braiding F.toCenter X X')
  rw [Center.comp_f, Center.comp_f] at h
  exact h

/-- The central structure at a tensor product of objects of `B` is the composite of the
central structures of the two factors, up to the tensor comparison of the functor. -/
theorem σ_tensor_left (X X' : B) (Y : C) :
    μ F.functor X X' ▷ Y ≫ (F.σ (X ⊗ X') Y).hom =
      (α_ _ _ _).hom ≫ F.functor.obj X ◁ (F.σ X' Y).hom ≫ (α_ _ _ _).inv ≫
        (F.σ X Y).hom ▷ F.functor.obj X' ≫ (α_ _ _ _).hom ≫ Y ◁ μ F.functor X X' := by
  rw [μ_functor]
  have h := (μ F.toCenter X X').comm Y
  rw [Center.tensor_β] at h
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom] at h
  refine h.trans ?_
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- The underlying functor preserves the unit object up to isomorphism. -/
theorem nonempty_functor_obj_unit_iso : Nonempty (F.functor.obj (𝟙_ B) ≅ 𝟙_ C) :=
  ⟨(Functor.Monoidal.εIso F.functor).symm⟩

/-- The functor to the centre sends the braiding of `B` to the braiding of the centre, up to
its tensor comparisons. -/
theorem toCenter_map_braiding (X X' : B) :
    F.toCenter.map (β_ X X').hom =
      δ F.toCenter X X' ≫ (β_ (F.toCenter.obj X) (F.toCenter.obj X')).hom ≫
        μ F.toCenter X' X :=
  Functor.map_braiding F.toCenter X X'

/-- The image of the self-braiding of an object of `B` is conjugate, by an isomorphism of the
centre, to the self-braiding of its image. -/
theorem exists_iso_toCenter_map_braiding_eq (X : B) :
    ∃ e : F.toCenter.obj (X ⊗ X) ≅ F.toCenter.obj X ⊗ F.toCenter.obj X,
      F.toCenter.map (β_ X X).hom =
        e.hom ≫ (β_ (F.toCenter.obj X) (F.toCenter.obj X)).hom ≫ e.inv :=
  ⟨(Functor.Monoidal.μIso F.toCenter X X).symm, Functor.map_braiding F.toCenter X X⟩

end Laws

section Examples

variable (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C]

/-- The identity functor of the Drinfeld centre of `C`, as a central functor from the centre
to `C`. -/
noncomputable def ofCenter : CentralFunctor (Center C) C where
  toCenter := 𝟭 (Center C)

/-- The functor underlying `ofCenter C` forgets the half-braidings. -/
theorem ofCenter_functor : (ofCenter C).functor = Center.forget C :=
  rfl

/-- The central structure of `ofCenter C` at an object of the centre is its half-braiding. -/
theorem ofCenter_σ (Z : Center C) (Y : C) : (ofCenter C).σ Z Y = Z.2.β Y :=
  rfl

variable [BraidedCategory C]

/-- Mathlib's functor from a braided category to its centre, which takes the braidings as
half-braidings, is braided. -/
@[instance_reducible]
noncomputable def ofBraidedBraided : (Center.ofBraided C).Braided where
  braided X Y := Center.ext _ _
    (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by
      rw [Category.id_comp, Category.comp_id])

/-- The identity functor of a braided monoidal category `C`, as a central functor from `C` to
itself through Mathlib's `Center.ofBraided`. -/
noncomputable def ofBraided : CentralFunctor C C where
  toCenter := Center.ofBraided C
  braided := ofBraidedBraided C

/-- The functor underlying `ofBraided C` is the identity on objects. -/
theorem ofBraided_functor_obj (X : C) : (ofBraided C).functor.obj X = X :=
  rfl

/-- The functor underlying `ofBraided C` is the identity on morphisms. -/
theorem ofBraided_functor_map {X Y : C} (f : X ⟶ Y) : (ofBraided C).functor.map f = f :=
  rfl

/-- The central structure of `ofBraided C` is the braiding of `C`. -/
theorem ofBraided_σ (X Y : C) : (ofBraided C).σ X Y = β_ X Y :=
  rfl

variable {C} {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- A braided monoidal functor `G` between braided monoidal categories, as a central functor:
the composite of `G` with Mathlib's `Center.ofBraided`. -/
noncomputable def ofBraidedFunctor (G : B ⥤ C) [G.Braided] : CentralFunctor B C where
  toCenter := G ⋙ Center.ofBraided C
  braided := letI := ofBraidedBraided C; inferInstance

/-- The functor underlying `ofBraidedFunctor G` is `G` on objects. -/
theorem ofBraidedFunctor_functor_obj (G : B ⥤ C) [G.Braided] (X : B) :
    (ofBraidedFunctor G).functor.obj X = G.obj X :=
  rfl

/-- The central structure of `ofBraidedFunctor G` is the braiding of `C` at the values of
`G`. -/
theorem ofBraidedFunctor_σ (G : B ⥤ C) [G.Braided] (X : B) (Y : C) :
    (ofBraidedFunctor G).σ X Y = β_ (G.obj X) Y :=
  rfl

end Examples

section GradedLines

open GradedLines

variable {A : Type u₁} [AddCommMonoid A] {k : Type u₂} [CommRing k]

/-- The graded lines of a bicharacter `χ`, as a central functor to themselves: the line of
degree `a` with the half-braidings `χ a b`. -/
noncomputable def lines (χ : A →+ A →+ Additive kˣ) : CentralFunctor (Lines χ) (Lines χ) where
  toCenter := GradedLines.toCenter χ χ
  braided := toCenterBraided fun _ _ => rfl

/-- The central structure of `lines χ` at lines of degrees `a` and `b` is the scalar `χ a b`. -/
theorem scalar_lines_σ (χ : A →+ A →+ Additive kˣ) (X Y : Lines χ) :
    Lines.scalar ((lines χ).σ X Y).hom = braidUnit χ X.deg Y.deg :=
  rfl

/-- For the rational bicharacter `(a, b) ↦ 2 ^ (a * b)` on the integers, the central structure
at the lines of degrees `2` and `3` is the scalar `64`. -/
theorem scalar_lines_σ_two_three :
    Lines.scalar ((lines (intBichar ratTwo)).σ (Lines.of _ 2) (Lines.of _ 3)).hom = 64 := by
  rw [scalar_lines_σ, Lines.deg_of, Lines.deg_of, braidUnit_intBichar]
  norm_num

/-- **A monoidal functor to the centre that is not central.**  For two bicharacters that differ
on some degree `a`, the monoidal functor `GradedLines.toCenter χ χ'`, which keeps the degrees
and gives the line of degree `a` the half-braidings `χ' a b`, is not the functor to the centre
of any central functor: it sends the self-braiding `χ a a` to a scalar other than the
self-braiding `χ' a a` of the image. -/
theorem toCenter_ne_of_braidUnit_ne (χ χ' : A →+ A →+ Additive kˣ) (a : A)
    (h : braidUnit χ a a ≠ braidUnit χ' a a) (F : CentralFunctor (Lines χ) (Lines χ')) :
    F.toCenter ≠ GradedLines.toCenter χ χ' := by
  intro hF
  obtain ⟨e, he⟩ := F.exists_iso_toCenter_map_braiding_eq (Lines.of χ a)
  obtain ⟨T⟩ := F
  subst hF
  exact toCenter_map_braiding_ne (Lines.of χ a) h e he

/-- On the integers, the functor from the graded lines of `(a, b) ↦ 2 ^ (a * b)` to the centre
of the graded lines of the Koszul sign rule `(a, b) ↦ (-1) ^ (a * b)` that keeps the degrees is
monoidal, but it is not the functor to the centre of a central functor. -/
theorem toCenter_ratTwo_ratNegOne_ne
    (F : CentralFunctor (Lines (intBichar ratTwo)) (Lines (intBichar ratNegOne))) :
    F.toCenter ≠ GradedLines.toCenter (intBichar ratTwo) (intBichar ratNegOne) := by
  refine toCenter_ne_of_braidUnit_ne _ _ 1 (fun h => ?_) F
  have h1 := congrArg Units.val h
  simp only [braidUnit_intBichar, mul_one, zpow_one, ratTwo_val, ratNegOne_val] at h1
  norm_num at h1

end GradedLines

section Discrete

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]

/-- **Why the name.**  For a monoid `M`, seen as a monoidal category with only identity
morphisms, the values of the functor underlying a central functor to `M` commute with every
element of `M`: they lie in the centre of `M`. -/
theorem functor_obj_as_mul_comm {M : Type u₂} [Monoid M] (F : CentralFunctor B (Discrete M))
    (X : B) (y : M) : (F.functor.obj X).as * y = y * (F.functor.obj X).as :=
  Discrete.eq_of_hom (F.σ X ⟨y⟩).hom

/-- No central functor to the symmetric group on three letters takes a transposition as a
value. -/
theorem functor_obj_as_ne_swap (F : CentralFunctor B (Discrete (Equiv.Perm (Fin 3)))) (X : B) :
    (F.functor.obj X).as ≠ Equiv.swap 0 1 := by
  intro h
  have h1 := functor_obj_as_mul_comm F X (Equiv.swap 1 2)
  rw [h] at h1
  revert h1
  decide

end Discrete

section Tensor

open Limits

variable (k : Type u₂) [Field k]

/-- **The source's notion.**  A linear braided functor `G` between linear braided categories
gives a central functor whose underlying functor is additive and linear. -/
theorem linear_ofBraidedFunctor {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    [BraidedCategory B] [Preadditive B] [Linear k B] {C : Type u₂} [Category.{v₂} C]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    (G : B ⥤ C) [G.Braided] [G.Additive] [G.Linear k] :
    ∃ _ : (ofBraidedFunctor G).functor.Additive, (ofBraidedFunctor G).functor.Linear k :=
  have h : (ofBraidedFunctor G).functor.Additive := ⟨G.map_add⟩
  ⟨h, ⟨fun f r => G.map_smul r f⟩⟩

/-- For the tensor category of finite-dimensional vector spaces over `k` the central functor
`ofBraided` is a central functor of tensor categories: its underlying functor to the category is
linear over `k` and exact. -/
theorem linear_exact_ofBraided_fgModuleCat :
    (∃ _ : (ofBraided (FGModuleCat.{u₂} k)).functor.Additive,
        (ofBraided (FGModuleCat.{u₂} k)).functor.Linear k) ∧
      PreservesFiniteLimits (ofBraided (FGModuleCat.{u₂} k)).functor ∧
      PreservesFiniteColimits (ofBraided (FGModuleCat.{u₂} k)).functor := by
  have h : (ofBraided (FGModuleCat.{u₂} k)).functor.Additive := ⟨rfl⟩
  let e : 𝟭 (FGModuleCat.{u₂} k) ≅ (ofBraided (FGModuleCat.{u₂} k)).functor :=
    NatIso.ofComponents (fun X => Iso.refl X) fun f =>
      (Category.comp_id f).trans (Category.id_comp f).symm
  exact ⟨⟨h, ⟨fun _ _ => rfl⟩⟩, preservesFiniteLimits_of_natIso e,
    preservesFiniteColimits_of_natIso e⟩

/-- The graded lines of a bicharacter with values in a field: the underlying functor of the
central functor `lines χ` is linear. -/
theorem linear_lines {A : Type u₁} [AddCommMonoid A] (χ : A →+ A →+ Additive kˣ) :
    ∃ _ : (lines χ).functor.Additive, (lines χ).functor.Linear k :=
  have h : (lines χ).functor.Additive := ⟨rfl⟩
  ⟨h, ⟨fun _ _ => rfl⟩⟩

end Tensor

section Link

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- A braided monoidal functor is braided for the reverse braidings of its source and its
target. -/
@[instance_reducible]
def braidedReverse (T : B ⥤ D) [hT : T.Braided] :
    @Functor.Braided B _ _ (reverseBraiding B) D _ _ (reverseBraiding D) T :=
  @Functor.Braided.mk B _ _ (reverseBraiding B) D _ _ (reverseBraiding D) T hT.toMonoidal
    fun X Y => by
      change μ T X Y ≫ T.map (β_ Y X).inv = (β_ (T.obj Y) (T.obj X)).inv ≫ μ T Y X
      rw [Iso.eq_inv_comp, ← Functor.LaxBraided.braided_assoc, ← T.map_comp, Iso.hom_inv_id,
        T.map_id, Category.comp_id]

/-- A monoidal functor that is braided for the reverse braidings of its source and its target
is braided. -/
@[instance_reducible]
def braidedOfReverse (T : B ⥤ D)
    (hT : @Functor.Braided B _ _ (reverseBraiding B) D _ _ (reverseBraiding D) T) : T.Braided :=
  @Functor.Braided.mk B _ _ _ D _ _ _ T hT.toMonoidal fun X Y => by
    let _ := hT.toMonoidal
    have h : μ T Y X ≫ T.map (β_ X Y).inv = (β_ (T.obj X) (T.obj Y)).inv ≫ μ T X Y :=
      hT.braided Y X
    rw [← (Iso.eq_inv_comp _).1 h, Category.assoc, Category.assoc, ← T.map_comp,
      Iso.inv_hom_id, T.map_id, Category.comp_id]

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- **Link with `CategoryTheory.CentralFunctor`**, the central functors of the library in the
convention in which the centre carries the reverse of Mathlib's braiding.  A functor to the
centre of `C` belongs to a central functor from `B` in the sense of this file exactly when it
belongs to a central functor in that sense from `B` with the reverse braiding. -/
theorem exists_toCenter_eq_iff_exists_toFunctor_eq (T : B ⥤ Center C) :
    (∃ F : CentralFunctor B C, F.toCenter = T) ↔
      ∃ G : @_root_.CategoryTheory.CentralFunctor B _ _ (reverseBraiding B) C _ _,
        @_root_.CategoryTheory.CentralFunctor.toFunctor B _ _ (reverseBraiding B) C _ _ G = T := by
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨@_root_.CategoryTheory.CentralFunctor.mk B _ _ (reverseBraiding B) C _ _ F.toCenter
      (braidedReverse F.toCenter), rfl⟩
  · rintro ⟨⟨T', hT'⟩, rfl⟩
    exact ⟨{ toCenter := T', braided := braidedOfReverse T' hT' }, rfl⟩

end Link

end CategoryTheory.BraidedCategory.CentralFunctor
