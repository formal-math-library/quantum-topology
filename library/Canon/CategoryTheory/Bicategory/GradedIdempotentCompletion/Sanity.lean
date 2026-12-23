/-
Tests of the idempotent completion of a bicategory with grading shifts: its comparison
pseudofunctor, its grading shifts and its graded 2-homs.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.CategoryTheory.GradedMat.Linear
import Canon.Lemmas.CategoryTheory.KaroubiHomOfId
import Canon.Lemmas.Checks.LocalIdempotentCompletion
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests of the idempotent completion of a bicategory with grading shifts

The first three sections work in the idempotent completion `gradedIdempotentCompletion k B` of an
arbitrary bicategory `B` whose categories of 1-morphisms are preadditive, linear over `k` and
carry shifts.

* The comparison pseudofunctor is a bijection on objects, it is fully faithful on 2-morphisms,
  additive and linear, every 1-morphism of the completion is a retract of a 1-morphism of `B`,
  and functors from the 1-morphisms of the completion to a category in which idempotents split
  are the same as functors from the 1-morphisms of `B`.  It is universal among the pseudofunctors
  to bicategories in which idempotent 2-morphisms split.
* The grading shifts of the completion extend those of `B` along the comparison, and they are
  additive in the degree up to isomorphism.
* The case of the source: when `B` is a graded additive `k`-linear 2-category, with additive and
  linear composition that commutes with the grading shift, so is the completion; the bicategory
  of graded finite sets and rational matrices is one.  An extension of an additive and linear
  pseudofunctor to the completion is additive and linear.
* The graded 2-hom from `x` to `y` is the direct sum of its summands of degree `t`, and the
  summand of degree `t` is the module of 2-morphisms `x{t} ⟶ y`; between 1-morphisms `f` and `g`
  of `B` it is the module of 2-morphisms `f{t} ⟶ g` of `B`.

The last section works in the completion of the bicategory of graded finite sets and rational
matrices of degree zero, on one object.  Between the one-element sets of degrees `0` and `3`
there is no non-zero 2-morphism, and the graded 2-hom has dimension one and lies in degree `3`;
in the other direction it lies in degree `-3`.  The matrix with all entries `1 / 2` on a
two-element set is an idempotent; with it the two-element set is a 1-morphism of the completion
isomorphic to a one-element set, and its graded 2-hom to the one-element set has dimension one.
-/

namespace GradedIdempotentCompletionSanity

open CategoryTheory Bicategory Idempotents LocalIdempotentCompletion
open scoped Pseudofunctor.StrongTrans

universe w v u

section Components

variable (k : Type*) [Ring k] (B : Type u) [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The comparison pseudofunctor: the first component of the idempotent completion. -/
abbrev comparison : Pseudofunctor B (LocalIdempotentCompletion B) :=
  (gradedIdempotentCompletion k B).1

variable {B}

/-- The grading shift by `t` of the 1-morphisms from `a` to `b`: the second component of the
idempotent completion. -/
abbrev shift (a b : LocalIdempotentCompletion B) (t : ℤ) : (a ⟶ b) ⥤ (a ⟶ b) :=
  (gradedIdempotentCompletion k B).2.1 a b t

/-- The graded 2-hom from `x` to `y`: the third component of the idempotent completion. -/
abbrev gradedHom {a b : LocalIdempotentCompletion B} (x y : a ⟶ b) : ModuleCat.{w} k :=
  (gradedIdempotentCompletion k B).2.2 x y

end Components

section Comparison

variable (k : Type*) [Ring k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, HasShift (a ⟶ b) ℤ] {a b c : B}

/-- The objects of the idempotent completion are the objects of `B`. -/
theorem comparison_obj_bijective : Function.Bijective (comparison k B).obj :=
  Function.bijective_id

/-- The comparison pseudofunctor takes an object to itself. -/
theorem comparison_obj_as (a : B) : ((comparison k B).obj a).as = a :=
  rfl

/-- The comparison pseudofunctor takes a 1-morphism `f` to the pair with 1-morphism `f`. -/
theorem comparison_map_X (f : a ⟶ b) : ((comparison k B).map f).X = f :=
  rfl

/-- The comparison pseudofunctor takes a 1-morphism `f` to the pair with idempotent `𝟙 f`. -/
theorem comparison_map_p (f : a ⟶ b) : ((comparison k B).map f).p = 𝟙 f :=
  rfl

/-- The comparison pseudofunctor takes a 2-morphism to itself. -/
theorem comparison_map₂_f {f g : a ⟶ b} (η : f ⟶ g) : ((comparison k B).map₂ η).f = η :=
  rfl

/-- The comparison pseudofunctor is fully faithful on 2-morphisms. -/
theorem comparison_map₂_bijective (f g : a ⟶ b) :
    Function.Bijective fun η : f ⟶ g => (comparison k B).map₂ η :=
  ⟨fun _ _ h => congrArg Karoubi.Hom.f h, fun φ => ⟨φ.f, Karoubi.Hom.ext rfl⟩⟩

/-- The comparison pseudofunctor preserves the identity 1-morphisms: the structure isomorphism
is the identity 2-morphism of `B`. -/
theorem comparison_mapId_hom_f (a : B) : ((comparison k B).mapId a).hom.f = 𝟙 (𝟙 a) :=
  rfl

/-- The comparison pseudofunctor preserves the composition of 1-morphisms: the structure
isomorphism is the identity 2-morphism of `B`. -/
theorem comparison_mapComp_hom_f (f : a ⟶ b) (g : b ⟶ c) :
    ((comparison k B).mapComp f g).hom.f = 𝟙 (f ≫ g) :=
  rfl

/-- The inverse of the structure isomorphism for a composite is the identity 2-morphism of
`B`. -/
theorem comparison_mapComp_inv_f (f : a ⟶ b) (g : b ⟶ c) :
    ((comparison k B).mapComp f g).inv.f = 𝟙 (f ≫ g) :=
  rfl

/-- The composite in the completion of the images of `f` and `g` is the pair of `f ≫ g` and its
identity: composition in the completion extends that of `B`. -/
theorem comparison_map_comp_X_p (f : a ⟶ b) (g : b ⟶ c) :
    ((comparison k B).map f ≫ (comparison k B).map g).X = f ≫ g ∧
      ((comparison k B).map f ≫ (comparison k B).map g).p = 𝟙 (f ≫ g) :=
  ⟨rfl, hcomp₂_id f g⟩

/-- Every 1-morphism `x = (f, e)` of the completion is a retract of the image of `f`, and the
composite through it is the image of the idempotent `e`: the comparison makes `e` split. -/
theorem exists_retract (x : (comparison k B).obj a ⟶ (comparison k B).obj b) :
    ∃ (i : x ⟶ (comparison k B).map x.X) (r : (comparison k B).map x.X ⟶ x),
      i ≫ r = 𝟙 x ∧ r ≫ i = (comparison k B).map₂ x.p :=
  ⟨⟨x.p, by
      change x.p ≫ x.p ≫ 𝟙 x.X = x.p
      rw [Category.comp_id, x.idem]⟩,
    ⟨x.p, by
      change 𝟙 x.X ≫ x.p ≫ x.p = x.p
      rw [Category.id_comp, x.idem]⟩, Karoubi.Hom.ext x.idem, Karoubi.Hom.ext x.idem⟩

/-- Idempotent 2-morphisms of the completion split. -/
theorem isIdempotentComplete_hom (a b : B) :
    IsIdempotentComplete ((comparison k B).obj a ⟶ (comparison k B).obj b) :=
  inferInstance

/-- The comparison is universal among functors to categories in which idempotents split:
restriction along it is an equivalence from the functors on the 1-morphisms of the completion to
the functors on the 1-morphisms of `B`. -/
theorem whiskeringLeft_mapFunctor_isEquivalence (a b : B) (D : Type*) [Category D]
    [IsIdempotentComplete D] :
    ((Functor.whiskeringLeft (a ⟶ b) ((comparison k B).obj a ⟶ (comparison k B).obj b) D).obj
      ((comparison k B).mapFunctor a b)).IsEquivalence :=
  inferInstanceAs ((Functor.whiskeringLeft (a ⟶ b) (Karoubi (a ⟶ b)) D).obj
    (toKaroubi (a ⟶ b))).IsEquivalence

/-- The universal property of the comparison, existence: every pseudofunctor to a bicategory in
which idempotent 2-morphisms split extends to the completion, up to an equivalence. -/
theorem exists_extension {D : Type*} [Bicategory D] [∀ a b : D, IsIdempotentComplete (a ⟶ b)]
    (F : Pseudofunctor B D) :
    ∃ (G : Pseudofunctor (LocalIdempotentCompletion B) D) (θ : (comparison k B).comp G ⟶ F),
      ∀ a, ∃ e : G.obj ((comparison k B).obj a) ≌ F.obj a, e.hom = θ.app a :=
  Checks.LocalIdempotentCompletion.exists_extension F

/-- The universal property of the comparison, uniqueness: a strong transformation between the
restrictions of two pseudofunctors on the completion comes from exactly one transformation between
the pseudofunctors, so that any two extensions are equivalent. -/
theorem existsUnique_restrict_eq {D : Type*} [Bicategory D]
    {G G' : Pseudofunctor (LocalIdempotentCompletion B) D}
    (η : (comparison k B).comp G ⟶ (comparison k B).comp G') :
    ∃! θ : G ⟶ G', Checks.LocalIdempotentCompletion.restrict θ = η :=
  Checks.LocalIdempotentCompletion.existsUnique_restrict_eq η

/-- An extension to the completion of an additive and linear pseudofunctor is additive and
linear: its values at 2-morphisms of the completion are fixed by those at 2-morphisms of `B`. -/
theorem map₂_smul_add {D : Type*} [Bicategory D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] (G : Pseudofunctor (LocalIdempotentCompletion B) D)
    (hG : ∀ {f g : a ⟶ b} (r : k) (η θ : f ⟶ g), G.map₂ ((comparison k B).map₂ (r • η + θ)) =
      r • G.map₂ ((comparison k B).map₂ η) + G.map₂ ((comparison k B).map₂ θ))
    {x y : (comparison k B).obj a ⟶ (comparison k B).obj b} (r : k) (φ ψ : x ⟶ y) :
    G.map₂ (r • φ + ψ) = r • G.map₂ φ + G.map₂ ψ := by
  obtain ⟨i, r', h⟩ : ∃ (i : x ⟶ (comparison k B).map x.X) (r' : (comparison k B).map y.X ⟶ y),
      ∀ χ : x ⟶ y, i ≫ (comparison k B).map₂ χ.f ≫ r' = χ :=
    ⟨x.decompId_i, y.decompId_p, fun χ => Karoubi.Hom.ext (by
      change x.p ≫ χ.f ≫ y.p = χ.f
      rw [Karoubi.comp_p, Karoubi.p_comp])⟩
  have hG' (χ : x ⟶ y) :
      G.map₂ χ = G.map₂ i ≫ G.map₂ ((comparison k B).map₂ χ.f) ≫ G.map₂ r' :=
    (congrArg G.map₂ (h χ).symm).trans ((G.map₂_comp i _).trans
      (congrArg (G.map₂ i ≫ ·) (G.map₂_comp _ r')))
  rw [hG' (r • φ + ψ), hG' φ, hG' ψ, ← Linear.comp_smul, ← Preadditive.comp_add,
    ← Linear.smul_comp, ← Preadditive.add_comp]
  exact congrArg (fun t => G.map₂ i ≫ t ≫ G.map₂ r') (hG r φ.f ψ.f)

/-- The comparison pseudofunctor is additive on 2-morphisms. -/
theorem comparison_map₂_add {f g : a ⟶ b} (η θ : f ⟶ g) :
    (comparison k B).map₂ (η + θ) = (comparison k B).map₂ η + (comparison k B).map₂ θ :=
  rfl

/-- The comparison pseudofunctor is linear on 2-morphisms. -/
theorem comparison_map₂_smul {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    (comparison k B).map₂ (r • η) = r • (comparison k B).map₂ η :=
  rfl

/-- The sum of two 2-morphisms of the completion is the sum of the 2-morphisms of `B`. -/
theorem hom_add_f {x y : (comparison k B).obj a ⟶ (comparison k B).obj b} (φ ψ : x ⟶ y) :
    (φ + ψ).f = φ.f + ψ.f :=
  rfl

/-- A scalar multiplies the underlying 2-morphism of `B`. -/
theorem hom_smul_f {x y : (comparison k B).obj a ⟶ (comparison k B).obj b} (r : k)
    (φ : x ⟶ y) : (r • φ).f = r • φ.f :=
  rfl

/-- The categories of 1-morphisms of the completion have finite direct sums when those of `B`
have. -/
theorem hasFiniteBiproducts_hom [∀ a b : B, Limits.HasFiniteBiproducts (a ⟶ b)] (a b : B) :
    Limits.HasFiniteBiproducts ((comparison k B).obj a ⟶ (comparison k B).obj b) :=
  inferInstanceAs (Limits.HasFiniteBiproducts (Karoubi (a ⟶ b)))

end Comparison

section Shift

variable (k : Type*) [Ring k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- The shift of `(f, e)` has the 1-morphism `f{t}`. -/
theorem shift_obj_X {a b : LocalIdempotentCompletion B} (t : ℤ) (x : a ⟶ b) :
    ((shift k a b t).obj x).X = x.X⟦t⟧ :=
  rfl

/-- The shift of `(f, e)` has the idempotent `e{t}`. -/
theorem shift_obj_p {a b : LocalIdempotentCompletion B} (t : ℤ) (x : a ⟶ b) :
    ((shift k a b t).obj x).p = x.p⟦t⟧' :=
  rfl

/-- The shift of a 2-morphism of the completion is the shift of the 2-morphism of `B`. -/
theorem shift_map_f {a b : LocalIdempotentCompletion B} (t : ℤ) {x y : a ⟶ b} (φ : x ⟶ y) :
    ((shift k a b t).map φ).f = φ.f⟦t⟧' :=
  rfl

/-- The shift of the completion is the extension of the shift of `B` to the Karoubi
envelope. -/
theorem shift_eq_functorExtension₂ (a b : LocalIdempotentCompletion B) (t : ℤ) :
    shift k a b t =
      (functorExtension₂ (a.as ⟶ b.as) (a.as ⟶ b.as)).obj
        (CategoryTheory.shiftFunctor (a.as ⟶ b.as) t) :=
  rfl

/-- The shift of the image of a 1-morphism `f` of `B` is the image of `f{t}`. -/
theorem shift_obj_comparison_map {a b : B} (t : ℤ) (f : a ⟶ b) :
    (shift k ((comparison k B).obj a) ((comparison k B).obj b) t).obj ((comparison k B).map f) =
      (comparison k B).map (f⟦t⟧) :=
  Karoubi.ext rfl (by
    change (CategoryTheory.shiftFunctor (a ⟶ b) t).map (𝟙 f) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 (f⟦t⟧)
    simp)

/-- The shifts of the completion extend the shifts of `B` along the comparison. -/
theorem nonempty_mapFunctor_comp_shift_iso {a b : B} (t : ℤ) :
    Nonempty ((comparison k B).mapFunctor a b ⋙
        shift k ((comparison k B).obj a) ((comparison k B).obj b) t ≅
      CategoryTheory.shiftFunctor (a ⟶ b) t ⋙ (comparison k B).mapFunctor a b) :=
  ⟨(functorExtension₁CompWhiskeringLeftToKaroubiIso (a ⟶ b) (a ⟶ b)).app _⟩

/-- The shift by `0` of the completion is isomorphic to the identity. -/
theorem nonempty_shift_zero_iso (a b : LocalIdempotentCompletion B) :
    Nonempty (shift k a b 0 ≅ 𝟭 (a ⟶ b)) :=
  ⟨(functorExtension₁ (a.as ⟶ b.as) (a.as ⟶ b.as)).mapIso
      (Functor.isoWhiskerRight (shiftFunctorZero (a.as ⟶ b.as) ℤ) (toKaroubi (a.as ⟶ b.as)) ≪≫
        Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm) ≪≫
    (karoubiUniversal₁ (a.as ⟶ b.as) (a.as ⟶ b.as)).counitIso.app (𝟭 _)⟩

/-- The shift by `s + t` of the completion is isomorphic to the shift by `s` followed by the
shift by `t`. -/
theorem nonempty_shift_add_iso (a b : LocalIdempotentCompletion B) (s t : ℤ) :
    Nonempty (shift k a b (s + t) ≅ shift k a b s ⋙ shift k a b t) :=
  ⟨(functorExtension₁ (a.as ⟶ b.as) (a.as ⟶ b.as)).mapIso
      (Functor.isoWhiskerRight (shiftFunctorAdd (a.as ⟶ b.as) s t) (toKaroubi (a.as ⟶ b.as)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (CategoryTheory.shiftFunctor (a.as ⟶ b.as) s)
          ((functorExtension₁CompWhiskeringLeftToKaroubiIso (a.as ⟶ b.as) (a.as ⟶ b.as)).app
            (CategoryTheory.shiftFunctor (a.as ⟶ b.as) t ⋙ toKaroubi (a.as ⟶ b.as))).symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    functorExtension₁Comp _ _ _ _ _⟩

/-- Between the images of 1-morphisms `f` and `g` of `B`, the 2-morphisms of the completion from
the shift of `f` are the 2-morphisms `f{t} ⟶ g` of `B`. -/
theorem hom_shift_comparison_bijective {a b : B} (f g : a ⟶ b) (t : ℤ) :
    Function.Bijective
      fun φ : (shift k ((comparison k B).obj a) ((comparison k B).obj b) t).obj
        ((comparison k B).map f) ⟶ (comparison k B).map g => (φ.f : f⟦t⟧ ⟶ g) :=
  ⟨fun _ _ h => Karoubi.Hom.ext h, fun η =>
    ⟨Karoubi.homOfId ((CategoryTheory.shiftFunctor (a ⟶ b) t).map_id f) rfl η, rfl⟩⟩

end Shift

/-- Two objects of a Karoubi envelope are isomorphic when an isomorphism `σ` of the underlying
objects carries one idempotent to the other; the isomorphism is the idempotent followed by
`σ`. -/
theorem exists_iso_of_comp_eq {C : Type*} [Category C] {P Q : Karoubi C} (σ : P.X ≅ Q.X)
    (h : P.p ≫ σ.hom = σ.hom ≫ Q.p) : ∃ e : P ≅ Q, e.hom.f = P.p ≫ σ.hom := by
  have h' : Q.p ≫ σ.inv = σ.inv ≫ P.p := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨{
    hom := ⟨P.p ≫ σ.hom, ?_⟩
    inv := ⟨Q.p ≫ σ.inv, ?_⟩
    hom_inv_id := Karoubi.Hom.ext ?_
    inv_hom_id := Karoubi.Hom.ext ?_ }, rfl⟩
  · rw [Category.assoc, ← h, P.idem_assoc, P.idem_assoc]
  · rw [Category.assoc, ← h', Q.idem_assoc, Q.idem_assoc]
  · change (P.p ≫ σ.hom) ≫ Q.p ≫ σ.inv = P.p
    rw [h', Category.assoc, Iso.hom_inv_id_assoc, P.idem]
  · change (Q.p ≫ σ.inv) ≫ P.p ≫ σ.hom = Q.p
    rw [h, Category.assoc, Iso.inv_hom_id_assoc, Q.idem]

/-- The horizontal composite of two 2-morphisms of the completion is that of `B`. -/
theorem hcomp₂_f {B : Type u} [Bicategory.{w, v} B] {a b c : LocalIdempotentCompletion B}
    {x x' : a ⟶ b} {y y' : b ⟶ c} (φ : x ⟶ x') (ψ : y ⟶ y') :
    (hcomp₂ φ ψ).f = hcomp₂ φ.f ψ.f := by
  change hcomp₂ φ.f y.p ≫ hcomp₂ x'.p ψ.f = hcomp₂ φ.f ψ.f
  rw [hcomp₂_comp_hcomp₂, Karoubi.comp_p, Karoubi.p_comp]

/-- A graded additive `k`-linear 2-category, as the source defines it, with the auto-equivalence
`S a b` of the category of 1-morphisms from `a` to `b` for its grading: the categories of
1-morphisms have finite direct sums, the auto-equivalences are additive and linear, and the
composition of 1-morphisms is additive and linear in each variable and commutes with the
auto-equivalences in each variable, up to natural isomorphism. -/
structure IsGradedLinear (k : Type*) [Ring k] (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    (S : ∀ a b : B, (a ⟶ b) ⥤ (a ⟶ b)) : Prop extends LocallyPreadditive B where
  /-- The 1-morphisms have finite direct sums. -/
  hasFiniteBiproducts (a b : B) : Limits.HasFiniteBiproducts (a ⟶ b)
  /-- The grading is by an auto-equivalence. -/
  isEquivalence (a b : B) : (S a b).IsEquivalence
  /-- The auto-equivalence is additive. -/
  map_add {a b : B} {f g : a ⟶ b} (η θ : f ⟶ g) :
    (S a b).map (η + θ) = (S a b).map η + (S a b).map θ
  /-- The auto-equivalence is linear. -/
  map_smul {a b : B} {f g : a ⟶ b} (r : k) (η : f ⟶ g) :
    (S a b).map (r • η) = r • (S a b).map η
  /-- The composition is linear in the second 1-morphism. -/
  whiskerLeft_smul {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h) :
    f ◁ (r • η) = r • (f ◁ η)
  /-- The composition is linear in the first 1-morphism. -/
  smul_whiskerRight {a b c : B} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c) :
    (r • η) ▷ h = r • (η ▷ h)
  /-- The composition commutes with the grading in the first 1-morphism. -/
  exists_shift_comp_iso (a b c : B) :
    ∃ σ : ∀ (f : a ⟶ b) (g : b ⟶ c), (S a b).obj f ≫ g ≅ (S a c).obj (f ≫ g),
      ∀ {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g'),
        hcomp₂ ((S a b).map η) θ ≫ (σ f' g').hom = (σ f g).hom ≫ (S a c).map (hcomp₂ η θ)
  /-- The composition commutes with the grading in the second 1-morphism. -/
  exists_comp_shift_iso (a b c : B) :
    ∃ σ : ∀ (f : a ⟶ b) (g : b ⟶ c), f ≫ (S b c).obj g ≅ (S a c).obj (f ≫ g),
      ∀ {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g'),
        hcomp₂ η ((S b c).map θ) ≫ (σ f' g').hom = (σ f g).hom ≫ (S a c).map (hcomp₂ η θ)

/-! The completion of a graded additive `k`-linear bicategory is again one: when whiskering in
`B` is additive and linear, and its shifts are additive, linear and commute with the composition
of 1-morphisms, the same holds in the completion. -/

section GradedLinear

variable (k : Type*) [Ring k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- If whiskering is additive in `B`, whiskering on the left is additive in the completion. -/
theorem whiskerLeft_add [LocallyPreadditive B] {a b c : LocalIdempotentCompletion B} (x : a ⟶ b)
    {y y' : b ⟶ c} (φ ψ : y ⟶ y') : x ◁ (φ + ψ) = x ◁ φ + x ◁ ψ :=
  Karoubi.Hom.ext (by
    change hcomp₂ x.p (φ.f + ψ.f) = hcomp₂ x.p φ.f + hcomp₂ x.p ψ.f
    simp only [hcomp₂, LocallyPreadditive.whiskerLeft_add, Preadditive.comp_add])

/-- If whiskering is additive in `B`, whiskering on the right is additive in the completion. -/
theorem add_whiskerRight [LocallyPreadditive B] {a b c : LocalIdempotentCompletion B}
    {x x' : a ⟶ b} (φ ψ : x ⟶ x') (y : b ⟶ c) : (φ + ψ) ▷ y = φ ▷ y + ψ ▷ y :=
  Karoubi.Hom.ext (by
    change hcomp₂ (φ.f + ψ.f) y.p = hcomp₂ φ.f y.p + hcomp₂ ψ.f y.p
    simp only [hcomp₂, LocallyPreadditive.add_whiskerRight, Preadditive.add_comp])

/-- If whiskering is linear in `B`, whiskering on the left is linear in the completion. -/
theorem whiskerLeft_smul
    (hB : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : k) (η : g ⟶ h),
      f ◁ (r • η) = r • (f ◁ η))
    {a b c : LocalIdempotentCompletion B} (x : a ⟶ b) {y y' : b ⟶ c} (r : k) (φ : y ⟶ y') :
    x ◁ (r • φ) = r • (x ◁ φ) :=
  Karoubi.Hom.ext (by
    change hcomp₂ x.p (r • φ.f) = r • hcomp₂ x.p φ.f
    simp only [hcomp₂, hB, Linear.comp_smul])

/-- If whiskering is linear in `B`, whiskering on the right is linear in the completion. -/
theorem smul_whiskerRight
    (hB : ∀ {a b c : B} {f g : a ⟶ b} (r : k) (η : f ⟶ g) (h : b ⟶ c),
      (r • η) ▷ h = r • (η ▷ h))
    {a b c : LocalIdempotentCompletion B} {x x' : a ⟶ b} (r : k) (φ : x ⟶ x') (y : b ⟶ c) :
    (r • φ) ▷ y = r • (φ ▷ y) :=
  Karoubi.Hom.ext (by
    change hcomp₂ (r • φ.f) y.p = r • hcomp₂ φ.f y.p
    simp only [hcomp₂, hB, Linear.smul_comp])

variable [∀ a b : B, HasShift (a ⟶ b) ℤ]

/-- If the shifts of `B` are additive, so are those of the completion. -/
theorem shift_map_add
    [∀ (a b : B) (t : ℤ), (CategoryTheory.shiftFunctor (a ⟶ b) t).Additive]
    {a b : LocalIdempotentCompletion B} (t : ℤ) {x y : a ⟶ b} (φ ψ : x ⟶ y) :
    (shift k a b t).map (φ + ψ) = (shift k a b t).map φ + (shift k a b t).map ψ :=
  Karoubi.Hom.ext (by
    change (φ.f + ψ.f)⟦t⟧' = φ.f⟦t⟧' + ψ.f⟦t⟧'
    exact Functor.map_add _)

/-- If the shifts of `B` are linear, so are those of the completion. -/
theorem shift_map_smul
    [∀ (a b : B) (t : ℤ), (CategoryTheory.shiftFunctor (a ⟶ b) t).Linear k]
    {a b : LocalIdempotentCompletion B} (t : ℤ) {x y : a ⟶ b} (r : k) (φ : x ⟶ y) :
    (shift k a b t).map (r • φ) = r • (shift k a b t).map φ :=
  Karoubi.Hom.ext (by
    change (r • φ.f)⟦t⟧' = r • φ.f⟦t⟧'
    exact Functor.map_smul _ _ _)

/-- If the shift of `B` commutes with the composition of 1-morphisms by isomorphisms
`f{t} g ≅ (f g){t}` natural in `f` and `g`, so does the shift of the completion: there is an
isomorphism whose 2-morphism of `B` is that of `B` composed with the idempotents. -/
theorem exists_shift_comp_iso (t : ℤ) {a b c : LocalIdempotentCompletion B}
    (σ : ∀ (f : a.as ⟶ b.as) (g : b.as ⟶ c.as), f⟦t⟧ ≫ g ≅ (f ≫ g)⟦t⟧)
    (hσ : ∀ {f f' : a.as ⟶ b.as} {g g' : b.as ⟶ c.as} (η : f ⟶ f') (θ : g ⟶ g'),
      hcomp₂ (η⟦t⟧' ) θ ≫ (σ f' g').hom = (σ f g).hom ≫ (hcomp₂ η θ)⟦t⟧' )
    (x : a ⟶ b) (y : b ⟶ c) :
    ∃ e : (shift k a b t).obj x ≫ y ≅ (shift k a c t).obj (x ≫ y),
      e.hom.f = hcomp₂ (x.p⟦t⟧' ) y.p ≫ (σ x.X y.X).hom :=
  exists_iso_of_comp_eq (P := (shift k a b t).obj x ≫ y) (Q := (shift k a c t).obj (x ≫ y))
    (σ x.X y.X) (hσ x.p y.p)

/-- If the shift of `B` commutes with the composition of 1-morphisms by isomorphisms
`f g{t} ≅ (f g){t}` natural in `f` and `g`, so does the shift of the completion. -/
theorem exists_comp_shift_iso (t : ℤ) {a b c : LocalIdempotentCompletion B}
    (σ : ∀ (f : a.as ⟶ b.as) (g : b.as ⟶ c.as), f ≫ g⟦t⟧ ≅ (f ≫ g)⟦t⟧)
    (hσ : ∀ {f f' : a.as ⟶ b.as} {g g' : b.as ⟶ c.as} (η : f ⟶ f') (θ : g ⟶ g'),
      hcomp₂ η (θ⟦t⟧' ) ≫ (σ f' g').hom = (σ f g).hom ≫ (hcomp₂ η θ)⟦t⟧' )
    (x : a ⟶ b) (y : b ⟶ c) :
    ∃ e : x ≫ (shift k b c t).obj y ≅ (shift k a c t).obj (x ≫ y),
      e.hom.f = hcomp₂ x.p (y.p⟦t⟧' ) ≫ (σ x.X y.X).hom :=
  exists_iso_of_comp_eq (P := x ≫ (shift k b c t).obj y) (Q := (shift k a c t).obj (x ≫ y))
    (σ x.X y.X) (hσ x.p y.p)

/-- The grading shifts of the completion are auto-equivalences. -/
theorem isEquivalence_shift (a b : LocalIdempotentCompletion B) (t : ℤ) :
    (shift k a b t).IsEquivalence := by
  obtain ⟨z⟩ := nonempty_shift_zero_iso k a b
  obtain ⟨e⟩ := nonempty_shift_add_iso k a b t (-t)
  obtain ⟨e'⟩ := nonempty_shift_add_iso k a b (-t) t
  exact (CategoryTheory.Equivalence.mk (shift k a b t) (shift k a b (-t))
    (z.symm ≪≫ eqToIso (by rw [add_neg_cancel]) ≪≫ e)
    (e'.symm ≪≫ eqToIso (by rw [neg_add_cancel]) ≪≫ z)).isEquivalence_functor

/-- The case of the source: the idempotent completion of a graded additive `k`-linear 2-category,
with its grading shift, is a graded additive `k`-linear 2-category. -/
theorem isGradedLinear_completion
    (hB : IsGradedLinear k B fun a b => CategoryTheory.shiftFunctor (a ⟶ b) (1 : ℤ)) :
    IsGradedLinear k (LocalIdempotentCompletion B) fun a b => shift k a b 1 where
  whiskerLeft_add x _ _ φ ψ :=
    have := hB.toLocallyPreadditive
    whiskerLeft_add x φ ψ
  add_whiskerRight φ ψ y :=
    have := hB.toLocallyPreadditive
    add_whiskerRight φ ψ y
  hasFiniteBiproducts a b :=
    have := hB.hasFiniteBiproducts a.as b.as
    inferInstanceAs (Limits.HasFiniteBiproducts (Karoubi (a.as ⟶ b.as)))
  isEquivalence a b := isEquivalence_shift k a b 1
  map_add φ ψ := Karoubi.Hom.ext (hB.map_add φ.f ψ.f)
  map_smul r φ := Karoubi.Hom.ext (hB.map_smul r φ.f)
  whiskerLeft_smul x _ _ r φ := whiskerLeft_smul k hB.whiskerLeft_smul x r φ
  smul_whiskerRight r φ y := smul_whiskerRight k hB.smul_whiskerRight r φ y
  exists_shift_comp_iso a b c := by
    obtain ⟨σ, hσ⟩ := hB.exists_shift_comp_iso a.as b.as c.as
    choose e he using exists_shift_comp_iso k 1 σ hσ
    refine ⟨e, fun {x x' y y'} φ ψ => Karoubi.Hom.ext ?_⟩
    change (hcomp₂ ((shift k a b 1).map φ) ψ).f ≫ (e x' y').hom.f =
      (e x y).hom.f ≫ (hcomp₂ φ ψ).f⟦(1 : ℤ)⟧'
    rw [he, he, hcomp₂_f, hcomp₂_f]
    change hcomp₂ (φ.f⟦(1 : ℤ)⟧' ) ψ.f ≫ hcomp₂ (x'.p⟦(1 : ℤ)⟧' ) y'.p ≫ (σ x'.X y'.X).hom =
      (hcomp₂ (x.p⟦(1 : ℤ)⟧' ) y.p ≫ (σ x.X y.X).hom) ≫ (hcomp₂ φ.f ψ.f)⟦(1 : ℤ)⟧'
    rw [hcomp₂_comp_hcomp₂_assoc, Category.assoc, ← hσ, hcomp₂_comp_hcomp₂_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp only [Karoubi.comp_p, Karoubi.p_comp]
  exists_comp_shift_iso a b c := by
    obtain ⟨σ, hσ⟩ := hB.exists_comp_shift_iso a.as b.as c.as
    choose e he using exists_comp_shift_iso k 1 σ hσ
    refine ⟨e, fun {x x' y y'} φ ψ => Karoubi.Hom.ext ?_⟩
    change (hcomp₂ φ ((shift k b c 1).map ψ)).f ≫ (e x' y').hom.f =
      (e x y).hom.f ≫ (hcomp₂ φ ψ).f⟦(1 : ℤ)⟧'
    rw [he, he, hcomp₂_f, hcomp₂_f]
    change hcomp₂ φ.f (ψ.f⟦(1 : ℤ)⟧' ) ≫ hcomp₂ x'.p (y'.p⟦(1 : ℤ)⟧' ) ≫ (σ x'.X y'.X).hom =
      (hcomp₂ x.p (y.p⟦(1 : ℤ)⟧' ) ≫ (σ x.X y.X).hom) ≫ (hcomp₂ φ.f ψ.f)⟦(1 : ℤ)⟧'
    rw [hcomp₂_comp_hcomp₂_assoc, Category.assoc, ← hσ, hcomp₂_comp_hcomp₂_assoc,
      ← Functor.map_comp, ← Functor.map_comp]
    simp only [Karoubi.comp_p, Karoubi.p_comp]

open GradedMat in
/-- An example of the source's kind: the bicategory of graded finite sets and rational matrices of
degree zero is a graded additive linear 2-category. -/
theorem isGradedLinear_gradedMat (ι : Type) :
    IsGradedLinear ℚ (GradedMatBicategory ι)
      fun a b => CategoryTheory.shiftFunctor (a ⟶ b) (1 : ℤ) where
  hasFiniteBiproducts _ _ :=
    have : Limits.HasZeroObject GradedMat :=
      ⟨⟨⟨Empty, Empty.elim⟩, (Limits.IsZero.iff_id_eq_zero _).2 (hom_ext (Matrix.ext nofun))⟩⟩
    have : Limits.HasFiniteProducts GradedMat := hasFiniteProducts_of_has_binary_and_terminal
    Limits.HasFiniteBiproducts.of_hasFiniteProducts (C := GradedMat)
  isEquivalence _ _ := inferInstance
  map_add η θ := hom_ext rfl
  map_smul r η := hom_ext rfl
  whiskerLeft_smul f g h r η := hom_ext (by
    change mat (MonoidalCategory.whiskerLeft (C := GradedMat) f (Y₁ := g) (Y₂ := h) (r • η)) =
      r • mat (MonoidalCategory.whiskerLeft (C := GradedMat) f (Y₁ := g) (Y₂ := h) η)
    rw [mat_whiskerLeft, mat_whiskerLeft, mat_smul, Matrix.kronecker_smul])
  smul_whiskerRight {a b c f g} r η h := hom_ext (by
    change mat (MonoidalCategory.whiskerRight (C := GradedMat) (X₁ := f) (X₂ := g) (r • η) h) =
      r • mat (MonoidalCategory.whiskerRight (C := GradedMat) (X₁ := f) (X₂ := g) η h)
    rw [mat_whiskerRight, mat_whiskerRight, mat_smul, Matrix.smul_kronecker])
  exists_shift_comp_iso a b c := by
    refine ⟨fun f g => shiftTensorIso f g 1, fun {f f' g g'} η θ => hom_ext ?_⟩
    change mat (X := tensor f g) (Y := tensor f' g') (hcomp₂ η θ) *
        permMat (Equiv.refl (f'.carrier × g'.carrier)) =
      permMat (Equiv.refl (f.carrier × g.carrier)) *
        mat (X := tensor f g) (Y := tensor f' g') (hcomp₂ η θ)
    simp only [Equiv.coe_refl, permMat_id, Matrix.mul_one, Matrix.one_mul]
  exists_comp_shift_iso a b c := by
    refine ⟨fun f g => tensorShiftIso f g 1, fun {f f' g g'} η θ => hom_ext ?_⟩
    change mat (X := tensor f g) (Y := tensor f' g') (hcomp₂ η θ) *
        permMat (Equiv.refl (f'.carrier × g'.carrier)) =
      permMat (Equiv.refl (f.carrier × g.carrier)) *
        mat (X := tensor f g) (Y := tensor f' g') (hcomp₂ η θ)
    simp only [Equiv.coe_refl, permMat_id, Matrix.mul_one, Matrix.one_mul]

end GradedLinear

section GradedHom

variable (k : Type*) [Ring k] {B : Type u} [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [∀ a b : B, HasShift (a ⟶ b) ℤ] {a b : LocalIdempotentCompletion B} (x y : a ⟶ b)

/-- The summands of the graded 2-hom span it. -/
theorem iSup_gradedHomDegree : ⨆ t, gradedHomDegree k x y t = ⊤ :=
  DFinsupp.iSup_range_lsingle

/-- The summand of degree `t` of the graded 2-hom is the module of 2-morphisms `x{t} ⟶ y`, up to
a linear isomorphism. -/
theorem nonempty_gradedHomDegree_linearEquiv (t : ℤ) :
    Nonempty (gradedHomDegree k x y t ≃ₗ[k] ((shift k a b t).obj x ⟶ y)) :=
  ⟨(LinearEquiv.ofInjective (DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t)
    (DirectSum.of_injective t)).symm⟩

/-- The summands of the graded 2-hom are independent. -/
theorem iSupIndep_gradedHomDegree : iSupIndep (gradedHomDegree k x y) := by
  intro t
  rw [Submodule.disjoint_def]
  rintro _ ⟨ψ, rfl⟩ hm
  have hle : ⨆ (s : ℤ) (_ : s ≠ t), gradedHomDegree k x y s ≤
      LinearMap.ker (DirectSum.component k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t) :=
    iSup₂_le fun s hs => by
      rintro _ ⟨χ, rfl⟩
      exact DirectSum.of_eq_of_ne _ _ _ hs.symm
  have h0 : DirectSum.component k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t
      (DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t ψ) = 0 := hle hm
  rw [DirectSum.component.lof_self] at h0
  subst h0
  exact map_zero (DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t)

/-- The graded 2-hom is the direct sum of its summands. -/
theorem isInternal_gradedHomDegree : DirectSum.IsInternal (gradedHomDegree k x y) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_gradedHomDegree k x y)
    (iSup_gradedHomDegree k x y)

/-- The summand of degree `t` vanishes when there is no non-zero 2-morphism `x{t} ⟶ y`. -/
theorem gradedHomDegree_eq_bot {t : ℤ} (h : ∀ ψ : (shift k a b t).obj x ⟶ y, ψ = 0) :
    gradedHomDegree k x y t = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨ψ, rfl⟩
  rw [h ψ]
  exact map_zero (DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t)

/-- The summand of degree `t` is not zero when there is a non-zero 2-morphism `x{t} ⟶ y`. -/
theorem gradedHomDegree_ne_bot {t : ℤ} {ψ : (shift k a b t).obj x ⟶ y} (hψ : ψ ≠ 0) :
    gradedHomDegree k x y t ≠ ⊥ := fun h => hψ (by
  have hm : DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t ψ ∈
      gradedHomDegree k x y t := ⟨ψ, rfl⟩
  rw [h] at hm
  exact DirectSum.of_injective (β := fun t => ((shiftFunctor a b t).obj x ⟶ y)) t
    (hm.trans (map_zero (DirectSum.of (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t)).symm))

/-- When there is no non-zero 2-morphism `x{s} ⟶ y` for `s ≠ t`, the graded 2-hom is the module
of 2-morphisms `x{t} ⟶ y`, up to a linear isomorphism. -/
theorem nonempty_gradedHom_linearEquiv {t : ℤ}
    (h : ∀ s, s ≠ t → ∀ ψ : (shift k a b s).obj x ⟶ y, ψ = 0) :
    Nonempty (gradedHom k x y ≃ₗ[k] ((shift k a b t).obj x ⟶ y)) :=
  ⟨LinearEquiv.ofBijective
    (DirectSum.component k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t)
    ⟨(injective_iff_map_eq_zero _).2 fun m hm => DFinsupp.ext fun s => by
        by_cases hs : s = t
        · subst hs
          exact hm
        · exact h s hs _,
      fun ψ => ⟨DirectSum.lof k ℤ (fun t => ((shiftFunctor a b t).obj x ⟶ y)) t ψ,
        DirectSum.component.lof_self (M := fun t => ((shiftFunctor a b t).obj x ⟶ y)) k t ψ⟩⟩⟩

/-- Between the images of 1-morphisms `f` and `g` of `B`, the summand of degree `t` of the graded
2-hom is the module of 2-morphisms `f{t} ⟶ g` of `B`, up to a linear isomorphism. -/
theorem nonempty_gradedHomDegree_comparison_linearEquiv {a b : B} (f g : a ⟶ b) (t : ℤ) :
    Nonempty (gradedHomDegree k ((comparison k B).map f) ((comparison k B).map g) t ≃ₗ[k]
      (f⟦t⟧ ⟶ g)) := by
  obtain ⟨e⟩ :=
    nonempty_gradedHomDegree_linearEquiv k ((comparison k B).map f) ((comparison k B).map g) t
  exact ⟨e.trans (LinearEquiv.ofBijective ⟨⟨fun φ => φ.f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    (hom_shift_comparison_bijective k f g t))⟩

end GradedHom

section Model

open GradedMat

/-- The object of the idempotent completion of the bicategory of graded finite sets on one
object. -/
noncomputable def star : LocalIdempotentCompletion (GradedMatBicategory Unit) :=
  (comparison ℚ (GradedMatBicategory Unit)).obj (GradedMatBicategory.obj ())

/-- The one-element set of degree `s`, as a 1-morphism of the idempotent completion. -/
noncomputable def pt (s : ℤ) : star ⟶ star :=
  (comparison ℚ (GradedMatBicategory Unit)).map
    (GradedMatBicategory.hom (GradedMatBicategory.obj ()) (GradedMatBicategory.obj ()) (point s))

/-- The shift by `t` of the one-element set of degree `s` is the one-element set with the degree
raised by `t`. -/
theorem shift_pt_X (s t : ℤ) :
    ((shift ℚ star star t).obj (pt s)).X = shiftObj (point s) t :=
  rfl

/-- The 2-morphism with entry `1` from the shift by `t` of the one-element set of degree `s` to
the one-element set of degree `s + t`. -/
noncomputable def ptHom (s t : ℤ) : (shift ℚ star star t).obj (pt s) ⟶ pt (s + t) :=
  Karoubi.homOfId ((CategoryTheory.shiftFunctor GradedMat t).map_id (point s)) rfl
    (pointHom (X := shiftObj (point s) t) (Y := point (s + t)) rfl)

/-- The 2-morphism `ptHom` is not zero. -/
theorem ptHom_ne_zero (s t : ℤ) : ptHom s t ≠ 0 := fun h =>
  pointHom_ne_zero (X := shiftObj (point s) t) (Y := point (s + t)) rfl
    (congrArg Karoubi.Hom.f h)

/-- There is no non-zero 2-morphism from the shift by `t` of the one-element set of degree `s`
to the one-element set of a degree other than `s + t`. -/
theorem hom_shift_pt_eq_zero {s t r : ℤ} (h : s + t ≠ r)
    (φ : (shift ℚ star star t).obj (pt s) ⟶ pt r) : φ = 0 :=
  Karoubi.Hom.ext (eq_zero_of_deg_ne (X := shiftObj (point s) t) (Y := point r) φ.f
    fun _ _ => h)

/-- There is no non-zero 2-morphism between one-element sets of different degrees. -/
theorem hom_pt_eq_zero {s r : ℤ} (h : s ≠ r) (φ : pt s ⟶ pt r) : φ = 0 :=
  Karoubi.Hom.ext (eq_zero_of_deg_ne (X := point s) (Y := point r) φ.f fun _ _ => h)

/-- The 2-morphisms from the shift by `t` of the one-element set of degree `s` to the
one-element set of degree `s + t` form a module of dimension one. -/
theorem finrank_hom_shift_pt (s t : ℤ) :
    Module.finrank ℚ ((shift ℚ star star t).obj (pt s) ⟶ pt (s + t)) = 1 :=
  finrank_eq_one (ptHom s t) (ptHom_ne_zero s t) fun w =>
    ⟨mat (X := shiftObj (point s) t) (Y := point (s + t)) w.f default default,
      Karoubi.Hom.ext
        (eq_smul_pointHom (X := shiftObj (point s) t) (Y := point (s + t)) rfl w.f).symm⟩

/-- The graded 2-hom from the one-element set of degree `0` to that of degree `3` has a non-zero
summand of degree `3`. -/
theorem gradedHomDegree_pt_ne_bot : gradedHomDegree ℚ (pt 0) (pt 3) 3 ≠ ⊥ :=
  gradedHomDegree_ne_bot ℚ (pt 0) (pt 3) (ptHom_ne_zero 0 3)

/-- The summands of degree other than `3` of the graded 2-hom from the one-element set of
degree `0` to that of degree `3` vanish. -/
theorem gradedHomDegree_pt_eq_bot (t : ℤ) (ht : t ≠ 3) : gradedHomDegree ℚ (pt 0) (pt 3) t = ⊥ :=
  gradedHomDegree_eq_bot ℚ (pt 0) (pt 3)
    (hom_shift_pt_eq_zero fun h => ht ((zero_add t).symm.trans h))

/-- The graded 2-hom from the one-element set of degree `0` to that of degree `3` has dimension
one. -/
theorem finrank_gradedHom_pt : Module.finrank ℚ (gradedHom ℚ (pt 0) (pt 3)) = 1 := by
  obtain ⟨e⟩ := nonempty_gradedHom_linearEquiv ℚ (pt 0) (pt 3) (t := 3)
    fun s hs => hom_shift_pt_eq_zero fun h => hs ((zero_add s).symm.trans h)
  exact e.finrank_eq.trans (finrank_hom_shift_pt 0 3)

/-- The graded 2-hom from the one-element set of degree `3` to that of degree `0` has a non-zero
summand of degree `-3`: negative degrees occur. -/
theorem gradedHomDegree_pt_neg_ne_bot : gradedHomDegree ℚ (pt 3) (pt 0) (-3) ≠ ⊥ :=
  gradedHomDegree_ne_bot ℚ (pt 3) (pt 0) (ptHom_ne_zero 3 (-3))

/-- The matrix on two elements all of whose entries are `1 / 2`. -/
def halfMat : Matrix Bool Bool ℚ :=
  Matrix.of fun _ _ => 1 / 2

/-- The matrix from two elements to one element with entries `1`. -/
def colMat : Matrix Bool PUnit.{1} ℚ :=
  Matrix.of fun _ _ => 1

/-- The matrix from one element to two elements with entries `1 / 2`. -/
def rowMat : Matrix PUnit.{1} Bool ℚ :=
  Matrix.of fun _ _ => 1 / 2

/-- The matrix with all entries `1 / 2` is idempotent. -/
theorem halfMat_mul_halfMat : halfMat * halfMat = halfMat := by
  ext i j
  simp [halfMat, Matrix.mul_apply]

/-- The column of ones is fixed by the matrix with all entries `1 / 2`. -/
theorem halfMat_mul_colMat : halfMat * colMat = colMat := by
  ext i j
  simp [halfMat, colMat, Matrix.mul_apply]

/-- The row with entries `1 / 2` is fixed by the matrix with all entries `1 / 2`. -/
theorem rowMat_mul_halfMat : rowMat * halfMat = rowMat := by
  ext i j
  simp [halfMat, rowMat, Matrix.mul_apply]

/-- The column of ones times the row with entries `1 / 2` is the matrix with all entries
`1 / 2`. -/
theorem colMat_mul_rowMat : colMat * rowMat = halfMat := by
  ext i j
  simp [halfMat, colMat, rowMat, Matrix.mul_apply]

/-- The row with entries `1 / 2` times the column of ones is `1`. -/
theorem rowMat_mul_colMat : rowMat * colMat = 1 := by
  ext i j
  simp [colMat, rowMat, Matrix.mul_apply]

/-- A column fixed by the matrix with all entries `1 / 2` has equal entries. -/
theorem apply_true_eq_apply_false {N : Matrix Bool PUnit.{1} ℚ} (h : halfMat * N = N) :
    N true PUnit.unit = N false PUnit.unit := by
  have ht := congrFun (congrFun h true) PUnit.unit
  have hf := congrFun (congrFun h false) PUnit.unit
  simp only [Matrix.mul_apply, halfMat, Matrix.of_apply, Fintype.sum_bool] at ht hf
  linarith

/-- The graded finite set with two elements of degree `0`. -/
def pair : GradedMat where
  carrier := Bool
  deg _ := 0

/-- The endomorphism of `pair` all of whose entries are `1 / 2`. -/
def half : pair ⟶ pair :=
  ofMat (X := pair) (Y := pair) halfMat fun _ _ h => (h rfl).elim

/-- The morphism from `pair` to the one-element set of degree `0` with entries `1`. -/
def pairToPoint : pair ⟶ point 0 :=
  ofMat (X := pair) (Y := point 0) colMat fun _ _ h => (h rfl).elim

/-- The morphism from the one-element set of degree `0` to `pair` with entries `1 / 2`. -/
def pointToPair : point 0 ⟶ pair :=
  ofMat (X := point 0) (Y := pair) rowMat fun _ _ h => (h rfl).elim

/-- The endomorphism `half` is idempotent. -/
theorem half_comp_half : half ≫ half = half :=
  hom_ext halfMat_mul_halfMat

/-- The 1-morphism `(pair, half)` of the idempotent completion. -/
def halfPt : star ⟶ star :=
  ⟨GradedMatBicategory.hom (GradedMatBicategory.obj ()) (GradedMatBicategory.obj ()) pair, half,
    half_comp_half⟩

/-- In the completion the two-element set with the idempotent `half` is isomorphic to the
one-element set of degree `0`: the idempotent splits. -/
theorem nonempty_halfPt_iso : Nonempty (halfPt ≅ pt 0) :=
  ⟨{  hom := ⟨pairToPoint, by
        change half ≫ pairToPoint ≫ 𝟙 (point 0) = pairToPoint
        rw [Category.comp_id]
        exact hom_ext halfMat_mul_colMat⟩
      inv := ⟨pointToPair, by
        change 𝟙 (point 0) ≫ pointToPair ≫ half = pointToPair
        rw [Category.id_comp]
        exact hom_ext rowMat_mul_halfMat⟩
      hom_inv_id := Karoubi.Hom.ext (hom_ext colMat_mul_rowMat)
      inv_hom_id := Karoubi.Hom.ext (hom_ext rowMat_mul_colMat) }⟩

/-- The 2-morphism with entries `1` from the shift by `0` of the two-element set with the
idempotent `half` to the one-element set of degree `0`. -/
noncomputable def halfPtHom : (shift ℚ star star 0).obj halfPt ⟶ pt 0 :=
  ⟨ofMat (X := shiftObj pair 0) (Y := point 0) colMat fun _ _ h => (h rfl).elim,
    hom_ext (X := shiftObj pair 0) (Y := point 0) (by
      change halfMat * (colMat * (1 : Matrix PUnit.{1} PUnit.{1} ℚ)) = colMat
      rw [Matrix.mul_one, halfMat_mul_colMat])⟩

/-- The 2-morphisms from the shift by `0` of the two-element set with the idempotent `half` to
the one-element set of degree `0` form a module of dimension one, not two: they are the
matrices with the same entry on both elements, those that factor through the image of the
idempotent. -/
theorem finrank_hom_shift_halfPt :
    Module.finrank ℚ ((shift ℚ star star 0).obj halfPt ⟶ pt 0) = 1 :=
  finrank_eq_one halfPtHom
    (fun h => one_ne_zero (α := ℚ) (congrFun (congrFun (congrArg
      (fun φ : (shift ℚ star star 0).obj halfPt ⟶ pt 0 =>
        mat (X := shiftObj pair 0) (Y := point 0) φ.f) h) true) default))
    fun w => ⟨mat (X := shiftObj pair 0) (Y := point 0) w.f true default,
      Karoubi.Hom.ext (hom_ext (X := shiftObj pair 0) (Y := point 0) (Matrix.ext fun i j => by
        have hw := apply_true_eq_apply_false
          (congrArg (mat (X := shiftObj pair 0) (Y := point 0)) (Karoubi.p_comp w))
        change mat (X := shiftObj pair 0) (Y := point 0) w.f true default * 1 =
          mat (X := shiftObj pair 0) (Y := point 0) w.f i j
        rw [mul_one]
        cases i
        · exact hw
        · rfl))⟩

/-- The graded 2-hom from the two-element set with the idempotent `half` to the one-element set
of degree `0` has dimension one, as that from the one-element set of degree `0` has: the
2-morphisms of the completion are those compatible with the idempotents. -/
theorem finrank_gradedHom_halfPt : Module.finrank ℚ (gradedHom ℚ halfPt (pt 0)) = 1 := by
  obtain ⟨e⟩ := nonempty_gradedHom_linearEquiv ℚ halfPt (pt 0) (t := 0) fun s hs ψ =>
    Karoubi.Hom.ext (eq_zero_of_deg_ne (X := shiftObj pair s) (Y := point 0) ψ.f
      fun _ _ h => hs ((zero_add s).symm.trans h))
  exact e.finrank_eq.trans finrank_hom_shift_halfPt

end Model

end GradedIdempotentCompletionSanity
