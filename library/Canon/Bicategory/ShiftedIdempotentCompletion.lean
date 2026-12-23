/-
The idempotent completion of the 2-category of formal direct sums of shifted 1-morphisms of a
graded 2-category.
-/
import Canon.Bicategory.Shifted
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.Bicategory.ShiftedEqToHom
import Canon.Lemmas.Bicategory.ShiftedFormalSums
import Canon.Lemmas.Bicategory.ShiftedLinear
import Canon.Lemmas.CategoryTheory.MatShift

/-!
# The idempotent completion of the degree-preserving part of a graded 2-category

Let `B` be a graded bicategory whose categories of 1-morphisms are linear over `k`, with
homogeneous parts closed under the scalars: a 2-category with graded spaces of 2-morphisms, as
the 2-category `U*` of the source is.  Its degree-preserving part, the 2-category `U` of the
source, is the bicategory `FormalSums (Shifted B)`, the second component of
`Shifted.bicategory`: the 1-morphisms are the formal finite direct sums of shifted 1-morphisms
`f{t}`, and the 2-morphisms are the matrices whose entry from `f{t}` to `g{t'}` is a 2-morphism
`f ⟶ g` of `B` of degree `t - t'`.  Its categories of 1-morphisms are additive and linear over
`k`.

## Main definitions

* `CategoryTheory.Bicategory.Shifted.homShift a b`: the grading shifts `x ↦ x{s}` of the
  category of shifted 1-morphisms from `a` to `b`.
* `CategoryTheory.Bicategory.Shifted.formalSumsHomShift a b`,
  `CategoryTheory.Bicategory.Shifted.formalSumsHomLinear k B hdeg a b`: the grading shifts and
  the scalars of the category of formal direct sums of shifted 1-morphisms from `a` to `b`;
  the shift translates every summand and a scalar multiplies every entry of a matrix.
* `CategoryTheory.Bicategory.Shifted.completeIdempotents k B hdeg`: the idempotent completion
  of `FormalSums (Shifted B)` with its comparison pseudofunctor, its grading shifts and its
  enriched homs `⨁ s : ℤ, Hom(x{s}, y)`.
-/

namespace CategoryTheory.Bicategory.Shifted

universe w v u

section Shift

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The grading shifts of the category of shifted 1-morphisms from `a` to `b`: the shift by
the integer `s` is the translation `x ↦ x{s}`, which adds `s` to the shift of a shifted
1-morphism and does not change the underlying 2-morphisms of `B`.  Translating by zero does
nothing and translating by `s` and then by `t` is translating by `s + t`: these equalities of
shifted 1-morphisms are the isomorphisms of the shift. -/
@[instance_reducible]
noncomputable def homShift (a b : Shifted B) : HasShift (a ⟶ b) ℤ :=
  hasShiftMk (a ⟶ b) ℤ
    { F := translation a b
      zero := NatIso.ofComponents (fun x => eqToIso (translate_zero x)) fun {x y} _ =>
        (isIdentification_eqToHom (translate_zero y)).comp_eq_comp
          (isIdentification_eqToHom (translate_zero x))
          ((Category.comp_id _).trans (Category.id_comp _).symm)
      add := fun s t => NatIso.ofComponents
        (fun x => eqToIso (translate_translate x s t).symm) fun {x y} _ =>
        (isIdentification_eqToHom (translate_translate y s t).symm).comp_eq_comp
          (isIdentification_eqToHom (translate_translate x s t).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
      assoc_hom_app := fun s t r x =>
        ((isIdentification_eqToHom (translate_translate x (s + t) r).symm).comp
          ((isIdentification_eqToHom (translate_translate x s t).symm).translate r)).ext
          ((isIdentification_eqToHom (congrArg (translate x) (add_assoc s t r))).comp
            ((isIdentification_eqToHom (translate_translate x s (t + r)).symm).comp
              (isIdentification_eqToHom (translate_translate (translate x s) t r).symm)))
      zero_add_hom_app := fun s x =>
        (isIdentification_eqToHom (translate_translate x 0 s).symm).ext
          ((isIdentification_eqToHom (congrArg (translate x) (zero_add s))).comp
            ((isIdentification_eqToHom (translate_zero x).symm).translate s))
      add_zero_hom_app := fun s x =>
        (isIdentification_eqToHom (translate_translate x s 0).symm).ext
          ((isIdentification_eqToHom (congrArg (translate x) (add_zero s))).comp
            (isIdentification_eqToHom (translate_zero (translate x s)).symm)) }

/-- The grading shift by `s` of the shifted 1-morphisms from `a` to `b` is an additive
functor: it does not change the underlying 2-morphisms of `B`. -/
theorem shiftFunctor_additive (a b : Shifted B) (s : ℤ) :
    (@shiftFunctor (a ⟶ b) ℤ _ _ (homShift a b) s).Additive :=
  ⟨fun {_ _ η θ} => (translateMap s).map_add η θ⟩

/-- The grading shifts of the category of formal finite direct sums of shifted 1-morphisms from
`a` to `b`: the shift by the integer `s` translates every summand, so that the shift of the
formal direct sum of the `xᵢ` is the formal direct sum of the `xᵢ{s}`, and it does not change
the entries of a matrix of 2-morphisms. -/
@[instance_reducible]
noncomputable def formalSumsHomShift (a b : FormalSums (Shifted B)) : HasShift (a ⟶ b) ℤ :=
  hasShiftMk (Mat_ (a.as ⟶ b.as)) ℤ
    (@Mat_.shiftMkCore (a.as ⟶ b.as) _ _ (homShift a.as b.as) (shiftFunctor_additive a.as b.as))

end Shift

variable (k : Type*) [Ring k] (B : Type u) [Bicategory.{w, v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Grading B]

/-- The categories of formal finite direct sums of shifted 1-morphisms of a graded bicategory
`B` with `k`-linear categories of 1-morphisms are linear over `k`, when the homogeneous parts
of the 2-morphisms of `B` are closed under the scalars: a scalar multiplies every entry of a
matrix of 2-morphisms. -/
@[instance_reducible]
noncomputable def formalSumsHomLinear
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (a b : FormalSums (Shifted B)) : Linear k (a ⟶ b) :=
  @Mat_.entrywiseLinear (a.as ⟶ b.as) _ _ k _ (homLinear hdeg a.as b.as)

/-- The idempotent completion of the degree-preserving part of a graded bicategory `B` with
`k`-linear categories of 1-morphisms, with its comparison pseudofunctor, grading shifts and
enriched homs.  The homogeneous parts of the 2-morphisms of `B` are closed under the scalars
(`hdeg`), as for the 2-category `U*` of the source.

* The degree-preserving part of `B` is the bicategory `FormalSums (Shifted B)`, the second
  component of `Shifted.bicategory`.  It has the objects of `B`.  Its 1-morphisms are the
  formal finite direct sums of shifted 1-morphisms `f{t}`, and its 2-morphisms are the matrices
  whose entry from a summand `f{t}` to a summand `g{t'}` is a 2-morphism `f ⟶ g` of `B` of
  degree `t - t'`.  Its categories of 1-morphisms are additive and linear over `k`
  (`Shifted.formalSumsHomLinear`), with the grading shifts that translate every summand by `s`
  (`Shifted.formalSumsHomShift`).
* The completion is `LocalIdempotentCompletion (FormalSums (Shifted B))`: it has the objects of
  `B`, its category of 1-morphisms from `a` to `b` is the Karoubi envelope of that of
  `FormalSums (Shifted B)`, and its composition is induced by that of `FormalSums (Shifted B)`.
* The value is the triple `Bicategory.gradedIdempotentCompletion k (FormalSums (Shifted B))`:
  the comparison pseudofunctor from `FormalSums (Shifted B)` to the completion, the canonical
  embedding into the Karoubi envelope on each category of 1-morphisms; the grading shifts
  `x ↦ x{s}` of the Karoubi envelopes; and the enriched hom, for 1-morphisms `x` and `y` of
  the completion from `a` to `b` the `k`-module `⨁ s : ℤ, Hom(x{s}, y)`.

For the formal direct sums with the one summand `f{t}` and the one summand `g{t'}`, the
enriched hom is linearly isomorphic to the module of all 2-morphisms `f ⟶ g` of `B`, with
summand `s` the degree `t + s - t'`.  The 2-categories `U̇` of Khovanov and Lauda and of Lauda,
`KacMoody.U.idempotentCompletion` and `KacMoody.Lauda.UDot`, are instances of this construction. -/
noncomputable def completeIdempotents
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n) :
    Pseudofunctor (FormalSums (Shifted B)) (LocalIdempotentCompletion (FormalSums (Shifted B))) ×
      (∀ a b : LocalIdempotentCompletion (FormalSums (Shifted B)), ℤ → (a ⟶ b) ⥤ (a ⟶ b)) ×
      (∀ {a b : LocalIdempotentCompletion (FormalSums (Shifted B))},
        (a ⟶ b) → (a ⟶ b) → ModuleCat.{w} k) :=
  @Bicategory.gradedIdempotentCompletion k _ (FormalSums (Shifted B)) _ _
    (formalSumsHomLinear k B hdeg) formalSumsHomShift

end CategoryTheory.Bicategory.Shifted
