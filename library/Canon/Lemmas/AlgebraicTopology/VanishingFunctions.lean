/-
The integer-valued functions on a space that vanish on a subspace, as a functor of the pair.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.Category.TopPair
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Functions that vanish on a subspace

To a pair `(X, Y)` of spaces assign the group `F(X, Y)` of all functions `X → ℤ`, continuous or
not, that vanish on `Y`.  This is a contravariant functor from pairs to abelian groups.  With
zero connecting homomorphisms it satisfies the exactness, excision and additivity axioms of a
cohomology theory, but it is not invariant under weak homotopy equivalences, nor under homotopy
equivalences: the projection of the real line to a point induces the inclusion of the constant
functions in all functions `ℝ → ℤ`.

## Main definitions and statements

* `TopPair.vanishingFunctions`: the functor `F`.
* `TopPair.vanishingFunctions.exact₁`, `exact₂`, `exact₃`: the sequence
  `⋯ ⟶ F(X, Y) ⟶ F(X, Z) ⟶ F(Y, Z) ⟶ F(X, Y) ⟶ ⋯` of a triple, with zero connecting
  homomorphisms, is exact.
* `TopPair.vanishingFunctions.bijective_map_excision`: excision, for every `U ⊆ Y`.
* `TopPair.vanishingFunctions.bijective_sigma`: additivity.
* `TopPair.vanishingFunctions.not_bijective_map_const_real`: the projection `ℝ ⟶ pt` does not
  induce a bijection.
-/

universe u

open CategoryTheory Opposite Topology

namespace TopPair

/-- The subgroup of the functions `X → ℤ` that vanish on the subspace of a pair. -/
def vanishingSubgroup (P : TopPair.{u}) : AddSubgroup (P.fst → ℤ) where
  carrier := {φ | ∀ a : P.snd, φ (P.map a) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {φ ψ} hφ hψ a => by
    change φ (P.map a) + ψ (P.map a) = 0
    rw [hφ a, hψ a, add_zero]
  neg_mem' := fun {φ} hφ a => by
    change -φ (P.map a) = 0
    rw [hφ a, neg_zero]

/-- The functor that sends a pair `(X, Y)` to the group of the functions `X → ℤ` that vanish on
`Y`, and a map of pairs to the composition with it. -/
def vanishingFunctions : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of (vanishingSubgroup P.unop)
  map f := AddCommGrpCat.ofHom
    { toFun := fun φ => ⟨fun x => φ.1 (Hom.fst f.unop x), fun a =>
        (congrArg φ.1 (Hom.w_apply f.unop a).symm).trans (φ.2 (Hom.snd f.unop a))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace vanishingFunctions

theorem map_apply {P Q : TopPair.{u}} (f : P ⟶ Q) (φ : vanishingFunctions.obj (op Q))
    (x : P.fst) : ((vanishingFunctions.map f.op).hom φ).1 x = φ.1 (Hom.fst f x) :=
  rfl

variable {Z Y X : TopCat.{u}} (i : Z ⟶ Y) (k : Y ⟶ X) (hi : IsEmbedding i) (hk : IsEmbedding k)

/-- Exactness at `F(X, Z)`: a function on `X` that vanishes on `Z` restricts to zero on `Y`
exactly when it vanishes on `Y`. -/
theorem exact₁ :
    Function.Exact
      (vanishingFunctions.map (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi))
        (Y := TopPair.of k hk) (𝟙 X) i).op).hom
      (vanishingFunctions.map (TopPair.ofHom (X := TopPair.of i hi)
        (Y := TopPair.of (i ≫ k) (hk.comp hi)) k (𝟙 Z)).op).hom := by
  intro φ
  constructor
  · intro h
    refine ⟨⟨φ.1, fun y => ?_⟩, Subtype.ext rfl⟩
    exact congrFun (congrArg Subtype.val h) y
  · rintro ⟨ψ, rfl⟩
    exact Subtype.ext (funext fun y => ψ.2 y)

/-- Exactness at `F(Y, Z)`, the connecting homomorphism being zero: every function on `Y` that
vanishes on `Z` extends by zero to a function on `X` that vanishes on `Z`. -/
theorem exact₂ :
    Function.Exact
      (vanishingFunctions.map (TopPair.ofHom (X := TopPair.of i hi)
        (Y := TopPair.of (i ≫ k) (hk.comp hi)) k (𝟙 Z)).op).hom
      (0 : vanishingFunctions.obj (op (TopPair.of i hi)) →+
        vanishingFunctions.obj (op (TopPair.of k hk))) := by
  intro ψ
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  refine ⟨⟨Function.extend k ψ.1 0, fun z => ?_⟩, Subtype.ext (funext fun y => ?_)⟩
  · exact (hk.injective.extend_apply ψ.1 0 (i z)).trans (ψ.2 z)
  · exact hk.injective.extend_apply ψ.1 0 y

/-- Exactness at `F(X, Y)`, the connecting homomorphism being zero: the functions that vanish
on `Y` are among the functions that vanish on `Z`. -/
theorem exact₃ :
    Function.Exact
      (0 : vanishingFunctions.obj (op (TopPair.of i hi)) →+
        vanishingFunctions.obj (op (TopPair.of k hk)))
      (vanishingFunctions.map (TopPair.ofHom (X := TopPair.of (i ≫ k) (hk.comp hi))
        (Y := TopPair.of k hk) (𝟙 X) i).op).hom := by
  intro φ
  constructor
  · intro h
    exact ⟨0, Subtype.ext (congrArg Subtype.val h).symm⟩
  · rintro ⟨ψ, rfl⟩
    rfl

/-- Excision: for `U ⊆ Y ⊆ X`, restriction is a bijection from the functions on `X` that
vanish on `Y` to the functions on `X − U` that vanish on `Y − U`. -/
theorem bijective_map_excision (X : TopCat.{u}) (Y U : Set X) (h : U ⊆ Y) :
    Function.Bijective
      (vanishingFunctions.map
        (TopPair.ofHom (X := ofSubset (X := TopCat.of ↥Uᶜ) (Subtype.val ⁻¹' Y)) (Y := ofSubset Y)
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
          (TopCat.ofHom ⟨fun x => ⟨x.1.1, x.2⟩,
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩)).op).hom := by
  classical
  constructor
  · intro φ ψ e
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ U
    · exact (φ.2 ⟨x, h hx⟩).trans (ψ.2 ⟨x, h hx⟩).symm
    · exact congrFun (congrArg Subtype.val e) ⟨x, hx⟩
  · intro ψ
    refine ⟨⟨fun x => if hx : x ∈ U then 0 else ψ.1 ⟨x, hx⟩, ?_⟩,
      Subtype.ext (funext fun x => dif_neg x.2)⟩
    rintro ⟨y, hyY⟩
    change (if hx : y ∈ U then (0 : ℤ) else ψ.1 ⟨y, hx⟩) = 0
    by_cases hy : y ∈ U
    · exact dif_pos hy
    · exact (dif_neg hy).trans (ψ.2 ⟨⟨y, hy⟩, hyY⟩)

/-- Additivity: a function on a disjoint union is a family of functions on the summands. -/
theorem bijective_sigma (ι : Type u) (X : ι → TopCat.{u}) :
    Function.Bijective fun a : vanishingFunctions.obj (op (incl.obj (TopCat.of (Σ α, X α)))) =>
      fun α => (vanishingFunctions.map (incl.map (TopCat.sigmaι.{u, u} X α)).op).hom a := by
  constructor
  · intro φ ψ e
    refine Subtype.ext (funext fun ⟨α, x⟩ => ?_)
    exact congrFun (congrArg Subtype.val (congrFun e α)) x
  · intro c
    exact ⟨⟨fun p => (c p.1).1 p.2, fun a => a.elim⟩, funext fun α => Subtype.ext rfl⟩

/-- The projection of the real line to a point does not induce a bijection: its image consists
of the constant functions. -/
theorem not_bijective_map_const_real :
    ¬Function.Bijective (vanishingFunctions.map (incl.map (TopCat.ofHom
      (ContinuousMap.const ℝ PUnit.unit) : TopCat.of ℝ ⟶ TopCat.of PUnit)).op).hom := by
  rintro ⟨-, hs⟩
  obtain ⟨φ, hφ⟩ := hs ⟨fun x : ℝ => if x = 0 then 1 else 0, fun a => a.elim⟩
  have h0 := congrFun (congrArg Subtype.val hφ) (0 : ℝ)
  have h1 := congrFun (congrArg Subtype.val hφ) (1 : ℝ)
  have e : (if (0 : ℝ) = 0 then (1 : ℤ) else 0) = if (1 : ℝ) = 0 then 1 else 0 :=
    h0.symm.trans h1
  simp at e

end vanishingFunctions

end TopPair
