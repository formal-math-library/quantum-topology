import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Right fibrations, cofinal maps and sifted simplicial sets

A map `p : S ⟶ T` of simplicial sets is cofinal when, for every right fibration `X ⟶ T`,
restriction along `p` is a homotopy equivalence from the sections of `X` over `T` to the maps
`S ⟶ X` over `T`.  A simplicial set is sifted when it is nonempty and its diagonal is cofinal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S T X : SSet.{u}}

/-- A map `q : X ⟶ T` of simplicial sets is a *right fibration* if every horn `Λ[n, i] ⟶ X`
with `0 < i ≤ n` over a simplex `Δ[n] ⟶ T` can be filled by a simplex of `X` lying over it.

See more: lurie-htt p.71 -/
def IsRightFibration (q : X ⟶ T) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → ∀ (σ₀ : (Λ[n + 1, i] : SSet.{u}) ⟶ X) (τ : Δ[n + 1] ⟶ T),
    σ₀ ≫ q = Λ[n + 1, i].ι ≫ τ → ∃ σ : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ σ = σ₀ ∧ σ ≫ q = τ

/-- The simplicial set `Map_T(S, X)` of maps from `p : S ⟶ T` to `q : X ⟶ T` over `T`: an
`n`-simplex is a map `h : S ⊗ Δ[n] ⟶ X` with `h ≫ q = pr_S ≫ p`.  This is the fibre over `p`
of the map `X^S ⟶ T^S` given by composition with `q`. -/
noncomputable def mapOver (p : S ⟶ T) (q : X ⟶ T) : SSet.{u} where
  obj n := { h : S ⊗ stdSimplex.obj n.unop ⟶ X // h ≫ q = fst S _ ≫ p }
  map φ := ↾fun h ↦ ⟨(S ◁ stdSimplex.map φ.unop) ≫ h.1, by
    rw [Category.assoc, h.2]; rfl⟩
  map_id n := by
    have h : stdSimplex.{u}.map (𝟙 n.unop) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (S ◁ stdSimplex.map (𝟙 _)) ≫ x.1 = x.1
    rw [h, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  map_comp f g := by
    have h : stdSimplex.{u}.map (g.unop ≫ f.unop) =
        stdSimplex.map g.unop ≫ stdSimplex.map f.unop := CategoryTheory.Functor.map_comp _ _ _
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (S ◁ stdSimplex.map (g.unop ≫ f.unop)) ≫ x.1 =
      (S ◁ stdSimplex.map g.unop) ≫ (S ◁ stdSimplex.map f.unop) ≫ x.1
    rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Restriction along `p : S ⟶ T` of the sections of `q : X ⟶ T`, as a map
`Map_T(T, X) ⟶ Map_T(S, X)`. -/
noncomputable def mapOver.restrict (p : S ⟶ T) (q : X ⟶ T) : mapOver (𝟙 T) q ⟶ mapOver p q where
  app n := ↾fun h ↦ ⟨(p ▷ _) ≫ h.1, by
    rw [Category.assoc, h.2, Category.comp_id]; rfl⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    change (p ▷ _) ≫ (T ◁ stdSimplex.map φ.unop) ≫ x.1 =
      (S ◁ stdSimplex.map φ.unop) ≫ (p ▷ _) ≫ x.1
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]

/-- A map `f : A ⟶ B` of simplicial sets is a *homotopy equivalence* if some `g : B ⟶ A`
admits simplicial homotopies from `f ≫ g` to the identity of `A` and from `g ≫ f` to the
identity of `B`. -/
def IsHomotopyEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, Nonempty (Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (Homotopy (g ≫ f) (𝟙 B))

/-- A map `p : S ⟶ T` of simplicial sets is *cofinal* if for every right fibration
`q : X ⟶ T` the restriction map `Map_T(T, X) ⟶ Map_T(S, X)` is a homotopy equivalence.

See more: lurie-htt p.241 -/
def IsCofinal (p : S ⟶ T) : Prop :=
  ∀ (X : SSet.{u}) (q : X ⟶ T), IsRightFibration q → IsHomotopyEquivalence (mapOver.restrict p q)

/-- A simplicial set `K` is *sifted* if it is nonempty and its diagonal `K ⟶ K ⊗ K` is
cofinal.

See more: lurie-htt p.524 -/
def IsSifted (K : SSet.{u}) : Prop :=
  Nonempty (K _⦋0⦌) ∧ IsCofinal (lift (𝟙 K) (𝟙 K))

end InfinityCat
