import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.Data.Real.Basic

/-!
# Homotopies given by real values at the vertices

An operation that takes an `l`-simplex and real values at its `l + 1` vertices to an `l`-simplex,
compatibly with the simplicial operators, gives a simplicial homotopy from its value at constant
`0` to its value at constant `1`.  Two such operations with a common map at the values `1` give a
homotopy inverse.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory HigherCat

namespace CobordismLurie.Compression

variable {A B : SSet.{0}}

/-- The natural transformation given by a weighted operation at a constant value. -/
def constWeight (h : ∀ L : SimplexCategoryᵒᵖ, A.obj L → (Fin (L.unop.len + 1) → ℝ) → B.obj L)
    (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : A.obj L) (w),
      B.map f (h L x w) = h L' (A.map f x) (w ∘ f.unop.toOrderHom)) (c : ℝ) : A ⟶ B where
  app L := TypeCat.ofHom fun x => h L x fun _ => c
  naturality L L' f := by
    ext x : 3
    exact (hnat f x fun _ => c).symm

/-- The values `0` and `1` at the vertices of a simplex of the interval. -/
def vertexWeight {L : SimplexCategoryᵒᵖ} (a : (Δ[1] : SSet.{0}).obj L) :
    Fin (L.unop.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv a).toOrderHom j : ℕ) : ℝ)

/-- A weighted operation joins its values at constant `0` and constant `1` by a homotopy. -/
theorem homotopyClass_constWeight
    (h : ∀ L : SimplexCategoryᵒᵖ, A.obj L → (Fin (L.unop.len + 1) → ℝ) → B.obj L)
    (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : A.obj L) (w),
      B.map f (h L x w) = h L' (A.map f x) (w ∘ f.unop.toOrderHom)) :
    HomotopyClass.mk (constWeight h hnat 0) = HomotopyClass.mk (constWeight h hnat 1) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h :=
        { app := fun L => TypeCat.ofHom fun p : (A ⊗ (Δ[1] : SSet.{0})).obj L =>
            h L p.1 (vertexWeight p.2)
          naturality := fun L L' f => by
            ext p : 3
            exact (hnat f p.1 (vertexWeight p.2)).symm }
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · ext L x
    exact congrArg (h L x)
      (funext fun _ => Nat.cast_zero : vertexWeight (SSet.ι₀.app L x).2 = fun _ => (0 : ℝ))
  · ext L x
    exact congrArg (h L x)
      (funext fun _ => Nat.cast_one : vertexWeight (SSet.ι₁.app L x).2 = fun _ => (1 : ℝ))
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- A map `i : A ⟶ B` is a weak equivalence when `A` and `B` carry weighted operations that are
the identity at constant `0` and agree at constant `1` with the composites with some `r`. -/
theorem isWeakEquivalence_of_weighted (i : A ⟶ B) (r : B ⟶ A)
    (hA : ∀ L : SimplexCategoryᵒᵖ, A.obj L → (Fin (L.unop.len + 1) → ℝ) → A.obj L)
    (hAnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : A.obj L) (w),
      A.map f (hA L x w) = hA L' (A.map f x) (w ∘ f.unop.toOrderHom))
    (hA₀ : ∀ L x, hA L x (fun _ => 0) = x)
    (hA₁ : ∀ L x, hA L x (fun _ => 1) = r.app L (i.app L x))
    (hB : ∀ L : SimplexCategoryᵒᵖ, B.obj L → (Fin (L.unop.len + 1) → ℝ) → B.obj L)
    (hBnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : B.obj L) (w),
      B.map f (hB L x w) = hB L' (B.map f x) (w ∘ f.unop.toOrderHom))
    (hB₀ : ∀ L x, hB L x (fun _ => 0) = x)
    (hB₁ : ∀ L x, hB L x (fun _ => 1) = i.app L (r.app L x)) :
    IsWeakEquivalence i := by
  refine isWeakEquivalence_of_homotopyInverse i r ?_ ?_
  · have e₀ : constWeight hA hAnat 0 = 𝟙 A := by
      ext L x
      exact hA₀ L x
    have e₁ : constWeight hA hAnat 1 = i ≫ r := by
      ext L x
      exact hA₁ L x
    rw [← e₀, ← e₁]
    exact (homotopyClass_constWeight hA hAnat).symm
  · have e₀ : constWeight hB hBnat 0 = 𝟙 B := by
      ext L x
      exact hB₀ L x
    have e₁ : constWeight hB hBnat 1 = r ≫ i := by
      ext L x
      exact hB₁ L x
    rw [← e₀, ← e₁]
    exact (homotopyClass_constWeight hB hBnat).symm

end CobordismLurie.Compression
