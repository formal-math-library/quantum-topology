import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Squares in a simplicial set

Corners and commutative squares of edges of a simplicial set, cartesian squares, and the fibre
products of two edges with a common target.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

variable {X : SSet.{u}}

/-- A lower corner in `X`: two edges with a common target. -/
abbrev LowerCorner (X : SSet.{u}) := (Λ[2, 2] : SSet.{u}) ⟶ X

/-- An upper corner in `X`: two edges with a common source. -/
abbrev UpperCorner (X : SSet.{u}) := (Λ[2, 0] : SSet.{u}) ⟶ X

/-- The lower corner of two edges with a common target: `f` is the edge from the vertex `0` of the
horn to `2`, and `v` is the edge from `1` to `2`. -/
noncomputable def LowerCorner.mk (f v : Δ[1] ⟶ X)
    (h : stdSimplex.δ 0 ≫ f = stdSimplex.δ 0 ≫ v) : LowerCorner X :=
  horn₂₂.isPushout.desc f v h

/-- The upper corner of two edges with a common source: `u` is the edge from the vertex `0` of the
horn to `1`, and `f'` is the edge from `0` to `2`. -/
noncomputable def UpperCorner.mk (u f' : Δ[1] ⟶ X)
    (h : stdSimplex.δ 1 ≫ u = stdSimplex.δ 1 ≫ f') : UpperCorner X :=
  horn₂₀.isPushout.desc u f' h

/-- A commutative square in `X`: a map from the product of two edges. -/
abbrev CommSquare (X : SSet.{u}) := squareShape.{u} ⟶ X

/-- The lower corner of the square: its edges from `(1, 0)` and from `(0, 1)` to `(1, 1)`. -/
noncomputable def squareLowerCorner : LowerCorner squareShape.{u} :=
  LowerCorner.mk (lift (const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) (𝟙 Δ[1]))
    (lift (𝟙 Δ[1]) (const ((stdSimplex.obj₀Equiv (n := 1)).symm 1))) (by
      rw [comp_lift, comp_lift, Category.comp_id, comp_const, stdSimplex.δ_zero_eq_const])

/-- The lower corner of a commutative square: its two edges into the last vertex. -/
noncomputable def CommSquare.lowerCorner (σ : CommSquare X) : LowerCorner X := squareLowerCorner ≫ σ

/-- The constant lower corner at the vertex `x`. -/
def LowerCorner.const (x : X _⦋0⦌) : LowerCorner X := SSet.const x

/-- A morphism of lower corners in `X`: a map from the product of the horn and an edge. -/
abbrev LowerCornerMorphism (X : SSet.{u}) := (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X

/-- The lower corner at the start of a morphism. -/
def LowerCornerMorphism.source (h : LowerCornerMorphism X) : LowerCorner X :=
  lift (𝟙 _) (const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)) ≫ h

/-- The lower corner at the end of a morphism. -/
def LowerCornerMorphism.target (h : LowerCornerMorphism X) : LowerCorner X :=
  lift (𝟙 _) (const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) ≫ h

/-- The map from the product of the horn and an edge to the square: over the start of the edge the
whole horn goes to `(0, 0)`, over its end it goes to the lower corner of the square. -/
def lowerCornerCollapse : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ squareShape.{u} where
  app _ := ↾fun p =>
    have key (a a') : ¬ (stdSimplex.asOrderHom p.1.1 a = 0 ∧ stdSimplex.asOrderHom p.1.1 a' = 1) :=
      fun h => p.1.2 (Set.eq_univ_of_forall fun m => by
        fin_cases m; exacts [Or.inl ⟨a, h.1⟩, Or.inl ⟨a', h.2⟩, Or.inr rfl])
    have aux : ∀ (e a a' : Fin 3) (b b' : Fin 2), e.val ≤ 1 → b ≤ b' → a ≤ a' →
        ¬ (a = 0 ∧ a' = 1) →
        (if b = 1 ∧ a ≠ e then (1 : Fin 2) else 0) ≤ (if b' = 1 ∧ a' ≠ e then 1 else 0) := by
      decide
    let c (e : Fin 3) (he : e.val ≤ 1) : Δ[1].obj _ := stdSimplex.objMk
      ⟨fun j => if stdSimplex.asOrderHom p.2 j = 1 ∧ stdSimplex.asOrderHom p.1.1 j ≠ e then
          (1 : Fin 2) else 0,
        fun j j' hj => aux e _ _ _ _ he ((stdSimplex.asOrderHom p.2).monotone hj)
          ((stdSimplex.asOrderHom p.1.1).monotone hj) (key j j')⟩
    (c 1 (by decide), c 0 (by decide))
  naturality _ _ _ := rfl

/-- A commutative square as a morphism from the constant corner at its first vertex to its lower
corner. -/
def CommSquare.toLowerCornerMorphism (σ : CommSquare X) : LowerCornerMorphism X :=
  lowerCornerCollapse ≫ σ

/-- The join of the simplex `Δ[k + 1]` and the horn `Λ[2, 2]`, as a part of `Δ[k + 4]`: the
simplices without the vertex `k + 2` or without the vertex `k + 3`. -/
def joinCospanShape (k : ℕ) : (Δ[k + 4] : SSet.{u}).Subcomplex where
  obj _ := {s | (⟨k + 2, by omega⟩ : Fin (k + 4 + 1)) ∉ Set.range (stdSimplex.asOrderHom s) ∨
    (⟨k + 3, by omega⟩ : Fin (k + 4 + 1)) ∉ Set.range (stdSimplex.asOrderHom s)}
  map _ s hs := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hs ⊢
    exact hs.imp (fun h h' => h (Set.range_comp_subset_range _ _ h'))
      (fun h h' => h (Set.range_comp_subset_range _ _ h'))

/-- The join of the boundary of `Δ[k + 1]` and the horn `Λ[2, 2]`: the simplices of
`joinCospanShape k` that miss one of the vertices up to `k + 1`. -/
def boundaryJoinCospanShape (k : ℕ) : (Δ[k + 4] : SSet.{u}).Subcomplex where
  obj U := {s | s ∈ (joinCospanShape k).obj U ∧
    ∃ i : Fin (k + 4 + 1), i.val ≤ k + 1 ∧ i ∉ Set.range (stdSimplex.asOrderHom s)}
  map φ s hs := by
    obtain ⟨h₁, i, hi, hi'⟩ := hs
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨(joinCospanShape k).map φ h₁, i, hi, fun h' => hi' (Set.range_comp_subset_range _ _ h')⟩

/-- The square in this join with the vertices `k + 1`, `k + 2`, `k + 3` and `k + 4`, the last vertex
of `Δ[k + 1]` and the three of the horn: `(a, b)` goes to `k + 1 + a + 2 b`. -/
def squareToJoin (k : ℕ) : squareShape.{u} ⟶ (boundaryJoinCospanShape.{u} k : SSet.{u}) where
  app _ := ↾fun p => ⟨stdSimplex.objMk
    ⟨fun j => ⟨k + 1 + (stdSimplex.asOrderHom p.1 j).val + 2 * (stdSimplex.asOrderHom p.2 j).val,
      by have := (stdSimplex.asOrderHom p.1 j).isLt; have := (stdSimplex.asOrderHom p.2 j).isLt
         change _ < k + 4 + 1; omega⟩,
      fun _ _ h => Fin.mk_le_mk.2 (by
        have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom p.1).monotone h)
        have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom p.2).monotone h)
        omega)⟩, by
    have v := fun j => (stdSimplex.asOrderHom p.1 j).isLt
    have w := fun j => (stdSimplex.asOrderHom p.2 j).isLt
    refine ⟨not_and_or.1 fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => ?_, ⟨0, by omega⟩, Nat.zero_le _,
      fun ⟨j, hj⟩ => ?_⟩
    · have ha' := congrArg Fin.val ha; have hb' := congrArg Fin.val hb
      change k + 1 + _ + 2 * _ = k + 2 at ha'; change k + 1 + _ + 2 * _ = k + 3 at hb'
      have := v a; have := v b; have := w a; have := w b
      rcases le_total a b with h | h
      · have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom p.1).monotone h); omega
      · have := Fin.le_iff_val_le_val.1 ((stdSimplex.asOrderHom p.2).monotone h); omega
    · have := congrArg Fin.val hj; change k + 1 + _ + 2 * _ = 0 at this; omega⟩
  naturality _ _ _ := rfl

/-- The square `σ` is cartesian: a map to `X` from the join of the boundary of a simplex and the
horn extends to the join of the whole simplex and the horn if its square at `squareToJoin` is `σ`.
-/
def CommSquare.IsCartesian (σ : CommSquare X) : Prop :=
  ∀ (k : ℕ) (a : (boundaryJoinCospanShape.{u} k : SSet.{u}) ⟶ X), squareToJoin k ≫ a = σ →
    ∃ b : (joinCospanShape.{u} k : SSet.{u}) ⟶ X,
      Subcomplex.homOfLE (by intro U s h; exact h.1) ≫ b = a

/-- The square `σ` is a fibre product of the two edges of `p`: it is cartesian, and `p` is its lower
corner. -/
def LowerCorner.IsFibreProduct (p : LowerCorner X) (σ : CommSquare X) : Prop :=
  σ.lowerCorner = p ∧ σ.IsCartesian

end SSet
