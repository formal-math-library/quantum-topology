import Canon.Topology.Category.TopCat.Limits.GraphDiagram
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Basic

/-!
# A tower of contractible spaces with empty limit

The half-lines `[k, ∞)` with their inclusions are a tower of contractible spaces.  No real number
lies in all of them, so the limit of the tower is empty, while its homotopy limit is contractible.
-/

universe v₁

open CategoryTheory

namespace ComplementaryLemmas

/-- The half-line `[k, ∞)`. -/
abbrev halfLine (k : ℕ) : TopCat.{0} := TopCat.of (Set.Ici (k : ℝ))

instance (k : ℕ) : ContractibleSpace (halfLine k) :=
  (convex_Ici (k : ℝ)).contractibleSpace ⟨k, Set.self_mem_Ici⟩

/-- The inclusion of a half-line in an earlier one. -/
def halfLineMap {a b : ℕ} (h : b ≤ a) : halfLine a ⟶ halfLine b :=
  TopCat.ofHom ⟨Set.inclusion (Set.Ici_subset_Ici.2 (Nat.cast_le.2 h)), continuous_inclusion _⟩

/-- A sequence of points of the half-lines cannot be constant. -/
theorem false_of_halfLine (x : ∀ k, halfLine k)
    (hx : ∀ k, halfLineMap k.le_succ (x (k + 1)) = x k) : False := by
  have h : ∀ k, (x k : ℝ) = x 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg Subtype.val (hx k)).trans ih
  obtain ⟨k, hk⟩ := exists_nat_gt (x 0 : ℝ)
  exact hk.not_ge ((x k).2.trans (h k).le)

variable [Quiver.{v₁} ℕ] (he : ∀ ⦃a b : ℕ⦄, (a ⟶ b) → a = b + 1)

/-- The tower of the half-lines over the graph of a tower. -/
def halfLineTower : ℕ ⥤q TopCat.{0} where
  obj := halfLine
  map f := halfLineMap (he f ▸ Nat.le_succ _)

/-- The limit of the tower of the half-lines is empty. -/
theorem isEmpty_diagramLimit_halfLineTower (e : ∀ k : ℕ, (k + 1 : ℕ) ⟶ (k : ℕ)) :
    IsEmpty (TopCat.DiagramLimit (halfLineTower he)) :=
  ⟨fun x => false_of_halfLine x.1 fun k => x.2 (e k)⟩

end ComplementaryLemmas
