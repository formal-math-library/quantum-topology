import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic


namespace Associahedron

abbrev Diagonal (n : ℕ) : Type :=
  {p : Fin (n + 1) × Fin (n + 1) // p.1.val + 2 ≤ p.2.val ∧ ¬(p.1.val = 0 ∧ p.2.val = n)}

def Diagonal.Crosses {n : ℕ} (d e : Diagonal n) : Prop :=
  (d.1.1 < e.1.1 ∧ e.1.1 < d.1.2 ∧ d.1.2 < e.1.2) ∨ (e.1.1 < d.1.1 ∧ d.1.1 < e.1.2 ∧ e.1.2 < d.1.2)

instance {n : ℕ} : DecidableRel (@Diagonal.Crosses n) := fun _ _ => instDecidableOr

@[ext]
structure Face (n : ℕ) where
  diagonals : Finset (Diagonal n)
  noncrossing : ∀ d ∈ diagonals, ∀ e ∈ diagonals, ¬d.Crosses e

namespace Face

variable {n : ℕ}

instance : DecidableEq (Face n) := fun F G =>
  decidable_of_iff (F.diagonals = G.diagonals) (Face.ext_iff (x := F) (y := G)).symm

instance : Fintype (Face n) :=
  let e : {s : Finset (Diagonal n) // ∀ d ∈ s, ∀ e ∈ s, ¬d.Crosses e} ≃ Face n :=
    { toFun := fun s => ⟨s.1, s.2⟩
      invFun := fun F => ⟨F.diagonals, F.noncrossing⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  @Fintype.ofEquiv _ _ (@Subtype.fintype _ _ (fun _ => Finset.decidableDforallFinset) _) e

instance : PartialOrder (Face n) where
  le F G := G.diagonals ⊆ F.diagonals
  le_refl F := Finset.Subset.refl F.diagonals
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := Face.ext (Finset.Subset.antisymm h₂ h₁)

instance : DecidableRel ((· ≤ ·) : Face n → Face n → Prop) := fun F G =>
  inferInstanceAs (Decidable (G.diagonals ⊆ F.diagonals))

instance : DecidablePred (IsMin : Face n → Prop) := fun F =>
  decidable_of_iff (∀ G : Face n, G ≤ F → F ≤ G) ⟨fun h _ hG => h _ hG, fun h _ hG => h hG⟩

def IsSide (F : Face n) (i j : Fin (n + 1)) : Prop :=
  j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = n) ∨ ∃ d ∈ F.diagonals, d.1 = (i, j)

instance (F : Face n) (i j : Fin (n + 1)) : Decidable (F.IsSide i j) := instDecidableOr

end Face

def lodayVertex {n : ℕ} (F : Face n) (i : Fin (n - 1)) : ℕ :=
  ∑ t ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))).filter (fun t =>
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ t.2.1.val = i.val + 1 ∧
        F.IsSide t.1 t.2.1 ∧ F.IsSide t.2.1 t.2.2 ∧ F.IsSide t.1 t.2.2),
    (t.2.1.val - t.1.val) * (t.2.2.val - t.2.1.val)

def polytope (n : ℕ) : Set (Fin (n - 1) → ℝ) :=
  convexHull ℝ {x | ∃ F : Face n, IsMin F ∧ x = fun i => (lodayVertex F i : ℝ)}

end Associahedron
