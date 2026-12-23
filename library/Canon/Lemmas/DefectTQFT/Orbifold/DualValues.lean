import Canon.DefectTQFT.Orbifold.Decoration

/-!
# Values of decorated duals

Labels and orientations of a decorated dual in a form that evaluates: the sets of vertices are
listed by running through all vertices instead of sorting.

## Main definitions

* `DefectTQFT.listedOrientation`: the orientation of a dual cell, evaluable.

## Main results

* `DefectTQFT.OrbifoldLabels.values_of_chain`: the label and, on a top simplex of a stratum, the
  orientation.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

variable {N : ℕ}

/-- The increasing listing of a set of vertices, by running through all. -/
def listed (s : Finset (Fin N)) : List (Fin N) := (List.finRange N).filter (· ∈ s)

theorem sort_eq_listed (s : Finset (Fin N)) : s.sort (· ≤ ·) = listed s := by
  refine List.Perm.eq_of_pairwise' (pairwise_sort s _)
    ((List.pairwise_le_finRange N).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (sort_nodup s _) ((List.nodup_finRange N).filter _)).2 ?_
  intro a
  simp

/-- The vertices of a flag in their order of appearance. -/
def listedFlag (t : Finset (Fin N)) : List (Finset (Fin N)) → List (Fin N)
  | [] => []
  | s :: l => listed (s \ t) ++ listedFlag s l

theorem flagList_eq_listedFlag (t : Finset (Fin N)) : ∀ l, flagList t l = listedFlag t l
  | [] => rfl
  | s :: l => by rw [flagList, listedFlag, sort_eq_listed, flagList_eq_listedFlag s l]

/-- The orientation of a dual cell. -/
def listedOrientation (σ : Finset (Fin N) → ℤˣ) : List (Finset (Fin N)) → ℤˣ
  | [] => 1
  | s :: l => (-1) ^ ((s.card - 1) * l.length) * listingSign σ (listedFlag ∅ (s :: l))

theorem dualOrientation_eq_listed (σ : Finset (Fin N) → ℤˣ) :
    ∀ l, dualOrientation σ l = listedOrientation σ l
  | [] => rfl
  | s :: l => by rw [dualOrientation, flagSign, listedOrientation, flagList_eq_listedFlag]

namespace OrbifoldLabels

variable {n c : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)
  {K : PreAbstractSimplicialComplex (Fin N)} {σ : Finset (Fin N) → ℤˣ}

/-- The values at an increasing list of numbers of a chain whose first member has `p` vertices. -/
theorem values_of_chain {l : List ℕ} (hl : l.Pairwise (· < ·)) {p : ℕ}
    (h : (∀ m ∈ l.toFinset, barycentreNumber (vertexSetOf N m) = m) ∧
      (chainOf N l.toFinset).Nonempty ∧
      (∀ a ∈ chainOf N l.toFinset, ∀ b ∈ chainOf N l.toFinset, a ⊆ b ∨ b ⊆ a) ∧
      (∀ s ∈ chainOf N l.toFinset, s.card + c ≤ n + 1) ∧
      (dualCell (chainOf N l.toFinset)).card = p)
    (hK : ∀ s ∈ chainOf N l.toFinset, s ∈ K.faces) :
    (A.dualComplex c K σ).label l.toFinset =
        some (A.stratum p (σ (dualCell (chainOf N l.toFinset)))) ∧
      ((A.dualComplex c K σ).IsTop l.toFinset →
        (A.dualComplex c K σ).orient l.toFinset =
          endFactor n c p * listedOrientation σ (l.map (vertexSetOf N))) := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, rfl⟩ := h
  refine ⟨if_pos ⟨⟨h₁, h₂, hK, fun a ha b hb _ => h₃ a ha b hb⟩, h₄⟩, fun ht => ?_⟩
  refine (if_pos ht).trans ?_
  rw [dualOrientation_eq_listed, (List.toFinset_sort (r := (· ≤ ·)) hl.nodup).2
    (hl.imp fun hab => hab.le)]

end OrbifoldLabels

end DefectTQFT

end
