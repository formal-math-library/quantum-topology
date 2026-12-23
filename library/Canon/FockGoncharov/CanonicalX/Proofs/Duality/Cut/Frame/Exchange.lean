import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Parts
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.HalfTwist

/-!
# Renamed and exchanged branches

Renaming the edges renames parts and classes. In the graph with the two children of a node
exchanged the node is found turned and the branches apart from it are found as before.

## Main results

* `Branch.parts_map`, `Branch.vec_map`: renamed branches.
* `Branch.hangs_exchange`: the children of one node exchanged.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*}

/-- The unit vector of a renamed edge. -/
theorem single_apply_symm [DecidableEq E] (σ : Equiv.Perm E) (k : E) :
    (Pi.single (σ k) 1 : E → ℤ) = fun e => (Pi.single k 1 : E → ℤ) (σ.symm e) :=
  funext fun e => by simp [Pi.single_apply, Equiv.symm_apply_eq]

namespace Branch

variable {Γ : TrivalentRibbonGraph E} {L : List (E × E)} {t : Branch E}
  {r f q x y : E × Bool} {s tx ty : Branch E}

/-- The edges of a node among the parts. -/
theorem node_spec (ht : t.Hangs Γ r) (hL : t.OnBands L)
    (hq : (q, Branch.node x y tx ty) ∈ t.parts r) :
    (q = r ∨ q.1 ∈ t.stems) ∧ x.1 ∈ t.stems ∧ y.1 ∈ t.stems := by
  obtain ⟨-, -, h3, h4⟩ := part_spec ht hL hq
  exact ⟨h4, h3.subset (by simp [stems]), h3.subset (by simp [stems])⟩

/-- The leaves are edges of bands. -/
theorem OnBands.not_isOffBands (hL : t.OnBands L) {e : E} (he : e ∈ t.leafEdges) :
    ¬ IsOffBands L e := by
  induction t with
  | loop l => exact hL.elim
  | band a b g =>
    intro h
    obtain ⟨h0, h1⟩ := h _ hL
    simp only [leafEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [h1 rfl, h0 rfl]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨-, l1, l2⟩ := hL
    rcases List.mem_append.1 he with he | he
    exacts [ih₁ l1 he, ih₂ l2 he]

section Map

variable {ρ : Equiv.Perm (E × Bool)} {σ : Equiv.Perm E} (hρ : ∀ z, (ρ z).1 = σ z.1)

/-- The parts of a renamed branch. -/
theorem parts_map (g : E × Bool → E × Bool) :
    (t.map g).parts (g r) = (t.parts r).map fun p => (g p.1, p.2.map g) := by
  induction t generalizing r with
  | loop l => rfl
  | band a b g' => rfl
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ => simp [parts, Branch.map, ih₁, ih₂]

include hρ

/-- A renamed branch is on the renamed bands. -/
theorem OnBands.map (hL : t.OnBands L) :
    (t.map ρ).OnBands (L.map fun p => (σ p.1, σ p.2)) := by
  induction t with
  | loop l => exact hL
  | band a b g => exact List.mem_map.2 ⟨_, hL, by simp [hρ]⟩
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ =>
    obtain ⟨⟨o1, o2⟩, l1, l2⟩ := hL
    have off : ∀ {e : E}, IsOffBands L e → IsOffBands (L.map fun p => (σ p.1, σ p.2)) (σ e) := by
      intro e he p hp
      obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
      simpa using he p hp'
    exact ⟨⟨hρ p₁ ▸ off o1, hρ p₂ ▸ off o2⟩, ih₁ l1, ih₂ l2⟩

/-- The class of a renamed branch. -/
theorem vec_map [DecidableEq E] : (t.map ρ).vec = fun e => t.vec (σ.symm e) := by
  have hs := single_apply_symm σ
  induction t with
  | loop l => simp [Branch.map, vec, hρ, hs]
  | band a b g => funext e; simp [Branch.map, vec, hρ, hs]
  | node p₁ p₂ t₁ t₂ ih₁ ih₂ => funext e; simp [Branch.map, vec, hρ, hs, ih₁, ih₂]

end Map

variable [DecidableEq E]

/-- A branch away from an exchanged vertex is found in the exchanged graph. -/
theorem hangs_conj_swap {o p : E × Bool} {u : Branch E} (ho : Γ.rot o = x) (hx : Γ.rot x = y)
    (hu : u.Hangs Γ p) (huL : u.OnBands L)
    (hoff : IsOffBands L o.1 ∧ IsOffBands L x.1 ∧ IsOffBands L y.1)
    (hp : otherEnd p ≠ o ∧ otherEnd p ≠ x ∧ otherEnd p ≠ y)
    (hs : o.1 ∉ u.stems ∧ x.1 ∉ u.stems ∧ y.1 ∉ u.stems) :
    u.Hangs (Γ.conj (Equiv.swap x y)) p := by
  refine hu.congr (conj_swap_rot ho hx hp.1 hp.2.1 hp.2.2) fun z hz => ?_
  have ne : ∀ {a : E × Bool}, IsOffBands L a.1 → a.1 ∉ u.stems → z ≠ a := by
    rintro a h1 h2 rfl
    rcases List.mem_append.1 hz with hz | hz
    exacts [h2 hz, huL.not_isOffBands hz h1]
  exact conj_swap_rot ho hx (ne hoff.1 hs.1) (ne hoff.2.1 hs.2.1) (ne hoff.2.2 hs.2.2)

/-- **Exchanged children.** In the graph with the children `x`, `y` of a node exchanged the node
is found turned. -/
theorem hangs_exchange (ht : (Branch.node x y tx ty).Hangs Γ q)
    (hL : (Branch.node x y tx ty).OnBands L) (hq : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y tx ty).stems).Nodup) :
    (Branch.node y x ty tx).Hangs (Γ.conj (Equiv.swap x y)) q := by
  obtain ⟨⟨u1, u2, u3⟩, gx, gy⟩ := ht
  obtain ⟨⟨ox, oy⟩, lx, ly⟩ := hL
  simp only [stems, List.nodup_cons, List.mem_cons, List.nodup_append, List.mem_append,
    not_or] at hn
  obtain ⟨⟨qx, qy, qtx, qty⟩, ⟨xy, xtx, xty⟩, ⟨ytx, yty⟩, -⟩ := hn
  have fne : ∀ {a b : E × Bool}, a.1 ≠ b.1 → a ≠ b := fun h e => h (congrArg Prod.fst e)
  have sq : Equiv.swap x y (otherEnd q) = otherEnd q :=
    Equiv.swap_apply_of_ne_of_ne (fne qx) (fne qy)
  have c1 := conj_rot Γ (Equiv.swap x y) (otherEnd q)
  have c2 := conj_rot Γ (Equiv.swap x y) x
  have c3 := conj_rot Γ (Equiv.swap x y) y
  rw [sq, u1, Equiv.swap_apply_left] at c1
  rw [Equiv.swap_apply_left, u2, Equiv.swap_apply_right] at c2
  rw [Equiv.swap_apply_right, u3, sq] at c3
  exact ⟨⟨c1, c2, c3⟩,
    hangs_conj_swap (o := otherEnd q) u1 u2 gy ly ⟨hq, ox, oy⟩
      ⟨fne (Ne.symm qy), fne (Ne.symm xy), otherEnd_ne y⟩ ⟨qty, xty, yty⟩,
    hangs_conj_swap (o := otherEnd q) u1 u2 gx lx ⟨hq, ox, oy⟩
      ⟨fne (Ne.symm qx), otherEnd_ne x, fne xy⟩ ⟨qtx, xtx, ytx⟩⟩

end Branch

end ConjectureProofs.FGDuality.Cut
