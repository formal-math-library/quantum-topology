/-
The band of an oriented surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Spots
import Canon.Lemmas.Combinatorics.FinePattern.TruncationOrientation

/-!
# Squares along an oriented boundary

If the boundary of an oriented surface is followed by positive triangles, the fan at each of its
vertices is run through against the orientation, so the top of each square, which goes forward, is
followed by positive triangles of the complex above it.

## Main results

* `FinePattern.Collar.positive_fan`: the triangles of a fan.
* `FinePattern.Collar.straightPositive_top`: the top is followed by positive triangles.
-/

open AbstractSimplicialComplex (crossPoint)

namespace FinePattern

attribute [local instance] AbstractSimplicialComplex.Truncation.fintype
  AbstractSimplicialComplex.Truncation.decEq

namespace Collar

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {X : Type} {b : X → V}
  {σ : Equiv.Perm X} (C : Collar G b σ) {P : V → V → V → Prop}
  (hP : IsOrientation (smallFaces (cliqueComplex G)) P)
  (hco : ∀ a b c d, P a b c → P a b d → c = d) (hσ : ∀ x, ∃ c, P (b x) (b (σ x)) c)

omit [Fintype V] in
include hP hco hσ in
/-- **A fan runs against the orientation.** -/
theorem positive_fan (x : X) {i : ℕ} (hi : i < (C.fan x).len) :
    P (b x) ((C.fan x).vertex (i + 1)) ((C.fan x).vertex i) := by
  set F := C.fan x
  obtain ⟨n, hn⟩ : ∃ n, i + 1 + n = F.len := ⟨F.len - (i + 1), by omega⟩
  induction n generalizing i with
  | zero =>
    obtain ⟨c, hc⟩ := hσ x
    obtain ⟨h₁, h₂, h₃, hK⟩ := hP.mem hc
    have hcl := ((mem_smallFaces_cliqueComplex.1 hK).1).2
    obtain ⟨j, hj, rfl⟩ := (F.mem_iff c).1 (hcl (by simp) (by simp) h₂)
    have hadj : G.Adj (F.vertex j) (F.vertex F.len) := by
      rw [F.last]
      exact hcl (by simp) (by simp) h₃.symm
    rcases F.adj_imp j hj F.len le_rfl hadj with h | h
    · rw [show i + 1 = F.len by omega, F.last, show i = j by omega]
      exact hc
    · omega
  | succ n ih =>
    have hnext := ih (i := i + 1) (by omega) (by omega)
    have h₁ := F.adj_center (i := i) hi.le
    have h₂ := F.adj_center (i := i + 1) hi
    have h₃ := F.adj i hi
    have h3 : ({b x, F.vertex i, F.vertex (i + 1)} : Finset V).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, h₁.ne, h₂.ne, h₃.ne, rfl⟩
    have hK : ({b x, F.vertex i, F.vertex (i + 1)} : Finset V) ∈ smallFaces (cliqueComplex G) :=
      mem_smallFaces_cliqueComplex.2
        ⟨⟨h3.le, by simp [SimpleGraph.isClique_insert, h₁, h₂, h₃]⟩, by omega⟩
    refine (hP.total h₁.ne h₂.ne h₃.ne hK).elim (fun h => ?_) fun h => hP.rotate h
    have e := hco _ _ _ _ (hP.rotate (hP.rotate h)) (hP.rotate (hP.rotate hnext))
    have := F.injOn (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 (show i + 1 + 1 ≤ F.len by omega)) e
    omega

variable {B : Finset V} (hB : ∀ v, v ∈ B ↔ v ∈ Set.range b) {r : ℝ}
  (T : (cliqueComplex G).Truncation B r)

include hP hco hσ hB in
/-- **The middle of a square is followed by positive triangles**, going forward from one crossed
edge to the next. -/
theorem straightPositive_top (hr : 0 < r) (hr' : r < 1) (x : X) {i : ℕ} (hi : i ≤ C.topSteps x)
    {k l m : T.Vertex} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hf : ({k, l, m} : Finset T.Vertex) ∈ T.complex.faces)
    (hk : T.pos k = crossPoint r (C.edgeAt x i))
    (hl : T.pos l = crossPoint r (C.edgeAt x (i + 1))) :
    straightPositive T.map P k l m := by
  obtain ⟨h₀, h₀'⟩ := C.start_mem x
  obtain ⟨h₁, h₁'⟩ := C.start_mem (σ x)
  have htop : C.topSteps x = C.turnStep x + (C.start (σ x) - 1) := rfl
  have hturn : C.turnStep x = (C.fan x).len - 1 - C.start x := rfl
  have key := fun {a c w : V} (hp : P a c w) (ha : a ∈ Set.range b) (hw : w ∉ Set.range b) =>
    straightPositive_crossing T hr hr' (fun _ h => card_le_three_cliqueComplex h) hP hp
      ((hB a).2 ha) (mt (hB w).1 hw) hkl hkm hlm hf
  have hout : ∀ y {n}, 0 < n → n < (C.fan y).len → (C.fan y).vertex n ∉ Set.range b :=
    fun y _ => (C.fan y).notMem_range C.induced
  rcases lt_trichotomy i (C.turnStep x) with h | h | h
  · rw [edgeAt, if_pos h.le, topVertex, if_pos h.le] at hk
    rw [edgeAt, if_pos (show i + 1 ≤ C.turnStep x by omega), topVertex,
      if_pos (show i + 1 ≤ C.turnStep x by omega), ← add_assoc] at hl
    exact key (C.positive_fan hP hco hσ x (i := C.start x + i) (by omega)) ⟨x, rfl⟩
      (hout x (by omega) (by omega)) hk
      (.inr ⟨mt (hB _).1 (hout x (by omega) (by omega)), hl⟩)
  · subst h
    rw [edgeAt, if_pos le_rfl, topVertex, if_pos le_rfl] at hk
    rw [edgeAt, if_neg (by omega), Nat.add_sub_cancel, topVertex, if_pos le_rfl] at hl
    have hp := C.positive_fan hP hco hσ x (i := C.start x + C.turnStep x) (by omega)
    rw [show C.start x + C.turnStep x + 1 = (C.fan x).len by omega, (C.fan x).last] at hp
    exact key hp ⟨x, rfl⟩ (hout x (by omega) (by omega)) hk (.inl ⟨(hB _).2 ⟨σ x, rfl⟩, hl⟩)
  · rw [edgeAt, if_neg (by omega), C.topVertex_of_ge x (show C.turnStep x ≤ i - 1 by omega),
      show 1 + (i - 1 - C.turnStep x) = i - C.turnStep x by omega] at hk
    rw [edgeAt, if_neg (by omega), Nat.add_sub_cancel, C.topVertex_of_ge x h.le,
      add_comm 1 (i - C.turnStep x)] at hl
    exact key (C.positive_fan hP hco hσ (σ x) (i := i - C.turnStep x) (by omega)) ⟨σ x, rfl⟩
      (hout _ (by omega) (by omega)) hk
      (.inr ⟨mt (hB _).1 (hout _ (by omega) (by omega)), hl⟩)

end Collar

end FinePattern
