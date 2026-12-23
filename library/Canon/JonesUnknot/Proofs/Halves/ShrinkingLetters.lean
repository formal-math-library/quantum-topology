/-
Letters after which a disc is no part of a diagram with the least number of crossings.
-/
import Canon.JonesUnknot.Proofs.Halves.SecondMove
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# Letters that make a diagram longer than necessary

Two letters may add crossings to a disc that can be removed by a second Reidemeister move, or that
are joined by three arcs.  Then the disc is no part of a prime diagram with the least number of
crossings.  The same is true for a letter that leaves two arcs on the rim.

## Main definition

* `RefinedNotions.JonesUnknot.AreShrinking`: two letters that add such crossings.

## Main results

* `RefinedNotions.JonesUnknot.isRelation_of_areShrinking`: these letters make no part of a least
  diagram.
* `RefinedNotions.JonesUnknot.relates_single_of_bigon`: the same for the second crossing of a disc.
* `RefinedNotions.JonesUnknot.isRelation_four`: a letter that leaves two arcs on the rim.
-/

open Diagram

namespace RefinedNotions.JonesUnknot

namespace Disc

variable {A : Disc} {h g r k p n q : ℕ}

/-- The arcs between two crossings that are added one after the other. -/
theorem mem_edges_act_act (hr : h % 6 / 2 + 1 = r) (hk : g % 6 / 2 + 1 = k) (hp : g / 6 = p)
    (hm : r ≤ A.rim.length) (hn : A.rim.length + 4 - 2 * r = n) (hq : q < k) (hq' : q < n)
    (h1 : (q + p) % n < 4 - r) :
    (4 * A.size + (r + (q + p) % n), 4 * (A.size + 1) + (k - 1 - q)) ∈
      ((A.act h).act g).edges := by
  have hrim : (A.act h).rim =
      List.range' (4 * A.size + r) (4 - r) ++ (A.rotate (h / 6)).rim.drop r := by
    rw [act, hr]
    rfl
  have hl : (A.act h).rim.length = n := by
    rw [act, hr, length_rim_attach, length_rim_rotate]
    lia
  have hq1 : (q + p) % n < (A.act h).rim.length := by
    rw [hl]
    exact Nat.mod_lt _ (by lia)
  rw [act, hk, hp, attach]
  refine List.mem_append_right _ (List.mem_iff_getElem.2 ⟨q, by simp [rotate, hl]; lia, ?_⟩)
  rw [List.getElem_zip, List.getElem_take, List.getElem_reverse]
  refine Prod.ext ?_ ?_
  · have h2 : ((A.act h).rotate p).rim[q]'(by simp [rotate, hl]; omega) =
        (A.act h).rim[(q + p) % n] := by
      simp only [rotate, List.getElem_rotate, hl]
    refine h2.trans ?_
    simp only [hrim]
    rw [List.getElem_append_left (by simpa using h1)]
    simp [add_assoc]
  · simp
    rfl

/-- The labels of two crossings that are added one after the other. -/
theorem over_act_act (hA : A.IsWellFormed) :
    ((A.act h).act g).over[A.size]? = some (h % 2 == 1) ∧
      ((A.act h).act g).over[A.size + 1]? = some (g % 2 == 1) := by
  have hl := hA.length_over
  constructor <;> simp [act, attach, rotate, hl]

/-- Two crossings that are joined by three arcs, on the rim of a disc. -/
theorem shrinks_act_act (hA : A.IsWellFormed) (h3 : 3 ≤ A.rim.length) (hr : h % 6 / 2 = 0)
    (hk : g % 6 / 2 = 2) (hp : g / 6 = 0) : ((A.act h).act g).Shrinks := by
  obtain ⟨n, hn⟩ : ∃ n, A.rim.length + 4 - 2 * 1 = n := ⟨_, rfl⟩
  have he : ∀ q < 3, (4 * A.size + (1 + q), 4 * (A.size + 1) + (2 - q)) ∈
      ((A.act h).act g).edges := fun q hq => by
    have hq' : (q + 0) % n = q := Nat.mod_eq_of_lt (by lia)
    have := mem_edges_act_act (A := A) (h := h) (g := g) (q := q) (by rw [hr]) (by rw [hk]) hp
      (by lia) hn hq (by lia) (by lia)
    rwa [hq'] at this
  -- the first dart leads to the disc
  obtain ⟨a, ha, ha'⟩ : ∃ a < 4 * A.size, (a, 4 * A.size) ∈ ((A.act h).act g).edges := by
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_length_pos (l := (A.rotate (h / 6)).rim)
      (by rw [length_rim_rotate]; omega)
    refine ⟨a, (hA.rotate _).rim_lt a (by rw [hal]; exact List.mem_cons_self), ?_⟩
    have h1 : (a, 4 * A.size) ∈ (A.act h).edges := by
      rw [act, hr, attach, hal]
      exact List.mem_append_right _ (by simp [rotate])
    exact List.mem_append_left _ h1
  rintro K B ⟨P, o, φ, ψ, hK, hAB, hmin⟩
  have hS : ∀ i < 4, (4 * A.size + i) / 4 ∈ ({A.size, A.size + 1} : Set ℕ) ∧
      (4 * (A.size + 1) + i) / 4 ∈ ({A.size, A.size + 1} : Set ℕ) := fun i hi =>
    ⟨Or.inl (by lia), Or.inr (by rw [Set.mem_singleton_iff]; lia)⟩
  have hlt : ∀ c ∈ ({A.size, A.size + 1} : Set ℕ), c < A.size + 1 + 1 := by
    rintro c (rfl | rfl) <;> lia
  refine hAB.left.not_isPrime hlt (x := 4 * A.size) (y := 4 * (A.size + 1) + 3)
    (hS 0 four_pos).1 (fun c hc e => ?_) (fun d hd => ?_) ((hmin P o hK).2 rfl)
  · have h4 := hAB.left.edge _ ha'
    have h5 : a / 4 = c := hAB.left.injective _ (by change _ < A.size + 1 + 1; lia) c (hlt c hc)
      (by rw [e, ← h4, P.edge_edge,
        ← hAB.left.fst_eq (d := a) (by change _ < 4 * (A.size + 1 + 1); omega)])
    rcases hc with rfl | rfl <;> lia
  · obtain ⟨i, hi, rfl | rfl⟩ : ∃ i < 4, d = 4 * A.size + i ∨ d = 4 * (A.size + 1) + i := by
      rcases hd with h | h
      · exact ⟨d % 4, Nat.mod_lt _ four_pos, Or.inl (by lia)⟩
      · rw [Set.mem_singleton_iff] at h
        exact ⟨d % 4, Nat.mod_lt _ four_pos, Or.inr (by lia)⟩
    · rcases i with _ | q
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, he q (by lia), Or.inl ⟨by simp [add_comm], (hS _ (by lia)).2⟩⟩)
    · rcases eq_or_ne i 3 with rfl | h3
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨_, he (2 - i) (by lia), Or.inr ⟨by simp; lia,
          (hS _ (by lia)).1⟩⟩)

end Disc

open Disc

/-- The crossings of the letters `h` and `g`, read one after the other on a disc with `m` arcs on
its rim, can be removed by a second Reidemeister move, or are joined by three arcs. -/
def AreShrinking (m h g : ℕ) : Prop :=
  let r := h % 6 / 2 + 1
  let k := g % 6 / 2 + 1
  let p := g / 6
  let n := m + 4 - 2 * r
  3 ≤ m ∧ 3 ≤ n ∧ ((∃ q < 2, q + 1 < k ∧ (q + p) % n + r < 3 ∧
    (h + g + r + k + (q + p) % n - q) % 2 = 1) ∨ r = 1 ∧ k = 3 ∧ p = 0)

instance (m h g : ℕ) : Decidable (AreShrinking m h g) := by
  unfold AreShrinking
  infer_instance

/-- Two letters that add crossings which can be removed, or that are joined by three arcs. -/
theorem isRelation_of_areShrinking {m h g : ℕ} (H : AreShrinking m h g) :
    IsRelation m [h] g [] 32 := by
  rintro A _ hA rfl
  obtain ⟨h3, hn, H⟩ := H
  refine ⟨⟨h3, by lia, trivial⟩, trivial, fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
  change ((A.act h).act g).Shrinks
  obtain ⟨r, hr⟩ : ∃ r, h % 6 / 2 + 1 = r := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ r, g % 6 / 2 + 1 = r := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, g / 6 = p := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, A.rim.length + 4 - 2 * r = n := ⟨_, rfl⟩
  simp only [hr, hk, hp, hn'] at H hn
  obtain ⟨ho, ho'⟩ := over_act_act (h := h) (g := g) hA.isWellFormed
  rcases H with ⟨q, -, h1, h2, h4⟩ | ⟨rfl, rfl, rfl⟩
  · have key := fun q => mem_edges_act_act (A := A) (q := q) hr hk hp (by lia) hn'
    have hq : (q + 1 + p) % n = (q + p) % n + 1 := by
      rw [show q + 1 + p = q + p + 1 by lia, Nat.add_mod, Nat.mod_eq_of_lt (by lia : 1 < n),
        Nat.mod_eq_of_lt (by lia)]
    have e1 := key q (by omega) (by lia) (by lia)
    have e2 := key (q + 1) (by omega) (by lia) (by omega)
    refine shrinks_of_bigon (c := A.size) (c' := A.size + 1) (i := r + (q + p) % n) (j := k - 2 - q)
      (by lia) (by lia) (by lia) ?_ ?_ ho (ho'.trans ?_)
    · rwa [show (k - 2 - q + 1) % 4 = k - 1 - q by lia]
    · rwa [show (r + (q + p) % n + 1) % 4 = r + (q + 1 + p) % n by lia,
        show k - 2 - q = k - 1 - (q + 1) by lia]
    · rw [Option.some_inj, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq,
        decide_eq_true_iff]
      omega
  · exact shrinks_act_act hA.isWellFormed h3 (by lia) (by lia) hp

/-- The second crossing of a disc, if it can be removed together with the first one. -/
theorem relates_single_of_bigon {b : Bool} {g : ℕ} (hk : g % 6 / 2 = 1)
    (hg : (g % 2 == 1) = (b == decide (g / 6 % 2 = 1))) : Relates (single b) [] g [] 32 := by
  refine ⟨⟨Nat.le_succ 3, trivial⟩, trivial, fun h => absurd h (lt_irrefl _), fun _ => ?_⟩
  change ((single b).act g).Shrinks
  obtain ⟨p, hp⟩ : ∃ p, g / 6 % 4 = p := ⟨_, rfl⟩
  have hp4 : p < 4 := by lia
  have h1 : ((single b).rotate (g / 6)) = (single b).rotate p := by
    rw [← hp]
    exact ((single b).rotate_mod _).symm
  refine shrinks_of_bigon (c := 0) (c' := 1) (i := p) (j := 0) hp4 four_pos zero_ne_one ?_ ?_ rfl ?_
  · rw [act, hk, h1]
    interval_cases p <;> simp [attach, rotate, single, List.range']
  · rw [act, hk, h1]
    interval_cases p <;> simp [attach, rotate, single, List.range']
  · rw [add_zero, ← hp, show g / 6 % 4 % 2 = g / 6 % 2 by lia, ← hg]
    rfl

/-- A letter that leaves two arcs on the rim. -/
theorem isRelation_four {g : ℕ} (hg : g % 6 / 2 = 2) : IsRelation 4 [] g [] 32 := by
  intro A k hA hm
  have hl : (A.act g).rim.length = 2 := by rw [length_rim_act (by lia), hm, hg]
  refine ⟨⟨by omega, trivial⟩, trivial, fun h => absurd h (lt_irrefl _), fun _ =>
    IsGrown.shrinks (m := k + 2) ?_ hl⟩
  exact ((hA.mono (Nat.le_add_right k 2)).rotate _).attach (by lia) (by lia)
    (by rw [length_rim_rotate]; lia) _ (by rw [← act, hl]; lia)

end RefinedNotions.JonesUnknot
