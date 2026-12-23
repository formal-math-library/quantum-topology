/-
Midpoints on edges with a letter through one split.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ShortEdges
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Regions

/-!
# Marked surfaces

Each edge with a letter gets its midpoint, which takes the value of the tail of the letter.  One
split keeps the letters single, the weights of the triangles at the midpoints and the sides.

## Main definitions

* `LowDimensionalTopology.Tower.crossWeight`, `LowDimensionalTopology.Tower.IsMarked`.

## Main results

* `LowDimensionalTopology.Tower.IsMarked.card_curve_at`: the valencies of the curves.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A sum over the triangles of a split surface goes over the old triangles. -/
theorem sum_splitEdge {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {a b p : α}
    (h : IsSplittable T a b p) (F : Finset α → ℕ) :
    ∑ s ∈ splitEdge T a b p, F s = ∑ t ∈ T,
      if a ∈ t ∧ b ∈ t then F (insert p (t.erase a)) + F (insert p (t.erase b)) else F t := by
  classical
  rw [splitEdge, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hab : a ∈ t ∧ b ∈ t
    · rw [if_pos hab, if_pos hab, Finset.sum_pair fun e => ?_]
      have : a ∈ insert p (t.erase a) := by rw [e]; simp [hab.1, h.ne]
      simp [h.ne_ends.1.symm] at this
    · rw [if_neg hab, if_neg hab, Finset.sum_singleton]
  · intro t ht u hu htu
    refine Finset.disjoint_left.2 fun s hst hsu => htu ?_
    have back : ∀ {v : Finset α}, v ∈ T →
        s ∈ (if a ∈ v ∧ b ∈ v then {insert p (v.erase a), insert p (v.erase b)}
          else ({v} : Finset (Finset α))) →
        v = if p ∈ s then insert a (insert b (s.erase p)) else s := by
      intro v hv hs
      have hpv := h.notMem_of_mem hv
      split_ifs at hs with hab
      · rcases Finset.mem_insert.1 hs with rfl | hs'
        · simp [hpv, Finset.insert_erase hab.1, Finset.insert_comm a b, hab.2,
            Finset.erase_insert (fun hw => hpv (Finset.mem_of_mem_erase hw))]
        · obtain rfl := Finset.mem_singleton.1 hs'
          simp [hpv, Finset.insert_erase hab.2, hab.1,
            Finset.erase_insert (fun hw => hpv (Finset.mem_of_mem_erase hw))]
      · obtain rfl := Finset.mem_singleton.1 hs
        simp [hpv]
    exact (back ht hst).trans (back hu hsu).symm

variable {α κ : Type*} [DecidableEq α]

/-- The weight of a triangle at a midpoint: two for a letter still on an edge, one for each
further midpoint. -/
def crossWeight (W : Finset α) (ψ : α → α → FreeGroup κ) (t : Finset α) (w : α) : ℕ :=
  open scoped Classical in
  if w ∈ t then
    (if ∃ x ∈ t, ∃ y ∈ t, x ∉ W ∧ y ∉ W ∧ ψ x y ≠ 1 then 2 else 0) +
      ((t.erase w).filter (· ∈ W)).card
  else 0

/-- Midpoints `W` with letters `lab` on a surface with single letters on its edges. -/
structure IsMarked [DecidableEq κ] (S : Finset (Finset α)) (ψ : α → α → FreeGroup κ)
    (W : Finset α) (lab : α → κ) : Prop where
  norm_le : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, (ψ x y).norm ≤ 1
  exists_old : ∀ t ∈ S, ∃ x ∈ t, x ∉ W
  boundary_old : ∀ e ∈ boundary S, ∃ x ∈ e, x ∉ W
  value : ∀ t ∈ S, ∀ w ∈ t, w ∈ W → ∀ x ∈ t,
    (x ∉ W → ψ w x = 1 ∨ ψ w x = FreeGroup.of (lab w)) ∧ (x ∈ W → ψ w x = 1 ∧ lab x = lab w)
  sides : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w ∈ s → w' ∈ s → w ∈ t →
    w' ∈ t → ∀ x ∈ s, ∀ y ∈ t, x ∉ W → y ∉ W → ψ w x ≠ ψ w y
  weight : ∀ w ∈ W,
    ∑ t ∈ S, crossWeight W ψ t w = if w ∈ vertices (boundary S) then 2 else 4

section Letters

variable [DecidableEq κ]

/-- A word of at most one letter whose quotient by a letter has at most one is that letter or
empty. -/
theorem eq_one_or_of_of_norm_le {g : FreeGroup κ} {i : κ} (hg : g.norm ≤ 1)
    (h : (g⁻¹ * FreeGroup.of i).norm ≤ 1) : g = 1 ∨ g = FreeGroup.of i := by
  obtain ⟨w, hw, hred⟩ : ∃ w, g = FreeGroup.mk w ∧ FreeGroup.IsReduced w ∧ w.length ≤ 1 :=
    ⟨g.toWord, FreeGroup.mk_toWord.symm, FreeGroup.isReduced_toWord, hg⟩
  rcases w with _ | ⟨⟨j, β⟩, _ | ⟨c, w⟩⟩
  · exact .inl (hw.trans FreeGroup.one_eq_mk.symm)
  · by_cases hji : j = i
    · subst hji
      cases β
      · exfalso
        have e : g⁻¹ * FreeGroup.of j = FreeGroup.mk [(j, true), (j, true)] := by
          rw [hw, FreeGroup.inv_mk, FreeGroup.of, FreeGroup.mul_mk]; rfl
        rw [e, FreeGroup.norm, FreeGroup.toWord_mk,
          (show FreeGroup.IsReduced [(j, true), (j, true)] by simp [FreeGroup.IsReduced]).reduce_eq]
          at h
        simp at h
      · exact .inr hw
    · exfalso
      have e : g⁻¹ * FreeGroup.of i = FreeGroup.mk [(j, !β), (i, true)] := by
        rw [hw, FreeGroup.inv_mk, FreeGroup.of, FreeGroup.mul_mk]; rfl
      rw [e, FreeGroup.norm, FreeGroup.toWord_mk,
        (show FreeGroup.IsReduced [(j, !β), (i, true)] by
          simp [FreeGroup.IsReduced, hji]).reduce_eq] at h
      simp at h
  · simp at hred

/-- A word of one letter is a letter or the inverse of one. -/
theorem exists_of_norm_eq_one {g : FreeGroup κ} (hg : g ≠ 1) (h : g.norm ≤ 1) :
    ∃ i, g = FreeGroup.of i ∨ g = (FreeGroup.of i)⁻¹ := by
  obtain ⟨w, hw, hred⟩ : ∃ w, g = FreeGroup.mk w ∧ w.length ≤ 1 :=
    ⟨g.toWord, FreeGroup.mk_toWord.symm, h⟩
  rcases w with _ | ⟨⟨j, β⟩, _ | ⟨c, w⟩⟩
  · exact absurd (hw.trans FreeGroup.one_eq_mk.symm) hg
  · refine ⟨j, ?_⟩
    cases β
    · exact .inr (hw.trans (by rw [FreeGroup.of, FreeGroup.inv_mk]; rfl))
    · exact .inl hw
  · simp at hred

end Letters

section Step

variable [DecidableEq κ] {S : Finset (Finset α)} {ψ ψ' : α → α → FreeGroup κ} {W : Finset α}
  {lab : α → κ} {a b p : α} {i : κ}

/-- **One midpoint.**  The midpoint of an edge with the letter `i` takes the value of its tail and
joins the midpoints. -/
theorem IsMarked.split (hM : IsMarked S ψ W lab) (hS : IsSurface S) (hψ : IsCocycle S ψ)
    (hsp : IsSplittable S a b p) (ha : a ∉ W) (hb : b ∉ W) (hW : p ∉ W)
    (hab : ψ a b = FreeGroup.of i)
    (hψ' : IsCocycle (splitEdge S a b p) ψ')
    (hold : ∀ x y, x ≠ p → y ≠ p → ψ' x y = ψ x y) (hnew : ∀ y, y ≠ p → ψ' p y = ψ a y) :
    IsMarked (splitEdge S a b p) ψ' (insert p W) (Function.update lab p i) := by
  classical
  obtain ⟨hpa, hpb⟩ := hsp.ne_ends
  set lab' := Function.update lab p i with hlab'
  have hlabW : ∀ w ∈ W, lab' w = lab w := fun w hw =>
    Function.update_of_ne (fun e : w = p => hW (e ▸ hw)) _ _
  have hne_p : ∀ t ∈ S, ∀ x ∈ t, x ≠ p := fun t ht x hx e => hsp.notMem_of_mem ht (e ▸ hx)
  have h1a : ψ a a = 1 := hψ.self a
  -- the values at the third corner of a triangle at the edge
  have corner : ∀ t ∈ S, a ∈ t → b ∈ t → ∀ c ∈ t, c ≠ a → c ≠ b →
      (c ∉ W → (ψ a c = 1 ∨ ψ a c = FreeGroup.of i)) ∧
      (c ∈ W → ψ a c = 1 ∧ lab c = i ∧ ψ c b = FreeGroup.of i) := by
    intro t ht hat hbt c hct hca hcb
    have hn : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (ψ x y).norm ≤ 1 := fun x hx y hy hxy =>
      hM.norm_le {x, y} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hxy, t, ht,
        by simp [Finset.insert_subset_iff, hx, hy]⟩) x (by simp) y (by simp)
    have hmul : ψ a c * ψ c b = FreeGroup.of i := (hψ.mul t ht a hat c hct b hbt).trans hab
    have hcb' : ψ c b = (ψ a c)⁻¹ * FreeGroup.of i := by rw [← hmul]; group
    refine ⟨fun _ => eq_one_or_of_of_norm_le (hn a hat c hct hca.symm)
      (hcb' ▸ hn c hct b hbt hcb), fun hcW => ?_⟩
    obtain ⟨hva, -⟩ := hM.value t ht c hct hcW a hat
    obtain ⟨hvb, -⟩ := hM.value t ht c hct hcW b hbt
    have hac : ψ a c = (ψ c a)⁻¹ := hψ.inv c a
    rcases hva ha with e₁ | e₁ <;> rcases hvb hb with e₂ | e₂
    · rw [hac, e₁, e₂] at hmul
      simp [eq_comm] at hmul
    · rw [hac, e₁, e₂, inv_one, one_mul] at hmul
      exact ⟨by rw [hac, e₁, inv_one], FreeGroup.of_injective hmul, by rw [e₂, hmul]⟩
    · rw [hac, e₁, e₂, mul_one] at hmul
      have := congrArg (fun g => FreeGroup.lift (fun _ : κ => Multiplicative.ofAdd (1 : ℤ)) g) hmul
      simp [Multiplicative.ext_iff] at this
    · rw [hac, e₁, e₂, inv_mul_cancel] at hmul
      exact absurd hmul (FreeGroup.of_ne_one i).symm
  -- the pieces at the edge
  have piece : ∀ t ∈ S, a ∈ t → b ∈ t → ∃ c, c ≠ a ∧ c ≠ b ∧ c ≠ p ∧ c ∈ t ∧ t = {a, b, c} ∧
      insert p (t.erase a) = {p, b, c} ∧ insert p (t.erase b) = {p, a, c} := fun t ht hat hbt => by
    obtain ⟨c, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hsp.exists_eq ht hat hbt
    exact ⟨c, h₁, h₂, h₃, by rw [h₄]; simp, h₄, h₅, h₆⟩
  have hbdry : ∀ w, w ≠ p → (w ∈ vertices (boundary (splitEdge S a b p)) ↔
      w ∈ vertices (boundary S)) := by
    intro w hwp
    rw [hsp.boundary_splitEdge]
    split_ifs with hbd
    · simp only [TriangleSurface.mem_vertices, Finset.mem_union, Finset.mem_erase,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨e, ⟨-, he⟩ | rfl | rfl, hwe⟩
        · exact ⟨e, he, hwe⟩
        all_goals simp only [Finset.mem_insert, Finset.mem_singleton, hwp, false_or] at hwe
        all_goals subst hwe
        all_goals exact ⟨_, hbd, by simp⟩
      · rintro ⟨e, he, hwe⟩
        by_cases hee : e = {a, b}
        · subst hee
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwe
          rcases hwe with rfl | rfl
          exacts [⟨_, .inr (.inl rfl), by simp⟩, ⟨_, .inr (.inr rfl), by simp⟩]
        · exact ⟨e, .inl ⟨hee, he⟩, hwe⟩
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf x hx y hy
    rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at hf
    rcases hf with hf | ⟨v, hv, rfl⟩
    · obtain ⟨-, t, ht, hft⟩ := TriangleSurface.mem_edges.1 (Finset.mem_of_mem_erase hf)
      rw [hold x y (hne_p t ht x (hft hx)) (hne_p t ht y (hft hy))]
      exact hM.norm_le f (Finset.mem_of_mem_erase hf) x hx y hy
    · obtain ⟨t, ht, hat, hbt, hvt⟩ := IsSplittable.mem_corners.1 hv
      have hvp := hne_p t ht v hvt
      have key : (ψ' p v).norm ≤ 1 := by
        rw [hnew v hvp]
        rcases eq_or_ne v a with rfl | hva
        · rw [h1a, FreeGroup.norm_one]; omega
        · exact hM.norm_le {a, v} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hva.symm, t, ht,
            by simp [Finset.insert_subset_iff, hat, hvt]⟩) a (by simp) v (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rw [hψ'.self, FreeGroup.norm_one]; omega
      · exact key
      · rw [hψ'.inv, FreeGroup.norm_inv_eq]; exact key
      · rw [hψ'.self, FreeGroup.norm_one]; omega
  · intro s hs
    obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨hat, hbt, rfl | rfl⟩⟩ := mem_splitEdge.1 hs
    · obtain ⟨x, hx, hxW⟩ := hM.exists_old s ht
      exact ⟨x, hx, by simp [hne_p s ht x hx, hxW]⟩
    · exact ⟨b, by simp [hbt, hsp.ne.symm], by simp [hpb.symm, hb]⟩
    · exact ⟨a, by simp [hat, hsp.ne], by simp [hpa.symm, ha]⟩
  · intro e he
    rw [hsp.boundary_splitEdge] at he
    have old : e ∈ boundary S → ∃ x ∈ e, x ∉ insert p W := fun he => by
      obtain ⟨x, hx, hxW⟩ := hM.boundary_old e he
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
      exact ⟨x, hx, by simp [hne_p t ht x (het hx), hxW]⟩
    split_ifs at he with hbd
    · simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with ⟨-, he⟩ | rfl | rfl
      exacts [old he, ⟨a, by simp, by simp [hpa.symm, ha]⟩, ⟨b, by simp, by simp [hpb.symm, hb]⟩]
    · exact old he
  · intro s hs w hws hwW x hxs
    obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨hat, hbt, hs'⟩⟩ := mem_splitEdge.1 hs
    · have hwp := hne_p s ht w hws
      have hxp := hne_p s ht x hxs
      simp only [Finset.mem_insert, hwp, hxp, false_or] at hwW ⊢
      rw [hold w x hwp hxp, hlabW w hwW]
      exact ⟨fun h => (hM.value s ht w hws hwW x hxs).1 h, fun h => ⟨((hM.value s ht w hws hwW x
        hxs).2 h).1, (hlabW x h).trans ((hM.value s ht w hws hwW x hxs).2 h).2⟩⟩
    have mem : ∀ z ∈ s, z = p ∨ z ∈ t := fun z hz => by
      rcases hs' with rfl | rfl <;> exact (Finset.mem_insert.1 hz).imp id Finset.mem_of_mem_erase
    rcases mem w hws with rfl | hwt
    · rcases mem x hxs with rfl | hxt
      · exact ⟨fun h => absurd (Finset.mem_insert_self _ _) h, fun _ => ⟨hψ'.self _, rfl⟩⟩
      have hxp := hne_p t ht x hxt
      simp only [Finset.mem_insert, hxp, false_or]
      rw [hnew x hxp, hlab', Function.update_self]
      by_cases hxa : x = a
      · subst hxa
        exact ⟨fun _ => .inl h1a, fun h => absurd h ha⟩
      by_cases hxb : x = b
      · subst hxb
        exact ⟨fun _ => .inr hab, fun h => absurd h hb⟩
      exact ⟨(corner t ht hat hbt x hxt hxa hxb).1, fun h =>
        ⟨((corner t ht hat hbt x hxt hxa hxb).2 h).1,
          by rw [← hlab', hlabW x h]; exact ((corner t ht hat hbt x hxt hxa hxb).2 h).2.1⟩⟩
    · have hwp := hne_p t ht w hwt
      simp only [Finset.mem_insert, hwp, false_or] at hwW
      rw [hlabW w hwW]
      rcases mem x hxs with rfl | hxt
      · have hwab : w ≠ a ∧ w ≠ b := ⟨fun e => ha (e ▸ hwW), fun e => hb (e ▸ hwW)⟩
        obtain ⟨h₁, h₂, -⟩ := (corner t ht hat hbt w hwt hwab.1 hwab.2).2 hwW
        refine ⟨fun h => absurd (Finset.mem_insert_self _ _) h, fun _ => ⟨?_, ?_⟩⟩
        · rw [hψ'.inv, hnew w hwp, h₁, inv_one]
        · rw [hlab', Function.update_self, h₂]
      · have hxp := hne_p t ht x hxt
        simp only [Finset.mem_insert, hxp, false_or]
        rw [hold w x hwp hxp]
        exact ⟨(hM.value t ht w hwt hwW x hxt).1, fun h => ⟨((hM.value t ht w hwt hwW x hxt).2 h).1,
          (hlabW x h).trans ((hM.value t ht w hwt hwW x hxt).2 h).2⟩⟩
  · intro s hs u hu hsu w hw w' hw' hww hws hw's hwu hw'u x hxs y hyu hxW hyW
    simp only [Finset.mem_insert, not_or] at hxW hyW
    -- a triangle at the edge has no two midpoints
    have par : ∀ s ∈ splitEdge S a b p, ∀ v ∈ s, ∀ v' ∈ s, v ≠ v' → v ∈ W → v' ∈ W →
        s ∈ S := by
      intro s hs v hv v' hv' hvv hvW hv'W
      obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨hat, hbt, hs'⟩⟩ := mem_splitEdge.1 hs
      · exact ht
      obtain ⟨c, hca, hcb, hcp, hct, htc, e₁, e₂⟩ := piece t ht hat hbt
      exfalso
      rcases hs' with rfl | rfl
      · rw [e₁] at hv hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
        grind
      · rw [e₂] at hv hv'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
        grind
    -- at the new midpoint the two ends tell the pieces apart
    have atp : ∀ s ∈ splitEdge S a b p, ∀ u ∈ splitEdge S a b p, s ≠ u → ∀ v ∈ W,
        p ∈ s → v ∈ s → p ∈ u → v ∈ u → ∀ x ∈ s, ∀ y ∈ u, x ≠ p → x ∉ W → y ≠ p → y ∉ W →
          ψ' p x ≠ ψ' p y := by
      intro s hs u hu hsu v hvW hps hvs hpu hvu x hxs y hyu hxp hxW hyp hyW
      obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨hat, hbt, hs'⟩⟩ := mem_splitEdge.1 hs
      · exact absurd hps (hsp.notMem_of_mem ht)
      obtain ⟨t', ht', ⟨-, rfl⟩ | ⟨hat', hbt', hu'⟩⟩ := mem_splitEdge.1 hu
      · exact absurd hpu (hsp.notMem_of_mem ht')
      obtain ⟨c, hca, hcb, hcp, hct, htc, e₁, e₂⟩ := piece t ht hat hbt
      obtain ⟨c', hca', hcb', hcp', hct', htc', e₁', e₂'⟩ := piece t' ht' hat' hbt'
      have hvc : v = c ∧ v = c' := by
        constructor
        · rcases hs' with rfl | rfl
          · rw [e₁] at hvs; simp at hvs; grind
          · rw [e₂] at hvs; simp at hvs; grind
        · rcases hu' with rfl | rfl
          · rw [e₁'] at hvu; simp at hvu; grind
          · rw [e₂'] at hvu; simp at hvu; grind
      obtain ⟨rfl, rfl⟩ := hvc
      rw [← htc'] at htc
      subst htc
      rw [hnew x hxp, hnew y hyp]
      have hxy : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        rcases hs' with rfl | rfl <;> rcases hu' with rfl | rfl
        · exact absurd rfl hsu
        · rw [e₁'] at hxs; rw [e₂'] at hyu; simp at hxs hyu; grind
        · rw [e₂'] at hxs; rw [e₁'] at hyu; simp at hxs hyu; grind
        · exact absurd rfl hsu
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h1a, hab]; exact (FreeGroup.of_ne_one i).symm
      · rw [h1a, hab]; exact FreeGroup.of_ne_one i
    simp only [Finset.mem_insert] at hw hw'
    rcases hw with rfl | hw
    · rcases hw' with rfl | hw'
      · exact absurd rfl hww
      · exact atp s hs u hu hsu w' hw' hws hw's hwu hw'u x hxs y hyu hxW.1 hxW.2 hyW.1 hyW.2
    rcases hw' with rfl | hw'
    · have h := atp s hs u hu hsu w hw hw's hws hw'u hwu x hxs y hyu hxW.1 hxW.2 hyW.1 hyW.2
      intro e
      refine h ?_
      rw [← hψ'.mul s hs w' hw's w hws x hxs, ← hψ'.mul u hu w' hw'u w hwu y hyu, e]
    · have hsS := par s hs w hws w' hw's hww hw hw'
      have huS := par u hu w hwu w' hw'u hww hw hw'
      rw [hold w x (hne_p s hsS w hws) hxW.1, hold w y (hne_p u huS w hwu) hyW.1]
      exact hM.sides s hsS u huS hsu w hw w' hw' hww hws hw's hwu hw'u x hxs y hyu hxW.2 hyW.2
  · intro w hw
    rw [sum_splitEdge hsp]
    simp only [Finset.mem_insert] at hw
    rcases hw with rfl | hw
    · -- the new midpoint
      have hcount : ∀ t ∈ S, (if a ∈ t ∧ b ∈ t then
          crossWeight (insert w W) ψ' (insert w (t.erase a)) w +
            crossWeight (insert w W) ψ' (insert w (t.erase b)) w
          else crossWeight (insert w W) ψ' t w) = if {a, b} ⊆ t then 2 else 0 := by
        intro t ht
        by_cases habt : a ∈ t ∧ b ∈ t
        swap
        · rw [if_neg habt, if_neg (fun h => habt ⟨h (by simp), h (by simp)⟩), crossWeight,
            if_neg (hsp.notMem_of_mem ht)]
        rw [if_pos habt, if_pos (by simp [Finset.insert_subset_iff, habt.1, habt.2])]
        obtain ⟨c, hca, hcb, hcp, hct, htc, e₁, e₂⟩ := piece t ht habt.1 habt.2
        have cell : ∀ d, d ≠ w → d ∉ W → d ≠ c →
            crossWeight (insert w W) ψ' {w, d, c} w =
              (if c ∉ W ∧ ψ d c ≠ 1 then 2 else 0) + if c ∈ W then 1 else 0 := by
          intro d hdp hdW hdc
          rw [crossWeight, if_pos (by simp)]
          congr 1
          · by_cases h : c ∉ W ∧ ψ d c ≠ 1
            · rw [if_pos h, if_pos ⟨d, by simp, c, by simp, by simp [hdp, hdW],
                by simp [hcp, h.1], by rw [hold d c hdp hcp]; exact h.2⟩]
            · rw [if_neg h, if_neg]
              rintro ⟨x, hx, y, hy, hxW, hyW, hxy⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy hxW hyW
              refine h ?_
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
              all_goals first
                | exact absurd rfl hxW.1
                | exact absurd rfl hyW.1
                | exact absurd (hψ'.self _) hxy
                | exact ⟨hyW.2, by rwa [hold _ _ hdp hcp] at hxy⟩
                | exact ⟨hxW.2, fun e => hxy (by rw [hold _ _ hcp hdp, hψ.inv, e, inv_one])⟩
          · have : ((({w, d, c} : Finset α)).erase w).filter (· ∈ insert w W) =
                if c ∈ W then {c} else ∅ := by
              ext z
              split_ifs with hc <;>
                simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_singleton, Finset.notMem_empty, iff_false] <;> grind
            rw [this]
            split_ifs <;> simp
        rw [e₁, e₂, cell b hpb.symm hb hcb.symm, cell a hpa.symm ha hca.symm]
        by_cases hcW : c ∈ W
        · simp [hcW]
        · have hmul : ψ a c * ψ c b = FreeGroup.of i :=
            (hψ.mul t ht a habt.1 c hct b habt.2).trans hab
          rcases (corner t ht habt.1 habt.2 c hct hca hcb).1 hcW with e | e
          · rw [e, one_mul] at hmul
            have : ψ b c ≠ 1 := fun h => FreeGroup.of_ne_one i
              (by rw [← hmul, hψ.inv b c, h, inv_one])
            simp [hcW, e, this]
          · rw [e, mul_eq_left] at hmul
            have : ψ b c = 1 := by rw [hψ.inv c b, hmul, inv_one]
            simp [hcW, e, this, FreeGroup.of_ne_one]
      rw [Finset.sum_congr rfl hcount, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      show degree S {a, b} * 2 = _
      by_cases hbd : ({a, b} : Finset α) ∈ boundary S
      · rw [(TriangleSurface.mem_boundary.1 hbd).2, if_pos]
        rw [hsp.boundary_splitEdge, if_pos hbd]
        exact TriangleSurface.mem_vertices.2 ⟨{w, a}, by simp, by simp⟩
      · rw [show degree S {a, b} = 2 from degree_eq_two hS.degree_le
          (Finset.mem_sdiff.2 ⟨hsp.mem_edges, hbd⟩), if_neg]
        rw [hsp.boundary_splitEdge, if_neg hbd]
        exact fun h => hsp.notMem (vertices_boundary_subset h)
    · -- an old midpoint
      have hwp : w ≠ p := fun e => hW (e ▸ hw)
      rw [if_congr (hbdry w hwp) rfl rfl, ← hM.weight w hw]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hsame : crossWeight (insert p W) ψ' t w = crossWeight W ψ t w := by
        have hfil : (t.erase w).filter (· ∈ insert p W) = (t.erase w).filter (· ∈ W) :=
          Finset.filter_congr fun z hz => by simp [hne_p t ht z (Finset.mem_of_mem_erase hz)]
        have hiff : (∃ x ∈ t, ∃ y ∈ t, x ∉ insert p W ∧ y ∉ insert p W ∧ ψ' x y ≠ 1) ↔
            ∃ x ∈ t, ∃ y ∈ t, x ∉ W ∧ y ∉ W ∧ ψ x y ≠ 1 :=
          exists_congr fun x => and_congr_right fun hx => exists_congr fun y =>
            and_congr_right fun hy => by
              simp [hne_p t ht x hx, hne_p t ht y hy,
                hold x y (hne_p t ht x hx) (hne_p t ht y hy)]
        rw [crossWeight, crossWeight, hfil]
        simp only [hiff]
        congr
      split_ifs with habt
      swap
      · exact hsame
      obtain ⟨c, hca, hcb, hcp, hct, htc, e₁, e₂⟩ := piece t ht habt.1 habt.2
      rw [e₁, e₂]
      by_cases hwt : w ∈ t
      · obtain rfl : w = c := by
          rw [htc] at hwt
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwt
          rcases hwt with rfl | rfl | rfl
          exacts [absurd hw ha, absurd hw hb, rfl]
        have cell : ∀ d, d ≠ p → d ∉ W → d ≠ w → crossWeight (insert p W) ψ' {p, d, w} w = 1 := by
          intro d hdp hdW hdw
          rw [crossWeight, if_pos (by simp), if_neg]
          · have : ((({p, d, w} : Finset α)).erase w).filter (· ∈ insert p W) = {p} := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
                Finset.mem_singleton]
              grind
            rw [this]
            rfl
          · rintro ⟨x, hx, y, hy, hxW, hyW, hxy⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy hxW hyW
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            all_goals first
              | exact absurd rfl hxW.1
              | exact absurd rfl hyW.1
              | exact absurd (hψ'.self _) hxy
              | exact absurd hw hxW.2
              | exact absurd hw hyW.2
        rw [cell b hpb.symm hb hcb.symm, cell a hpa.symm ha hca.symm, crossWeight, if_pos hwt,
          if_pos ⟨a, habt.1, b, habt.2, ha, hb, by rw [hab]; exact FreeGroup.of_ne_one i⟩]
        have : (t.erase w).filter (· ∈ W) = ∅ := Finset.filter_eq_empty_iff.2 fun z hz => by
          rw [htc] at hz
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz.2 with rfl | rfl | rfl
          exacts [ha, hb, absurd rfl hz.1]
        simp [this]
      · have hwabc : w ∉ ({p, b, c} : Finset α) ∧ w ∉ ({p, a, c} : Finset α) := by
          rw [htc] at hwt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwt ⊢
          exact ⟨⟨hwp, hwt.2.1, hwt.2.2⟩, hwp, hwt.1, hwt.2.2⟩
        rw [crossWeight, crossWeight, crossWeight, if_neg hwabc.1, if_neg hwabc.2, if_neg hwt]

/-- **The valencies of the curves.**  Without letters between old points one edge of the curves
ends at a midpoint on the boundary and two at every other. -/
theorem IsMarked.card_curve_at (hM : IsMarked S ψ W lab) (hS : IsSurface S)
    (hzero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → ψ x y = 1) {w : α} (hw : w ∈ W) :
    ((edges S).filter fun e => w ∈ e ∧ e ⊆ W).card =
      if w ∈ vertices (boundary S) then 1 else 2 := by
  classical
  set E := (edges S).filter fun e => w ∈ e ∧ e ⊆ W
  have h := hM.weight w hw
  have hterm : ∀ t ∈ S, crossWeight W ψ t w = (E.filter (· ⊆ t)).card := by
    intro t ht
    have h3 : ∀ x ∈ t, ∀ y ∈ t, x ∉ W → y ∉ W → ψ x y = 1 := fun x hx y hy hxW hyW => by
      rcases eq_or_ne x y with rfl | hxy
      · obtain ⟨z, hz, hzx⟩ : ∃ z ∈ t, z ≠ x :=
          Finset.exists_mem_ne (by rw [hS.card_eq t ht]; omega) x
        have he : ({x, z} : Finset α) ∈ edges S := TriangleSurface.mem_edges.2
          ⟨Finset.card_pair hzx.symm, t, ht, by simp [Finset.insert_subset_iff, hx, hz]⟩
        exact hzero _ he x (by simp) x (by simp) hxW hxW
      · exact hzero {x, y} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hxy, t, ht,
          by simp [Finset.insert_subset_iff, hx, hy]⟩) x (by simp) y (by simp) hxW hyW
    rw [crossWeight]
    split_ifs with hwt hpair
    · obtain ⟨x, hx, y, hy, hxW, hyW, hxy⟩ := hpair
      exact absurd (h3 x hx y hy hxW hyW) hxy
    · rw [Nat.zero_add]
      refine (Finset.card_bij (fun z _ => ({w, z} : Finset α)) ?_ ?_ ?_)
      · intro z hz
        obtain ⟨hz, hzW⟩ := Finset.mem_filter.1 hz
        obtain ⟨hzw, hzt⟩ := Finset.mem_erase.1 hz
        have hsub : ({w, z} : Finset α) ⊆ t := by simp [Finset.insert_subset_iff, hwt, hzt]
        exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨TriangleSurface.mem_edges.2
          ⟨Finset.card_pair hzw.symm, t, ht, hsub⟩, by simp,
            by simp [Finset.insert_subset_iff, hw, hzW]⟩, hsub⟩
      · intro z hz z' hz' e
        have : z ∈ ({w, z'} : Finset α) := e ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left (Finset.mem_erase.1 (Finset.mem_filter.1 hz).1).1
      · intro e he
        obtain ⟨he, het⟩ := Finset.mem_filter.1 he
        obtain ⟨he, hwe, heW⟩ := Finset.mem_filter.1 he
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (show (e.erase w).card = 1 by
          rw [Finset.card_erase_of_mem hwe, (TriangleSurface.mem_edges.1 he).1])
        have hze : z ∈ e.erase w := hz ▸ Finset.mem_singleton_self z
        exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hze).1,
          het (Finset.mem_of_mem_erase hze)⟩, heW (Finset.mem_of_mem_erase hze)⟩,
          by rw [← Finset.insert_erase hwe, hz]⟩
    · exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he het =>
        hwt (het (Finset.mem_filter.1 he).2.1))).symm
  have hdeg : ∀ e ∈ E, degree S e = 2 := fun e he => by
    obtain ⟨he, -, heW⟩ := Finset.mem_filter.1 he
    refine degree_eq_two hS.degree_le (Finset.mem_sdiff.2 ⟨he, fun hb => ?_⟩)
    obtain ⟨x, hx, hxW⟩ := hM.boundary_old e hb
    exact hxW (heW hx)
  rw [Finset.sum_congr rfl hterm] at h
  have hswap : ∑ t ∈ S, (E.filter (· ⊆ t)).card = E.card * 2 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter]
    exact hdeg e he
  rw [hswap] at h
  split_ifs at h ⊢ <;> omega

end Step

end LowDimensionalTopology.Tower
