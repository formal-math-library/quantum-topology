/-
Levels of a function near a totally disconnected set of zeros.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Profinite

/-!
# Sheets over a point

The zeros of a continuous function on a compact space may be totally disconnected.  Then the
components of its sublevel sets are small, and there are two levels with the same components near
the zeros.

## Main result

* `BareCurves.Sheets.exists_levels`
-/

open Filter Set Topology

namespace BareCurves.Sheets

variable {S : Type*} [TopologicalSpace S] {g : S → ℝ}

/-- Components of a sublevel set are exhausted by those of smaller levels. -/
theorem exists_mem_connectedComponentIn [LocallyConnectedSpace S] (hg : Continuous g) {b : ℝ}
    {p q : S} (h : q ∈ connectedComponentIn {x | g x < b} p) :
    ∃ a < b, q ∈ connectedComponentIn {x | g x < a} p := by
  have ho (a : ℝ) (x : S) : IsOpen (connectedComponentIn {x | g x < a} x) :=
    (isOpen_lt hg continuous_const).connectedComponentIn
  have hm {a a' : ℝ} (h : a ≤ a') (x : S) : connectedComponentIn {x | g x < a} x ⊆
    connectedComponentIn {x | g x < a'} x := connectedComponentIn_mono x fun _ hx => hx.trans_le h
  have hp : p ∈ {x | g x < b} := connectedComponentIn_nonempty_iff.1 ⟨q, h⟩
  have h1 : connectedComponentIn {x | g x < b} p ⊆
      ⋃ a < b, connectedComponentIn {x | g x < a} p := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (isOpen_biUnion fun a _ => ho a p) ?_ fun x ⟨hx, hx'⟩ => ?_
    · obtain ⟨a, ha, hab⟩ := exists_between (show g p < b from hp)
      exact ⟨p, mem_connectedComponentIn hp, mem_biUnion hab (mem_connectedComponentIn ha)⟩
    · obtain ⟨a, ha, hab⟩ := exists_between (show g x < b from connectedComponentIn_subset _ p hx')
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ (ho a x) (mem_connectedComponentIn ha)
      obtain ⟨a', hab', hy'⟩ := mem_iUnion₂.1 hy'
      refine mem_biUnion (max_lt hab hab') ?_
      rw [connectedComponentIn_eq (hm (le_max_right a a') p hy'),
        ← connectedComponentIn_eq (hm (le_max_left a a') x hy)]
      exact mem_connectedComponentIn (ha.trans_le (le_max_left a a'))
  simpa using h1 h

/-- Components of small sublevel sets are small, if the zeros are totally disconnected. -/
theorem eventually_notMem_connectedComponentIn [CompactSpace S] [T2Space S] (hg : Continuous g)
    (hg0 : ∀ p, 0 ≤ g p) (h : IsTotallyDisconnected {p | g p = 0}) {Q : Set (S × S)} (hQ : IsOpen Q)
    (hQ' : ∀ p, (p, p) ∈ Q) : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ y ∈ Qᶜ,
      y.2 ∉ connectedComponentIn {x | g x < b} y.1 := by
  refine hQ.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
  rcases (hg0 y.1).lt_or_eq with h1 | h1
  · have h2 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, y), z.1 < g z.2.1 :=
      (isOpen_lt continuous_fst (by fun_prop)).mem_nhds h1
    filter_upwards [h2] with z hz h3
    exact (connectedComponentIn_nonempty_iff.1 ⟨_, h3⟩ : z.2.1 ∈ {x | g x < z.1}).not_gt hz
  rcases (hg0 y.2).lt_or_eq with h2 | h2
  · have h3 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, y), z.1 < g z.2.2 :=
      (isOpen_lt continuous_fst (by fun_prop)).mem_nhds h2
    filter_upwards [h3] with z hz h3
    exact (connectedComponentIn_subset {x | g x < z.1} _ h3 : g z.2.2 < z.1).not_gt hz
  set K := {p | g p = 0}
  have hK : IsClosed K := isClosed_eq hg continuous_const
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 h
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have hne : (⟨y.1, h1.symm⟩ : K) ≠ ⟨y.2, h2.symm⟩ := fun h3 => hy <| by
    rw [show y = (y.1, y.1) from Prod.ext rfl (congrArg Subtype.val h3).symm]
    exact hQ' y.1
  obtain ⟨U, hU, hpU, hqU⟩ := exists_isClopen_of_totally_separated hne
  obtain ⟨A, B, hA, hB, hUA, hUB, hAB⟩ := SeparatedNhds.of_isCompact_isCompact
    (hU.1.isCompact.image continuous_subtype_val)
    (hU.compl.1.isCompact.image continuous_subtype_val)
    ((disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
  have h3 : ∀ᶠ b in 𝓝 (0 : ℝ), ∀ x ∈ (A ∪ B)ᶜ, b < g x := by
    refine (hA.union hB).isClosed_compl.isCompact.eventually_forall_of_forall_eventually
      fun x hx => (isOpen_lt continuous_fst (by fun_prop)).mem_nhds ((hg0 x).lt_of_ne fun h3 => ?_)
    by_cases h4 : (⟨x, h3.symm⟩ : K) ∈ U
    · exact hx (.inl (hUA (mem_image_of_mem _ h4)))
    · exact hx (.inr (hUB ⟨_, h4, rfl⟩))
  have h4 : ∀ᶠ z : ℝ × S × S in 𝓝 (0, y), z.2.1 ∈ A ∧ z.2.2 ∈ B :=
    continuous_snd.tendsto (0, y) |>.eventually ((hA.prod hB).mem_nhds
      ⟨hUA (mem_image_of_mem _ hpU), hUB (mem_image_of_mem _ hqU)⟩)
  filter_upwards [h4, continuous_fst.tendsto (0, y) |>.eventually h3] with z hz h3 h5
  have h6 := connectedComponentIn_subset {x | g x < z.1} z.2.1
  obtain ⟨x, -, hx⟩ := isPreconnected_connectedComponentIn A B hA hB (fun x hx => by
    by_contra h7
    exact (h3 x h7).not_gt (h6 hx)) ⟨_, mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, h5⟩), hz.1⟩ ⟨_, h5, hz.2⟩
  exact hAB.notMem_of_mem_left hx.1 hx.2

/-- **Sheets over a point** with a totally disconnected fibre: there are two levels with the same
small components near the fibre. -/
theorem exists_levels [CompactSpace S] [T2Space S] [LocallyConnectedSpace S] (hg : Continuous g)
    (hg0 : ∀ p, 0 ≤ g p) (h : IsTotallyDisconnected {p | g p = 0}) {Q : Set (S × S)} (hQ : IsOpen Q)
    (hQ' : ∀ p, (p, p) ∈ Q) {R : ℝ} (hR : 0 < R) :
    ∃ a b ρ, 0 < ρ ∧ 2 * ρ ≤ a ∧ a < b ∧ b ≤ 2 * a ∧ b ≤ R ∧
      (∀ p, ∀ q ∈ connectedComponentIn {x | g x < b} p, (p, q) ∈ Q) ∧
      ∀ p q, g p ≤ ρ → g q ≤ ρ → q ∈ connectedComponentIn {x | g x < b} p →
        q ∈ connectedComponentIn {x | g x < a} p := by
  obtain ⟨b, ⟨hb, hbR⟩, hb0⟩ := (((eventually_notMem_connectedComponentIn hg hg0 h hQ hQ').and
    (eventually_le_nhds hR)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set K := {p | g p ≤ b / 4}
  have hK : IsCompact K := (isClosed_le hg continuous_const).isCompact
  have ho (a : ℝ) (x : S) : IsOpen (connectedComponentIn {x | g x < a} x) :=
    (isOpen_lt hg continuous_const).connectedComponentIn
  have h1 : ∀ᶠ z : ℝ × S × S in 𝓝[<] b ×ˢ 𝓝ˢ (K ×ˢ K),
      z.2.2 ∈ connectedComponentIn {x | g x < b} z.2.1 →
        z.2.2 ∈ connectedComponentIn {x | g x < z.1} z.2.1 := by
    refine (hK.prod hK).mem_prod_nhdsSet_of_forall fun y hy => ?_
    by_cases h1 : y.2 ∈ connectedComponentIn {x | g x < b} y.1
    · obtain ⟨a, hab, ha⟩ := exists_mem_connectedComponentIn hg h1
      filter_upwards [prod_mem_prod (Ico_mem_nhdsLT hab) (((ho a y.1).prod (ho a y.1)).mem_nhds
        ⟨mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, ha⟩), ha⟩)] with z hz _
      have h2 := hz.2.2
      rw [connectedComponentIn_eq hz.2.1] at h2
      exact connectedComponentIn_mono _ (fun x hx => hx.trans_le hz.1.1) h2
    · have h2 {p : S} (hp : g p ≤ b / 4) : p ∈ connectedComponentIn {x | g x < b} p :=
        mem_connectedComponentIn (hp.trans_lt (by linarith [show 0 < b from hb0]))
      filter_upwards [prod_mem_prod univ_mem (((ho b y.1).prod (ho b y.2)).mem_nhds
        ⟨h2 hy.1, h2 hy.2⟩)] with z hz h3
      rw [← connectedComponentIn_eq hz.2.1] at h3
      refine (h1 ?_).elim
      rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq hz.2.2]
      exact h2 hy.2
  obtain ⟨a, h1, ha, hab⟩ := (h1.curry.and (Ico_mem_nhdsLT (half_lt_self hb0))).exists
  exact ⟨a, b, b / 4, by linarith [show 0 < b from hb0], by linarith, hab, by linarith, hbR,
    fun p q hq => by_contra fun h2 => hb (p, q) h2 hq,
    fun p q hp hq => h1.self_of_nhdsSet (p, q) ⟨hp, hq⟩⟩

end BareCurves.Sheets
