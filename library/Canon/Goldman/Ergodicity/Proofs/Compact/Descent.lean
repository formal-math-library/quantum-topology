/-
Connected zero sets of functions without traps.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Descent to the zero set

Let `h ≥ 0` be a continuous function with compact sublevels on a connected, locally connected
Hausdorff space such that every point of positive value is in the closure of the strict sublevel
of its value and has a neighbourhood that this sublevel meets in a preconnected set.  Then the
zero set is connected: two zeros lie in one component of every strict sublevel, as the infimum of
the values at which they do can be neither attained nor positive.

## Main results

* `Goldman.CompactErgodicity.isPreconnected_iInter_of_antitone`: decreasing compact connected sets.
* `Goldman.CompactErgodicity.isConnected_setOf_eq_zero`: the zero set is connected.
-/

open Set Filter
open scoped Topology

namespace Goldman.CompactErgodicity

variable {X : Type*} [TopologicalSpace X]

/-- The intersection of a decreasing sequence of compact preconnected sets of a Hausdorff space
is preconnected. -/
theorem isPreconnected_iInter_of_antitone [T2Space X] {K : ℕ → Set X} (hK : Antitone K)
    (hc : ∀ k, IsCompact (K k)) (hp : ∀ k, IsPreconnected (K k)) : IsPreconnected (⋂ k, K k) := by
  set L := ⋂ k, K k
  have hL : IsCompact L :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun k => (hc k).isClosed) (iInter_subset K 0)
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hLuv huv
  obtain ⟨U, V, hU, hV, hLU, hLV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hL.inter_right hu) (hL.inter_right hv)
      (Set.disjoint_left.2 fun x hx hx' => huv.subset ⟨hx.1, hx.2, hx'.2⟩)
  by_contra hcon
  rw [not_or, Set.not_subset, Set.not_subset] at hcon
  obtain ⟨⟨a, haL, hau⟩, ⟨b, hbL, hbv⟩⟩ := hcon
  have ha : a ∈ V := hLV ⟨haL, (hLuv haL).resolve_left hau⟩
  have hb : b ∈ U := hLU ⟨hbL, (hLuv hbL).resolve_right hbv⟩
  have hne : ∀ k, (K k \ (U ∪ V)).Nonempty := fun k => by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    obtain ⟨z, -, hzU, hzV⟩ := hp k U V hU hV h ⟨b, mem_iInter.1 hbL k, hb⟩
      ⟨a, mem_iInter.1 haL k, ha⟩
    exact Set.disjoint_left.1 hUV hzU hzV
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun k => K k \ (U ∪ V)) (fun k => sdiff_subset_sdiff_left (hK (Nat.le_succ k))) hne
    ((hc 0).diff (hU.union hV)) fun k => (hc k).isClosed.sdiff (hU.union hV)
  rw [mem_iInter] at hz
  have hzL : z ∈ L := mem_iInter.2 fun k => (hz k).1
  rcases hLuv hzL with h | h
  · exact (hz 0).2 (Or.inl (hLU ⟨hzL, h⟩))
  · exact (hz 0).2 (Or.inr (hLV ⟨hzL, h⟩))

variable [LocallyConnectedSpace X] {h : X → ℝ}

/-- Two points in one component of a strict sublevel are in one component of a lower one. -/
theorem exists_lt_mem_connectedComponentIn (hh : Continuous h) {s : Set X} {a b : X}
    (hs : IsPreconnected s) (ha : a ∈ s) (hb : b ∈ s) {c : ℝ} (hsc : ∀ x ∈ s, h x < c) :
    ∃ c' < c, b ∈ connectedComponentIn {x | h x < c'} a := by
  set W : Set X := ⋃ c' ∈ Iio c, connectedComponentIn {x | h x < c'} a
  have hopen : ∀ c', IsOpen (connectedComponentIn {x | h x < c'} a) := fun c' =>
    (isOpen_lt hh continuous_const).connectedComponentIn
  have hmono : ∀ {c₁ c₂ : ℝ}, c₁ ≤ c₂ →
      connectedComponentIn {x | h x < c₁} a ⊆ connectedComponentIn {x | h x < c₂} a :=
    fun h12 => connectedComponentIn_mono a fun x hx => lt_of_lt_of_le hx h12
  have hsW : s ⊆ W := by
    refine hs.subset_of_closure_inter_subset (isOpen_biUnion fun c' _ => hopen c') ?_ ?_
    · obtain ⟨c', h1, h2⟩ := exists_between (hsc a ha)
      exact ⟨a, ha, mem_biUnion (mem_Iio.2 h2) (mem_connectedComponentIn h1)⟩
    · rintro x ⟨hxcl, hxs⟩
      obtain ⟨c₁, h1, h2⟩ := exists_between (hsc x hxs)
      set N := connectedComponentIn {y | h y < c₁} x
      obtain ⟨y, hyN, hyW⟩ := mem_closure_iff.1 hxcl N
        (isOpen_lt hh continuous_const).connectedComponentIn (mem_connectedComponentIn h1)
      obtain ⟨c₂, hc₂, hy⟩ := mem_iUnion₂.1 hyW
      refine mem_biUnion (show max c₁ c₂ ∈ Iio c from max_lt h2 hc₂) ?_
      have hN : N ⊆ connectedComponentIn {z | h z < max c₁ c₂} x :=
        connectedComponentIn_mono x fun z hz => lt_of_lt_of_le hz.out (le_max_left _ _)
      rw [connectedComponentIn_eq (hmono (le_max_right c₁ c₂) hy),
        ← connectedComponentIn_eq (hN hyN)]
      exact mem_connectedComponentIn (lt_of_lt_of_le h1 (le_max_left _ _))
  obtain ⟨c', hc', hb'⟩ := mem_iUnion₂.1 (hsW hb)
  exact ⟨c', hc', hb'⟩

variable [T2Space X]

omit [LocallyConnectedSpace X] in
/-- Two points in one component of every strict sublevel above `c` are in one connected set of
values at most `c`. -/
theorem exists_isPreconnected_le (hh : Continuous h) (hc : ∀ c, IsCompact {x | h x ≤ c})
    {a b : X} {c : ℝ} (hab : ∀ c' > c, b ∈ connectedComponentIn {x | h x < c'} a) :
    ∃ L, IsPreconnected L ∧ a ∈ L ∧ b ∈ L ∧ ∀ x ∈ L, h x ≤ c := by
  set K : ℕ → Set X := fun k =>
    closure (connectedComponentIn {x | h x < c + 1 / ((k : ℝ) + 1)} a)
  have hpos : ∀ k : ℕ, c < c + 1 / ((k : ℝ) + 1) := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hle : ∀ k, K k ⊆ {x | h x ≤ c + 1 / ((k : ℝ) + 1)} := fun k =>
    closure_minimal ((connectedComponentIn_subset _ _).trans fun x hx => le_of_lt hx.out)
      (isClosed_le hh continuous_const)
  refine ⟨⋂ k, K k, isPreconnected_iInter_of_antitone (fun i j hij => ?_)
    (fun k => (hc _).of_isClosed_subset isClosed_closure (hle k))
    (fun k => isPreconnected_connectedComponentIn.closure), ?_, ?_, fun x hx => ?_⟩
  · refine closure_mono (connectedComponentIn_mono a fun x (hx : h x < _) => ?_)
    have : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    show h x < _
    linarith
  · refine mem_iInter.2 fun k => subset_closure (mem_connectedComponentIn ?_)
    exact (connectedComponentIn_nonempty_iff.1 ⟨b, hab _ (hpos k)⟩)
  · exact mem_iInter.2 fun k => subset_closure (hab _ (hpos k))
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    have := hle k (mem_iInter.1 hx k)
    simp only [mem_ofPred_eq] at this
    linarith

/-- **Descent.**  A continuous `h ≥ 0` with compact sublevels, each positive value of which has
below it a non-trivial connected piece near each of its points, has a connected zero set. -/
theorem isConnected_setOf_eq_zero [PreconnectedSpace X] [Nonempty X] (hh : Continuous h)
    (h0 : ∀ x, 0 ≤ h x) (hc : ∀ c, IsCompact {x | h x ≤ c})
    (hcl : ∀ x, 0 < h x → x ∈ closure {y | h y < h x})
    (hloc : ∀ x, 0 < h x → ∃ W ∈ 𝓝 x, IsPreconnected (W ∩ {y | h y < h x})) :
    IsConnected {x | h x = 0} := by
  have hne : {x | h x = 0}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨x, hx, hmin⟩ := (hc (h x₀)).exists_isMinOn ⟨x₀, le_refl (h x₀)⟩ hh.continuousOn
    refine ⟨x, le_antisymm (not_lt.1 fun hpos => ?_) (h0 x)⟩
    obtain ⟨y, hy⟩ := closure_nonempty_iff.1 ⟨x, hcl x hpos⟩
    have : h x ≤ h y := hmin (le_of_lt (lt_of_lt_of_le hy.out hx))
    exact absurd hy.out (not_lt.2 this)
  refine ⟨hne, isPreconnected_of_forall_pair fun p hp q hq => ?_⟩
  suffices hall : ∀ c > (0 : ℝ), q ∈ connectedComponentIn {x | h x < c} p by
    obtain ⟨L, hL, hpL, hqL, hL0⟩ := exists_isPreconnected_le hh hc hall
    exact ⟨L, fun x hx => le_antisymm (hL0 x hx) (h0 x), hpL, hqL, hL⟩
  set T := {c : ℝ | 0 < c ∧ q ∈ connectedComponentIn {x | h x < c} p}
  obtain ⟨C, hC⟩ : T.Nonempty := by
    have harc := exists_lt_mem_connectedComponentIn (h := fun x => h x / (1 + h x))
      (hh.div₀ (continuous_const.add hh) fun x => by linarith [h0 x]) isPreconnected_univ
      (mem_univ p) (mem_univ q) (c := 1)
      fun x _ => by rw [div_lt_one (by linarith [h0 x])]; linarith
    obtain ⟨c', hc', hq'⟩ := harc
    have hpc : h p / (1 + h p) < c' := (connectedComponentIn_nonempty_iff.1 ⟨q, hq'⟩).out
    have hc0 : 0 < c' := lt_of_le_of_lt (by rw [hp.out]; simp) hpc
    refine ⟨c' / (1 - c'), div_pos hc0 (by linarith), ?_⟩
    refine connectedComponentIn_mono p (fun x hx => ?_) hq'
    have hx' : h x < c' * (1 + h x) := (div_lt_iff₀ (by linarith [h0 x])).1 hx.out
    show h x < c' / (1 - c')
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hup : ∀ {c c'}, c ∈ T → c ≤ c' → c' ∈ T := fun hc1 hle =>
    ⟨hc1.1.trans_le hle,
      connectedComponentIn_mono p (fun x hx => lt_of_lt_of_le hx.out hle) hc1.2⟩
  intro c hc1
  by_contra hcq
  have hbdd : BddBelow T := ⟨0, fun x hx => hx.1.le⟩
  have hc₀ : c ≤ sInf T := le_csInf ⟨C, hC⟩ fun d hd => le_of_not_gt fun hdc =>
    hcq (hup hd hdc.le).2
  set c₀ := sInf T
  have hc₀pos : 0 < c₀ := lt_of_lt_of_le hc1 hc₀
  obtain ⟨L, hL, hpL, hqL, hLc⟩ := exists_isPreconnected_le hh hc (c := c₀)
    fun c' hc' => by
      obtain ⟨d, hd, hdc⟩ := exists_lt_of_csInf_lt ⟨C, hC⟩ hc'
      exact (hup hd hdc.le).2
  set S := {x | h x < c₀}
  set K := connectedComponentIn S p
  have hpS : p ∈ S := by
    show h p < c₀
    rw [hp.out]
    exact hc₀pos
  have hKS : ∀ x ∈ closure K, h x < c₀ → x ∈ K := fun x hx hxc => by
    obtain ⟨y, hy, hyK⟩ := mem_closure_iff.1 hx _
      (isOpen_lt hh continuous_const).connectedComponentIn
      (mem_connectedComponentIn (F := S) hxc)
    rw [show K = connectedComponentIn S p from rfl, connectedComponentIn_eq hyK,
      ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hxc
  set u := interior {y | h y ≤ c₀ → y ∈ closure K}
  have hu : ∀ x, x ∈ closure K → h x ≤ c₀ → x ∈ u := by
    intro x hxK hxc
    rcases lt_or_eq_of_le hxc with hlt | heq
    · exact mem_interior.2 ⟨K, fun y hy _ => subset_closure hy,
        (isOpen_lt hh continuous_const).connectedComponentIn, hKS x hxK hlt⟩
    obtain ⟨W, hW, hWc⟩ := hloc x (heq ▸ hc₀pos)
    rw [heq] at hWc
    have hxW : x ∈ interior W := mem_interior_iff_mem_nhds.2 hW
    obtain ⟨z, hzW, hzK⟩ := mem_closure_iff.1 hxK _ isOpen_interior hxW
    have hsub : W ∩ S ⊆ K := by
      rw [show K = connectedComponentIn S p from rfl, connectedComponentIn_eq hzK]
      exact hWc.subset_connectedComponentIn
        ⟨interior_subset hzW, connectedComponentIn_subset S p hzK⟩ inter_subset_right
    refine mem_interior.2 ⟨interior W, fun y hy hyc => ?_, isOpen_interior, hxW⟩
    have hyS : y ∈ closure S := by
      rcases lt_or_eq_of_le hyc with h' | h'
      · exact subset_closure h'
      · have := hcl y (h' ▸ hc₀pos)
        rwa [h'] at this
    exact closure_mono (fun z hz => hsub ⟨interior_subset hz.1, hz.2⟩)
      (isOpen_interior.inter_closure ⟨hy, hyS⟩)
  have hLK : L ⊆ closure K := by
    intro x hx
    by_contra hxn
    obtain ⟨y, hyL, hyu, hyn⟩ := hL u (closure K)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun y hy => (em (y ∈ closure K)).imp (fun hyK => hu y hyK (hLc y hy)) id)
      ⟨p, hpL, hu p (subset_closure (mem_connectedComponentIn hpS)) (le_of_lt hpS)⟩
      ⟨x, hx, hxn⟩
    exact hyn (interior_subset hyu (hLc y hyL))
  obtain ⟨c', hc', hq'⟩ := exists_lt_mem_connectedComponentIn hh
    (isPreconnected_connectedComponentIn (F := S) (x := p)) (mem_connectedComponentIn hpS)
    (hKS q (hLK hqL) (show h q < c₀ by rw [hq.out]; exact hc₀pos)) (c := c₀)
    fun x hx => connectedComponentIn_subset S p hx
  rcases le_or_gt c' 0 with hneg | hpos'
  · exact absurd (connectedComponentIn_nonempty_iff.1 ⟨q, hq'⟩).out
      (not_lt.2 (hneg.trans (hp.out ▸ le_rfl)))
  · exact absurd (csInf_le hbdd ⟨hpos', hq'⟩) (not_le.2 hc')

end Goldman.CompactErgodicity
