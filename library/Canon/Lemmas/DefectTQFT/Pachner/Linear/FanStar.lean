/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Fan
import Canon.Lemmas.DefectTQFT.Pachner.Linear.GeneralPosition

/-!
# Starring a face of a fan

A function on the rays of a fan is convex at a wall if it is positive on a relation of the rays on
both sides of the wall.  This is kept by starrings, if the function is lowered a little at the new
ray.

* `DefectTQFT.Linear.IsWall.of_starAt`: the walls after a starring.
* `DefectTQFT.Linear.IsConvexFor`, `DefectTQFT.Linear.eventually_isConvexFor`.
-/

open Finset Module Filter Topology

namespace DefectTQFT.Linear

noncomputable section

variable {V N : Type*} [DecidableEq V] [AddCommGroup N] [Module ℝ N]

/-- The simplices `s` and `t` have a common wall, opposite to `v` and `u`. -/
structure IsWall (L : Chain V) (s t : Finset V) (v u : V) : Prop where
  mem_left : s ∈ L.support
  mem_right : t ∈ L.support
  left : v ∈ s
  right : u ∈ t
  erase_eq : s.erase v = t.erase u
  ne : v ≠ u

theorem IsWall.symm {L : Chain V} {s t : Finset V} {v u : V} (h : IsWall L s t v u) :
    IsWall L t s u v :=
  ⟨h.mem_right, h.mem_left, h.right, h.left, h.erase_eq.symm, h.ne.symm⟩

theorem IsWall.notMem {L : Chain V} {s t : Finset V} {v u : V} (h : IsWall L s t v u) : u ∉ s :=
  fun hu => notMem_erase u t (h.erase_eq ▸ mem_erase.2 ⟨h.ne.symm, hu⟩)

/-- There is a relation `c` of the rays of `s` and `t`, positive on both sides of the wall, where
`H` is positive, unless `P` relates the wall to the vertices opposite to it. -/
def IsConvexFor (P : Finset V → V → V → Prop) (ρ : V → N) (H : V → ℝ) (s t : Finset V)
    (v u : V) : Prop :=
  ∃ c : V →₀ ℝ, c.support ⊆ s ∪ t ∧ 0 < c v ∧ 0 < c u ∧ Finsupp.linearCombination ℝ ρ c = 0 ∧
    (0 < Finsupp.linearCombination ℝ H c ∨ P (s.erase v) v u)

/-- There is a relation of the rays of `s` and `t`, positive on both sides of the wall, where `H` is
positive, unless the wall lies in the zeros of a functional in `A`. -/
abbrev IsConvexAt (A : Set (Dual ℝ N)) (ρ : V → N) (H : V → ℝ) (s t : Finset V) (v u : V) : Prop :=
  IsConvexFor (fun W v u => ∃ φ ∈ A, (∀ x ∈ W, φ (ρ x) = 0) ∧ φ (ρ v) ≠ 0 ∧ φ (ρ u) ≠ 0) ρ H s t v u

variable {P : Finset V → V → V → Prop} {A : Set (Dual ℝ N)} {ρ : V → N} {H : V → ℝ} {L : Chain V}
  {e : Finset V} {t : V}

theorem IsConvexFor.symm (hP : ∀ W v u, P W v u → P W u v) {s t : Finset V} {v u : V}
    (h : IsConvexFor P ρ H s t v u) (h' : s.erase v = t.erase u) : IsConvexFor P ρ H t s u v := by
  obtain ⟨c, hc, hv, hu, hρ, h⟩ := h
  exact ⟨c, union_comm s t ▸ hc, hu, hv, hρ, h.imp_right fun h => hP _ _ _ (h' ▸ h)⟩

theorem IsWall.of_starAt_of_mem (ht : ∀ s ∈ L.support, t ∉ s) {u s' : Finset V} {x v v' : V}
    (hu : u ∈ L.support) (he : e ⊆ u) (hx : x ∈ e)
    (h : IsWall (starAt e t L) (insert t (u.erase x)) s' v v') (hs' : s' ∈ L.support)
    (hes' : ¬e ⊆ s') : v = t ∧ IsWall L u s' x v' := by
  have hv : v = t := by
    by_contra hv
    have : t ∈ (insert t (u.erase x)).erase v := mem_erase.2 ⟨Ne.symm hv, mem_insert_self _ _⟩
    exact ht s' hs' (mem_of_mem_erase (h.erase_eq ▸ this))
  subst hv
  have herase : u.erase x = s'.erase v' := by
    rw [← h.erase_eq, erase_insert fun h' => ht u hu (mem_of_mem_erase h')]
  refine ⟨rfl, hu, hs', he hx, h.right, herase, ?_⟩
  rintro rfl
  exact hes' (he.trans (by rw [← insert_erase (he hx), herase, insert_erase h.right]))

/-- The walls after a starring. -/
theorem IsWall.of_starAt (ht : ∀ s ∈ L.support, t ∉ s) {s s' : Finset V} {v v' : V}
    (h : IsWall (starAt e t L) s s' v v') :
    IsWall L s s' v v' ∨
    (v = t ∧ ∃ u x, e ⊆ u ∧ x ∈ e ∧ s = insert t (u.erase x) ∧ IsWall L u s' x v') ∨
    (v' = t ∧ ∃ u x, e ⊆ u ∧ x ∈ e ∧ s' = insert t (u.erase x) ∧ IsWall L u s x v) ∨
    (∃ u u' x, e ⊆ u ∧ e ⊆ u' ∧ x ∈ e ∧ s = insert t (u.erase x) ∧ s' = insert t (u'.erase x) ∧
      IsWall L u u' v v' ∧ v ∉ e ∧ v' ∉ e) ∨
    ∃ u ∈ L.support, e ⊆ u ∧ v ∈ e ∧ v' ∈ e ∧ s = insert t (u.erase v') ∧
      s' = insert t (u.erase v) := by
  rcases mem_support_starAt ht h.mem_left with ⟨hs, hes⟩ | ⟨u, hu, heu, x, hx, rfl⟩ <;>
    rcases mem_support_starAt ht h.mem_right with ⟨hs', hes'⟩ | ⟨u', hu', heu', y, hy, rfl⟩
  · exact .inl ⟨hs, hs', h.left, h.right, h.erase_eq, h.ne⟩
  · obtain ⟨hv, h'⟩ := h.symm.of_starAt_of_mem ht hu' heu' hy hs hes
    exact .inr (.inr (.inl ⟨hv, u', y, heu', hy, rfl, h'⟩))
  · obtain ⟨hv, h'⟩ := h.of_starAt_of_mem ht hu heu hx hs' hes'
    exact .inr (.inl ⟨hv, u, x, heu, hx, rfl, h'⟩)
  · have hv : v ≠ t := by
      rintro rfl
      have : v ∈ (insert v (u'.erase y)).erase v' := mem_erase.2 ⟨h.ne, mem_insert_self _ _⟩
      exact notMem_erase v _ (h.erase_eq ▸ this)
    have hv' : v' ≠ t := by
      rintro rfl
      have : v' ∈ (insert v' (u.erase x)).erase v := mem_erase.2 ⟨h.ne.symm, mem_insert_self _ _⟩
      exact notMem_erase v' _ (h.erase_eq ▸ this)
    have hvu := mem_of_mem_insert_of_ne h.left hv
    have hvu' := mem_of_mem_insert_of_ne h.right hv'
    have herase : (u.erase x).erase v = (u'.erase y).erase v' := by
      have := congrArg (·.erase t) h.erase_eq
      simpa only [erase_right_comm (b := t), erase_insert fun h' => ht u hu (mem_of_mem_erase h'),
        erase_insert fun h' => ht u' hu' (mem_of_mem_erase h')] using this
    rcases eq_or_ne x y with rfl | hxy
    · have huu' : u.erase v = u'.erase v' := by
        rw [← insert_erase (mem_erase.2 ⟨(ne_of_mem_erase hvu).symm, heu hx⟩), erase_right_comm,
          herase, erase_right_comm,
          insert_erase (mem_erase.2 ⟨(ne_of_mem_erase hvu').symm, heu' hx⟩)]
      have h' : IsWall L u u' v v' :=
        ⟨hu, hu', mem_of_mem_erase hvu, mem_of_mem_erase hvu', huu', h.ne⟩
      exact .inr (.inr (.inr (.inl ⟨u, u', x, heu, heu', hx, rfl, rfl, h',
        fun hv => h'.symm.notMem (heu' hv), fun hv => h'.notMem (heu hv)⟩)))
    · obtain rfl : y = v := by
        by_contra hyv
        exact notMem_erase y u' (mem_of_mem_erase (herase ▸ mem_erase.2 ⟨hyv, mem_erase.2
          ⟨hxy.symm, heu hy⟩⟩))
      obtain rfl : x = v' := by
        by_contra hxv
        exact notMem_erase x u (mem_of_mem_erase (herase ▸ mem_erase.2 ⟨hxv, mem_erase.2
          ⟨hxy, heu' hx⟩⟩))
      obtain rfl : u = u' := by
        rw [← insert_erase (heu hx), ← insert_erase hvu, herase, insert_comm, insert_erase hvu',
          insert_erase (heu' hy)]
      exact .inr (.inr (.inr (.inr ⟨u, hu, heu, hy, hx, rfl, rfl⟩)))

theorem linearCombination_update {M : Type*} [AddCommGroup M] [Module ℝ M] (f : V → M) (m : M)
    {c : V →₀ ℝ} (hc : c t = 0) : Finsupp.linearCombination ℝ (Function.update f t m) c =
      Finsupp.linearCombination ℝ f c := by
  simp only [Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun x hx => ?_
  rw [Function.update_of_ne]
  rintro rfl
  exact Finsupp.mem_support_iff.1 hx hc

theorem card_of_mem_support_starAt (ht : ∀ s ∈ L.support, t ∉ s) {n : ℕ}
    (hn : ∀ s ∈ L.support, s.card = n) {s : Finset V} (hs : s ∈ (starAt e t L).support) :
    s.card = n := by
  rcases mem_support_starAt ht hs with ⟨hs, -⟩ | ⟨u, hu, heu, x, hx, rfl⟩
  · exact hn s hs
  · rw [card_insert_of_notMem fun h => ht u hu (mem_of_mem_erase h), card_erase_add_one (heu hx),
      hn u hu]

/-- Cones stay simplicial in a starring. -/
theorem linearIndependent_of_mem_support_starAt (ht : ∀ s ∈ L.support, t ∉ s)
    (hte : t ∉ e) {w : V →₀ ℝ} (hw : w.support = e)
    (hρ : Finsupp.linearCombination ℝ ρ w = ρ t)
    (hi : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ v) {s : Finset V}
    (hs : s ∈ (starAt e t L).support) : LinearIndependent ℝ fun v : s => ρ v := by
  rcases mem_support_starAt ht hs with ⟨hs, -⟩ | ⟨u, hu, heu, x, hx, rfl⟩
  · exact hi s hs
  · have htu : t ∉ u.erase x := fun h => ht u hu (mem_of_mem_erase h)
    have hiu := linearIndependent_iff_weights.1 (hi u hu)
    refine linearIndependent_iff_weights.2 fun c hc => ?_
    rw [sum_insert htu, ← hρ, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (hw ▸ heu) _ (by simp), smul_sum] at hc
    have h := hiu (fun z => c t * w z + if z = x then 0 else c z) (by
      rw [← hc]
      simp only [add_smul, mul_smul, sum_add_distrib, ite_smul, zero_smul]
      rw [← add_sum_erase u (fun z => if z = x then 0 else c z • ρ z) (heu hx), if_pos rfl,
        zero_add]
      exact congrArg₂ _ rfl (sum_congr rfl fun z hz => if_neg (ne_of_mem_erase hz)))
    have hct : c t = 0 := by
      have := h x (heu hx)
      rw [if_pos rfl, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (Finsupp.mem_support_iff.1 (hw ▸ hx))
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact hct
    · simpa [hct, ne_of_mem_erase hz] using h z (mem_of_mem_erase hz)

/-- After a starring of `e` the function lowered a little at the new ray is convex. The relation
`P` has to survive when `t` takes the place of a vertex `x` of `e`, either opposite to the wall or
in the wall. -/
theorem eventually_isConvexFor (h : ∀ s s' v v', IsWall L s s' v v' → IsConvexFor P ρ H s s' v v')
    (ht : ∀ s ∈ L.support, t ∉ s) (hte : t ∉ e) {w : V →₀ ℝ} (hw : w.support = e)
    (hw₀ : ∀ x ∈ e, 0 < w x) (hρ : Finsupp.linearCombination ℝ ρ w = ρ t)
    (hP : ∀ W v v', P W v v' → P W v' v)
    (hP₁ : ∀ W x v', x ∈ e → e.erase x ⊆ W → P W x v' → P W t v')
    (hP₂ : ∀ W x v v', x ∈ e → e ⊆ W → P W v v' → P (insert t (W.erase x)) v v') :
    ∀ᶠ ε in 𝓝[>] 0, ∀ s s' v v', IsWall (starAt e t L) s s' v v' → IsConvexFor P ρ
      (Function.update H t (Finsupp.linearCombination ℝ H w - ε)) s s' v v' := by
  choose! c hcs hcv hcv' hcρ hc using h
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ L.support, ∀ s' ∈ L.support, ∀ v ∈ s, ∀ v' ∈ s', ∀ x ∈ e,
      0 < Finsupp.linearCombination ℝ H (c s s' v v') →
        c s s' v v' x / w x * ε < Finsupp.linearCombination ℝ H (c s s' v v') := by
    refine (eventually_all_finset _).2 fun s _ => (eventually_all_finset _).2 fun s' _ =>
      (eventually_all_finset _).2 fun v _ => (eventually_all_finset _).2 fun v' _ =>
      (eventually_all_finset _).2 fun x _ => eventually_all.2 fun hH => ?_
    have : Tendsto (fun ε => c s s' v v' x / w x * ε) (𝓝[>] 0) (𝓝 (c s s' v v' x / w x * 0)) :=
      ((continuous_const_mul _).tendsto 0).mono_left nhdsWithin_le_nhds
    exact this.eventually_lt_const (by simpa using hH)
  have hwz {z : V} (hz : z ∉ e) : w z = 0 := Finsupp.notMem_support_iff.1 (hw ▸ hz)
  filter_upwards [hε, self_mem_nhdsWithin] with ε hε hε₀
  set H' := Function.update H t (Finsupp.linearCombination ℝ H w - ε) with hH'
  set g := w - Finsupp.single t 1 with hg
  have hgρ : Finsupp.linearCombination ℝ ρ g = 0 := by
    rw [hg, map_sub, hρ, Finsupp.linearCombination_single, one_smul, sub_self]
  have hgH : Finsupp.linearCombination ℝ H' g = ε := by
    rw [hg, map_sub, hH', linearCombination_update H _ (hwz hte), Finsupp.linearCombination_single,
      Function.update_self, one_smul, sub_sub_cancel]
  have hct {u u' : Finset V} {v v' : V} (h : IsWall L u u' v v') : c u u' v v' t = 0 := by
    refine Finsupp.notMem_support_iff.1 fun h' => ?_
    rcases mem_union.1 (hcs _ _ _ _ h h') with h' | h'
    exacts [ht _ h.mem_left h', ht _ h.mem_right h']
  have hgz {z : V} (hz : z ≠ t) : g z = w z := by
    rw [hg, Finsupp.sub_apply, Finsupp.single_eq_of_ne hz, sub_zero]
  have key {u u' : Finset V} {v v' : V} (h : IsWall L u u' v v') (heu : e ⊆ u) {x : V}
      (hx : x ∈ e) : ∃ c' : V →₀ ℝ, c'.support ⊆ insert t ((u ∪ u').erase x) ∧
        c' t = c u u' v v' x / w x ∧ (∀ z, z ∉ e → z ≠ t → c' z = c u u' v v' z) ∧
        Finsupp.linearCombination ℝ ρ c' = 0 ∧
        (0 < Finsupp.linearCombination ℝ H (c u u' v v') →
          0 < Finsupp.linearCombination ℝ H' c') := by
    refine ⟨c u u' v v' - (c u u' v v' x / w x) • g, fun z hz => ?_, ?_, fun z hze hzt => ?_, ?_,
      fun hH => ?_⟩
    · rw [mem_insert, or_iff_not_imp_left]
      intro hzt
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, hgz hzt,
        smul_eq_mul] at hz
      refine mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl
        rw [div_mul_cancel₀ _ (hw₀ z hx).ne', sub_self] at hz
        exact hz rfl
      · by_contra hzu
        refine hz ?_
        rw [Finsupp.notMem_support_iff.1 fun h' => hzu (hcs _ _ _ _ h h'),
          hwz fun h' => hzu (mem_union_left _ (heu h')), mul_zero, sub_zero]
    · rw [Finsupp.sub_apply, Finsupp.smul_apply, hct h, hg, Finsupp.sub_apply, (hwz hte),
        Finsupp.single_eq_same, smul_eq_mul]
      ring
    · rw [Finsupp.sub_apply, Finsupp.smul_apply, hgz hzt, hwz hze, smul_zero, sub_zero]
    · rw [map_sub, map_smul, hgρ, hcρ _ _ _ _ h, smul_zero, sub_zero]
    · rw [map_sub, map_smul, hgH, hH', linearCombination_update H _ (hct h), smul_eq_mul, sub_pos]
      exact hε u h.mem_left u' h.mem_right v h.left v' h.right x hx hH
  have hout {u s' : Finset V} {x v' : V} (heu : e ⊆ u) (hx : x ∈ e) (h : IsWall L u s' x v') :
      IsConvexFor P ρ H' (insert t (u.erase x)) s' t v' := by
    obtain ⟨c', hc's, hc't, hc'z, hc'ρ, hc'H⟩ := key h heu hx
    refine ⟨c', hc's.trans ?_, ?_, ?_, hc'ρ, (hc _ _ _ _ h).imp hc'H fun hP' => ?_⟩
    · intro z
      simp only [mem_insert, mem_erase, mem_union]
      tauto
    · exact hc't ▸ div_pos (hcv _ _ _ _ h) (hw₀ x hx)
    · rw [hc'z v' (fun h' => h.notMem (heu h')) fun h' => ht _ h.mem_right (h' ▸ h.right)]
      exact hcv' _ _ _ _ h
    · rw [erase_insert fun h' => ht _ h.mem_left (mem_of_mem_erase h')]
      exact hP₁ _ x _ hx (erase_subset_erase x heu) hP'
  intro s s' v v' hs
  rcases hs.of_starAt ht with h' | ⟨rfl, u, x, heu, hx, rfl, h'⟩ | ⟨rfl, u, x, heu, hx, rfl, h'⟩ |
    ⟨u, u', x, heu, heu', hx, rfl, rfl, h', hv, hv'⟩ | ⟨u, hu, heu, hv, hv', rfl, rfl⟩
  · refine ⟨c s s' v v', hcs _ _ _ _ h', hcv _ _ _ _ h', hcv' _ _ _ _ h', hcρ _ _ _ _ h', ?_⟩
    rw [linearCombination_update H _ (hct h')]
    exact hc _ _ _ _ h'
  · exact hout heu hx h'
  · exact (hout heu hx h').symm hP hs.erase_eq.symm
  · obtain ⟨c', hc's, -, hc'z, hc'ρ, hc'H⟩ := key h' heu hx
    have hvt : v ≠ t := fun h => ht _ h'.mem_left (h ▸ h'.left)
    refine ⟨c', hc's.trans ?_, ?_, ?_, hc'ρ, (hc _ _ _ _ h').imp hc'H fun hP' => ?_⟩
    · intro z
      simp only [mem_insert, mem_erase, mem_union]
      tauto
    · exact hc'z v hv hvt ▸ hcv _ _ _ _ h'
    · exact hc'z v' hv' (fun h => ht _ h'.mem_right (h ▸ h'.right)) ▸ hcv' _ _ _ _ h'
    · rw [erase_insert_of_ne hvt.symm, erase_right_comm]
      exact hP₂ _ x _ _ hx (fun z hz => mem_erase.2 ⟨fun h => hv (h ▸ hz), heu hz⟩) hP'
  · have hg₀ {z : V} (hz : z ∈ e) : 0 < g z := hgz (fun h => hte (h ▸ hz)) ▸ hw₀ z hz
    refine ⟨g, fun z hz => ?_, hg₀ hv, hg₀ hv', hgρ, .inl (hgH ▸ hε₀)⟩
    rcases eq_or_ne z t with rfl | hzt
    · simp
    · have hze : z ∈ e := hw ▸ Finsupp.mem_support_iff.2 (hgz hzt ▸ Finsupp.mem_support_iff.1 hz)
      rcases eq_or_ne z v' with rfl | hzv'
      · simp [heu hze, hs.ne.symm]
      · simp [heu hze, hzv']

/-- After a starring of `e` the function lowered a little at the new ray is convex. -/
theorem eventually_isConvexAt (h : ∀ s s' v v', IsWall L s s' v v' →
    IsConvexAt A ρ H s s' v v') (ht : ∀ s ∈ L.support, t ∉ s) (hte : t ∉ e) {w : V →₀ ℝ}
    (hw : w.support = e) (hw₀ : ∀ x ∈ e, 0 < w x) (hρ : Finsupp.linearCombination ℝ ρ w = ρ t) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ s s' v v', IsWall (starAt e t L) s s' v v' → IsConvexAt A ρ
      (Function.update H t (Finsupp.linearCombination ℝ H w - ε)) s s' v v' := by
  have hφt (φ : Dual ℝ N) : φ (ρ t) = ∑ z ∈ e, w z * φ (ρ z) := by
    rw [← hρ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hw]
    exact sum_congr rfl fun z _ => by rw [map_smul, smul_eq_mul]
  refine eventually_isConvexFor h ht hte hw hw₀ hρ ?_ ?_ ?_
  · rintro W v v' ⟨φ, hφ, h₀, hv, hv'⟩
    exact ⟨φ, hφ, h₀, hv', hv⟩
  · rintro W x v' hx hW ⟨φ, hφ, h₀, hφx, hφv'⟩
    refine ⟨φ, hφ, h₀, ?_, hφv'⟩
    rw [hφt, sum_eq_single_of_mem x hx fun z hz hzx => by
      rw [h₀ z (hW (mem_erase.2 ⟨hzx, hz⟩)), mul_zero]]
    exact mul_ne_zero (hw₀ x hx).ne' hφx
  · rintro W x v v' - hW ⟨φ, hφ, h₀, h⟩
    refine ⟨φ, hφ, fun z hz => ?_, h⟩
    rcases mem_insert.1 hz with rfl | hz
    · rw [hφt, sum_eq_zero fun y hy => by rw [h₀ y (hW hy), mul_zero]]
    · exact h₀ z (mem_of_mem_erase hz)

/-- Functions that are nowhere concave and bend the exceptional walls make a convex function
strictly convex. -/
theorem exists_isConvexFor_false {ι : Type*} (S : Finset ι) (f : ι → V → ℝ)
    (h : ∀ s s' v v', IsWall L s s' v v' → IsConvexFor P ρ H s s' v v')
    (hf : ∀ s s' v v', IsWall L s s' v v' → ∀ c : V →₀ ℝ, c.support ⊆ s ∪ s' → 0 < c v → 0 < c v' →
      Finsupp.linearCombination ℝ ρ c = 0 → (∀ i ∈ S, 0 ≤ Finsupp.linearCombination ℝ (f i) c) ∧
        (P (s.erase v) v v' → ∃ i ∈ S, 0 < Finsupp.linearCombination ℝ (f i) c)) :
    ∃ H' : V → ℝ, ∀ s s' v v', IsWall L s s' v v' →
      IsConvexFor (fun _ _ _ => False) ρ H' s s' v v' := by
  choose! c hcs hcv hcv' hcρ hc using h
  have hf' {s s' v v'} (hw : IsWall L s s' v v') :=
    hf _ _ _ _ hw _ (hcs _ _ _ _ hw) (hcv _ _ _ _ hw) (hcv' _ _ _ _ hw) (hcρ _ _ _ _ hw)
  have hadd (ε : ℝ) (c : V →₀ ℝ) : Finsupp.linearCombination ℝ (ε • H + ∑ i ∈ S, f i) c =
      ε * Finsupp.linearCombination ℝ H c + ∑ i ∈ S, Finsupp.linearCombination ℝ (f i) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
    rw [sum_comm]
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ L.support, ∀ s' ∈ L.support, ∀ v ∈ s, ∀ v' ∈ s',
      IsWall L s s' v v' →
        0 < Finsupp.linearCombination ℝ (ε • H + ∑ i ∈ S, f i) (c s s' v v') := by
    refine (eventually_all_finset _).2 fun s _ => (eventually_all_finset _).2 fun s' _ =>
      (eventually_all_finset _).2 fun v _ => (eventually_all_finset _).2 fun v' _ =>
      eventually_all.2 fun hw => ?_
    simp only [hadd]
    rcases hc _ _ _ _ hw with hH | hP
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact add_pos_of_pos_of_nonneg (mul_pos hε hH) (sum_nonneg (hf' hw).1)
    · have : Tendsto (fun ε => ε * Finsupp.linearCombination ℝ H (c s s' v v') +
          ∑ i ∈ S, Finsupp.linearCombination ℝ (f i) (c s s' v v')) (𝓝[>] 0)
          (𝓝 (0 * Finsupp.linearCombination ℝ H (c s s' v v') +
            ∑ i ∈ S, Finsupp.linearCombination ℝ (f i) (c s s' v v'))) :=
        (((continuous_mul_const _).add_const _).tendsto 0).mono_left nhdsWithin_le_nhds
      refine this.eventually_const_lt ?_
      rw [zero_mul, zero_add]
      exact sum_pos' (hf' hw).1 ((hf' hw).2 hP)
  obtain ⟨ε, hε⟩ := hε.exists
  exact ⟨_, fun s s' v v' hw => ⟨c s s' v v', hcs _ _ _ _ hw, hcv _ _ _ _ hw, hcv' _ _ _ _ hw,
    hcρ _ _ _ _ hw, .inl (hε s hw.mem_left s' hw.mem_right v hw.left v' hw.right hw)⟩⟩

/-- A combination of vertices of two simplices with a common wall. -/
theorem IsWall.linearCombination_eq {M : Type*} [AddCommGroup M] [Module ℝ M] {s s' : Finset V}
    {v v' : V} (h : IsWall L s s' v v') {c : V →₀ ℝ} (hc : c.support ⊆ s ∪ s') (f : V → M) :
    Finsupp.linearCombination ℝ f c = c v' • f v' + ∑ z ∈ s, c z • f z := by
  have hs : s ∪ s' ⊆ insert v' s := by
    refine union_subset (subset_insert _ _) ?_
    rw [← insert_erase h.right, ← h.erase_eq]
    exact insert_subset_insert _ (erase_subset _ _)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hc.trans hs) _ (by simp),
    sum_insert h.notMem]

/-- Rays with a convex function are those of a fan. -/
theorem IsFan.of_isConvexAt (hL : bd L = 0) (hs : ∀ s ∈ L.support, s.card = finrank ℝ N)
    (hi : ∀ s ∈ L.support, LinearIndependent ℝ fun v : s => ρ v)
    (h : ∀ s s' v v', IsWall L s s' v v' → IsConvexAt A ρ H s s' v v') : IsFan ρ L := by
  refine ⟨hL, hs, hi, fun s hs s' hs' v hv v' hv' he hne => ?_⟩
  have hw : IsWall L s s' v v' := ⟨hs, hs', hv, hv', he, hne⟩
  obtain ⟨c, hc, hcv, hcv', hcρ, -⟩ := h s s' v v' hw
  obtain ⟨φ, hφ⟩ := exists_dual_eq (hi s hs) fun x => if x = v then 1 else 0
  have hφv : φ (ρ v) = 1 := by rw [hφ v hv, if_pos rfl]
  refine ⟨φ, fun x hx => ?_, hφv ▸ one_pos, ?_⟩
  · rw [hφ x (mem_of_mem_erase hx), if_neg (ne_of_mem_erase hx)]
  · have h₀ := congrArg φ hcρ
    rw [hw.linearCombination_eq hc, map_zero, map_add, map_sum, map_smul,
      sum_eq_single_of_mem v hv fun z hz hzv => by rw [map_smul, hφ z hz, if_neg hzv, smul_zero],
      map_smul, hφv, smul_eq_mul, smul_eq_mul, mul_one] at h₀
    exact neg_of_mul_neg_right (by linarith) hcv'.le

/-- In a fan each wall lies in the zeros of a functional, and there are finitely many. -/
theorem IsFan.exists_isConvexAt [FiniteDimensional ℝ N] (h : IsFan ρ L) :
    ∃ A : Set (Dual ℝ N), A.Finite ∧ ∀ s s' v v', IsWall L s s' v v' →
      IsConvexAt A ρ 0 s s' v v' := by
  have (s s' : Finset V) (v v' : V) (hw : IsWall L s s' v v') :=
    h.opposite s hw.mem_left s' hw.mem_right v hw.left v' hw.right hw.erase_eq hw.ne
  choose! φ hφ hφv hφv' using this
  refine ⟨⋃ s ∈ L.support, ⋃ s' ∈ L.support, ⋃ v ∈ s, ⋃ v' ∈ s', {φ s s' v v'}, ?_,
    fun s s' v v' hw => ?_⟩
  · exact L.support.finite_toSet.biUnion fun s _ => L.support.finite_toSet.biUnion fun s' _ =>
      s.finite_toSet.biUnion fun v _ => s'.finite_toSet.biUnion fun v' _ => Set.finite_singleton _
  · have hs : Submodule.span ℝ (ρ '' s) = ⊤ := by
      rw [Set.image_eq_range]
      exact (h.linearIndependent s hw.mem_left).span_eq_top_of_card_eq_finrank'
        (by rw [Fintype.card_coe, h.card_eq s hw.mem_left])
    obtain ⟨d, hds, hd⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1
      (hs ▸ Submodule.mem_top : ρ v' ∈ Submodule.span ℝ (ρ '' s))
    have hdv' : d v' = 0 := Finsupp.notMem_support_iff.1 fun h => hw.notMem (hds h)
    have hc : (Finsupp.single v' 1 - d).support ⊆ s ∪ s' := fun z hz =>
      (mem_union.1 (Finsupp.support_sub hz)).elim
        (fun hz => mem_union_right _ (by
          obtain rfl := mem_singleton.1 (Finsupp.support_single_subset hz)
          exact hw.right)) fun hz => mem_union_left _ (hds hz)
    have hcρ : Finsupp.linearCombination ℝ ρ (Finsupp.single v' 1 - d) = 0 := by
      rw [map_sub, hd, Finsupp.linearCombination_single, one_smul, sub_self]
    have hcv' : (Finsupp.single v' (1 : ℝ) - d : V →₀ ℝ) v' = 1 := by simp [hdv']
    refine ⟨_, hc, ?_, one_pos.trans_eq hcv'.symm, hcρ, .inr ⟨φ s s' v v', ?_, hφ _ _ _ _ hw,
      (hφv _ _ _ _ hw).ne', (hφv' _ _ _ _ hw).ne⟩⟩
    · have h₀ := congrArg (φ s s' v v') hcρ
      rw [hw.linearCombination_eq hc, map_zero, map_add, map_sum, map_smul,
        sum_eq_single_of_mem v hw.left fun z hz hzv => by
          rw [map_smul, hφ _ _ _ _ hw z (mem_erase.2 ⟨hzv, hz⟩), smul_zero],
        map_smul, hcv', smul_eq_mul, smul_eq_mul, one_mul] at h₀
      have := hφv' _ _ _ _ hw
      exact pos_of_mul_pos_left (by linarith) (hφv _ _ _ _ hw).le
    · simp only [Set.mem_iUnion]
      exact ⟨s, hw.mem_left, s', hw.mem_right, v, hw.left, v', hw.right, rfl⟩

end

end DefectTQFT.Linear
