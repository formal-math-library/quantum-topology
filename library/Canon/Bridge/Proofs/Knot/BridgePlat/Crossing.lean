import Canon.Bridge.Proofs.Knot.BridgePlat.Branches
import Canon.Other.Proofs.Lemmas.Knot.Tangle.BraidSlices

/-!
# The crossings of a knot in sliced position

Passing the height of a double point exchanges two neighbours of a line, and the slice between
the two levels is the crossing of the two, traced along the knot. So the part of the knot between
two levels without turning heights is traced by the slices of a braid word.

## Main definitions

* `Canon.BridgePlat.Covers`: the crossings are those with heights in an interval.

## Main results

* `Canon.BridgePlat.IsSlicedPosition.exists_crossing`
* `Canon.BridgePlat.IsSlicedPosition.exists_braid`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgePlat

open SlicedTangle

variable (K : Knot) (t : ℤ → ℝ)

/-- The ends of the branches of a line. -/
def ends (L : List ℤ) : List (TangleEnd Unit) := L.map endAt

/-- The points of the branches of a line at a height. -/
def points (r : ℝ) (L : List ℤ) : List (EuclideanSpace ℝ (Fin 3)) :=
  L.map fun i => place K t i r

/-- The pairs are, each once, the crossings with heights between two levels. -/
structure Covers (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))) (r r' : ℝ) :
    Prop where
  mem : ∀ x ∈ X, x.1 1 ∈ Ioo r r'
  nodup : (X.map fun x => x.1 1).Nodup
  cover : ∀ s, IsCrossed K s → level K s ∈ Ioo r r' →
    ∃ x ∈ X, K.curve s = x.1 ∨ K.curve s = x.2

variable {K t} {c : ℝ}

/-- Crossings of adjacent intervals of heights are put together. -/
theorem Covers.append {X Y : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))}
    {r r' r'' : ℝ} (hX : Covers K X r r') (hY : Covers K Y r' r'') (h₁ : r ≤ r') (h₂ : r' ≤ r'')
    (hreg : Regular K r') : Covers K (X ++ Y) r r'' := by
  refine ⟨fun x hx => ?_, ?_, fun s hs hl => ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · exact ⟨(hX.mem x h).1, (hX.mem x h).2.trans_le h₂⟩
    · exact ⟨h₁.trans_lt (hY.mem x h).1, (hY.mem x h).2⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hX.nodup, hY.nodup, fun a ha b hb e => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
    linarith [(hX.mem x hx).2, (hY.mem y hy).1]
  · rcases lt_trichotomy (level K s) r' with h | h | h
    · obtain ⟨x, hx, hxs⟩ := hX.cover s hs ⟨hl.1, h⟩
      exact ⟨x, List.mem_append.2 (.inl hx), hxs⟩
    · exact absurd h (hreg s (.inl hs))
    · obtain ⟨x, hx, hxs⟩ := hY.cover s hs ⟨h, hl.2⟩
      exact ⟨x, List.mem_append.2 (.inr hx), hxs⟩

/-- Points of one curve point have parameters that differ by periods. -/
theorem exists_eq_add_int {s u : ℝ} (h : K.curve s = K.curve u) : ∃ k : ℤ, u = s + k :=
  (K.1.eq_imp _ _ _ _ h).2

namespace IsSlicedPosition

variable (h : IsSlicedPosition K t c)
include h

/-- The height rises along the branches with upward ends and falls along the others. -/
theorem endAt_sign {i : ℤ} {s : ℝ} (hs : s ∈ Icc (t i) (t (i + 1)))
    (hd : deriv (level K) s ≠ 0) :
    if (endAt i).2 then 0 < deriv (level K) s else deriv (level K) s < 0 := by
  have hI := h.mem_Ioo_of_deriv_ne hs hd
  by_cases he : Even i
  · simpa [endAt, he] using h.peaked_level.rises i he s hI
  · simpa [endAt, he] using h.peaked_level.falls i he s hI

/-- Strands between two heights that pass no double point are traced. -/
theorem tracedStrands_points {r r' : ℝ} (hlt : r < r') : ∀ L : List ℤ,
    (∀ i ∈ L, r ∈ levels K t i ∧ r' ∈ levels K t i ∧
      ∀ s ∈ Icc (t i) (t (i + 1)), level K s ∈ Ioo r r' → ¬ IsCrossed K s) →
    TracedStrands K.1 (ends L) (points K t r L) (points K t r' L)
  | [], _ => .nil
  | i :: L, hL => .cons
      (.inr (h.dirLeads_place (hL i (by simp)).1 (hL i (by simp)).2.1 hlt (hL i (by simp)).2.2))
      (tracedStrands_points hlt L fun j hj => hL j (by simp [hj]))

omit h in
/-- The points of a line at a regular height are simple. -/
theorem isSimplePoint_points {r : ℝ} (hreg : Regular K r) {L : List ℤ}
    (hL : ∀ i ∈ L, r ∈ levels K t i) : ∀ p ∈ points K t r L, K.1.IsSimplePoint p := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  exact isSimplePoint_place hreg (hL i hi)

/-- The parameter of a branch has the inverse derivative of the height. -/
theorem hasDerivAt_param {i : ℤ} {u : ℝ} (hn : levels K t i ∈ 𝓝 u)
    (hd : deriv (level K) (param K t i u) ≠ 0) :
    HasDerivAt (param K t i) (deriv (level K) (param K t i u))⁻¹ u :=
  HasDerivAt.of_local_left_inverse ((h.continuousOn_param i).continuousAt hn)
    ((contDiff_level.differentiable (by simp)) _).hasDerivAt hd
    (mem_of_superset hn fun _ hv => level_param hv)

/-- A level and the only special height just above it make one crossing of two neighbours. -/
theorem exists_crossing {r r' h₀ p : ℝ} (hr : Regular K r) (hr' : Regular K r')
    (hlt : r < h₀) (hlt' : h₀ < r') (hp : IsCrossed K p) (hph : level K p = h₀)
    (honly : ∀ s, Special K s → level K s ∈ Icc r r' → level K s = h₀) {L : List ℤ}
    (hL : IsLine K t r L) :
    ∃ (pos : ℕ) (o : Bool) (L' : List ℤ)
      (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))),
      pos + 1 < L.length ∧ IsLine K t r' L' ∧ ends L' = swapAt (ends L) pos ∧
      Traced K.1 (crossingAt (ends L) pos o) (points K t r L) (points K t r' L') X ∧
      Covers K X r r' := by
  have hrr : r < r' := hlt.trans hlt'
  have hh : h₀ ∈ Icc r r' := ⟨hlt.le, hlt'.le⟩
  have hband : ∀ {s}, Special K s → level K s ∈ Icc r r' →
      shadowAt K s = shadowAt K p ∧ deriv (level K) s ≠ 0 := fun {s} hs hI => by
    have e := (honly s hs hI).trans hph.symm
    refine ⟨h.shadowAt_eq hs (.inl hp) e, fun hd => ?_⟩
    obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero hd (.inl hp) e.symm
    exact h.deriv_level_ne hp (by rwa [hk, deriv_level_add_int] at hd)
  have hend : ∀ n : ℤ, level K (t n) ∉ Icc r r' := fun n hn =>
    (hband (.inr (h.peaked_level.crit n)) hn).2 (h.peaked_level.crit n)
  have hmem : ∀ (n : ℤ) {u v : ℝ}, u ∈ Icc r r' → v ∈ Icc r r' →
      u ∈ levels K t n → v ∈ levels K t n := fun n u v hu hv hn =>
    (h.mem_levels_iff_of_band (fun hm => hend n (uIcc_subset_Icc hu hv hm))
      fun hm => hend (n + 1) (uIcc_subset_Icc hu hv hm)).1 hn
  obtain ⟨q, hq, hqp⟩ := hp
  suffices main : ∀ p q : ℝ, level K p = h₀ → (¬ ∃ k : ℤ, p = q + k) →
      shadowAt K q = shadowAt K p → ∀ i ∈ Ico (0 : ℤ) 4, ∀ j ∈ Ico (0 : ℤ) 4, ∀ ki kj : ℤ,
      p + ki ∈ Icc (t i) (t (i + 1)) → q + kj ∈ Icc (t j) (t (j + 1)) →
      place K t i r 0 < place K t j r 0 →
      ∃ (pos : ℕ) (o : Bool) (L' : List ℤ)
        (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))),
        pos + 1 < L.length ∧ IsLine K t r' L' ∧ ends L' = swapAt (ends L) pos ∧
        Traced K.1 (crossingAt (ends L) pos o) (points K t r L) (points K t r' L') X ∧
        Covers K X r r' by
    have hqh : level K q = h₀ := (congrArg Prod.snd hqp).trans hph
    obtain ⟨i, hi, ki, hki⟩ := h.exists_branch p
    obtain ⟨j, hj, kj, hkj⟩ := h.exists_branch q
    have hri : r ∈ levels K t i := hmem i hh ⟨le_rfl, hrr.le⟩
      ⟨_, hki, (level_add_int p ki).trans hph⟩
    have hrj : r ∈ levels K t j := hmem j hh ⟨le_rfl, hrr.le⟩
      ⟨_, hkj, (level_add_int q kj).trans hqh⟩
    have hij : i ≠ j := fun e => by
      subst e
      refine hq ⟨kj - ki, ?_⟩
      have := h.injOn_level i hki hkj (by rw [level_add_int, level_add_int, hph, hqh])
      push_cast; linarith
    rcases (h.place_ne hr hi hj hij hri hrj).lt_or_gt with hl | hl
    · exact main p q hph hq hqp i hi j hj ki kj hki hkj hl
    · exact main q p hqh (fun ⟨k, hk⟩ => hq ⟨-k, by push_cast; linarith⟩) hqp.symm
        j hj i hi kj ki hkj hki hl
  clear hq hqp q hband hph p
  intro p q hph hq hqp i hi j hj ki kj hki hkj hside
  have hqh : level K q = h₀ := (congrArg Prod.snd hqp).trans hph
  have hqc : IsCrossed K q :=
    ⟨p, fun ⟨k, hk⟩ => hq ⟨-k, by push_cast; linarith⟩, hqp.symm⟩
  have hband : ∀ {s}, Special K s → level K s ∈ Icc r r' →
      shadowAt K s = shadowAt K p ∧ deriv (level K) s ≠ 0 := fun {s} hs hI => by
    have e := (honly s hs hI).trans hph.symm
    refine ⟨h.shadowAt_eq hs (.inl ⟨q, hq, hqp⟩) e, fun hd => ?_⟩
    obtain ⟨k, hk⟩ := h.eq_add_int_of_deriv_eq_zero hd (.inl ⟨q, hq, hqp⟩) e.symm
    exact h.deriv_level_ne ⟨q, hq, hqp⟩ (by rwa [hk, deriv_level_add_int] at hd)
  have hpd := h.deriv_level_ne ⟨q, hq, hqp⟩
  have hlp : level K (p + ki) = h₀ := (level_add_int p ki).trans hph
  have hlq : level K (q + kj) = h₀ := (level_add_int q kj).trans hqh
  have hpi : param K t i h₀ = p + ki := by rw [← hlp]; exact h.param_level hki
  have hqj : param K t j h₀ = q + kj := by rw [← hlq]; exact h.param_level hkj
  have hih : h₀ ∈ levels K t i := ⟨_, hki, hlp⟩
  have hjh : h₀ ∈ levels K t j := ⟨_, hkj, hlq⟩
  have hij : i ≠ j := fun e => by
    subst e
    exact hq ⟨kj - ki, by push_cast; linarith [hpi.symm.trans hqj]⟩
  have hpc : IsCrossed K p := ⟨q, hq, hqp⟩
  have hshp : ∀ n, shadowAt K (param K t n h₀) = shadowAt K p → h₀ ∈ levels K t n →
      n ∈ Ico (0 : ℤ) 4 → n = i ∨ n = j := fun n hsh hn hn4 => by
    have key : ∀ {a : ℤ} {v : ℝ} {m k : ℤ}, a ∈ Ico (0 : ℤ) 4 →
        v + k ∈ Icc (t a) (t (a + 1)) → IsCrossed K v →
        param K t n h₀ = v + k + m → n = a := fun {a v m k} ha hv hvc hnv => by
      have hI := h.mem_Ioo_of_deriv_ne hv (deriv_level_add_int v k ▸ h.deriv_level_ne hvc)
      have hn' : v + k ∈ Icc (t (n + 4 * -m)) (t (n + 4 * -m + 1)) := by
        have := h.add_mem_Icc_add_four (i := n) (k := -m) (s := param K t n h₀) |>.2 (param_mem hn)
        rw [hnv] at this
        push_cast at this
        simpa using this
      have := h.index_eq hI hn'
      have := ha.1; have := ha.2; have := hn4.1; have := hn4.2
      omega
    rcases no_triple h.generic hqp hsh with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact absurd ⟨k, hk⟩ hq
    · exact .inl (key (m := -k - ki) hi hki hpc (by push_cast; linarith))
    · exact .inr (key (m := -k - kj) hj hkj hqc (by push_cast; linarith))
  have hspec : ∀ n ∈ Ico (0 : ℤ) 4, ∀ u ∈ Icc r r', u ∈ levels K t n →
      Special K (param K t n u) → u = h₀ ∧ (n = i ∨ n = j) := fun n hn u hu hun hs => by
    have hlu : level K (param K t n u) = u := level_param hun
    obtain rfl : u = h₀ := hlu ▸ honly _ hs (hlu.symm ▸ hu)
    exact ⟨rfl, hshp n (hband hs (hlu.symm ▸ hu)).1 hun hn⟩
  have hsub : ∀ {n : ℤ}, h₀ ∈ levels K t n → Icc r r' ⊆ levels K t n :=
    fun {n} hn => fun u hu => hmem n hh hu hn
  have hiL : i ∈ L := (hL.mem_iff i).2 ⟨hi, hsub hih ⟨le_rfl, hrr.le⟩⟩
  have hjL : j ∈ L := (hL.mem_iff j).2 ⟨hj, hsub hjh ⟨le_rfl, hrr.le⟩⟩
  have hne : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ∀ u ∈ Icc r r', place K t a u 0 = place K t b u 0 →
      u = h₀ ∧ (a = i ∨ a = j) ∧ (b = i ∨ b = j) := fun a ha b hb hab u hu he => by
    obtain ⟨ha4, har⟩ := (hL.mem_iff a).1 ha
    obtain ⟨hb4, hbr⟩ := (hL.mem_iff b).1 hb
    have hau := hmem a ⟨le_rfl, hrr.le⟩ hu har
    have hbu := hmem b ⟨le_rfl, hrr.le⟩ hu hbr
    obtain ⟨e, h₁⟩ := hspec a ha4 u hu hau (h.special_of_place_eq ha4 hb4 hab hau hbu he)
    exact ⟨e, h₁, (hspec b hb4 u hu hbu
      (h.special_of_place_eq hb4 ha4 hab.symm hbu hau he.symm)).2⟩
  set g : ℤ → ℤ → ℝ → ℝ := fun a b u => place K t a u 0 - place K t b u 0 with hg
  have hcont : ∀ {a b : ℤ}, a ∈ L → b ∈ L → ContinuousOn (g a b) (Icc r r') := fun {a b} ha hb =>
    ((h.continuousOn_place a 0).mono fun u hu =>
        hmem a ⟨le_rfl, hrr.le⟩ hu ((hL.mem_iff a).1 ha).2).sub
      ((h.continuousOn_place b 0).mono fun u hu =>
        hmem b ⟨le_rfl, hrr.le⟩ hu ((hL.mem_iff b).1 hb).2)
  have hkeep : ∀ a ∈ L, ∀ b ∈ L, place K t a r 0 < place K t b r 0 → ¬ (a = i ∧ b = j) →
      ∀ u ∈ Icc r r', place K t a u 0 < place K t b u 0 := fun a ha b hb hab hne' u hu => by
    have hab' : a ≠ b := fun e => lt_irrefl _ (e ▸ hab)
    refine sub_neg.1 ((neg_iff_neg_of_ne_zero ((hcont ha hb).mono
      (uIcc_subset_Icc ⟨le_rfl, hrr.le⟩ hu)) fun v hv hv0 => ?_).1 (sub_neg.2 hab))
    obtain ⟨-, h₁, h₂⟩ := hne a ha b hb hab' v (uIcc_subset_Icc ⟨le_rfl, hrr.le⟩ hu hv)
      (sub_eq_zero.1 hv0)
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      first | exact hab' rfl | exact hne' ⟨rfl, rfl⟩ | exact hside.not_gt hab
  have hshij : shadowAt K (param K t i h₀) = shadowAt K (param K t j h₀) := by
    rw [hpi, hqj, shadowAt_add_int, shadowAt_add_int, hqp]
  have hx₀ : place K t i h₀ 0 = place K t j h₀ 0 := congrArg Prod.fst hshij
  obtain ⟨l, m, hLm⟩ := List.mem_iff_append.1 hiL
  have hpw := hL.pairwise
  rw [hLm, List.pairwise_append, List.pairwise_cons] at hpw
  obtain ⟨hpl, ⟨hpi', hpm⟩, hplm⟩ := hpw
  have hjm : j ∈ m := by
    rw [hLm, List.mem_append, List.mem_cons] at hjL
    rcases hjL with h' | h' | h'
    · exact absurd (hplm j h' i (by simp)) hside.not_gt
    · exact absurd h'.symm hij
    · exact h'
  obtain ⟨n, rr, rfl⟩ : ∃ n rr, m = n :: rr :=
    List.exists_cons_of_ne_nil fun e => by simp [e] at hjm
  obtain rfl : n = j := by
    by_contra hnj
    have hnL : n ∈ L := by simp [hLm]
    have hin := hpi' n (by simp)
    have hnj' : place K t n r 0 < place K t j r 0 :=
      (List.pairwise_cons.1 hpm).1 j ((List.mem_cons.1 hjm).resolve_left (Ne.symm hnj))
    exact (((hkeep i hiL n hnL hin fun e => hnj e.2) h₀ hh).trans
      ((hkeep n hnL j hjL hnj' fun e => lt_irrefl _ (e.1 ▸ hin)) h₀ hh)).ne hx₀
  obtain ⟨hpj', hprr⟩ := List.pairwise_cons.1 hpm
  -- the neighbours change sides at the height of the crossing
  have hlvl : ∀ {a : ℤ}, h₀ ∈ levels K t a → levels K t a ∈ 𝓝 h₀ := fun {a} ha =>
    mem_of_superset (Icc_mem_nhds hlt hlt') (hsub ha)
  have hyi : deriv (level K) (param K t i h₀) ≠ 0 := by
    rw [hpi, deriv_level_add_int]; exact hpd
  have hyj : deriv (level K) (param K t n h₀) ≠ 0 := by
    rw [hqj, deriv_level_add_int]; exact h.deriv_level_ne hqc
  set x : ℝ → ℝ := fun s => K.curve s 0
  have hxd : Differentiable ℝ x := (K.contDiff_curve_apply 0).differentiable (by simp)
  set d := deriv x (param K t i h₀) * (deriv (level K) (param K t i h₀))⁻¹ -
    deriv x (param K t n h₀) * (deriv (level K) (param K t n h₀))⁻¹ with hd
  have hgd : HasDerivAt (g i n) d h₀ :=
    ((hxd _).hasDerivAt.comp h₀ (h.hasDerivAt_param (hlvl hih) hyi)).sub
      ((hxd _).hasDerivAt.comp h₀ (h.hasDerivAt_param (hlvl hjh) hyj))
  have hcross : Link.planeCross (deriv (shadowAt K) (param K t i h₀))
      (deriv (shadowAt K) (param K t n h₀)) =
      deriv (level K) (param K t i h₀) * deriv (level K) (param K t n h₀) * d := by
    simp only [deriv_shadowAt, Link.planeCross, hd]
    change deriv x _ * deriv (level K) _ - deriv (level K) _ * deriv x _ = _
    field_simp
  have hd0 : d ≠ 0 := fun e => by
    rw [e, mul_zero] at hcross
    refine planeCross_ne_zero h.generic (fun ⟨k, hk⟩ => ?_) hshij.symm hcross
    rw [hpi, hqj] at hk
    exact hq ⟨k + kj - ki, by push_cast; linarith⟩
  have hg0 : g i n h₀ = 0 := sub_eq_zero.2 hx₀
  have hleft : ∀ u ∈ Ico r h₀, g i n u < 0 := fun u hu =>
    (neg_iff_neg_of_ne_zero ((hcont hiL hjL).mono (uIcc_subset_Icc ⟨le_rfl, hrr.le⟩
      ⟨hu.1, hu.2.le.trans hh.2⟩)) fun v hv hv0 => by
        rw [uIcc_of_le hu.1] at hv
        exact (hv.2.trans_lt hu.2).ne (hne i hiL n hjL hij v
          ⟨hv.1, hv.2.trans (hu.2.le.trans hh.2)⟩ (sub_eq_zero.1 hv0)).1).1 (sub_neg.2 hside)
  have hdpos : 0 < d := by
    refine hd0.lt_or_gt.resolve_left fun hneg => ?_
    have hI : ∀ᶠ u in 𝓝[<] h₀, u ∈ Ico r h₀ := Ico_mem_nhdsLT hlt
    obtain ⟨u, hu, hs⟩ := (hI.and
      ((hgd.tendsto_slope.eventually_lt_const hneg).filter_mono
        (nhdsWithin_mono _ fun u (hu : u < h₀) => hu.ne))).exists
    rw [slope_def_field, hg0, sub_zero, div_lt_iff_of_neg (sub_neg.2 hu.2), zero_mul] at hs
    exact (hleft u hu).not_gt hs
  have hgr : 0 < g i n r' := by
    have hI : ∀ᶠ u in 𝓝[>] h₀, u ∈ Ioc h₀ r' := Ioc_mem_nhdsGT hlt'
    obtain ⟨u, hu, hs⟩ := (hI.and
      ((hgd.tendsto_slope.eventually_const_lt hdpos).filter_mono
        (nhdsWithin_mono _ fun u (hu : h₀ < u) => hu.ne'))).exists
    rw [slope_def_field, hg0, sub_zero, lt_div_iff₀ (sub_pos.2 hu.1), zero_mul] at hs
    have hur : u ∈ Icc r r' := ⟨hlt.le.trans hu.1.le, hu.2⟩
    have hnz : ∀ v ∈ uIcc u r', g i n v ≠ 0 := fun v hv hv0 => by
      rw [uIcc_of_le hu.2] at hv
      exact (hu.1.trans_le hv.1).ne' (hne i hiL n hjL hij v
        ⟨hur.1.trans hv.1, hv.2⟩ (sub_eq_zero.1 hv0)).1
    refine (hnz r' right_mem_uIcc).lt_or_gt.resolve_left fun hneg => hs.not_gt ?_
    exact (neg_iff_neg_of_ne_zero ((hcont hiL hjL).mono
      (uIcc_subset_Icc hur ⟨hrr.le, le_rfl⟩)) hnz).2 hneg
  -- the new line and the slice
  have hsw : IsLine K t r' (l ++ n :: i :: rr) := by
    refine ⟨?_, fun a => ?_⟩
    · have e : r' ∈ Icc r r' := ⟨hrr.le, le_rfl⟩
      have hin : ∀ a, a ∈ l ∨ a = i ∨ a = n ∨ a ∈ rr → a ∈ L := by
        intro a ha; simp only [hLm, List.mem_append, List.mem_cons]; exact ha
      have hni : ∀ a b, place K t a r 0 < place K t b r 0 → a ∈ L → b ∈ L →
          (a ≠ i ∨ b ≠ n) → place K t a r' 0 < place K t b r' 0 :=
        fun a b hab ha hb hor => hkeep a ha b hb hab (fun e => hor.elim (· e.1) (· e.2)) r' e
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons] at hplm hpl ⊢
      refine ⟨hpl.imp_of_mem fun {a b} ha hb hab => hni a b hab (hin a (.inl ha))
          (hin b (.inl hb)) (.inl fun ea => lt_irrefl (place K t i r 0)
            (ea ▸ hplm a ha i (.inl rfl))),
        ⟨?_, fun b hb => hni i b (hpi' b (by simp [hb])) hiL (hin b (.inr (.inr (.inr hb))))
          (.inr fun eb => lt_irrefl _ (eb ▸ hpj' b hb)),
        hprr.imp_of_mem fun {a b} ha hb hab => hni a b hab (hin a (.inr (.inr (.inr ha))))
          (hin b (.inr (.inr (.inr hb)))) (.inr fun eb => lt_irrefl _ (eb ▸ hpj' b hb))⟩,
        fun a ha b hb => ?_⟩
      · rintro b (rfl | hb)
        · exact sub_pos.1 hgr
        · exact hni n b (hpj' b hb) hjL (hin b (.inr (.inr (.inr hb)))) (.inl hij.symm)
      · have ha' : a ≠ i := fun ea => lt_irrefl (place K t i r 0) (ea ▸ hplm a ha i (.inl rfl))
        have hb' : b ∈ L ∧ place K t a r 0 < place K t b r 0 := by
          rcases hb with rfl | rfl | hb
          · exact ⟨hjL, hplm a ha b (.inr (.inl rfl))⟩
          · exact ⟨hiL, hplm a ha b (.inl rfl)⟩
          · exact ⟨hin b (.inr (.inr (.inr hb))), hplm a ha b (.inr (.inr hb))⟩
        exact hni a b hb'.2 (hin a (.inl ha)) hb'.1 (.inl ha')
    · have hperm : a ∈ l ++ n :: i :: rr ↔ a ∈ L := by
        simp only [hLm, List.mem_append, List.mem_cons]; tauto
      rw [hperm, hL.mem_iff]
      exact and_congr_right fun _ =>
        ⟨hmem a ⟨le_rfl, hrr.le⟩ ⟨hrr.le, le_rfl⟩, hmem a ⟨hrr.le, le_rfl⟩ ⟨le_rfl, hrr.le⟩⟩
  set xa := place K t i h₀
  set xb := place K t n h₀
  have hxz : xb 2 ≠ xa 2 := fun e => hq <| by
    have e' : K.curve (param K t n h₀) = K.curve (param K t i h₀) := by
      ext v
      fin_cases v
      exacts [hx₀.symm, (level_param hjh).trans (level_param hih).symm, e]
    obtain ⟨k, hk⟩ := exists_eq_add_int e'
    rw [hpi, hqj] at hk
    exact ⟨k + kj - ki, by push_cast; linarith⟩
  set o := decide (xb 2 < xa 2) with ho
  have hfree : ∀ a ∈ L, a ≠ i → a ≠ n → ∀ s ∈ Icc (t a) (t (a + 1)),
      level K s ∈ Ioo r r' → ¬ IsCrossed K s := fun a ha h₁ h₂ s hs hl hc => by
    have := (hspec a ((hL.mem_iff a).1 ha).1 _ (Ioo_subset_Icc_self hl) ⟨s, hs, rfl⟩
      (by rw [h.param_level hs]; exact .inl hc)).2
    exact this.elim h₁ h₂
  have hhalf : ∀ (a : ℤ) {u v : ℝ}, Ioo u v ⊆ Ioo r h₀ ∪ Ioo h₀ r' →
      ∀ s ∈ Icc (t a) (t (a + 1)), level K s ∈ Ioo u v → ¬ IsCrossed K s :=
    fun a u v huv s _ hl hc => by
      rcases huv hl with hI | hI
      · exact hI.2.ne (honly s (.inl hc) ⟨hI.1.le, hI.2.le.trans hh.2⟩)
      · exact hI.1.ne' (honly s (.inl hc) ⟨hh.1.trans hI.1.le, hI.2.le⟩)
  refine ⟨l.length, o, l ++ n :: i :: rr, [if o then (xa, xb) else (xb, xa)],
    by simp [hLm], hsw, ?_, ?_, ?_⟩
  · simp only [ends, hLm, List.map_append, List.map_cons]
    have := swapAt_append_left (l.map endAt) (endAt i :: endAt n :: rr.map endAt) 0
    simpa [swapAt] using this.symm
  · have hw : crossingAt (Coupon := NoCoupon Unit) (ends L) l.length o =
        [⟨ends l, .crossing (endAt i) (endAt n) o, ends rr⟩] := by
      have := crossingAt_append_left (Coupon := NoCoupon Unit) (l.map endAt)
        (endAt i :: endAt n :: rr.map endAt) 0 o
      simpa [ends, hLm, crossingAt, Slice.whisker] using this
    rw [hw]
    have hr'L : ∀ a ∈ l ++ n :: i :: rr, r' ∈ levels K t a := fun a ha => ((hsw.mem_iff a).1 ha).2
    suffices hs : TracedSlice K.1 ⟨ends l, .crossing (endAt i) (endAt n) o, ends rr⟩
        (points K t r L) (points K t r' (l ++ n :: i :: rr)) [if o then (xa, xb) else (xb, xa)] from
      .cons hs (.nil _)
    refine ⟨fun v hv => ?_,
      points K t r l, [place K t i r, place K t n r], points K t r rr,
      points K t r' l, [place K t n r', place K t i r'], points K t r' rr,
      by simp [points, hLm], by simp [points],
      h.tracedStrands_points hrr l fun a ha => ?_, h.tracedStrands_points hrr rr fun a ha => ?_,
      ?_⟩
    · rcases List.mem_append.1 hv with hv' | hv'
      · exact isSimplePoint_points hr (fun a ha => ((hL.mem_iff a).1 ha).2) v hv'
      · exact isSimplePoint_points hr' hr'L v hv'
    · have haL : a ∈ L := by simp [hLm, ha]
      exact ⟨((hL.mem_iff a).1 haL).2, hr'L a (by simp [ha]), hfree a haL
        (fun e => lt_irrefl _ (e ▸ hplm a ha i (by simp)))
        (fun e => lt_irrefl _ (e ▸ hplm a ha n (by simp)))⟩
    · have haL : a ∈ L := by simp [hLm, ha]
      exact ⟨((hL.mem_iff a).1 haL).2, hr'L a (by simp [ha]), hfree a haL
        (fun e => lt_irrefl _ (e ▸ hpi' a (by simp [ha])))
        (fun e => lt_irrefl _ (e ▸ hpj' a ha))⟩
    · refine ⟨place K t i r, place K t n r, place K t i r', place K t n r', xa, xb, rfl, rfl,
        rfl, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hshij, ?_, ?_⟩
      · exact h.dirLeads_place (hsub hih ⟨le_rfl, hrr.le⟩) hih hlt
          (hhalf i subset_union_left)
      · exact h.dirLeads_place hih (hsub hih ⟨hrr.le, le_rfl⟩) hlt'
          (hhalf i subset_union_right)
      · exact h.dirLeads_place (hsub hjh ⟨le_rfl, hrr.le⟩) hjh hlt
          (hhalf n subset_union_left)
      · exact h.dirLeads_place hjh (hsub hjh ⟨hrr.le, le_rfl⟩) hlt'
          (hhalf n subset_union_right)
      · by_cases hz : xb 2 < xa 2
        · simp [ho, hz]
        · simp [ho, hz, (not_lt.1 hz).lt_of_ne hxz.symm]
      · intro i' u j' w hu hw
        rw [K.curve_apply] at hu hw
        obtain ⟨ku, hku⟩ := exists_eq_add_int hu
        obtain ⟨kw, hkw⟩ := exists_eq_add_int hw
        rw [eq_component i', eq_component j', shadow_component]
        rw [show u = param K t i h₀ + ((-ku : ℤ) : ℝ) by push_cast; linarith,
          show w = param K t n h₀ + ((-kw : ℤ) : ℝ) by push_cast; linarith,
          ← shadow_component, K.1.deriv_shadow_add_int, K.1.deriv_shadow_add_int, shadow_component,
          hcross]
        have si := h.endAt_sign (param_mem hih) hyi
        have sj := h.endAt_sign (param_mem hjh) hyj
        cases hbi : (endAt i).2 <;> cases hbj : (endAt n).2 <;>
          simp only [hbi, hbj, Bool.false_eq_true, if_false, if_true] at si sj <;>
          simp only [reduceCtorEq, if_false, if_true]
        · exact mul_pos (mul_pos_of_neg_of_neg si sj) hdpos
        · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos si sj) hdpos
        · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg si sj) hdpos
        · exact mul_pos (mul_pos si sj) hdpos
  · have hl₁ : xa 1 = h₀ := level_param hih
    have hl₂ : xb 1 = h₀ := level_param hjh
    refine ⟨fun v hv => ?_, List.nodup_singleton _, fun s hs hl =>
      ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · rw [List.mem_singleton] at hv
      subst hv
      split_ifs <;> simp [hl₁, hl₂, hlt, hlt']
    · have hsh := (hband (.inl hs) (Ioo_subset_Icc_self hl)).1
      suffices K.curve s = xa ∨ K.curve s = xb by split_ifs <;> simp [this, this.symm]
      have hadd : ∀ v (k : ℤ), K.curve (v + k) = K.curve v := fun v k =>
        K.1.curve_add_int (component K) v k
      rcases no_triple h.generic hqp hsh with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd ⟨k, hk⟩ hq
      · exact .inl (by rw [show xa = K.curve (p + ki) from congrArg K.curve hpi, hadd, hk, hadd])
      · exact .inr (by rw [show xb = K.curve (q + kj) from congrArg K.curve hqj, hadd, hk, hadd])

/-- Between two levels without turning height a knot in sliced position is traced by the slices of
a braid word, up to a level with no special height above it. -/
theorem exists_braid {n : ℕ} {r u : ℝ} (hr : Regular K r) (hu : Regular K u) (hru : r ≤ u)
    (hno : ∀ s, deriv (level K) s = 0 → level K s ∉ Icc r u) {L : List ℤ} (hL : IsLine K t r L)
    (hn : L.length = n) :
    ∃ (w : BraidWord n) (r'' : ℝ) (L' : List ℤ)
      (X : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))),
      r'' ∈ Icc r u ∧ Regular K r'' ∧ (∀ s, Special K s → level K s ∉ Ioc r'' u) ∧
      IsLine K t r'' L' ∧ ends L' = braidEnds (ends L) w ∧
      Traced K.1 (braidSlices (ends L) w) (points K t r L) (points K t r'' L') X ∧
      Covers K X r r'' := by
  induction hN : (level K '' {s | Special K s} ∩ Ioc r u).ncard using Nat.strong_induction_on
    generalizing r L with
  | h N ih =>
    set S := level K '' {s | Special K s} ∩ Ioc r u
    have hS : S.Finite := h.finite_special_levels.inter_of_left _
    by_cases hne : S.Nonempty
    · obtain ⟨h₀, hh₀, hmin⟩ := exists_min_image S id hS hne
      obtain ⟨⟨p, hp, rfl⟩, hpr, hpu⟩ := hh₀
      have hpu' : level K p < u := hpu.lt_of_ne (hu p hp)
      obtain ⟨r₁, hr₁, hreg₁, hgap⟩ := h.exists_gap hpu'
      have hpc : IsCrossed K p := hp.resolve_right fun hd => hno p hd ⟨hpr.le, hpu⟩
      obtain ⟨pos, o, L₁, X₁, hpos, hL₁, hends₁, htr₁, hX₁⟩ := h.exists_crossing hr hreg₁ hpr
        hr₁.1 hpc rfl (fun s hs hI => by
          by_contra hne'
          have hrs : r < level K s := hI.1.lt_of_ne (fun e => hr s hs e.symm)
          rcases lt_or_gt_of_ne hne' with hlt | hgt
          · exact hlt.not_ge (hmin _ ⟨⟨s, hs, rfl⟩, hrs, hI.2.trans hr₁.2.le⟩)
          · exact hgap s hs ⟨hgt, hI.2⟩) hL
      have hlen₁ : L₁.length = n := by
        simpa [ends, length_swapAt, hn] using congrArg List.length hends₁
      have hlt : (level K '' {s | Special K s} ∩ Ioc r₁ u).ncard < N := by
        refine hN ▸ ncard_lt_ncard ⟨fun v hv => ⟨hv.1, ⟨hpr.trans (hr₁.1.trans hv.2.1), hv.2.2⟩⟩,
          fun hsub => ?_⟩ hS
        exact (hsub ⟨⟨p, hp, rfl⟩, hpr, hpu⟩).2.1.not_gt hr₁.1
      obtain ⟨w, r'', L', X, hr'', hreg'', hclear, hL', hends', htr, hX⟩ :=
        ih _ hlt hreg₁ hr₁.2.le (fun s hs hI => hno s hs ⟨hpr.le.trans (hr₁.1.le.trans hI.1), hI.2⟩)
          hL₁ hlen₁ rfl
      refine ⟨w ++ [(⟨pos, by omega⟩, o)], r'', L', X₁ ++ X,
        ⟨hpr.le.trans (hr₁.1.le.trans hr''.1), hr''.2⟩, hreg'', hclear, hL', ?_, ?_,
        hX₁.append hX (hpr.trans hr₁.1).le hr''.1 hreg₁⟩
      · rw [hends', braidEnds_append, hends₁]
        rfl
      · rw [braidSlices_append]
        refine Traced.append ?_ ?_ (Q := points K t r₁ L₁)
        · simpa [braidSlices, braidEnds] using htr₁
        · simpa [braidEnds, ← hends₁] using htr
    · exact ⟨[], r, L, [], ⟨le_rfl, hru⟩, hr, fun s hs hI => hne ⟨_, ⟨s, hs, rfl⟩, hI⟩, hL, rfl,
        .nil _, fun x hx => absurd hx (by simp), List.nodup_nil,
        fun s _ hl => absurd (hl.1.trans hl.2) (lt_irrefl r)⟩

end IsSlicedPosition

end Canon.BridgePlat

end
