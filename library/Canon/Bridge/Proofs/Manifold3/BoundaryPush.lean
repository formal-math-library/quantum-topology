import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Pushing a compact manifold into itself along a collar of its boundary

A compact topological manifold has a collar of its whole boundary, and along it a family of
self-embeddings that moves the boundary to every height up to one half.

## Main definitions

* `Canon.CollarPush`: a collar with the family of pushes and their properties.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.nonempty_collarPush`: compact manifolds have one.
-/

noncomputable section

open Set Topology

namespace Canon

/-- The height to which the push of amount `s` moves height `t`: linear up to three quarters,
constant above. -/
def collarPushHeight (s t : ℝ) : ℝ :=
  t + s * max 0 (1 - 4 / 3 * t)

/-- Pushing raises heights. -/
theorem le_collarPushHeight {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : t ≤ collarPushHeight s t :=
  le_add_of_nonneg_right (mul_nonneg hs (le_max_left _ _))

/-- Below three quarters the push is linear. -/
theorem collarPushHeight_of_le {s t : ℝ} (ht : t ≤ 3 / 4) :
    collarPushHeight s t = t + s * (1 - 4 / 3 * t) := by
  rw [collarPushHeight, max_eq_right (by linarith)]

/-- Above three quarters nothing moves. -/
theorem collarPushHeight_of_ge {s t : ℝ} (ht : 3 / 4 ≤ t) : collarPushHeight s t = t := by
  rw [collarPushHeight, max_eq_left (by linarith), mul_zero, add_zero]

/-- A push by at most one half keeps the unit interval. -/
theorem collarPushHeight_lt_one {s t : ℝ} (hs' : s ≤ 1 / 2) (ht' : t < 1) :
    collarPushHeight s t < 1 := by
  rcases le_or_gt t (3 / 4) with h | h
  · rw [collarPushHeight_of_le h]
    nlinarith
  · rwa [collarPushHeight_of_ge h.le]

/-- A push by at most one half is strictly increasing. -/
theorem collarPushHeight_strictMono {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    StrictMono (collarPushHeight s) := by
  intro t u htu
  simp only [collarPushHeight]
  rcases le_or_gt t (3 / 4) with h | h <;> rcases le_or_gt u (3 / 4) with h' | h'
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    nlinarith
  · linarith
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith

/-- Two pushes compose to one. -/
theorem collarPushHeight_collarPushHeight {s s' : ℝ} (hs' : s ≤ 1 / 2) (t : ℝ) :
    collarPushHeight s' (collarPushHeight s t) =
      collarPushHeight (s' + s * (1 - 4 / 3 * s')) t := by
  rcases le_or_gt t (3 / 4) with h | h
  · have h1 : collarPushHeight s t ≤ 3 / 4 := by rw [collarPushHeight_of_le h]; nlinarith
    rw [collarPushHeight_of_le h1, collarPushHeight_of_le h, collarPushHeight_of_le h]
    ring
  · rw [collarPushHeight_of_ge h.le, collarPushHeight_of_ge h.le, collarPushHeight_of_ge h.le]

/-- The amount of a push as an element of `[0, 1/2]`. -/
def pushAmount (s : ℝ) : ℝ :=
  max 0 (min s (1 / 2))

/-- A push amount is between zero and one half. -/
theorem pushAmount_mem (s : ℝ) : 0 ≤ pushAmount s ∧ pushAmount s ≤ 1 / 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- Amounts between zero and one half are unchanged. -/
theorem pushAmount_of_mem {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) : pushAmount s = s := by
  rw [pushAmount, min_eq_left hs', max_eq_right hs]

variable (n : ℕ) (M : Type*) [TopologicalSpace M]

/-- A collar of the boundary of `M` with the pushes of `M` into itself along it. -/
structure CollarPush where
  /-- The collar. -/
  collar : manifoldBoundary n M × Ico (0 : ℝ) 1 → M
  /-- The push by an amount, which is cut off to `[0, 1/2]`. -/
  push : ℝ → M → M
  isOpenEmbedding : IsOpenEmbedding collar
  collar_zero : ∀ a : manifoldBoundary n M, collar (a, ⟨0, by simp⟩) = a
  eq_zero_of_mem : ∀ p, collar p ∈ manifoldBoundary n M → (p.2 : ℝ) = 0
  continuous_push : Continuous fun p : ℝ × M => push p.1 p.2
  push_collar : ∀ (s : ℝ) (p : manifoldBoundary n M × Ico (0 : ℝ) 1),
    ∃ q : Ico (0 : ℝ) 1, (q : ℝ) = collarPushHeight (pushAmount s) p.2 ∧
      push s (collar p) = collar (p.1, q)
  push_of_notMem : ∀ (s : ℝ) (x : M), x ∉ range collar → push s x = x

variable {n M}

/-- A compact manifold with boundary has a collar with pushes. -/
theorem IsTopologicalManifoldWithBoundary.nonempty_collarPush [NeZero n] [CompactSpace M]
    (h : IsTopologicalManifoldWithBoundary n M) : Nonempty (CollarPush n M) := by
  classical
  have := h.t2Space
  obtain ⟨U, c, -, hU, hc, hc0, hcb, -⟩ := h.exists_collar isCompact_univ
  have hU' : U = univ := eq_univ_of_forall fun x => hU x (mem_univ _)
  subst hU'
  let κ : manifoldBoundary n M × Ico (0 : ℝ) 1 → M := fun p => c (⟨p.1, mem_univ _⟩, p.2)
  have hκ : IsOpenEmbedding κ := hc.comp
    ((Homeomorph.Set.univ (manifoldBoundary n M)).symm.prodCongr
      (Homeomorph.refl _)).isOpenEmbedding
  let e := hκ.toHomeomorph
  let val : ℝ → manifoldBoundary n M × Ico (0 : ℝ) 1 → M := fun s q => κ (q.1,
    ⟨collarPushHeight (pushAmount s) q.2, (q.2.2.1).trans
      (le_collarPushHeight (pushAmount_mem s).1 _),
      collarPushHeight_lt_one (pushAmount_mem s).2 q.2.2.2⟩)
  let P : ℝ → M → M := fun s x => if hx : x ∈ range κ then val s (e.symm ⟨x, hx⟩) else x
  have hPκ : ∀ s p, P s (κ p) = val s p := fun s p => by
    have : e.symm ⟨κ p, mem_range_self p⟩ = p := e.symm_apply_apply p
    simp only [P, dif_pos (mem_range_self p), this]
  have hval : Continuous fun q : ℝ × (manifoldBoundary n M × Ico (0 : ℝ) 1) => val q.1 q.2 :=
    hκ.continuous.comp (Continuous.prodMk (continuous_fst.comp continuous_snd)
      (Continuous.subtype_mk (by unfold collarPushHeight pushAmount; fun_prop) _))
  let B : Set M := κ '' {p | (p.2 : ℝ) ≤ 3 / 4}
  have hBc : IsClosed B := by
    have : CompactSpace (manifoldBoundary n M) :=
      isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
    let ι : manifoldBoundary n M × Icc (0 : ℝ) (3 / 4) → manifoldBoundary n M × Ico (0 : ℝ) 1 :=
      fun p => (p.1, ⟨p.2, p.2.2.1, p.2.2.2.trans_lt (by norm_num)⟩)
    have hι : Continuous ι := continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have : B = range (κ ∘ ι) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, ⟨p.2, p.2.2.1, hp⟩), rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨ι p, p.2.2.2, rfl⟩
    rw [this]
    exact (isCompact_range (hκ.continuous.comp hι)).isClosed
  refine ⟨{
    collar := κ
    push := P
    isOpenEmbedding := hκ
    collar_zero := fun a => hc0 ⟨a, mem_univ a⟩
    eq_zero_of_mem := fun p hp => hcb (⟨p.1, mem_univ _⟩, p.2) hp
    continuous_push := ?_
    push_collar := fun s p => ⟨_, rfl, hPκ s p⟩
    push_of_notMem := fun s x hx => dif_neg hx }⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  by_cases hx : x ∈ range κ
  · have hopen : IsOpen (univ ×ˢ range κ : Set (ℝ × M)) := isOpen_univ.prod hκ.isOpen_range
    refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds ⟨mem_univ _, hx⟩)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hval.comp (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (e.symm.continuous.comp
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val)
        fun q : (univ ×ˢ range κ : Set (ℝ × M)) => q.2.2)))).congr fun q => ?_
    simp only [Set.domRestrict_apply, Function.comp_apply, P, dif_pos q.2.2]
  · have hopen : IsOpen (univ ×ˢ Bᶜ : Set (ℝ × M)) := isOpen_univ.prod hBc.isOpen_compl
    refine ContinuousOn.continuousAt (continuous_snd.continuousOn.congr fun q hq => ?_)
      (hopen.mem_nhds ⟨mem_univ _, fun h => hx (image_subset_range _ _ h)⟩)
    by_cases hy : q.2 ∈ range κ
    · obtain ⟨p, hp⟩ := hy
      rw [← hp, hPκ]
      refine congrArg κ (Prod.ext rfl (Subtype.ext (collarPushHeight_of_ge ?_)))
      exact (not_le.1 fun h => hq.2 ⟨p, h, hp⟩).le
    · exact dif_neg hy

namespace CollarPush

variable (C : CollarPush n M)

/-- The push by nothing is the identity. -/
theorem push_zero (x : M) : C.push 0 x = x := by
  by_cases hx : x ∈ range C.collar
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq, he⟩ := C.push_collar 0 p
    rw [he]
    refine congrArg C.collar (Prod.ext rfl (Subtype.ext (hq.trans ?_)))
    simp [collarPushHeight, pushAmount_of_mem le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · exact C.push_of_notMem 0 x hx

/-- A boundary point is pushed to the height of the amount. -/
theorem push_boundary {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (a : manifoldBoundary n M) :
    C.push s a = C.collar (a, ⟨s, hs, hs'.trans_lt (by norm_num)⟩) := by
  obtain ⟨q, hq, he⟩ := C.push_collar s (a, ⟨0, by simp⟩)
  rw [C.collar_zero] at he
  rw [he]
  refine congrArg C.collar (Prod.ext rfl (Subtype.ext (hq.trans ?_)))
  simp [collarPushHeight, pushAmount_of_mem hs hs']

/-- Every push is injective. -/
theorem injective_push (s : ℝ) : Function.Injective (C.push s) := by
  intro x y hxy
  have hmem : ∀ x, x ∈ range C.collar ↔ C.push s x ∈ range C.collar := fun x => by
    refine ⟨fun ⟨p, hp⟩ => ?_, fun h => by_contra fun hx => ?_⟩
    · obtain ⟨q, -, he⟩ := C.push_collar s p
      exact hp ▸ ⟨_, he.symm⟩
    · rw [C.push_of_notMem s x hx] at h
      exact hx h
  by_cases hx : x ∈ range C.collar
  · obtain ⟨p', hp'⟩ := (hmem y).2 (hxy ▸ (hmem x).1 hx)
    obtain ⟨p, rfl⟩ := hx
    subst hp'
    obtain ⟨q, hq, he⟩ := C.push_collar s p
    obtain ⟨q', hq', he'⟩ := C.push_collar s p'
    rw [he, he'] at hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective hxy)
    have h3 : collarPushHeight (pushAmount s) p.2 = collarPushHeight (pushAmount s) p'.2 := by
      rw [← hq, ← hq']
      exact congrArg Subtype.val h2
    exact congrArg C.collar (Prod.ext h1 (Subtype.ext
      ((collarPushHeight_strictMono (pushAmount_mem s).1 (pushAmount_mem s).2).injective h3)))
  · have hy : y ∉ range C.collar := fun hy => hx ((hmem x).2 (hxy ▸ (hmem y).1 hy))
    rwa [C.push_of_notMem s x hx, C.push_of_notMem s y hy] at hxy

/-- A push lands no lower in the collar than its amount. -/
theorem le_height_of_push_eq {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) {x : M}
    {p : manifoldBoundary n M × Ico (0 : ℝ) 1} (h : C.push s x = C.collar p) :
    s ≤ p.2 ∧ ((p.2 : ℝ) = s → x = p.1) := by
  obtain ⟨u, rfl⟩ : x ∈ range C.collar := by
    by_contra hx
    exact hx ⟨p, h.symm.trans (C.push_of_notMem s x hx)⟩
  obtain ⟨q, hq, he⟩ := C.push_collar s u
  obtain rfl := C.isOpenEmbedding.injective (he.symm.trans h)
  rw [pushAmount_of_mem hs hs'] at hq
  have h0 : collarPushHeight s 0 = s := by simp [collarPushHeight]
  have hmono := collarPushHeight_strictMono hs hs'
  have hle : collarPushHeight s 0 ≤ collarPushHeight s u.2 := hmono.monotone u.2.2.1
  rw [h0, ← hq] at hle
  refine ⟨hle, fun h1 => ?_⟩
  have : (u.2 : ℝ) = 0 := hmono.injective (by rw [h0, ← hq]; exact h1)
  rw [show u = (u.1, ⟨0, by simp⟩) from Prod.ext rfl (Subtype.ext this)]
  exact C.collar_zero u.1

/-- A push by a positive amount misses the boundary. -/
theorem push_notMem_boundary {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (x : M) :
    C.push s x ∉ manifoldBoundary n M := by
  intro hb
  have h := (C.le_height_of_push_eq hs.le hs' (p := (⟨C.push s x, hb⟩, ⟨0, by simp⟩))
    (C.collar_zero ⟨C.push s x, hb⟩).symm).1
  exact absurd h (not_le.2 hs)

/-- Two pushes compose. -/
theorem push_push {s s' : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) (hs' : 0 ≤ s') (hs2' : s' ≤ 1 / 2)
    (hsum : s' + s * (1 - 4 / 3 * s') ≤ 1 / 2) (x : M) :
    C.push s' (C.push s x) = C.push (s' + s * (1 - 4 / 3 * s')) x := by
  have hnn : 0 ≤ s' + s * (1 - 4 / 3 * s') :=
    add_nonneg hs' (mul_nonneg hs (by linarith))
  by_cases hx : x ∈ range C.collar
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, hq, he⟩ := C.push_collar s p
    obtain ⟨q', hq', he'⟩ := C.push_collar s' (p.1, q)
    obtain ⟨r, hr, her⟩ := C.push_collar (s' + s * (1 - 4 / 3 * s')) p
    rw [he, he', her]
    refine congrArg C.collar (Prod.ext rfl (Subtype.ext ?_))
    rw [pushAmount_of_mem hs hs2] at hq
    rw [pushAmount_of_mem hs' hs2'] at hq'
    rw [pushAmount_of_mem hnn hsum] at hr
    rw [hq', hr]
    show collarPushHeight s' q = _
    rw [hq, collarPushHeight_collarPushHeight hs2]
  · rw [C.push_of_notMem s x hx, C.push_of_notMem s' x hx, C.push_of_notMem _ x hx]

/-- Everything that is not lower in the collar than the amount is in the range of the push. -/
theorem mem_range_push {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) {x : M}
    (hx : ∀ p : manifoldBoundary n M × Ico (0 : ℝ) 1, C.collar p = x → s ≤ p.2) :
    x ∈ range (C.push s) := by
  by_cases hxc : x ∈ range C.collar
  · obtain ⟨p, rfl⟩ := hxc
    have hp := hx p rfl
    have hex : ∃ u : Ico (0 : ℝ) 1, collarPushHeight s u = p.2 := by
      rcases le_or_gt (p.2 : ℝ) (3 / 4) with h | h
      · have hd : 0 < 1 - 4 / 3 * s := by linarith
        have hu : ((p.2 : ℝ) - s) / (1 - 4 / 3 * s) ≤ 3 / 4 := by
          rw [div_le_iff₀ hd]; linarith
        refine ⟨⟨_, div_nonneg (by linarith) hd.le, hu.trans_lt (by norm_num)⟩, ?_⟩
        rw [collarPushHeight_of_le hu]
        linear_combination div_mul_cancel₀ ((p.2 : ℝ) - s) hd.ne'
      · exact ⟨p.2, collarPushHeight_of_ge h.le⟩
    obtain ⟨u, hu⟩ := hex
    obtain ⟨q, hq, he⟩ := C.push_collar s (p.1, u)
    refine ⟨C.collar (p.1, u), he.trans (congrArg C.collar (Prod.ext rfl (Subtype.ext ?_)))⟩
    rw [hq, pushAmount_of_mem hs hs', hu]
  · exact ⟨x, C.push_of_notMem s x hxc⟩

end CollarPush

end Canon
