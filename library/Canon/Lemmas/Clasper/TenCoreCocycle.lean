/-
A cocycle with values in the permutations of five letters on the complement of the ten cores of
the H-tree.
-/
import Canon.Lemmas.Clasper.IcosahedralMeridian

/-!
# A representation of the group of the ten cores of the H-tree

The ten cores of the H-tree are the six cores of the flat Y-clasper and their images under the
half turn `Clasper.stdFlip false` of the band, which exchanges the two cores of the middle edge.
Over the half space `re < 7/2` only the first six are present, over `17/10 < re` only their
images, and over the strip between them only the middle pair, whose walls carry the same element
on both sides of the turn.  So the cocycle of the six cores and its image under the turn agree on
the strip and glue to a cocycle on the complement of the ten cores.  It is trivial on the
parallels at the two nodes and on the twisted parallels at the four leaves, and not trivial on a
meridian.

## Main definitions and results

* `Clasper.tenCoreComplement`: the complement of the ten cores.
* `Clasper.mem_complement_tenCores_iff`: over `re < 7/2` the complement of the ten cores is that
  of the six.
* `Clasper.exists_isCocycleOn_tenCores`: the cocycle and its values.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-- Beyond `17/10` in the direction of the middle edge, a point is outside the circles of the
other two slots. -/
theorem re_wallLevel_pos_of_re {p : ℝ × ℂ} (hp : 17 / 10 < p.2.re) {n : Fin 3} (hn : n ≠ 0)
    (b : Bool) : 0 < (wallLevel (n, b) p).re := by
  have hd := slotDir_re_of_ne_zero hn
  cases b
  · rw [re_wallLevel_false]
    have h := Complex.re_le_norm (p.2 - slotDir n)
    rw [Complex.sub_re, hd] at h
    linarith
  · rw [re_wallLevel_true]
    have h := Complex.re_le_norm (p.2 - slotDir n * (21 / 5))
    rw [Complex.sub_re, Complex.mul_re, hd] at h
    norm_num at h
    linarith

/-- The half turn of the band exchanges the two levels of the middle edge. -/
theorem wallLevel_zero_stdFlip (b : Bool) (p : ℝ × ℂ) :
    wallLevel (0, b) (stdFlip false p) = wallLevel (0, !b) p := by
  cases b
  · rw [Bool.not_false, wallLevel_zero_false, wallLevel_zero_true]
  · rw [Bool.not_true, wallLevel_zero_false, wallLevel_zero_true, stdFlip_stdFlip]

/-- The complement of the ten cores of the H-tree: the points off the six cores of the flat
Y-clasper and off their images under the half turn of the band. -/
def tenCoreComplement : Set (ℝ × ℂ) :=
  {p | (∀ x, wallLevel x p ≠ 0) ∧ ∀ x, wallLevel x (stdFlip false p) ≠ 0}

/-- Over the half space `re < 7/2` a point off the six cores of the flat Y-clasper is off their
images under the half turn of the band. -/
theorem mem_complement_tenCores_iff {p : ℝ × ℂ} (hp : p.2.re < 7 / 2) :
    p ∈ tenCoreComplement ↔ ∀ x, wallLevel x p ≠ 0 := by
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  rintro ⟨n, b⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [wallLevel_zero_stdFlip]
    exact h _
  · intro h0
    have h1 := re_wallLevel_pos_of_re (p := stdFlip false p)
      (by rw [stdFlip_false_snd_re]; linarith) hn b
    rw [h0, Complex.zero_re] at h1
    exact lt_irrefl 0 h1

/-- The regions of the strip over the middle of the edge, by the walls of the middle pair which
they may meet. -/
def middlePatch : Bool → Bool → Patch
  | false, false => .free
  | true, false => .wall (0, false)
  | false, true => .wall (0, true)
  | true, true => .clasp 0

private theorem mem_support_middlePatch : ∀ (a b : Bool) (n : Fin 3) (c : Bool),
    (n, c) ∈ (middlePatch a b).support ↔ n = 0 ∧ (bif c then b else a) = true := by
  decide

/-- Membership of a region of the strip. -/
private theorem mem_middlePatch_iff {p : ℝ × ℂ} (hp : 17 / 10 < p.2.re) {a b : Bool} :
    p ∈ patchSet (middlePatch a b) ↔
      (bif a then IsUnder (0, false) p else ¬ OnWall (0, false) p) ∧
        (bif b then IsUnder (0, true) p else ¬ OnWall (0, true) p) := by
  constructor
  · rintro ⟨hu, hw, -⟩
    constructor
    · cases a
      · exact hw _ (by simp [mem_support_middlePatch])
      · exact hu _ (by simp [mem_support_middlePatch])
    · cases b
      · exact hw _ (by simp [mem_support_middlePatch])
      · exact hu _ (by simp [mem_support_middlePatch])
  · rintro ⟨ha, hb⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨n, c⟩ hx
      rw [mem_support_middlePatch] at hx
      obtain ⟨rfl, hc⟩ := hx
      cases c
      · simp only [cond_false] at hc
        subst hc
        exact ha
      · simp only [cond_true] at hc
        subst hc
        exact hb
    · rintro ⟨n, c⟩ hx
      rcases eq_or_ne n 0 with rfl | hn
      · cases c
        · cases a
          · exact ha
          · simp [mem_support_middlePatch] at hx
        · cases b
          · exact hb
          · simp [mem_support_middlePatch] at hx
      · exact not_onWall_of_re_ne_zero (re_wallLevel_pos_of_re hp hn c).ne'
    · have h := re_wallLevel_pos_of_re hp (show (0 - 1 : Fin 3) ≠ 0 by decide) false
      cases a <;> cases b
      exacts [trivial, trivial, h.ne', h]

/-- The function of a region of the strip: each wall of the middle pair carries the letter of the
slot `0`. -/
private theorem patchValue_middlePatch {p : ℝ × ℂ} (hp : 17 / 10 < p.2.re) (a b : Bool) :
    patchValue (middlePatch a b) p = (bif b && side (0, true) p then arcLetter 0 else 1) *
      bif a && side (0, false) p then arcLetter 0 else 1 := by
  have h : side (0 - 1, false) p = false :=
    side_of_nonneg (re_wallLevel_pos_of_re hp (by decide) false).le
  rw [zero_sub] at h
  cases a <;> cases b <;> simp [middlePatch, patchValue, nodeLetter, h]

variable {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5)}

/-- On the strip the cocycle of the six cores is invariant under the half turn of the band. -/
private theorem eq_map_stdFlip (hΨ : VanKampen.IsCocycleOn {p | ∀ x, wallLevel x p ≠ 0} Ψ)
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) {a b : ℝ × ℂ} (p : Path a b)
    (hp : ∀ t, (∀ x, wallLevel x (p t) ≠ 0) ∧ (∀ x, wallLevel x (stdFlip false (p t)) ≠ 0) ∧
      17 / 10 < (p t).2.re ∧ (p t).2.re < 7 / 2) :
    Ψ _ _ p = Ψ _ _ (p.map contMDiff_stdFlip_false.continuous) := by
  refine VanKampen.IsCocycleOn.eq_of_forall_mem
    (U := {q : ℝ × ℂ | (∀ x, wallLevel x q ≠ 0) ∧ (∀ x, wallLevel x (stdFlip false q) ≠ 0) ∧
      17 / 10 < q.2.re ∧ q.2.re < 7 / 2})
    (W := fun i : Bool × Bool => patchSet (middlePatch i.1 i.2)) (fun _ => isOpen_patchSet _)
    (hΨ.mono fun q hq => hq.1)
    ((hΨ.comap contMDiff_stdFlip_false.continuous).mono fun q hq => hq.2.1)
    (fun q hq => ?_) (fun i a b r hr hri => ?_) p hp
  · -- the four regions cover the strip
    classical
    have hon : ∀ c, OnWall (0, c) q → IsUnder (0, c) q := fun c h =>
      Or.inr (h.2.lt_of_ne fun h0 => hq.1 (0, c) (Complex.ext h.1 h0))
    refine mem_iUnion.2 ⟨(decide (OnWall (0, false) q), decide (OnWall (0, true) q)),
      (mem_middlePatch_iff hq.2.2.1).2 ⟨?_, ?_⟩⟩
    · by_cases h : OnWall (0, false) q <;> simp [h, hon false]
    · by_cases h : OnWall (0, true) q <;> simp [h, hon true]
  · -- on each of them the turn exchanges the walls
    obtain ⟨u, v⟩ := i
    have hside : ∀ c (q : ℝ × ℂ), side (0, c) (stdFlip false q) = side (0, !c) q := fun c q => by
      unfold side
      rw [wallLevel_zero_stdFlip]
    have hstrip : ∀ t, 17 / 10 < (stdFlip false (r t)).2.re := fun t => by
      rw [stdFlip_false_snd_re]
      linarith [(hr t).2.2.2]
    have hflip : ∀ t, stdFlip false (r t) ∈ patchSet (middlePatch v u) := by
      intro t
      obtain ⟨h1, h2⟩ := (mem_middlePatch_iff (hr t).2.2.1).1 (hri t)
      rw [mem_middlePatch_iff (hstrip t)]
      unfold IsUnder OnWall at h1 h2 ⊢
      simp only [wallLevel_zero_stdFlip, Bool.not_false, Bool.not_true]
      exact ⟨h2, h1⟩
    have hval : ∀ t, patchValue (middlePatch v u) (stdFlip false (r t)) =
        patchValue (middlePatch u v) (r t) := by
      intro t
      rw [patchValue_middlePatch (hstrip t), patchValue_middlePatch (hr t).2.2.1, hside, hside,
        Bool.not_false, Bool.not_true]
      cases v <;> cases u <;> cases side (0, true) (r t) <;> cases side (0, false) (r t) <;> simp
    show Ψ _ _ r = Ψ _ _ (r.map contMDiff_stdFlip_false.continuous)
    rw [hP _ r hri, hP _ (r.map contMDiff_stdFlip_false.continuous) hflip]
    have h0 := hval 0
    have h1 := hval 1
    rw [r.source] at h0
    rw [r.target] at h1
    rw [h0, h1]

/-- A point of the standard parallel is at distance at most `61/20` from the axis. -/
private theorem norm_parallel_le (t : ℝ) : ‖(stdTube (t, (1 : ℂ))).2‖ ≤ 61 / 20 := by
  have h := norm_add_le (1 : ℂ) ((stdTube (t, (1 : ℂ))).2 - 1)
  rw [stdTube_snd_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_one,
    Complex.norm_real, ← stdTube_snd_sub_one, add_sub_cancel] at h
  norm_num at h ⊢
  linarith

/-- The twisted parallel at a leaf stays at distance at most `61/20` from the axis. -/
theorem norm_leafTwist_parallel_le (t : ℝ) :
    ‖(leafTwist (stdTube (t, (1 : ℂ)))).2‖ ≤ 61 / 20 := by
  rcases lt_or_ge (stdTube (t, (1 : ℂ))).2.re 0 with h | h
  · have hd : stdTube (t, (1 : ℂ)) ∈ leafDomain :=
      (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1
    obtain ⟨hm, hre⟩ := leafTwist_mem hd
    rcases hm.1 with h1 | h1
    · linarith [h1.2]
    · exact absurd (hre.2 h) (not_lt.2 h1.2.1.le)
  · rw [leafTwist_of_re_nonneg h]
    exact norm_parallel_le t

/-- **The cocycle of the ten cores.**  On the complement of the six cores of the flat Y-clasper
and of their images under the half turn of the band there is a cocycle with values in the
permutations of five letters which is trivial on the parallels of the cores at the nodes and on
the twisted parallels of the cores at the leaves of the slots `1` and `2`, and on their images
under the turn, but not trivial on some closed curve. -/
theorem exists_isCocycleOn_tenCores :
    ∃ Φ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5),
      VanKampen.IsCocycleOn tenCoreComplement Φ ∧
      (∀ k, (∀ t, slotRot k (stdTube (t, 1)) ∈ tenCoreComplement) →
        VanKampen.segOn Φ (fun t => slotRot k (stdTube (t, 1))) 0 (2 * π) = 1) ∧
      (∀ k, (∀ t, stdFlip false (slotRot k (stdTube (t, 1))) ∈ tenCoreComplement) →
        VanKampen.segOn Φ (fun t => stdFlip false (slotRot k (stdTube (t, 1)))) 0 (2 * π) = 1) ∧
      (∀ k : Fin 3, k ≠ 0 →
        (∀ t, slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))) ∈ tenCoreComplement) →
        VanKampen.segOn Φ (fun t => slotRot k (stdFlip false (leafTwist (stdTube (t, 1))))) 0
          (2 * π) = 1) ∧
      (∀ k : Fin 3, k ≠ 0 →
        (∀ t, stdFlip false (slotRot k (stdFlip false (leafTwist (stdTube (t, 1))))) ∈
          tenCoreComplement) →
        VanKampen.segOn Φ
          (fun t => stdFlip false (slotRot k (stdFlip false (leafTwist (stdTube (t, 1)))))) 0
          (2 * π) = 1) ∧
      ∃ m : ℝ → ℝ × ℂ, Continuous m ∧ m 0 = m 1 ∧ (∀ s, m s ∈ tenCoreComplement) ∧
        VanKampen.segOn Φ m 0 1 ≠ 1 := by
  obtain ⟨Ψ, hΨ, hP⟩ := exists_isCocycleOn_coreComplement
  set E := tenCoreComplement with hE
  have hσ : Continuous (stdFlip false) := contMDiff_stdFlip_false.continuous
  have hEo : IsOpen E := by
    have h6 : IsOpen {p : ℝ × ℂ | ∀ x, wallLevel x p ≠ 0} := by
      rw [← iUnion_patchSet]
      exact isOpen_iUnion isOpen_patchSet
    exact h6.inter (h6.preimage hσ)
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  set U := E ∩ {p : ℝ × ℂ | p.2.re < 7 / 2} with hU
  set V := E ∩ {p : ℝ × ℂ | 17 / 10 < p.2.re} with hV
  obtain ⟨Φ, hΦ, hΦU, hΦV⟩ := VanKampen.exists_isCocycleOn_union_of_eq (U := U) (V := V)
    (hEo.inter (isOpen_lt hre continuous_const)) (hEo.inter (isOpen_lt continuous_const hre))
    (hΨ.mono fun p hp => hp.1.1) ((hΨ.comap hσ).mono fun p hp => hp.1.2) fun {a b} p hpU hpV =>
      eq_map_stdFlip hΨ hP p fun t => ⟨(hpU t).1.1, (hpU t).1.2, (hpV t).2, (hpU t).2⟩
  have hUV : U ∪ V = E := by
    rw [hU, hV, ← inter_union_distrib_left, inter_eq_left]
    intro p _
    rcases lt_or_ge p.2.re (7 / 2) with h | h
    · exact Or.inl h
    · exact Or.inr (show (17 / 10 : ℝ) < p.2.re by linarith)
  rw [hUV] at hΦ
  -- the values over the two half spaces
  have hleft : ∀ {F : ℝ → ℝ × ℂ} {a b : ℝ}, (∀ t, F t ∈ E) → (∀ t, (F t).2.re < 7 / 2) →
      VanKampen.segOn Φ F a b = VanKampen.segOn Ψ F a b := fun h1 h2 =>
    VanKampen.segOn_eq_of_forall_eq hΦU fun t _ => ⟨h1 t, h2 t⟩
  have hright : ∀ {F : ℝ → ℝ × ℂ} {a b : ℝ}, Continuous F → (∀ t, F t ∈ E) →
      (∀ t, 17 / 10 < (F t).2.re) →
      VanKampen.segOn Φ F a b = VanKampen.segOn Ψ (fun t => stdFlip false (F t)) a b := by
    intro F a b hF h1 h2
    have hc : ContinuousOn (fun t => stdFlip false (F t)) (uIcc a b) :=
      (hσ.comp hF).continuousOn
    have hseg : ∀ t : unitInterval, FundamentalGroup.segPath F a b hF.continuousOn t ∈ V :=
      fun t => ⟨h1 (a + (t : ℝ) * (b - a)), h2 (a + (t : ℝ) * (b - a))⟩
    rw [VanKampen.segOn_eq Φ hF.continuousOn, hΦV _ hseg, VanKampen.segOn_eq Ψ hc]
    exact VanKampen.congr_of_forall_eq Ψ _ _ fun _ => rfl
  -- the parallels
  have hnode : Continuous fun t : ℝ => stdTube (t, (1 : ℂ)) :=
    contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
  have hleaf : Continuous fun t : ℝ => leafTwist (stdTube (t, (1 : ℂ))) :=
    contMDiffOn_leafTwist.continuousOn.comp_continuous hnode fun t =>
      (stdTube_mem_leafDomain_of_norm_le_two t (by simp)).1
  have hnre : ∀ (k : Fin 3) t, (slotRot k (stdTube (t, (1 : ℂ)))).2.re < 7 / 2 := fun k t => by
    have h : (slotDir k * (stdTube (t, (1 : ℂ))).2).re ≤ 61 / 20 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_slotDir, one_mul]
      exact norm_parallel_le t
    show (slotDir k * (stdTube (t, (1 : ℂ))).2).re < 7 / 2
    linarith
  have hlre : ∀ k : Fin 3, k ≠ 0 → ∀ t,
      (slotRot k (stdFlip false (leafTwist (stdTube (t, (1 : ℂ)))))).2.re < 7 / 2 :=
      fun k hk t => by
    show (slotDir k * (stdFlip false (leafTwist (stdTube (t, (1 : ℂ))))).2).re < 7 / 2
    rw [stdFlip_false, mul_sub, Complex.sub_re]
    have h1 : -(slotDir k * (leafTwist (stdTube (t, (1 : ℂ)))).2).re ≤ 61 / 20 := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_slotDir, one_mul]
      exact norm_leafTwist_parallel_le t
    have h2 : (slotDir k * (26 / 5 : ℂ)).re = -13 / 5 := by
      rw [Complex.mul_re, slotDir_re_of_ne_zero hk]
      norm_num
    linarith
  have hflip : ∀ {F : ℝ → ℝ × ℂ}, Continuous F → (∀ t, stdFlip false (F t) ∈ E) →
      (∀ t, (F t).2.re < 7 / 2) →
      ((∀ t x, wallLevel x (F t) ≠ 0) → VanKampen.segOn Ψ F 0 (2 * π) = 1) →
      VanKampen.segOn Φ (fun t => stdFlip false (F t)) 0 (2 * π) = 1 := by
    intro F hF h1 h2 h3
    rw [hright (F := fun t => stdFlip false (F t)) (hσ.comp hF) h1 fun t => by
      rw [stdFlip_false_snd_re]; linarith [h2 t]]
    simp only [stdFlip_stdFlip]
    exact h3 fun t x => by simpa [stdFlip_stdFlip] using (h1 t).2 x
  refine ⟨Φ, hΦ, fun k hk => ?_, fun k hk => ?_, fun k hk0 hk => ?_, fun k hk0 hk => ?_, ?_⟩
  · rw [hleft hk (hnre k)]
    exact segOn_nodeParallel hΨ hP k fun t => (hk t).1
  · exact hflip ((contDiff_slotRot k).continuous.comp hnode) hk (hnre k)
      (segOn_nodeParallel hΨ hP k)
  · rw [hleft hk (hlre k hk0)]
    exact segOn_leafParallel hΨ hP k fun t => (hk t).1
  · exact hflip (((contDiff_slotRot k).continuous.comp hσ).comp hleaf) hk (hlre k hk0)
      (segOn_leafParallel hΨ hP k)
  · obtain ⟨m, hm, hm01, hmE, hmre, hval⟩ := exists_leafMeridian hΨ hP 1
    have hm0 : ∀ s, (m s).2.re < 7 / 2 := fun s => by linarith [hmre (by decide) s]
    have hmE' : ∀ s, m s ∈ E := fun s => (mem_complement_tenCores_iff (hm0 s)).2 (hmE s)
    refine ⟨m, hm, hm01, hmE', ?_⟩
    rwa [hleft hmE' hm0]

end Clasper
