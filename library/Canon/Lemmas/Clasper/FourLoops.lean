/-
Four loops, two through each disk-leaf of the standard edge, and their linking after surgery.
-/
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.EdgeTree

/-!
# Four loops through the standard edge

Two parallel copies of the loop `Clasper.leafLoop`, at distance `1/10` on either side of its
plane, and their images under the half turn run through the disk-leaves of the standard edge, two
through each.  The surgery map of the clasp links each loop through the first disk-leaf with each
loop through the second.

## Main definitions and results

* `Clasper.shiftedLoop`, `Clasper.fourLoops`: the loops and the link.
* `Clasper.exChart_mem_carrier_fourLoops`: it is in standard position for the standard edge.
* `Clasper.nonempty_inter_carrier_fourLoops`: it crosses each disk-leaf.
* `Clasper.modelLinking_fourLoops`: loops on different sides have linking integral `0` before
  the surgery and `4π` after it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The loop `leafLoop` pushed by `s` across its plane. -/
def shiftedLoop (s t : ℝ) : ℝ × ℂ := leafLoop t + (0, (s : ℂ) * Complex.I)

theorem shiftedLoop_zero : shiftedLoop 0 = leafLoop :=
  funext fun t => by simp [shiftedLoop]

theorem shiftedLoop_snd_re (s t : ℝ) :
    (shiftedLoop s t).2.re = -(10 * expNegInvGlue (1 / 2 - Real.cos t)) := by
  simp [shiftedLoop, leafLoop_snd_re]

theorem shiftedLoop_snd_re_nonpos (s t : ℝ) : (shiftedLoop s t).2.re ≤ 0 := by
  rw [shiftedLoop_snd_re]
  linarith [expNegInvGlue.nonneg (1 / 2 - Real.cos t)]

theorem shiftedLoop_snd_im (s t : ℝ) : (shiftedLoop s t).2.im = s := by
  simp [shiftedLoop, leafLoop_snd_im]

theorem shiftedLoop_periodic (s : ℝ) : Function.Periodic (shiftedLoop s) (2 * Real.pi) :=
  fun t => by simp [shiftedLoop, leafLoop_periodic t]

theorem contDiff_shiftedLoop {s : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ s) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftedLoop (s p) p.2 :=
  (contDiff_leafLoop.comp contDiff_snd).add
    (contDiff_const.prodMk ((Complex.ofRealCLM.contDiff.comp hs).mul contDiff_const))

/-- In the chart domain of the first disk-leaf a pushed loop is vertical. -/
theorem shiftedLoop_snd_of_mem {s t : ℝ} (h : shiftedLoop s t ∈ diskLeafDomain) :
    (shiftedLoop s t).2 = (s : ℂ) * Complex.I := by
  suffices (leafLoop t).2 = 0 by simp [shiftedLoop, this]
  rcases h with ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · refine leafLoop_snd_eq_zero_of_mem (Or.inl ⟨by simpa [shiftedLoop] using h1, ?_⟩)
    refine lt_of_le_of_lt ?_ h2
    rw [norm_leafLoop_snd]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [shiftedLoop_snd_re, abs_neg]
    exact le_abs_self _
  · linarith [shiftedLoop_snd_re_nonpos s t]

/-- The half turn carries a pushed loop off the chart domain of the first disk-leaf. -/
theorem stdFlip_shiftedLoop_notMem (s t : ℝ) :
    stdFlip false (shiftedLoop s t) ∉ diskLeafDomain := by
  have h0 := shiftedLoop_snd_re_nonpos s t
  rw [stdFlip_false_apply]
  rintro (⟨-, h⟩ | ⟨-, -, h, -⟩)
  · have := (Complex.re_le_norm _).trans_lt h
    norm_num at this
    linarith
  · norm_num at h
    linarith

/-- A loop pushed by at most `2/5` avoids the cores of the clasp. -/
theorem shiftedLoop_notMem_claspCores {s : ℝ} (hs : |s| ≤ 2 / 5) (t : ℝ) :
    shiftedLoop s t ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · obtain ⟨h1, h2⟩ := stdTube_mem_leafDomain_of_norm_le_two u (w := 0) (by simp)
    rw [hu] at h1 h2
    rw [shiftedLoop_snd_of_mem h1.1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h2
    linarith
  · have h : (stdFlip false (stdTube (u, 0))).2.re = (shiftedLoop s t).2.re := by rw [hu]
    rw [stdFlip_false_apply] at h
    have h' : (26 / 5 - (stdTube (u, 0)).2 : ℂ).re = (shiftedLoop s t).2.re := h
    rw [Complex.sub_re, (stdTube_coords u 0).2.1] at h'
    simp only [Complex.zero_re, zero_div, add_zero] at h'
    norm_num at h'
    linarith [Real.cos_le_one u, shiftedLoop_snd_re_nonpos s t]

/-- The half turn of such a loop avoids them too. -/
theorem stdFlip_shiftedLoop_notMem_claspCores {s : ℝ} (hs : |s| ≤ 2 / 5) (t : ℝ) :
    stdFlip false (shiftedLoop s t) ∉ claspCores := by
  intro h
  refine shiftedLoop_notMem_claspCores hs t (mem_claspCores.2 ?_)
  rcases mem_claspCores.1 h with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inr ⟨u, by rw [hu, stdFlip_false_involutive]⟩
  · exact Or.inl ⟨u, Function.Involutive.injective stdFlip_false_involutive hu⟩

/-- The pushes of the four loops. -/
def loopPush (j : Fin 4) : ℝ := if j = 0 ∨ j = 2 then 1 / 10 else -(1 / 10)

/-- Two loops through the same disk-leaf with the same push are the same loop. -/
theorem eq_of_loopPush_eq {i j : Fin 4} (h : i = 0 ∨ i = 1 ↔ j = 0 ∨ j = 1)
    (hp : loopPush i = loopPush j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp +decide [loopPush] at h hp ⊢ <;> norm_num at hp

/-- The four loops as curves. -/
def fourLoop (j : Fin 4) (t : ℝ) : ℝ × ℂ :=
  if j = 0 ∨ j = 1 then shiftedLoop (loopPush j) t else stdFlip false (shiftedLoop (loopPush j) t)

/-- The link of four loops, two through each disk-leaf of the standard edge. -/
def fourLoops : Knot.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) 4 where
  toFun := fourLoop
  contMDiff' j := by
    rw [contMDiff_iff_contDiff]
    have h : ContDiff ℝ ∞ (shiftedLoop (loopPush j)) := contDiff_leafLoop.add contDiff_const
    unfold fourLoop
    by_cases hj : j = 0 ∨ j = 1
    · simpa [hj] using h
    · simp only [hj, if_false]
      exact contDiff_stdFlip_false.comp h
  periodic' j t := by
    unfold fourLoop
    rw [shiftedLoop_periodic (loopPush j) t]
  mfderiv_ne_zero' j t := by
    rw [mfderiv_eq_fderiv]
    have key : ∀ (g : ℝ → ℝ × ℂ) (v : ℝ × ℂ), HasDerivAt g v t → v ≠ 0 → fderiv ℝ g t ≠ 0 := by
      intro g v hg hv h0
      have h1 := hg.hasFDerivAt.fderiv
      rw [h0] at h1
      exact hv (by simpa using (congrArg (fun L : ℝ →L[ℝ] ℝ × ℂ => L 1) h1).symm)
    have hX := hasDerivAt_leafLoop_fst t
    have hZ := (hasDerivAt_leafLoop_snd t).add_const ((loopPush j : ℂ) * Complex.I)
    have e : shiftedLoop (loopPush j) = fun t => (2 * Real.sin t,
        ((-(10 * expNegInvGlue (1 / 2 - Real.cos t)) : ℝ) : ℂ) +
          (loopPush j : ℂ) * Complex.I) := by
      funext u
      simp [shiftedLoop, leafLoop]
    unfold fourLoop
    by_cases hj : j = 0 ∨ j = 1
    · simp only [hj, if_true, e]
      refine key _ _ (hX.prodMk hZ) fun h0 => ?_
      rw [Prod.mk_eq_zero] at h0
      exact (leafLoop_velocity_ne_zero t).elim (fun hv => hv h0.1) fun hv => hv h0.2
    · simp only [hj, if_false, e, stdFlip_false_apply]
      refine key _ _ (HasDerivAt.prodMk hX (hZ.const_sub (26 / 5))) fun h0 => ?_
      rw [Prod.mk_eq_zero] at h0
      exact (leafLoop_velocity_ne_zero t).elim (fun hv => hv h0.1)
        fun hv => hv (neg_eq_zero.1 h0.2)
  injective' i j s t h := by
    have heq : ∀ {i j : Fin 4} {s t : ℝ},
        shiftedLoop (loopPush i) s = shiftedLoop (loopPush j) t →
          loopPush i = loopPush j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
      intro i j s t h
      have hp : loopPush i = loopPush j := by
        simpa [shiftedLoop_snd_im] using congrArg (fun p : ℝ × ℂ => p.2.im) h
      refine ⟨hp, exists_int_of_leafLoop_eq ?_⟩
      rw [shiftedLoop, shiftedLoop, hp] at h
      exact add_right_cancel h
    have hne : ∀ {a b u v : ℝ}, shiftedLoop a u ≠ stdFlip false (shiftedLoop b v) := by
      intro a b u v he
      have := congrArg (fun p : ℝ × ℂ => p.2.re) he
      simp only [stdFlip_false_apply] at this
      norm_num at this
      linarith [shiftedLoop_snd_re_nonpos a u, shiftedLoop_snd_re_nonpos b v]
    unfold fourLoop at h
    by_cases hi : i = 0 ∨ i = 1 <;> by_cases hj : j = 0 ∨ j = 1 <;>
      simp only [hi, hj, if_true, if_false] at h
    · exact ⟨eq_of_loopPush_eq (iff_of_true hi hj) (heq h).1, (heq h).2⟩
    · exact absurd h hne
    · exact absurd h.symm hne
    · have h' := heq (Function.Involutive.injective stdFlip_false_involutive h)
      exact ⟨eq_of_loopPush_eq (iff_of_false hi hj) h'.1, h'.2⟩

/-- The plane coordinates of the loops through the first disk-leaf. -/
def pushPoints : Finset ℂ := {((1 / 10 : ℝ) : ℂ) * Complex.I, ((-(1 / 10) : ℝ) : ℂ) * Complex.I}

/-- A pushed loop contains the vertical segment over its push. -/
theorem exists_shiftedLoop_eq {s h : ℝ} (hh : |h| < 1) :
    ∃ t, shiftedLoop s t = (h, (s : ℂ) * Complex.I) := by
  obtain ⟨t, ht⟩ := exists_leafLoop_eq hh
  exact ⟨t, by simp [shiftedLoop, ht]⟩

/-- In the chart domain of the first disk-leaf the four loops are the segments over the two
pushes; the half turn exchanges the two sides. -/
theorem mem_carrier_fourLoops_iff {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    (p ∈ fourLoops.carrier ↔ p.2 ∈ pushPoints) ∧
      (stdFlip false p ∈ fourLoops.carrier ↔ p.2 ∈ pushPoints) := by
  have hh : |p.1| < 1 := by rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have hto : ∀ j t, shiftedLoop (loopPush j) t = p → p.2 ∈ pushPoints := by
    intro j t he
    subst he
    rw [shiftedLoop_snd_of_mem hp]
    fin_cases j <;> simp [pushPoints, loopPush]
  have hnot : ∀ j t, stdFlip false (shiftedLoop (loopPush j) t) ≠ p := fun j t he =>
    stdFlip_shiftedLoop_notMem _ t (he ▸ hp)
  have hpick : p.2 ∈ pushPoints → ∀ b : Bool, ∃ j : Fin 4, (j = 0 ∨ j = 1 ↔ b = true) ∧
      p.2 = (loopPush j : ℂ) * Complex.I := by
    intro hm b
    simp only [pushPoints, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hm | hm <;> cases b
    · exact ⟨2, by simp, by simpa [loopPush] using hm⟩
    · exact ⟨0, by simp, by simpa [loopPush] using hm⟩
    · exact ⟨3, by simp, by simpa [loopPush] using hm⟩
    · exact ⟨1, by simp, by simpa [loopPush] using hm⟩
  simp only [Knot.Link.carrier, mem_iUnion, mem_range]
  refine ⟨⟨?_, fun hm => ?_⟩, ?_, fun hm => ?_⟩
  · rintro ⟨j, t, he⟩
    change fourLoop j t = p at he
    unfold fourLoop at he
    by_cases hj : j = 0 ∨ j = 1
    · exact hto j t (by simpa [hj] using he)
    · exact absurd (by simpa [hj] using he) (hnot j t)
  · obtain ⟨j, hj, he⟩ := hpick hm true
    obtain ⟨t, ht⟩ := exists_shiftedLoop_eq (s := loopPush j) hh
    refine ⟨j, t, ?_⟩
    show fourLoop j t = p
    rw [fourLoop, if_pos (hj.2 rfl), ht, ← he]
  · rintro ⟨j, t, he⟩
    change fourLoop j t = _ at he
    unfold fourLoop at he
    by_cases hj : j = 0 ∨ j = 1
    · simp only [hj, if_true] at he
      exact absurd (by rw [he, stdFlip_false_involutive]) (hnot j t)
    · simp only [hj, if_false] at he
      exact hto j t (Function.Involutive.injective stdFlip_false_involutive he)
  · obtain ⟨j, hj, he⟩ := hpick hm false
    obtain ⟨t, ht⟩ := exists_shiftedLoop_eq (s := loopPush j) hh
    refine ⟨j, t, ?_⟩
    show fourLoop j t = stdFlip false p
    rw [fourLoop, if_neg (fun h => Bool.false_ne_true (hj.1 h)), ht, ← he]

/-- The four loops are in standard position for the standard edge. -/
theorem exChart_mem_carrier_fourLoops (d : Fin 2) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ fourLoops.carrier ↔ p.2 ∈ F := by
  refine ⟨pushPoints, fun ζ hζ => ?_, fun p hp => ?_⟩
  · simp only [pushPoints, Finset.mem_insert, Finset.mem_singleton] at hζ
    rcases hζ with rfl | rfl <;>
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real] <;> norm_num
  · fin_cases d
    · exact (mem_carrier_fourLoops_iff hp).1
    · exact (mem_carrier_fourLoops_iff hp).2

/-- The four loops cross each disk-leaf of the standard edge. -/
theorem nonempty_inter_carrier_fourLoops (d : Fin 2) :
    ((edgeTree fourLoops.carrier exChart_mem_carrier_fourLoops).diskLeaf d ∩
      fourLoops.carrier).Nonempty := by
  obtain ⟨F, hF, -⟩ := exChart_mem_carrier_fourLoops d
  set ζ : ℂ := ((1 / 10 : ℝ) : ℂ) * Complex.I with hζ
  have hn : ‖ζ‖ ≤ 2 := by
    rw [hζ, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    norm_num
  have hmem : ((0, ζ) : ℝ × ℂ) ∈ stdDisc :=
    ⟨rfl, hn.trans (by norm_num), fun k => (Complex.re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj, norm_slotDir, one_mul]; exact hn)⟩
  have hd := stdDisc_subset_diskLeafDomain hmem
  refine ⟨exChart (Sum.inr (Sum.inl d)) (0, ζ), mem_image_of_mem _ hmem, ?_⟩
  fin_cases d
  · exact (mem_carrier_fourLoops_iff hd).1.2 (by simp [pushPoints, hζ])
  · exact (mem_carrier_fourLoops_iff hd).2.2 (by simp [pushPoints, hζ])

/-- The linking integral of two pushed loops on different sides, before and after surgery, is
that of the two loops in the middle. -/
theorem modelLinking_shiftedLoop {a b : ℝ} (ha : |a| ≤ 2 / 5) (hb : |b| ≤ 2 / 5) :
    modelLinking (shiftedLoop a) (fun t => stdFlip false (shiftedLoop b t)) = 0 ∧
      modelLinking (fun t => claspSurgery (shiftedLoop a t))
        (fun t => claspSurgery (stdFlip false (shiftedLoop b t))) = 4 * Real.pi := by
  have hσ : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hbd : ∀ {a : ℝ}, |a| ≤ 2 / 5 → ∀ u, |Real.smoothTransition u * a| ≤ 2 / 5 :=
    fun {a} ha u => by
      rw [abs_mul, abs_of_nonneg (hσ u).1]
      nlinarith [(hσ u).2, abs_nonneg a]
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftedLoop (Real.smoothTransition p.1 * a) p.2 :=
    contDiff_shiftedLoop (contDiff_smoothTransition_fst.mul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stdFlip false (shiftedLoop (Real.smoothTransition p.1 * b) p.2) :=
    contDiff_stdFlip_false.comp
      (contDiff_shiftedLoop (contDiff_smoothTransition_fst.mul contDiff_const))
  have hcomp : ∀ {g : ℝ × ℝ → ℝ × ℂ}, ContDiff ℝ ∞ g → (∀ p, g p ∉ claspCores) →
      ContDiff ℝ 2 fun p => claspSurgery (g p) := fun {g} hg hn =>
    contDiff_iff_contDiffAt.2 fun p =>
      (ContDiffAt.comp (g := claspSurgery) (f := g) p (smoothPosAt_claspSurgery (hn p)).1
        hg.contDiffAt).of_le (by norm_cast)
  have hper : ∀ u a, Function.Periodic (shiftedLoop (Real.smoothTransition u * a)) (2 * Real.pi) :=
    fun u a => shiftedLoop_periodic _
  have hne : ∀ u s t, shiftedLoop (Real.smoothTransition u * a) s ≠
      stdFlip false (shiftedLoop (Real.smoothTransition u * b) t) := by
    intro u s t he
    have := congrArg (fun p : ℝ × ℂ => p.2.re) he
    simp only [stdFlip_false_apply] at this
    norm_num at this
    linarith [shiftedLoop_snd_re_nonpos (Real.smoothTransition u * a) s,
      shiftedLoop_snd_re_nonpos (Real.smoothTransition u * b) t]
  constructor
  · have key := modelLinking_eq_of_family (h1.of_le (by norm_cast)) (h2.of_le (by norm_cast))
      (fun u => hper u a) (fun u t => congrArg (stdFlip false) (hper u b t)) hne 1 0
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul,
      shiftedLoop_zero] at key
    exact key.trans modelLinking_leafLoop_stdFlip
  · have key := modelLinking_eq_of_family
      (hcomp h1 fun p => shiftedLoop_notMem_claspCores (hbd ha p.1) p.2)
      (hcomp h2 fun p => stdFlip_shiftedLoop_notMem_claspCores (hbd hb p.1) p.2)
      (fun u t => congrArg claspSurgery (hper u a t))
      (fun u t => congrArg (fun q => claspSurgery (stdFlip false q)) (hper u b t))
      (fun u s t he => hne u s t (injOn_claspSurgery
        (shiftedLoop_notMem_claspCores (hbd ha u) s)
        (stdFlip_shiftedLoop_notMem_claspCores (hbd hb u) t) he)) 1 0
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, one_mul,
      shiftedLoop_zero] at key
    exact key.trans modelLinking_claspSurgery_leafLoops

/-- Loops through different disk-leaves: unlinked before surgery, linked once after it. -/
theorem modelLinking_fourLoops (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : ¬(j = 0 ∨ j = 1)) :
    modelLinking (fourLoops i) (fourLoops j) = 0 ∧
      modelLinking (fun t => claspSurgery (fourLoops i t))
        (fun t => claspSurgery (fourLoops j t)) = 4 * Real.pi := by
  have hb : ∀ j, |loopPush j| ≤ 2 / 5 := fun j => by
    fin_cases j <;> simp +decide [loopPush] <;> norm_num
  have ei : fourLoops i = shiftedLoop (loopPush i) :=
    funext fun t => (rfl : fourLoops i t = fourLoop i t).trans (if_pos hi)
  have ej : fourLoops j = fun t => stdFlip false (shiftedLoop (loopPush j) t) :=
    funext fun t => (rfl : fourLoops j t = fourLoop j t).trans (if_neg hj)
  rw [ei, ej]
  exact modelLinking_shiftedLoop (hb i) (hb j)

end Clasper
