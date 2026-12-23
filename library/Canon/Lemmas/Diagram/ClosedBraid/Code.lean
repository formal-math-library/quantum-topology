/-
The code of a closed braid diagram has as many Seifert circles as the diagram has strands.
-/
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.ClosedBraid.Angle
import Canon.Lemmas.Diagram.MarkedArcs
import Canon.Lemmas.Diagram.Vogel.BraidFormCircles

/-!
# Seifert circles of closed braid diagrams

Along a Seifert circle of a closed braid diagram about `O` the angle about `O` increases.  The
circle is embedded except that it turns at crossings, each of which it visits once, so it turns
once around `O` and meets a ray that avoids the crossings exactly once.  So does a component
without crossings, and every point of the diagram on such a ray lies on exactly one of these.

## Main results

* `Diagram.PlaneDiagram.IsClosedBraidDiagram.numSeifertCircles_eq`
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ} {O : EuclideanSpace ℝ (Fin 2)}

/-- Two darts at one crossing at which strands leave lie on different Seifert circles. -/
theorem eq_of_dartCircle_eq_of_fst_eq {d d' : P.Dart} (hd : o.out d = true)
    (hd' : o.out d' = true) (hfst : d.1 = d'.1)
    (hc : P.dartCircle (P.seifertResolution o) d = P.dartCircle (P.seifertResolution o) d') :
    d = d' := by
  obtain ⟨g, hg⟩ := P.exists_circle_numbering o
  have hne : P.leftCircle o d.1 ≠ P.rightCircle o d.1 := fun he => by
    have := hg d.1
    rw [he] at this
    linarith
  obtain ⟨c, i⟩ := d
  obtain ⟨c', i'⟩ := d'
  obtain rfl : c = c' := hfst
  rcases P.eq_of_out o hd with h | h <;> rcases P.eq_of_out o hd' with h' | h'
  · exact h.trans h'.symm
  · rw [h, h'] at hc
    exact absurd hc hne
  · rw [h, h'] at hc
    exact absurd hc.symm hne
  · exact h.trans h'.symm

/-- An inner point of two arcs between crossings is in the same place on the same arc. -/
theorem IsMarking.eq_of_mem_arcs (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hd : o.out d = true) (hd' : o.out d' = true) {ε ε' u u' : ℝ}
    (hfree : ∀ v ∈ Ioo 0 ε, D (comp d) (par d + v) ∉ D.crossings)
    (hfree' : ∀ v ∈ Ioo 0 ε', D (comp d') (par d' + v) ∉ D.crossings)
    (hu : u ∈ Ioo 0 ε) (hu' : u' ∈ Ioo 0 ε')
    (hp : D (comp d) (par d + u) = D (comp d') (par d' + u')) : d = d' ∧ u = u' := by
  have hs : SameParam (comp d) (comp d') (par d + u) (par d' + u') :=
    by_contra fun hs => hfree u hu (D.mem_crossings hp hs)
  have key : ∀ {d d' : P.Dart} {ε' u u' : ℝ},
      (∀ v ∈ Ioo 0 ε', D (comp d') (par d' + v) ∉ D.crossings) → u' ∈ Ioo 0 ε' → 0 < u →
        SameParam (comp d) (comp d') (par d + u) (par d' + u') → u' ≤ u := by
    intro d d' ε' u u' hfree' hu' hu hs
    by_contra hlt
    refine hfree' (u' - u) ⟨by linarith [not_le.1 hlt], by linarith [hu'.2]⟩ ?_
    rw [← D.apply_eq_of_sameParam (show SameParam (comp d) (comp d') (par d) (par d' + (u' - u))
      by simpa [add_assoc, sub_eq_add_neg] using hs.add_right (-u))]
    exact h.mem_crossings d
  have he : u = u' := le_antisymm (key hfree hu hu'.1 hs.symm) (key hfree' hu' hu.1 hs)
  subst he
  exact ⟨h.dart_ext (by simpa using hs.add_right (-u)) (hd.trans hd'.symm), rfl⟩

/-- A Seifert circle through crossings meets a ray that avoids the crossings exactly once. -/
theorem IsMarking.existsUnique_polarPoint_seifertCircle (h : P.IsMarking o D comp par)
    (hA : ∀ i, AngleIncreases (D i) O) {δ : P.Dart → ℝ}
    (hδ : ∀ d, o.out d = true → 0 < δ d ∧
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + δ d) ∧
        ∀ v ∈ Ioo 0 (δ d), D (comp d) (par d + v) ∉ D.crossings)
    {φ : ℝ} (hφ : ∀ r, 0 < r → polarPoint O r φ ∉ D.crossings) {d₀ : P.Dart}
    (hd₀ : o.out d₀ = true) :
    ∃! q, (∃ r, 0 < r ∧ q = polarPoint O r φ) ∧ ∃ d, o.out d = true ∧
      P.dartCircle (P.seifertResolution o) d = P.dartCircle (P.seifertResolution o) d₀ ∧
        ∃ u ∈ Ioo 0 (δ d), D (comp d) (par d + u) = q := by
  classical
  choose θ ψ w hw hθ hstep hψc hψ hγ using
    fun i => (hA i).exists_radius (D.contDiff i).continuous (D.periodic i)
  set σ := P.seifertPerm o with hσ
  set e : ℕ → P.Dart := fun j => σ^[j] d₀
  have heo : ∀ j, o.out (e j) = true := fun j => by
    induction j with
    | zero => exact hd₀
    | succ j ih => simp only [e, Function.iterate_succ_apply', hσ, P.out_seifertPerm]; exact ih
  have hec : ∀ j, P.dartCircle (P.seifertResolution o) (e j) =
      P.dartCircle (P.seifertResolution o) d₀ := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [e, Function.iterate_succ_apply', hσ, P.dartCircle_seifertPerm]
      exact ih
  set N := Function.minimalPeriod σ d₀
  have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts _)
  have heN : e N = e 0 := Function.iterate_minimalPeriod
  have heinj : ∀ {j j'}, j < N → j' < N → e j = e j' → j = j' := fun hj hj' he =>
    Function.iterate_injOn_Iio_minimalPeriod hj hj' he
  -- the next dart sits at the end of the arc
  have hnext : ∀ j, D (comp (e (j + 1))) (par (e (j + 1))) =
      D (comp (e j)) (par (e j) + δ (e j)) := fun j => by
    rw [← D.apply_eq_of_sameParam (hδ _ (heo j)).2.1]
    refine h.fst_eq_iff.1 ?_
    simp only [e, Function.iterate_succ_apply', hσ, seifertPerm_apply, smooth_fst]
  -- the angle along the circle
  set A : ℕ → ℝ := fun j => θ (comp d₀) (par d₀) + ∑ m ∈ Finset.range j,
    (θ (comp (e m)) (par (e m) + δ (e m)) - θ (comp (e m)) (par (e m))) with hA'
  have hAsucc : ∀ j, A (j + 1) = A j +
      (θ (comp (e j)) (par (e j) + δ (e j)) - θ (comp (e j)) (par (e j))) := fun j => by
    simp only [hA', Finset.sum_range_succ]
    ring
  have hAmono : StrictMono A := strictMono_nat_of_lt_succ fun j => by
    have := hθ (comp (e j)) (show par (e j) < par (e j) + δ (e j) by linarith [(hδ _ (heo j)).1])
    linarith [hAsucc j]
  have hex : ∀ j, ∃ m : ℤ, θ (comp (e j)) (par (e j)) = A j + m * (2 * Real.pi) := fun j => by
    induction j with
    | zero => exact ⟨0, by simp [hA', e]⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨-, m', hm'⟩ := (polarPoint_eq_iff (hψ _ _) (hψ _ _)).1
        ((hγ _ _).symm.trans ((hnext j).trans (hγ _ _)))
      exact ⟨m + m', by push_cast; linarith [hAsucc j]⟩
  choose m hm using hex
  -- the radius along the circle
  set R : ℕ → ℝ → ℝ := fun j a => ψ (comp (e j)) (a + m j * (2 * Real.pi))
  have hRc : ∀ j, Continuous (R j) := fun j => (hψc _).comp (continuous_id.add continuous_const)
  have hend : ∀ j, θ (comp (e j)) (par (e j) + δ (e j)) = A (j + 1) + m j * (2 * Real.pi) :=
    fun j => by linarith [hAsucc j, hm j]
  have hRR : ∀ j, R j (A (j + 1)) = R (j + 1) (A (j + 1)) := fun j => by
    simp only [R]
    rw [← hend, ← hm]
    exact (((polarPoint_eq_iff (hψ _ _) (hψ _ _)).1
      ((hγ _ _).symm.trans ((hnext j).trans (hγ _ _)))).1).symm
  have hpoint : ∀ j a, polarPoint O (R j a) a =
      D (comp (e j)) ((θ (comp (e j))).symm (a + m j * (2 * Real.pi))) := fun j a => by
    rw [hγ, Homeomorph.apply_symm_apply, polarPoint_add_int_mul_two_pi]
  have hvert : ∀ j, polarPoint O (R j (A j)) (A j) = D (comp (e j)) (par (e j)) := fun j => by
    rw [hpoint, ← hm, Homeomorph.symm_apply_apply]
  let F : ℕ → ℝ → ℝ := fun j =>
    Nat.rec (R 0) (fun j f a => if a ≤ A j then f a else R j a) j
  have hFsucc : ∀ j a, F (j + 1) a = if a ≤ A j then F j a else R j a := fun _ _ => rfl
  have hF : ∀ j, Continuous (F j) ∧ F j (A j) = R j (A j) := fun j => by
    induction j with
    | zero => exact ⟨hRc 0, rfl⟩
    | succ j ih =>
      refine ⟨Continuous.if_le ih.1 (hRc j) continuous_id continuous_const
        fun a ha => ?_, ?_⟩
      · rw [show a = A j from ha]
        exact ih.2
      · rw [hFsucc, if_neg (not_le.2 (hAmono j.lt_succ_self)), hRR]
  have hFseg : ∀ {j J a}, j < J → a ∈ Icc (A j) (A (j + 1)) → F J a = R j a := by
    intro j J a hJ ha
    induction J, hJ using Nat.le_induction with
    | base =>
      rw [hFsucc]
      split_ifs with hle
      · rw [le_antisymm hle ha.1]
        exact (hF j).2
      · rfl
    | succ J hJ ih =>
      rw [hFsucc, if_pos (ha.2.trans (hAmono.monotone hJ)), ih]
  have hFvert : ∀ {j}, j ≤ N → F N (A j) = R j (A j) := fun {j} hj => by
    rcases hj.lt_or_eq with hlt | rfl
    · exact hFseg hlt ⟨le_rfl, hAmono.monotone j.le_succ⟩
    · exact (hF _).2
  have hinner : ∀ {j a}, j < N → a ∈ Ioo (A j) (A (j + 1)) →
      ∃ u ∈ Ioo 0 (δ (e j)), D (comp (e j)) (par (e j) + u) = polarPoint O (F N a) a ∧
        θ (comp (e j)) (par (e j) + u) = a + m j * (2 * Real.pi) := fun {j a} hj ha => by
    set t := (θ (comp (e j))).symm (a + m j * (2 * Real.pi)) with ht
    have h1 : par (e j) < t := (hθ (comp (e j))).lt_iff_lt.1 (by
      rw [ht, Homeomorph.apply_symm_apply, hm]; linarith [ha.1])
    have h2 : t < par (e j) + δ (e j) := (hθ (comp (e j))).lt_iff_lt.1 (by
      rw [ht, Homeomorph.apply_symm_apply, hend]; linarith [ha.2])
    refine ⟨t - par (e j), ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rw [hFseg hj ⟨ha.1.le, ha.2.le⟩, hpoint, add_sub_cancel]
    · rw [add_sub_cancel, ht, Homeomorph.apply_symm_apply]
  have hloc : ∀ J a, A 0 ≤ a → a ≤ A J →
      (∃ j ≤ J, a = A j) ∨ ∃ j < J, a ∈ Ioo (A j) (A (j + 1)) := by
    intro J a ha
    induction J with
    | zero => exact fun ha' => .inl ⟨0, le_rfl, le_antisymm ha' ha⟩
    | succ J ih =>
      intro ha'
      rcases le_or_gt a (A J) with hle | hgt
      · exact (ih hle).imp (fun ⟨j, hj, he⟩ => ⟨j, hj.trans J.le_succ, he⟩)
          fun ⟨j, hj, he⟩ => ⟨j, hj.trans J.lt_succ_self, he⟩
      · rcases ha'.lt_or_eq with hlt | he
        · exact .inr ⟨J, J.lt_succ_self, hgt, hlt⟩
        · exact .inl ⟨J + 1, le_rfl, he⟩
  -- the circle turns once
  have hAN0 : A N = A 0 + (-m N : ℤ) * (2 * Real.pi) := by
    have h1 := hm N
    rw [heN, hm 0] at h1
    have h2 : (m 0 : ℝ) * (2 * Real.pi) = 0 := by
      have h3 := hm 0
      simp only [hA', e, Function.iterate_zero_apply, Finset.range_zero, Finset.sum_empty,
        add_zero] at h3
      linarith
    push_cast
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℕ, -m N = W := Int.eq_ofNat_of_zero_le (by
    by_contra hlt
    have h1 : ((-m N : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 hlt
    nlinarith [hAmono hN, Real.pi_pos, hAN0])
  rw [hW, Int.cast_natCast] at hAN0
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hAmono hN
    simp [hAN0, h0] at this
  have hturn : A N = A 0 + 2 * Real.pi := by
    have hper : F N (A 0 + W * (2 * Real.pi)) = F N (A 0) := by
      rw [← hAN0, hFvert le_rfl, hFvert N.zero_le]
      simp only [R]
      rw [← hm, ← hm, heN]
    obtain ⟨x, hx, hx', hfx⟩ := exists_add_two_pi_eq (hF N).1 hW1 hper
    rw [← hAN0] at hx'
    have hp : polarPoint O (F N (x + 2 * Real.pi)) (x + 2 * Real.pi) = polarPoint O (F N x) x := by
      rw [hfx]
      simpa using polarPoint_add_int_mul_two_pi O (F N x) x 1
    have hcr : ∀ j, j ≤ N → polarPoint O (F N (A j)) (A j) ∈ D.crossings := fun j hj => by
      rw [hFvert hj, hvert]
      exact h.mem_crossings _
    have hnc : ∀ {j a}, j < N → a ∈ Ioo (A j) (A (j + 1)) →
        polarPoint O (F N a) a ∉ D.crossings := fun {j a} hj ha => by
      obtain ⟨u, hu, hu', -⟩ := hinner hj ha
      rw [← hu']
      exact (hδ _ (heo j)).2.2 u hu
    have hx2 : x < x + 2 * Real.pi := by linarith [Real.pi_pos]
    rcases hloc N x hx (by linarith) with ⟨j, hj, rfl⟩ | ⟨j, hj, hxj⟩ <;>
      rcases hloc N _ (by linarith) hx' with ⟨j', hj', hxj'⟩ | ⟨j', hj', hxj'⟩
    · have hlt : j < j' := hAmono.lt_iff_lt.1 (by linarith)
      rw [hxj', hFvert hj', hFvert hj, hvert, hvert] at hp
      have he : e j' = e j := eq_of_dartCircle_eq_of_fst_eq (heo _) (heo _) (h.fst_eq_iff.2 hp)
        ((hec _).trans (hec _).symm)
      rcases hj'.lt_or_eq with hlt' | rfl
      · exact absurd (heinj hlt' (hlt.trans hlt') he) hlt.ne'
      · rw [heN] at he
        obtain rfl := heinj hN hlt he
        linarith
    · exact absurd (hp ▸ hcr j hj) (hnc hj' hxj')
    · exact absurd (hp ▸ hxj' ▸ hcr j' hj') (hnc hj hxj)
    · obtain ⟨u, hu, hue, hua⟩ := hinner hj hxj
      obtain ⟨u', hu', hue', hua'⟩ := hinner hj' hxj'
      obtain ⟨hee, rfl⟩ := h.eq_of_mem_arcs (heo j') (heo j) (hδ _ (heo j')).2.2
        (hδ _ (heo j)).2.2 hu' hu (hue'.trans (hp.trans hue.symm))
      obtain rfl := heinj hj' hj hee
      linarith
  -- the angle of the ray
  set a := toIcoMod Real.two_pi_pos (A 0) φ with ha
  have haI : a ∈ Ico (A 0) (A N) := hturn ▸ toIcoMod_mem_Ico _ _ _
  have haφ : ∀ r, polarPoint O r a = polarPoint O r φ := fun r => by
    rw [← polarPoint_add_int_mul_two_pi O r a (toIcoDiv Real.two_pi_pos (A 0) φ), ha,
      ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
  refine ⟨polarPoint O (F N a) a, ?_, ?_⟩
  · rcases hloc N a haI.1 haI.2.le with ⟨j, hj, hja⟩ | ⟨j, hj, hja⟩
    · refine absurd (h.mem_crossings (e j)) ?_
      rw [← hvert, ← hja, haφ]
      exact hφ _ (hψ _ _)
    · obtain ⟨u, hu, hu', -⟩ := hinner hj hja
      exact ⟨⟨F N a, hFseg hj ⟨hja.1.le, hja.2.le⟩ ▸ hψ _ _, haφ _⟩, e j, heo j, hec j, u, hu, hu'⟩
  · rintro q ⟨⟨r, hr, hq⟩, d, hd, hdc, u, hu, rfl⟩
    obtain ⟨i, hi⟩ :=
      (P.sameCycle_of_dartCircle_eq o (hd₀.trans hd.symm) hdc.symm).exists_nat_pow_eq
    obtain ⟨j, hj, rfl⟩ : ∃ j < N, e j = d := ⟨i % N, Nat.mod_lt _ hN, by
      rw [← hi, ← Equiv.Perm.iterate_eq_pow]
      exact Function.iterate_mod_minimalPeriod_eq⟩
    set b := θ (comp (e j)) (par (e j) + u) - m j * (2 * Real.pi) with hb
    have hb1 : A j < b := by
      linarith [hm j, hθ (comp (e j)) (show par (e j) < par (e j) + u by linarith [hu.1])]
    have hb2 : b < A (j + 1) := by
      linarith [hend j, hθ (comp (e j))
        (show par (e j) + u < par (e j) + δ (e j) by linarith [hu.2])]
    have hqb : D (comp (e j)) (par (e j) + u) = polarPoint O (F N b) b := by
      rw [hFseg hj ⟨hb1.le, hb2.le⟩, hpoint, hb, sub_add_cancel, Homeomorph.symm_apply_apply]
    suffices hab : b = a by rw [hqb, hab]
    obtain ⟨-, l, hl⟩ := (polarPoint_eq_iff (hFseg hj ⟨hb1.le, hb2.le⟩ ▸ hψ _ _) hr).1
      (hqb.symm.trans hq)
    refine (((toIcoMod_eq_iff Real.two_pi_pos).2 ⟨⟨?_, ?_⟩, -l, ?_⟩).trans rfl).symm
    · linarith [hAmono.monotone j.zero_le]
    · linarith [hAmono.monotone (show j + 1 ≤ N by omega)]
    · rw [zsmul_eq_mul]
      push_cast
      linarith

end PD

/-- A component without crossings of a diagram with increasing angle meets every ray exactly
once. -/
theorem PlaneDiagram.existsUnique_polarPoint_component {k : ℕ} {D : PlaneDiagram k}
    {O : EuclideanSpace ℝ (Fin 2)} {i : Fin k} (hA : AngleIncreases (D i) O)
    (hfree : ∀ t, D i t ∉ D.crossings) (φ : ℝ) :
    ∃! q, (∃ r, 0 < r ∧ q = polarPoint O r φ) ∧ ∃ t, D i t = q := by
  obtain ⟨θ, ψ, w, hw, hθ, hstep, hψc, hψ, hγ⟩ :=
    hA.exists_radius (D.contDiff i).continuous (D.periodic i)
  have hper : ∀ a, ψ (a + w * (2 * Real.pi)) = ψ a := fun a => by
    have h1 := D.periodic i (θ.symm a)
    rw [hγ, hγ, hstep, θ.apply_symm_apply] at h1
    exact ((polarPoint_eq_iff (hψ _) (hψ _)).1 h1).1
  have hw1 : w = 1 := by
    obtain ⟨x, -, -, hx⟩ := exists_add_two_pi_eq hψc hw (hper 0)
    have hp : D i (θ.symm (x + 2 * Real.pi)) = D i (θ.symm x) := by
      rw [hγ, hγ, θ.apply_symm_apply, θ.apply_symm_apply, hx]
      simpa using polarPoint_add_int_mul_two_pi O (ψ x) x 1
    obtain ⟨-, l, hl⟩ : SameParam i i (θ.symm (x + 2 * Real.pi)) (θ.symm x) :=
      by_contra fun hs => hfree _ (D.mem_crossings hp hs)
    have hlt : θ.symm x < θ.symm (x + 2 * Real.pi) := hθ.lt_iff_lt.1 (by
      rw [θ.apply_symm_apply, θ.apply_symm_apply]; linarith [Real.pi_pos])
    have hl1 : (1 : ℝ) ≤ l := by
      have : (0 : ℝ) < l := pos_of_mul_pos_left (hl ▸ sub_pos.2 hlt) Real.two_pi_pos.le
      exact_mod_cast (Int.add_one_le_iff.2 (Int.cast_pos.1 this))
    have h1 := hθ.monotone (show θ.symm x + 2 * Real.pi ≤ θ.symm (x + 2 * Real.pi) by
      nlinarith [mul_nonneg (sub_nonneg.2 hl1) Real.two_pi_pos.le])
    rw [hstep, θ.apply_symm_apply, θ.apply_symm_apply] at h1
    have : (w : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have : w < 2 := by exact_mod_cast this
    omega
  refine ⟨polarPoint O (ψ φ) φ, ⟨⟨ψ φ, hψ φ, rfl⟩, θ.symm φ, by rw [hγ, θ.apply_symm_apply]⟩, ?_⟩
  rintro q ⟨⟨r, hr, rfl⟩, t, ht⟩
  rw [hγ] at ht
  obtain ⟨hr', l, hl⟩ := (polarPoint_eq_iff (hψ _) hr).1 ht
  have hP : Function.Periodic ψ (2 * Real.pi) := fun a => by simpa [hw1] using hper a
  rw [← hr', hl, hP.int_mul l φ]

/-- **The Seifert circles of a closed braid diagram**: a code of a closed `n`-braid diagram has
`n` Seifert circles. -/
theorem PlaneDiagram.IsClosedBraidDiagram.numSeifertCircles_eq {k n : ℕ} {D : PlaneDiagram k}
    {O : EuclideanSpace ℝ (Fin 2)} (hD : D.IsClosedBraidDiagram O n) {P : PD}
    {o : P.Orientation} (hP : P.Presents o D) : P.numSeifertCircles o = n := by
  classical
  obtain ⟨comp, par, h⟩ := hP
  have hex : ∀ d, ∃ ε : ℝ, o.out d = true → 0 < ε ∧
      SameParam (comp (P.edge d)) (comp d) (par (P.edge d)) (par d + ε) ∧
        ∀ v ∈ Ioo 0 ε, D (comp d) (par d + v) ∉ D.crossings := fun d => by
    by_cases hd : o.out d = true
    · obtain ⟨ε, hε⟩ := h.2.2.2.2.2.1 d hd
      exact ⟨ε, fun _ => hε⟩
    · exact ⟨0, fun hd' => absurd hd' hd⟩
  choose δ hδ using hex
  obtain ⟨φ, hφ⟩ := D.exists_forall_polarPoint_notMem_crossings O
  set s := P.seifertResolution o
  choose root hroot hrootc using fun d : {d // P.IsFirstOnCircle s d} =>
    P.exists_out_dartCircle_eq o d.1
  choose qc hqc hqcu using fun d : {d // P.IsFirstOnCircle s d} =>
    h.existsUnique_polarPoint_seifertCircle hD.1 hδ hφ (hroot d)
  choose ql hql hqlu using fun i : {i : Fin k // ∀ t, D i t ∉ D.crossings} =>
    D.existsUnique_polarPoint_component (hD.1 i.1) i.2 φ
  have hinj : Function.Injective (Sum.elim qc ql) := by
    rintro (d | i) (d' | i') he <;> simp only [Sum.elim_inl, Sum.elim_inr] at he
    · obtain ⟨-, a, ha, hac, u, hu, hq⟩ := hqc d
      obtain ⟨-, a', ha', hac', u', hu', hq'⟩ := hqc d'
      obtain ⟨rfl, -⟩ := h.eq_of_mem_arcs ha ha' (hδ a ha).2.2 (hδ a' ha').2.2 hu hu'
        (by rw [hq, hq', he])
      have hc : P.dartCircle s d.1 = P.dartCircle s d'.1 := by
        rw [← hrootc, ← hrootc, ← hac, hac']
      have hr : P.circleRoot s d.1 = P.circleRoot s d'.1 := congrArg Subtype.val (Sum.inl.inj hc)
      rw [(P.circleRoot_eq_self_iff s _).2 d.2, (P.circleRoot_eq_self_iff s _).2 d'.2] at hr
      exact congrArg Sum.inl (Subtype.ext hr)
    · obtain ⟨-, a, ha, -, u, hu, hq⟩ := hqc d
      obtain ⟨-, t, ht⟩ := hql i'
      have hs : SameParam (comp a) i'.1 (par a + u) t := by_contra fun hs =>
        (hδ a ha).2.2 u hu (D.mem_crossings (by rw [hq, ht, he]) hs)
      exact absurd (h.mem_crossings a) (hs.1 ▸ i'.2 (par a))
    · obtain ⟨-, a, ha, -, u, hu, hq⟩ := hqc d'
      obtain ⟨-, t, ht⟩ := hql i
      have hs : SameParam (comp a) i.1 (par a + u) t := by_contra fun hs =>
        (hδ a ha).2.2 u hu (D.mem_crossings (by rw [hq, ht, he]) hs)
      exact absurd (h.mem_crossings a) (hs.1 ▸ i.2 (par a))
    · obtain ⟨-, t, ht⟩ := hql i
      obtain ⟨-, t', ht'⟩ := hql i'
      have hs : SameParam i.1 i'.1 t t' := by_contra fun hs =>
        i.2 t (D.mem_crossings (by rw [ht, ht', he]) hs)
      exact congrArg Sum.inr (Subtype.ext hs.1)
  have hrange : {q | (∃ r, 0 < r ∧ q = polarPoint O r φ) ∧ ∃ i t, D i t = q} =
      Set.range (Sum.elim qc ql) := by
    ext q
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, i, t, ht⟩
      by_cases hfree : ∀ t, D i t ∉ D.crossings
      · exact ⟨.inr ⟨i, hfree⟩, (hqlu ⟨i, hfree⟩ _ ⟨⟨r, hr, rfl⟩, t, ht⟩).symm⟩
      · push Not at hfree
        obtain ⟨d, a, b, hat, htb, hd, hda, -, hab⟩ := h.exists_free_Ioo (ht ▸ hφ r hr) hfree
        have hu : t - a < δ d := by
          by_contra hle
          refine hab (a + δ d) ⟨by linarith [(hδ d hd).1], by linarith [not_lt.1 hle]⟩ ?_
          rw [← D.apply_eq_of_sameParam (hda.add_right (δ d)),
            ← D.apply_eq_of_sameParam (hδ d hd).2.1]
          exact h.mem_crossings _
        refine ⟨.inl ⟨P.circleRoot s d, P.isFirstOnCircle_circleRoot s d⟩,
          (hqcu _ _ ⟨⟨r, hr, rfl⟩, d, hd, ?_, t - a, ⟨by linarith, hu⟩, ?_⟩).symm⟩
        · rw [hrootc]
          exact (P.dartCircle_eq_iff_circleSetoid s _ _).2 (P.circleSetoid_circleRoot s d)
        · rw [D.apply_eq_of_sameParam (hda.add_right (t - a)), add_sub_cancel, ht]
    · rintro ⟨d | i, rfl⟩
      · obtain ⟨hr, a, -, -, u, -, hq⟩ := hqc d
        exact ⟨hr, comp a, par a + u, hq⟩
      · obtain ⟨hr, t, ht⟩ := hql i
        exact ⟨hr, i.1, t, ht⟩
  have hcount := hD.2 φ hφ
  rw [hrange, ← Set.image_univ, hinj.injOn.encard_image, Set.encard_univ,
    ENat.card_eq_coe_natCard, Nat.cast_inj, Nat.card_sum] at hcount
  change P.numCircles s = n
  rw [← P.card_circle, ← Nat.card_eq_fintype_card,
    show Nat.card (P.Circle s) = Nat.card ({d // P.IsFirstOnCircle s d} ⊕ Fin P.loops) from rfl,
    Nat.card_sum, Nat.card_fin, h.loops_eq, hcount]

end Diagram
