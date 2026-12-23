/-
The word read off a circle does not depend on the chart.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.LoopParameter
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.DefectTQFT.Gray.Engine.Glue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness of folding words

A circle with charts on the pictures of two words has the same letters at the same points in
both, and the change between the charts keeps the direction of the loop. So one word is a rotation
of the other, and two readings of defect data fold every line in the same way.

## Main results

* `DefectTQFT.StratifiedComplex.SpaceChart.word_isRotated`
* `DefectTQFT.AdjacencyReading.fold_eq`
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {L : Fin 4 → Type u}

namespace StratifiedComplex.SpaceChart

variable {S : StratifiedComplex L 2} {src tgt src' tgt' : L 2 → L 3} {a a' : L 3}
  {l l' : List (L 2 × ℤˣ)}

/-- A chart on the picture of a word. -/
abbrev WordChart (S : StratifiedComplex L 2) (src tgt : L 2 → L 3) (a : L 3)
    (l : List (L 2 × ℤˣ)) :=
  SpaceChart S middleSquare (markLabel (circleMark src tgt a l))
    (markVolume (circleMark src tgt a l) fun q => [cubeOutward q, Pi.single 2 1])

/-- The point at a position of one chart is at a position with the same letter in the other. -/
theorem exists_getElem_eq (C : WordChart S src tgt a l) (C' : WordChart S src' tgt' a' l')
    {x : S.Space} {k : ℕ} (hk : k < l.length)
    (hx : (C.toHomeomorph x).1 = squareLoop (slot l.length k)) :
    ∃ k', ∃ hk' : k' < l'.length,
      (C'.toHomeomorph x).1 = squareLoop (slot l'.length k') ∧ l'[k'] = l[k] := by
  have hl := C.labelAt_eq x
  rw [hx, markLabel, circleMark_slot hk] at hl
  have hl' := C'.labelAt_eq x
  rw [markLabel, hl] at hl'
  have hst := (Option.some_inj.1 hl').symm
  obtain ⟨k', hk', hx'⟩ := exists_slot_of_surface (C'.toHomeomorph x).2
    (by rw [hst]; rfl)
  refine ⟨k', hk', hx', ?_⟩
  rw [hx', circleMark_slot hk'] at hst
  have hlab : l'[k'].1 = l[k].1 := eq_of_heq (Sigma.mk.inj hst).2
  have hs : S.label (S.support x.1) = some ⟨2, l[k].1⟩ := hl
  have hcard : (S.support x.1).card = 1 := by
    have h1 := S.card_le hs
    have h2 := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
    change _ ≤ 2 + 1 at h1
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
  have hxv : x.1 v = 1 := by
    rw [eq_single_of_support_subset_singleton x hv.le, Pi.single_eq_same]
  have aff : ∀ f : S.Space → Fin 3 → ℝ, IsAffineOnHullInto f fun _ : Fin 1 => x := fun f w hw => by
    have h0 : w 0 = 1 := by simpa using hw.2
    exact ⟨x, by simp [h0], by simp [h0]⟩
  have hd : frameDet {v} (Finset.card_singleton v) (fun _ : Fin 1 => x.1) = 1 := by
    simp [frameDet, hxv]
  have htop : S.IsTop {v} := ⟨⟨2, l[k].1⟩, hv ▸ hs, by simp⟩
  have hp := C.pos {v} ⟨2, l[k].1⟩ 1 (Finset.card_singleton v) (fun _ => x) htop (hv ▸ hs)
    (fun _ => hv) (aff _) (by rw [hd]; exact one_ne_zero)
  have hp' := C'.pos {v} ⟨2, l[k].1⟩ 1 (Finset.card_singleton v) (fun _ => x) htop (hv ▸ hs)
    (fun _ => hv) (aff _) (by rw [hd]; exact one_ne_zero)
  have hout : ∀ {N j : ℕ}, j < N → cubeOutward (squareLoop (slot N j)) = Pi.single 1 1 :=
    fun {N j} h => by
      rw [squareLoop_side (b := 0) (by norm_num) (by simpa using (slot_mem h).1.le)
        (by simpa using (slot_mem h).2.le)]
      simp [cubeOutward]
  rw [hd] at hp hp'
  simp only [markVolume, hx, hx', Nat.cast_zero, zero_add, inv_one, one_smul,
    List.ofFn_zero, List.nil_append, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.reduceAdd] at hp hp'
  rw [circleMark_slot hk, hout hk] at hp
  rw [circleMark_slot hk', hout hk'] at hp'
  simp [Mark.orientValue] at hp hp'
  refine Prod.ext hlab ?_
  rcases Int.units_eq_one_or (S.orient {v}) with ho | ho <;>
    rcases Int.units_eq_one_or l[k].2 with h1 | h1 <;>
    rcases Int.units_eq_one_or l'[k'].2 with h2 | h2 <;> 
    revert hp hp' <;> norm_num [ho, h1, h2]

/-- On a short piece of an edge the parameters of two charts increase together. -/
theorem exists_lt_lt (C : WordChart S src tgt a l) (C' : WordChart S src' tgt' a' l') {c d : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1) (hd : 0 ≤ d) (hd' : d < 1) :
    ∃ y z : S.Space, ((C.toHomeomorph y).1 ≠ squareLoop c ∧ (C'.toHomeomorph y).1 ≠ squareLoop d) ∧
      ((C.toHomeomorph z).1 ≠ squareLoop c ∧ (C'.toHomeomorph z).1 ≠ squareLoop d) ∧
      loopParam c (C.toHomeomorph y).1 < loopParam c (C.toHomeomorph z).1 ∧
      loopParam d (C'.toHomeomorph y).1 < loopParam d (C'.toHomeomorph z).1 := by
  classical
  -- a point in the middle of an edge, at no corner for either chart
  let at' : ℝ → S.Space := fun t =>
    if h : squareLoop t ∈ middleSquare then C.toHomeomorph.symm ⟨_, h⟩
    else C.toHomeomorph.symm ⟨squareLoop 0, squareLoop_mem_middleSquare le_rfl (by norm_num)⟩
  have hat : ∀ t ∈ Ioo (1 : ℝ) 2, (C.toHomeomorph (at' t)).1 = squareLoop t := fun t ht => by
    simp [at', squareLoop_mem_middleSquare (by linarith [ht.1] : 0 ≤ t) (by linarith [ht.2])]
  have hinj : InjOn at' (Ioo 1 2) := fun t ht t' ht' h => by
    refine squareLoop_injOn le_rfl one_pos ⟨by linarith [ht.1], by linarith [ht.2]⟩
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ ?_
    rw [← hat t ht, ← hat t' ht', h]
  obtain ⟨x, hx, hvert, hcorner⟩ : ∃ x : S.Space, (∃ t ∈ Ioo (1 : ℝ) 2, at' t = x) ∧
      (∀ v ∈ S.vertexFinset, x.1 ≠ Pi.single v 1) ∧
      ∀ b < 6, (C'.toHomeomorph x).1 ≠ squareLoop (b : ℕ) ∧
        (C'.toHomeomorph x).1 ≠ squareLoop d := by
    set bad : Set S.Space :=
      Subtype.val ⁻¹' ↑(S.vertexFinset.image fun v => (Pi.single v 1 : ℕ → ℝ)) ∪
      (fun y => (C'.toHomeomorph y).1) ⁻¹'
        ↑(insert (squareLoop d) ((Finset.range 6).image fun b : ℕ => squareLoop (b : ℝ))) with hbad
    have hfin : bad.Finite :=
      (Set.Finite.preimage Subtype.val_injective.injOn (Finset.finite_toSet _)).union
        (Set.Finite.preimage (fun y _ z _ h => C'.toHomeomorph.injective (Subtype.ext h))
          (Finset.finite_toSet _))
    obtain ⟨x, hx, hxb⟩ := ((Ioo_infinite one_lt_two).image hinj).sdiff hfin |>.nonempty
    simp only [hbad, mem_union, mem_preimage, Finset.coe_image, Finset.coe_insert, mem_image,
      Finset.mem_coe, Finset.mem_range, mem_insert_iff, not_or, not_exists, not_and] at hxb
    exact ⟨x, hx, fun v hv e => hxb.1 v hv e.symm,
      fun b hb => ⟨fun e => hxb.2.2 b hb e.symm, hxb.2.1⟩⟩
  obtain ⟨t, ht, rfl⟩ := hx
  set x := at' t
  set m := loopParam d (C'.toHomeomorph x).1 with hm
  obtain ⟨hmI, hme⟩ := loopParam_mem hd hd' (C'.toHomeomorph x).2
  obtain ⟨b, hb, hb0, hb1⟩ := exists_nat_le (hd.trans hmI.1) (by linarith [hmI.2] : m < 5)
  have hbm : (b : ℝ) < m := hb0.lt_of_ne fun e => (hcorner b (by omega)).1 (by rw [← hme, ← e])
  have hxd := (hcorner 0 (by norm_num)).2
  have hxc : (C.toHomeomorph x).1 ≠ squareLoop c := fun e => by
    rw [hat t ht] at e
    have := squareLoop_injOn hc hc' ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨le_rfl, by linarith⟩ e
    linarith [ht.1]
  -- nearby points are on the same straight pieces
  have cont : ∀ {src₀ tgt₀ : L 2 → L 3} {a₀ : L 3} {l₀ : List (L 2 × ℤˣ)}
      (C₀ : WordChart S src₀ tgt₀ a₀ l₀) {c₀ : ℝ}, 0 ≤ c₀ → c₀ < 1 →
      (C₀.toHomeomorph x).1 ≠ squareLoop c₀ → ∀ U ∈ 𝓝 (loopParam c₀ (C₀.toHomeomorph x).1),
      ∀ᶠ y in 𝓝 x, (C₀.toHomeomorph y).1 ≠ squareLoop c₀ ∧
        loopParam c₀ (C₀.toHomeomorph y).1 ∈ U := by
    intro _ _ _ _ C₀ c₀ h0 h1 hne U hU
    have hopen : {y | (C₀.toHomeomorph y).1 ≠ squareLoop c₀} ∈ 𝓝 x :=
      (isOpen_ne_fun C₀.continuous_val continuous_const).mem_nhds hne
    have hcont : ContinuousAt (fun y => loopParam c₀ (C₀.toHomeomorph y).1) x :=
      (((continuousOn_loopParam h0 h1).comp C₀.continuous_val.continuousOn
        fun y hy => ⟨(C₀.toHomeomorph y).2, hy⟩)).continuousAt hopen
    exact Filter.inter_mem hopen (hcont hU)
  have htc : loopParam c (C.toHomeomorph x).1 = t := by
    rw [hat t ht, loopParam_squareLoop hc hc' ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hev := (cont C hc hc' hxc (Ioo 1 2) (htc ▸ Ioo_mem_nhds ht.1 ht.2)).and
    (cont C' hd hd' hxd (Ioo b (b + 1)) (Ioo_mem_nhds hbm hb1))
  -- the edge
  set s := S.support x.1 with hs_def
  obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  have hs2 : s.card = 2 := by
    have h1 := S.card_le hσ
    have h2 := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
    have h3 : (σ.1 : ℕ) < 4 := σ.1.isLt
    rw [← hs_def] at h1 h2
    by_contra h
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (by omega : s.card = 1)
    exact hvert v (subset_vertexFinset x.2.2.2.1 (by simp [← hs_def, hv]))
      (eq_single_of_support_subset_singleton x hv.le)
  obtain ⟨i3, u⟩ := σ
  obtain rfl : i3 = 3 := by
    have h1 := S.card_le hσ
    have h3 := i3.isLt
    rw [← hs_def] at h1
    exact Fin.ext (by change (i3 : ℕ) = 3; simp only [hs2] at h1; omega)
  have htop : S.IsTop s := ⟨_, hσ, by simp [hs2]⟩
  set v := s.orderEmbOfFin hs2 0 with hv_def
  set w := s.orderEmbOfFin hs2 1 with hw_def
  have hvw : v ≠ w := fun e => by simpa using (s.orderEmbOfFin hs2).injective e
  have hsvw : s = {v, w} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hv_def, hw_def]) (by rw [hs2, Finset.card_pair hvw])).symm
  have hpos : ∀ j ∈ s, 0 < x.1 j := fun j hj =>
    (x.2.1 j).lt_of_ne ((ne_zero_iff_mem_support x j).2 hj).symm
  set δ₀ := x.1 w / 2
  have hδ₀ : 0 < δ₀ := half_pos (hpos w (by simp [hsvw]))
  let γ : ℝ → ℕ → ℝ := fun e => x.1 + e • (Pi.single v 1 - Pi.single w 1)
  have hγ : ∀ e ∈ Icc (0 : ℝ) δ₀, γ e ∈ S.points := fun e he =>
    mem_points_of_mem_faces (s := s) x.2.2.2.1
      (fun j => by
        simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rcases eq_or_ne j w with rfl | hjw
        · simp [hvw.symm]; simp only [δ₀] at he hδ₀; linarith [he.2]
        · rcases eq_or_ne j v with rfl | hjv
          · simp [hjw]; linarith [x.2.1 v, he.1]
          · simp [hjv, hjw]; exact x.2.1 j)
      (fun j hj => by
        simp only [hsvw, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [γ, hj.1, hj.2, eq_zero_of_support_subset x (hs_def ▸ le_rfl)
          (show j ∉ s by simp [hsvw, hj.1, hj.2])])
      (by
        have h1 : x.1 v + x.1 w = 1 := by
          rw [← Finset.sum_pair hvw, ← hsvw]
          exact (Finset.sum_subset (subset_vertexFinset x.2.2.2.1) fun j _ hj =>
            eq_zero_of_support_subset x le_rfl hj).trans x.2.2.2.2
        rw [hsvw, Finset.sum_pair hvw]
        simp [γ, hvw, hvw.symm]
        linarith)
  have hγc : Continuous γ := by fun_prop
  obtain ⟨δ, hδ, hδδ, hnear⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ e, ∀ he : e ∈ Icc (0 : ℝ) δ₀, e ≤ δ →
      ((C.toHomeomorph ⟨γ e, hγ e he⟩).1 ≠ squareLoop c ∧
        loopParam c (C.toHomeomorph ⟨γ e, hγ e he⟩).1 ∈ Ioo (1 : ℝ) 2) ∧
      (C'.toHomeomorph ⟨γ e, hγ e he⟩).1 ≠ squareLoop d ∧
        loopParam d (C'.toHomeomorph ⟨γ e, hγ e he⟩).1 ∈ Ioo (b : ℝ) (b + 1) := by
    let g : Icc (0 : ℝ) δ₀ → S.Space := fun e => ⟨γ e.1, hγ e.1 e.2⟩
    have hg : Continuous g := (hγc.comp continuous_subtype_val).subtype_mk _
    have hg0 : g ⟨0, le_rfl, hδ₀.le⟩ = x := Subtype.ext (by simp [g, γ])
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
      (hg.continuousAt.preimage_mem_nhds (hg0.symm ▸ hev))
    refine ⟨min (r / 2) δ₀, lt_min (half_pos hr) hδ₀, min_le_right _ _, fun e he hle => ?_⟩
    exact hball (show (⟨e, he⟩ : Icc (0 : ℝ) δ₀) ∈ Metric.ball ⟨0, le_rfl, hδ₀.le⟩ r by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_0_eq_abs, abs_of_nonneg he.1]
      exact (hle.trans (min_le_left _ _)).trans_lt (half_lt_self hr))
  -- two points on which both charts are affine
  let p : Fin 2 → S.Space := ![⟨γ 0, hγ 0 ⟨le_rfl, hδ₀.le⟩⟩, ⟨γ δ, hγ δ ⟨hδ.le, hδδ⟩⟩]
  have hmemI : ∀ ω ∈ stdSimplex ℝ (Fin 2), ω 1 * δ ∈ Icc (0 : ℝ) δ₀ ∧ ω 1 * δ ≤ δ := fun ω hω =>
    have h1 : ω 1 ≤ 1 := by
      have := hω.2
      rw [Fin.sum_univ_two] at this
      linarith [hω.1 0]
    have h2 : ω 1 * δ ≤ δ := mul_le_of_le_one_left hδ.le h1
    ⟨⟨mul_nonneg (hω.1 1) hδ.le, h2.trans hδδ⟩, h2⟩
  let φ : ∀ ω ∈ stdSimplex ℝ (Fin 2), S.Space := fun ω hω => ⟨_, hγ _ (hmemI ω hω).1⟩
  have hφ : ∀ ω hω, (φ ω hω).1 = ∑ i, ω i • (p i).1 := fun ω hω => by
    have h1 := hω.2
    rw [Fin.sum_univ_two] at h1 ⊢
    funext j
    simp [φ, p, γ]
    linear_combination (-(x.1 j)) * h1
  have hps : ∀ i, S.support (p i).1 ⊆ s := fun i j hj => by
    by_contra hjs
    refine (ne_zero_iff_mem_support (p i) j).2 hj ?_
    simp only [hsvw, Finset.mem_insert, Finset.mem_singleton, not_or] at hjs
    fin_cases i <;> simp [p, γ, hjs.1, hjs.2,
      eq_zero_of_support_subset x le_rfl (show j ∉ s by simp [hsvw, hjs.1, hjs.2])]
  have hd0 : frameDet s hs2 (fun i => (p i).1) ≠ 0 := by
    have h1 : x.1 v + x.1 w = 1 := by
      rw [← Finset.sum_pair hvw, ← hsvw]
      exact (Finset.sum_subset (subset_vertexFinset x.2.2.2.1) fun j _ hj =>
        eq_zero_of_support_subset x le_rfl hj).trans x.2.2.2.2
    rw [frameDet, Matrix.det_fin_two]
    simp only [Matrix.of_apply, ← hv_def, ← hw_def]
    simp [p, γ, hvw, hvw.symm]
    nlinarith
  obtain ⟨r, hD, hr0, hra⟩ := exists_subtuple C.isPL C.continuous_val two_pos p φ hφ
  let ψ : ∀ ω ∈ stdSimplex ℝ (Fin 2), S.Space := fun ω hω =>
    φ (∑ i, ω i • (r i).1) ((convex_stdSimplex ℝ _).sum_mem (fun i _ => hω.1 i) hω.2
      fun i _ => (r i).2)
  let q : Fin 2 → S.Space := fun i => φ _ (r i).2
  have hψ : ∀ ω hω, (ψ ω hω).1 = ∑ i, ω i • (q i).1 := fun ω hω => by
    simp only [ψ, q, hφ]
    exact (sum_smul_sum ω (fun i => (r i).1) fun l => (p l).1).symm
  obtain ⟨r', hD', hr0', hra'⟩ := exists_subtuple C'.isPL C'.continuous_val two_pos q ψ hψ
  let q' : Fin 2 → S.Space := fun i => ψ _ (r' i).2
  have hCa : IsAffineOnHullInto (fun y => (C.toHomeomorph y).1) q' := fun ω hω => by
    have hmem : (∑ i, ω i • (r' i).1) ∈ stdSimplex ℝ (Fin 2) :=
      (convex_stdSimplex ℝ _).sum_mem (fun i _ => hω.1 i) hω.2 fun i _ => (r' i).2
    have hC : ∀ η, ∀ hη : η ∈ stdSimplex ℝ (Fin 2),
        (C.toHomeomorph (ψ η hη)).1 = ∑ i, η i • (C.toHomeomorph (q i)).1 := fun η hη => by
      obtain ⟨y, hy1, hy2⟩ := hra η hη
      rwa [show ψ η hη = y from Subtype.ext ((hψ η hη).trans hy1.symm)]
    refine ⟨ψ _ hmem, ?_, ?_⟩
    · simp only [q', hψ]
      exact (sum_smul_sum ω (fun i => (r' i).1) fun l => (q l).1).symm
    · simp only [q', hC]
      exact (sum_smul_sum ω (fun i => (r' i).1) fun l => (C.toHomeomorph (q l)).1).symm
  have hqs : ∀ i, S.support (q i).1 = s :=
    fun i => support_eq_of_pos hps hd0 (hr0 i) (hφ _ (r i).2)
  have hq0 : frameDet s hs2 (fun i => (q i).1) ≠ 0 := by
    simp only [q, hφ]
    rw [frameDet_sum_smul]
    exact mul_ne_zero hD hd0
  have hq's : ∀ i, S.support (q' i).1 = s :=
    fun i => support_eq_of_pos (fun j => (hqs j).le) hq0 (hr0' i) (hψ _ (r' i).2)
  have hq'0 : frameDet s hs2 (fun i => (q' i).1) ≠ 0 := by
    simp only [q', hψ]
    rw [frameDet_sum_smul]
    exact mul_ne_zero hD' hq0
  have hgood : ∀ i, ((C.toHomeomorph (q' i)).1 ≠ squareLoop c ∧
      loopParam c (C.toHomeomorph (q' i)).1 ∈ Ioo (1 : ℝ) 2) ∧
      (C'.toHomeomorph (q' i)).1 ≠ squareLoop d ∧
        loopParam d (C'.toHomeomorph (q' i)).1 ∈ Ioo (b : ℝ) (b + 1) :=
    fun i =>
      have hmem := (convex_stdSimplex ℝ _).sum_mem (fun j _ => (r' i).2.1 j) (r' i).2.2
        fun j _ => (r j).2
      hnear _ (hmemI _ hmem).1 (hmemI _ hmem).2
  have key : ∀ {src₀ tgt₀ : L 2 → L 3} {a₀ : L 3} {l₀ : List (L 2 × ℤˣ)}
      (C₀ : WordChart S src₀ tgt₀ a₀ l₀) {c₀ : ℝ} {b₀ : ℕ}, 0 ≤ c₀ → c₀ < 1 → b₀ < 5 →
      (∀ i, loopParam c₀ (C₀.toHomeomorph (q' i)).1 ∈ Ioo (b₀ : ℝ) (b₀ + 1)) →
      IsAffineOnHullInto (fun y => (C₀.toHomeomorph y).1) q' →
      0 < ((S.orient s : ℤ) : ℝ) * frameDet s hs2 (fun i => (q' i).1) *
        (loopParam c₀ (C₀.toHomeomorph (q' 1)).1 - loopParam c₀ (C₀.toHomeomorph (q' 0)).1) := by
    intro _ _ _ _ C₀ c₀ b₀ h0 h1 hb₀ hI haff
    set τ : Fin 2 → ℝ := fun i => loopParam c₀ (C₀.toHomeomorph (q' i)).1
    have hloop : ∀ i, (C₀.toHomeomorph (q' i)).1 = squareLoop (τ i) := fun i =>
      (loopParam_mem h0 h1 (C₀.toHomeomorph (q' i)).2).2.symm
    have hp := C₀.pos s ⟨3, u⟩ 2 hs2 q' htop hσ hq's haff hq'0
    obtain ⟨y, hy1, hy2⟩ := haff (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩
    have hys : S.support y.1 = s :=
      support_eq_of_pos (fun i => (hq's i).le) hq'0 (fun _ => by norm_num) hy1
    have hmid : (C₀.toHomeomorph y).1 = squareLoop ((τ 0 + τ 1) / 2) := by
      obtain ⟨a0, b0⟩ := hI 0
      obtain ⟨a1, b1⟩ := hI 1
      dsimp only at hy2
      rw [hy2, Fin.sum_univ_two, hloop, hloop, squareLoop_eq_lineMap hb₀ a0.le b0.le,
        squareLoop_eq_lineMap hb₀ a1.le b1.le,
        squareLoop_eq_lineMap hb₀ (by linarith : (b₀ : ℝ) ≤ (τ 0 + τ 1) / 2) (by linarith)]
      funext i
      simp [AffineMap.lineMap_apply_module, τ]
      ring
    have hlab := C₀.labelAt_eq y
    rw [labelAt, hys, hσ, markLabel, hmid] at hlab
    simp only [hloop] at hp
    rcases markVolume_straight hb₀ hI (Option.some_inj.1 hlab).symm with h | h
    · rwa [h] at hp
    · rw [h, mul_zero] at hp
      exact absurd hp (lt_irrefl _)
  have k1 := key C (b₀ := 1) hc hc' (by norm_num)
    (fun i => by simpa [one_add_one_eq_two] using (hgood i).1.2) hCa
  have k2 := key C' hd hd' hb (fun i => (hgood i).2.2) hra'
  rcases lt_or_gt_of_ne (show frameDet s hs2 (fun i => (q' i).1) * ((S.orient s : ℤ) : ℝ) ≠ 0 by
    intro e
    rw [mul_comm ((S.orient s : ℤ) : ℝ), e, zero_mul] at k1
    exact lt_irrefl _ k1) with h | h
  · exact ⟨q' 1, q' 0, ⟨(hgood 1).1.1, (hgood 1).2.1⟩, ⟨(hgood 0).1.1, (hgood 0).2.1⟩,
      by nlinarith, by nlinarith⟩
  · exact ⟨q' 0, q' 1, ⟨(hgood 0).1.1, (hgood 0).2.1⟩, ⟨(hgood 1).1.1, (hgood 1).2.1⟩,
      by nlinarith, by nlinarith⟩


/-- The parameter after the position `k` of the position `j`. -/
theorem loopParam_slot {N j k : ℕ} (hj : j < N) (hk : k < N) :
    loopParam (slot N k) (squareLoop (slot N j)) =
      slot N j + if k < j then 4 else 0 := by
  obtain ⟨h0, h1⟩ := slot_mem hj
  obtain ⟨k0, k1⟩ := slot_mem hk
  split_ifs with h
  · have h' := slot_lt_slot (N := N) h
    rw [← squareLoop_add_four h0.le h1.le,
      loopParam_squareLoop k0.le k1 ⟨by linarith, by linarith⟩]
  · have h' : slot N k ≤ slot N j := by
      rcases (Nat.not_lt.1 h).lt_or_eq with h | rfl
      exacts [(slot_lt_slot h).le, le_rfl]
    rw [add_zero, loopParam_squareLoop k0.le k1 ⟨h', by linarith⟩]

/-- Two charts of one circle show the same word up to rotation, and without letters the same
region. -/
theorem word_isRotated (C : WordChart S src tgt a l) (C' : WordChart S src' tgt' a' l') :
    l ~r l' ∧ (l = [] → a = a') := by
  classical
  let pt : Fin l.length → S.Space := fun j => C.toHomeomorph.symm ⟨squareLoop (slot l.length j),
    squareLoop_mem_middleSquare (slot_mem j.2).1.le (by linarith [(slot_mem j.2).2])⟩
  have hpt : ∀ j, (C.toHomeomorph (pt j)).1 = squareLoop (slot l.length j) := fun j => by
    simp [pt]
  choose σ hσ hσC hσl using fun j : Fin l.length => exists_getElem_eq C C' j.2 (hpt j)
  have hinj : Function.Injective pt := fun i j h => by
    have hloop : squareLoop (slot l.length i) = squareLoop (slot l.length j) := by
      rw [← hpt i, ← hpt j, h]
    exact Fin.ext (slot_injective _ (squareLoop_injOn le_rfl one_pos
      ⟨(slot_mem i.2).1.le, by linarith [(slot_mem i.2).2]⟩
      ⟨(slot_mem j.2).1.le, by linarith [(slot_mem j.2).2]⟩ hloop))
  let τ : Fin l.length → Fin l'.length := fun j => ⟨σ j, hσ j⟩
  have hτ : Function.Bijective τ := by
    refine ⟨fun i j h => hinj (C'.toHomeomorph.injective (Subtype.ext ?_)), fun j => ?_⟩
    · rw [hσC i, hσC j, show σ i = σ j from congrArg Fin.val h]
    · obtain ⟨k, hk, hkC, -⟩ := exists_getElem_eq C' C j.2 (x := C'.toHomeomorph.symm
        ⟨squareLoop (slot l'.length j), squareLoop_mem_middleSquare (slot_mem j.2).1.le
          (by linarith [(slot_mem j.2).2])⟩) (by simp)
      refine ⟨⟨k, hk⟩, Fin.ext (slot_injective _ (squareLoop_injOn le_rfl one_pos
        ⟨(slot_mem (hσ _)).1.le, by linarith [(slot_mem (hσ ⟨k, hk⟩)).2]⟩
        ⟨(slot_mem j.2).1.le, by linarith [(slot_mem j.2).2]⟩ ?_))⟩
      show squareLoop (slot l'.length (σ ⟨k, hk⟩)) = _
      rw [← hσC, show pt ⟨k, hk⟩ = _ from C.toHomeomorph.injective
        (Subtype.ext ((hpt ⟨k, hk⟩).trans hkC.symm))]
      simp
  have hlen : l.length = l'.length := by
    simpa using Fintype.card_of_bijective hτ
  rcases Nat.eq_zero_or_pos l.length with hn | hn
  · obtain rfl := List.length_eq_zero_iff.1 hn
    obtain rfl := List.length_eq_zero_iff.1 (hlen ▸ hn)
    refine ⟨List.IsRotated.refl _, fun _ => ?_⟩
    let x := C.toHomeomorph.symm ⟨squareLoop 0, squareLoop_mem_middleSquare le_rfl (by norm_num)⟩
    have h := (C.labelAt_eq x).symm.trans (C'.labelAt_eq x)
    simpa [markLabel, circleMark_nil, Mark.stratum] using h
  refine ⟨?_, fun h => absurd h (List.ne_nil_of_length_pos hn)⟩
  -- cut both loops at the lowest surface of the first chart
  let j₀ : Fin l.length := ⟨l.length - 1, by omega⟩
  set c := slot l.length j₀ with hc_def
  set d := slot l'.length (σ j₀) with hd_def
  obtain ⟨hc, hc'⟩ := slot_mem j₀.2
  obtain ⟨hd, hd'⟩ := slot_mem (hσ j₀)
  -- the change of parameters
  let at' : ℝ → S.Space := fun t =>
    if h : squareLoop t ∈ middleSquare then C.toHomeomorph.symm ⟨_, h⟩ else pt j₀
  have hmem : ∀ t ∈ Ioo c (c + 4), squareLoop t ∈ middleSquare := fun t ht =>
    squareLoop_mem_middleSquare (hc.le.trans ht.1.le) (by linarith [ht.2])
  have hat : ∀ t ∈ Ioo c (c + 4), (C.toHomeomorph (at' t)).1 = squareLoop t := fun t ht => by
    simp [at', hmem t ht]
  have hoff : ∀ t ∈ Ioo c (c + 4), (C'.toHomeomorph (at' t)).1 ≠ squareLoop d := fun t ht e => by
    have he : at' t = pt j₀ := C'.toHomeomorph.injective (Subtype.ext (e.trans (hσC j₀).symm))
    have h := squareLoop_injOn hc.le hc' ⟨ht.1.le, ht.2⟩ ⟨le_rfl, by linarith⟩
      (by rw [← hat t ht, he, hpt])
    linarith [ht.1]
  let h : ℝ → ℝ := fun t => loopParam d (C'.toHomeomorph (at' t)).1
  have hcont : ContinuousOn h (Ioo c (c + 4)) := by
    have hat' : ContinuousOn at' (Ioo c (c + 4)) := continuousOn_iff_continuous_domRestrict.2 <| by
      have e : (Ioo c (c + 4)).domRestrict at' =
          fun t => C.toHomeomorph.symm ⟨squareLoop t.1, hmem _ t.2⟩ :=
        funext fun t => dif_pos (hmem _ t.2)
      rw [e]
      exact C.toHomeomorph.symm.continuous.comp
        ((continuous_squareLoop.comp continuous_subtype_val).subtype_mk _)
    exact (continuousOn_loopParam hd.le hd').comp (C'.continuous_val.comp_continuousOn hat')
      fun t ht => ⟨(C'.toHomeomorph _).2, hoff t ht⟩
  have hinjOn : InjOn h (Ioo c (c + 4)) := fun t ht t' ht' e => by
    have e' : (C'.toHomeomorph (at' t)).1 = (C'.toHomeomorph (at' t')).1 := by
      rw [← (loopParam_mem hd.le hd' (C'.toHomeomorph (at' t)).2).2,
        ← (loopParam_mem hd.le hd' (C'.toHomeomorph (at' t')).2).2]
      exact congrArg squareLoop e
    refine squareLoop_injOn hc.le hc' ⟨ht.1.le, ht.2⟩ ⟨ht'.1.le, ht'.2⟩ ?_
    rw [← hat t ht, ← hat t' ht', C'.toHomeomorph.injective (Subtype.ext e')]
  have hmono : StrictMonoOn h (Ioo c (c + 4)) := by
    rcases hcont.strictMonoOn_of_injOn_Ioo (by linarith) hinjOn with hm | hm
    · exact hm
    obtain ⟨y, z, ⟨hy, -⟩, ⟨hz, -⟩, hyz, hyz'⟩ := exists_lt_lt C C' hc.le hc' hd.le hd'
    have hback : ∀ {w : S.Space}, (C.toHomeomorph w).1 ≠ squareLoop c →
        loopParam c (C.toHomeomorph w).1 ∈ Ioo c (c + 4) ∧
          h (loopParam c (C.toHomeomorph w).1) = loopParam d (C'.toHomeomorph w).1 :=
        fun {w} hw => by
      have hI := loopParam_mem_Ioo hc.le hc' (C.toHomeomorph w).2 hw
      refine ⟨hI, congrArg (fun v => loopParam d (C'.toHomeomorph v).1)
        (C.toHomeomorph.injective (Subtype.ext ?_))⟩
      rw [hat _ hI, (loopParam_mem hc.le hc' (C.toHomeomorph w).2).2]
    have hlt := hm (hback hy).1 (hback hz).1 hyz
    rw [(hback hy).2, (hback hz).2] at hlt
    exact absurd hlt hyz'.le.not_gt
  -- the order in which the surfaces are met
  let key : Fin l.length → Fin l'.length := fun i =>
    ⟨(σ j₀ + l'.length - σ ⟨l.length - 1 - i, by omega⟩) % l'.length, Nat.mod_lt _ (hlen ▸ hn)⟩
  have hkey : StrictMono key := by
    intro i i' hii
    have hp : ∀ m : Fin l.length, (m : ℕ) < j₀ →
        slot l.length m ∈ Ioo c (c + 4) ∧ h (slot l.length m) =
          slot l'.length (σ m) + if σ j₀ < σ m then 4 else 0 := fun m hm => by
      have hI : slot l.length m ∈ Ioo c (c + 4) :=
        ⟨slot_lt_slot hm, by linarith [(slot_mem m.2).2, hc]⟩
      refine ⟨hI, ?_⟩
      rw [← loopParam_slot (hσ m) (hσ j₀), ← hσC m]
      exact congrArg (fun v => loopParam d (C'.toHomeomorph v).1)
        (C.toHomeomorph.injective (Subtype.ext ((hat _ hI).trans (hpt m).symm)))
    have hne : ∀ m : Fin l.length, (m : ℕ) < j₀ → σ m ≠ σ j₀ := fun m hm e =>
      hm.ne (congrArg Fin.val (hτ.1 (Fin.ext e : τ m = τ j₀)))
    set m : Fin l.length := ⟨l.length - 1 - i, by omega⟩ with hm_def
    set m' : Fin l.length := ⟨l.length - 1 - i', by omega⟩ with hm'_def
    have hii' : (i : ℕ) < i' := hii
    have hm' : (m' : ℕ) < j₀ := by simp only [hm'_def, j₀]; omega
    have hs' := hσ m'
    have hs₀ := hσ j₀
    show (σ j₀ + l'.length - σ m) % l'.length < (σ j₀ + l'.length - σ m') % l'.length
    have hmod : ∀ {x}, x < l'.length → (σ j₀ + l'.length - x) % l'.length =
        if σ j₀ < x then σ j₀ + l'.length - x else σ j₀ - x := fun {x} hx => by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show σ j₀ + l'.length - x = σ j₀ - x + l'.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [hmod (hσ m), hmod hs']
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · have hm0 : m = j₀ := Fin.ext (by simp [hm_def, j₀, hi])
      rw [hm0]
      have := hne m' hm'
      split_ifs <;> omega
    · have hm : (m : ℕ) < j₀ := by simp only [hm_def, j₀]; omega
      have hlt := hmono (hp m hm).1 (hp m' hm').1 (slot_lt_slot (by simp [hm_def, hm'_def]; omega))
      rw [(hp m hm).2, (hp m' hm').2] at hlt
      have hmm : σ m ≠ σ m' := fun e => by
        have h' : m = m' := hτ.1 (Fin.ext e : τ m = τ m')
        simp [hm_def, hm'_def] at h'
        omega
      have hs := hσ m
      obtain ⟨a0, a1⟩ := slot_mem hs
      obtain ⟨b0, b1⟩ := slot_mem hs'
      have hord : σ m < σ m' → slot l'.length (σ m') < slot l'.length (σ m) := slot_lt_slot
      split_ifs at hlt ⊢ with g g' g'
      · rcases Nat.lt_or_ge (σ m) (σ m') with q | q
        · linarith [hord q]
        · omega
      · linarith
      · omega
      · rcases Nat.lt_or_ge (σ m) (σ m') with q | q
        · linarith [hord q]
        · omega
  have hid : ∀ i : Fin l.length, (key i : ℕ) = i := by
    have hsm : StrictMono fun i => Fin.cast hlen.symm (key i) := fun i i' h => hkey h
    intro i
    exact congrArg Fin.val (congrFun ((hsm.range_inj strictMono_id).1 (by
      rw [Set.range_id, (Finite.injective_iff_surjective.1 hsm.injective).range_eq])) i)
  have hrot : ∀ j : Fin l.length, σ j = (j + (σ j₀ + 1)) % l'.length := by
    intro j
    have h := hid ⟨l.length - 1 - j, by omega⟩
    have e : (⟨l.length - 1 - (l.length - 1 - (j : ℕ)), by omega⟩ : Fin l.length) = j :=
      Fin.ext (by simp; omega)
    simp only [key, e] at h
    have hj := hσ j
    have h₀ := hσ j₀
    have hjl := j.2
    rcases Nat.lt_or_ge (σ j₀) (σ j) with q | q
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show σ j₀ + l'.length - σ j = σ j₀ - σ j + l'.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
      rw [show (j : ℕ) + (σ j₀ + 1) = σ j + l'.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
  refine List.IsRotated.symm ⟨σ j₀ + 1, List.ext_getElem (by simp [hlen]) fun j hj hj' => ?_⟩
  rw [List.getElem_rotate]
  simp only [← hrot ⟨j, hj'⟩]
  exact hσl ⟨j, hj'⟩

end StratifiedComplex.SpaceChart

open StratifiedComplex

/-- Two readings fold every line in the same way. -/
theorem AdjacencyReading.fold_eq {D : DefectData.{u} 3} (A B : AdjacencyReading D)
    (X : D.Label 1) : A.fold X = B.fold X := by
  obtain ⟨S, hS, a, l, hf, ⟨φ⟩⟩ := A.line_sphere X
  obtain ⟨S', hS', a', l', hf', ⟨φ'⟩⟩ := B.line_sphere X
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
  obtain ⟨C, -⟩ := φ.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨C', -⟩ := φ'.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨C'', -⟩ := C'.exists_comp_iso e (isTame_middleSquare _ _ _ _).isVolume
  obtain ⟨hr, ha⟩ := SpaceChart.word_isRotated C C''
  rw [hf, hf']
  by_cases hl : l = []
  · subst hl
    obtain rfl : l' = [] := List.isRotated_nil_iff.1 hr.symm
    rw [if_pos rfl, if_pos rfl, ha rfl]
  · have hl' : l' ≠ [] := fun h => hl (List.isRotated_nil_iff.1 (h ▸ hr))
    rw [if_neg hl, if_neg hl', Cycle.coe_eq_coe.2 hr]

end DefectTQFT

end
