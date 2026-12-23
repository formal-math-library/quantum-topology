/-
Homeomorphisms of labelled complexes made piecewise linear along lines.
-/
import Canon.Lemmas.DefectTQFT.Bord.EdgeSlide
import Canon.Lemmas.DefectTQFT.Bord.Lines
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.DefectTQFT.SmoothSphere.SurfaceFrontier
import Canon.Lemmas.Topology.SupportedIsotopy
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.IntermediateValue

/-!
# Homeomorphisms made piecewise linear along lines

A homeomorphism of labelled complexes that is piecewise linear at the points of a closed set, which
contains the vertices and what goes to vertices, becomes piecewise linear along all lines by a
motion of the source that rests near this set: it slides finitely many segments of edges along
themselves until the homeomorphism is linear on them.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOnAt_arc`: one segment.
* `DefectTQFT.StratifiedComplex.exists_isotopy_isPLOnAt_lines`: all lines.
-/

open Set DecompositionSpace Topology Filter Function
open scoped unitInterval

universe u

namespace DefectTQFT.StratifiedComplex

/-- An injective function on an interval becomes linear after an increasing change of the parameter,
which rests outside the interval. -/
theorem exists_forall_apply_eq_linear {q : I → ℝ} {s t : I} (hst : s < t)
    (hq : ContinuousOn q (Icc s t)) (hi : InjOn q (Icc s t)) :
    ∃ k : I → I, Continuous k ∧ k 0 = 0 ∧ k 1 = 1 ∧ StrictMono k ∧ (∀ u, u ∉ Ioo s t → k u = u) ∧
      (∀ u ∈ Icc s t, k u ∈ Icc s t) ∧ ∃ m r : ℝ, ∀ u ∈ Icc s t, q (k u) = m * u + r := by
  wlog hm : StrictMonoOn q (Icc s t) generalizing q
  · obtain ⟨k, hk, h0, h1, hkm, hks, hkI, m, r, h⟩ := this hq.neg (fun u hu v hv h =>
      hi hu hv (neg_injective h)) fun u hu v hv h => neg_lt_neg
        (((hq.strictMonoOn_of_injOn_Icc' hst.le hi).resolve_left hm) hu hv h)
    refine ⟨k, hk, h0, h1, hkm, hks, hkI, -m, -r, fun u hu => neg_injective ((h u hu).trans ?_)⟩
    ring
  have hs : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have ht : t ∈ Icc s t := right_mem_Icc.2 hst.le
  have hst' : (0 : ℝ) < t - s := sub_pos.2 hst
  have hqst : 0 < q t - q s := sub_pos.2 (hm hs ht hst)
  let π : I → Icc s t := projIcc s t hst.le
  have hπ : Continuous π := continuous_projIcc
  -- the place at which the linear function has the value of the given one
  let f (v : I) : ℝ := v - (π v : I) + (s + (t - s) * ((q (π v) - q s) / (q t - q s)))
  have hfc : Continuous f := by
    have : Continuous fun v => q (π v) := hq.comp_continuous (continuous_subtype_val.comp hπ)
      fun v => (π v).2
    exact (continuous_subtype_val.sub (continuous_subtype_val.comp
      (continuous_subtype_val.comp hπ))).add (continuous_const.add
        (((this.sub continuous_const).div_const _).const_mul _))
  have hfI : ∀ v ∈ Icc s t, f v = s + (t - s) * ((q v - q s) / (q t - q s)) := fun v hv => by
    simp [f, π, projIcc_of_mem _ hv]
  have hfl : ∀ v ≤ s, f v = v := fun v hv => by simp [f, π, projIcc_of_le_left _ hv]
  have hfr : ∀ v, t ≤ v → f v = v := fun v hv => by
    simp [f, π, projIcc_of_right_le _ hv, div_self hqst.ne']
  have hf : StrictMono f := by
    refine StrictMonoOn.Iic_union_Ici (a := s) (fun v hv w hw h => ?_) ?_
    · rw [hfl v hv, hfl w hw]
      exact h
    · rw [← Icc_union_Ici_eq_Ici hst.le]
      refine StrictMonoOn.union (c := t) (fun v hv w hw h => ?_) (fun v hv w hw h => ?_)
        (isGreatest_Icc hst.le) isLeast_Ici
      · rw [hfI v hv, hfI w hw]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right
          (sub_lt_sub_right (hm hv hw h) _) hqst) hst') _
      · rw [hfr v hv, hfr w hw]
        exact h
  have h0 : f 0 = 0 := hfl 0 bot_le
  have h1 : f 1 = 1 := hfr 1 le_top
  let F (v : I) : I := ⟨f v, h0.symm.trans_le (hf.monotone bot_le),
    (hf.monotone le_top).trans_eq h1⟩
  have hF : StrictMono F := hf
  have hFs : Surjective F := fun v => mem_range_of_exists_le_of_exists_ge (hfc.subtype_mk _)
    ⟨0, (Subtype.ext h0 : F 0 = 0).trans_le bot_le⟩
    ⟨1, le_top.trans_eq (Subtype.ext h1 : F 1 = 1).symm⟩
  let e := hF.orderIsoOfSurjective F hFs
  have he (u) : F (e.symm u) = u := e.apply_symm_apply u
  have hFix {u : I} (hu : f u = u) : e.symm u = u :=
    e.injective ((e.apply_symm_apply u).trans (Subtype.ext hu.symm))
  have hI (u) (hu : u ∈ Icc s t) : e.symm u ∈ Icc s t :=
    ⟨(hFix (hfl s le_rfl)).symm.trans_le (e.symm.monotone hu.1),
      (e.symm.monotone hu.2).trans_eq (hFix (hfr t le_rfl))⟩
  refine ⟨e.symm, e.symm.continuous, e.symm.map_bot, e.symm.map_top, e.symm.strictMono,
    fun u hu => ?_, fun u hu => ?_, (q t - q s) / (t - s), q s - s * ((q t - q s) / (t - s)),
    fun u hu => ?_⟩
  · rcases le_or_gt u s with h | h
    · exact hFix (hfl u h)
    · exact hFix (hfr u (not_lt.1 fun h' => hu ⟨h, h'⟩))
  · exact hI u hu
  · have h2 := congrArg Subtype.val (he u)
    rw [show (F (e.symm u) : ℝ) = _ from hfI _ (hI u hu)] at h2
    rw [← h2]
    field_simp
    ring

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c} {a b : ℕ}

theorem card_support_le_of_mem_lines {x : P.Space} (hx : x ∈ P.lines) :
    (P.support x.1).card ≤ 2 := by
  obtain ⟨y, hy, h⟩ := hx
  have := P.card_le hy
  omega

/-- The points of lines near those inside an edge lie on this edge. -/
theorem support_eq_of_mem_lines (hab : a ≠ b) {x : P.Space} (hx : x ∈ P.lines) (ha : x.1 a ≠ 0)
    (hb : x.1 b ≠ 0) : P.support x.1 = {a, b} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(ne_zero_iff_mem_support x a).1 ha, (ne_zero_iff_mem_support x b).1 hb⟩
  · rw [Finset.card_pair hab]
    exact card_support_le_of_mem_lines hx

/-- A map that takes a part of an edge into an edge becomes linear there by a motion of the complex
near this part; elsewhere along the lines it stays piecewise linear. -/
theorem exists_isotopy_isPLOnAt_arc {g : P.Space → Q.Space} (hg : Continuous g) (hgi : Injective g)
    (hab : a ≠ b) (hP : {a, b} ∈ P.faces) {s t : I} (h0 : 0 < s) (hst : s < t) (h1 : t < 1)
    {a' b' : ℕ} (hab' : a' ≠ b')
    (hs : ∀ u ∈ Icc s t, Q.support (g (edgePoint hab hP u)).1 = {a', b'})
    {U : Set P.Space} (hU : IsOpen U) (hUs : ∀ u ∈ Icc s t, edgePoint hab hP (u : I) ∈ U) :
    ∃ (C : Set P.Space) (T : SupportedIsotopy P.Space C), IsClosed C ∧ C ⊆ U ∧
      (∀ τ x, P.support (T.slice τ x).1 = P.support x.1) ∧
      (∀ x ∈ P.lines, Q.support (g (T.slice 1 x)).1 = Q.support (g x).1) ∧
      ∀ x ∈ P.lines, (IsPLOnAt g P.lines x ∨ x.1 a ≠ 0 ∧ x.1 b ∈ Ioo (s : ℝ) t) →
        IsPLOnAt (fun x => g (T.slice 1 x)) P.lines x := by
  have hγ : Continuous fun u : I => edgePoint hab hP u :=
    continuous_edgePoint.comp continuous_subtype_val
  have hs0 : ∀ u ∈ Icc s t, u ≠ 0 ∧ u ≠ 1 := fun u hu =>
    ⟨(h0.trans_le hu.1).ne', (hu.2.trans_lt h1).ne⟩
  have hγb (u : I) : (edgePoint hab hP u).1 b = u := by simp [edgePoint_val u.2.1 u.2.2, hab.symm]
  have hQ : {a', b'} ∈ Q.faces :=
    hs s (left_mem_Icc.2 hst.le) ▸ (g (edgePoint hab hP s)).2.2.2.1
  -- the change of the parameter
  let q (u : I) : ℝ := (g (edgePoint hab hP u)).1 b'
  have hq : Continuous q :=
    (continuous_apply b').comp (continuous_subtype_val.comp (hg.comp hγ))
  have hgq (u) (hu : u ∈ Icc s t) : g (edgePoint hab hP u) = edgePoint hab' hQ (q u) :=
    eq_edgePoint _ (hs u hu).le
  obtain ⟨k, hkc, hk0, hk1, hk, hkr, hkI, m, r, hkq⟩ := exists_forall_apply_eq_linear hst
    hq.continuousOn fun u hu v hv h => Subtype.ext (injOn_edgePoint u.2 v.2 (hgi (by
      rw [hgq u hu, hgq v hv, h])))
  -- its motion, with small support
  have hv (v : ℕ) : Continuous fun p : P.Space × I => p.1.1 v :=
    (continuous_apply v).comp (continuous_subtype_val.comp continuous_fst)
  have hK : IsClosed {p : P.Space × I | p.2 ∈ Icc s t ∧ p.1.1 b = (p.1.1 a + p.1.1 b) * p.2} :=
    (isClosed_Icc.preimage continuous_snd).inter (isClosed_eq (hv b)
      (((hv a).add (hv b)).mul (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨δ, hδ, hδU⟩ := (hK.inter (hU.isClosed_compl.preimage continuous_fst)).isCompact
    |>.exists_forall_le' (f := fun p : P.Space × I => 1 - (p.1.1 a + p.1.1 b)) (a := 0)
      (continuous_const.sub ((hv a).add (hv b))).continuousOn fun p hp => by
        refine sub_pos.2 ((add_le_one hab p.1).lt_of_ne fun h => hp.2 ?_)
        have hb := hp.1.2
        rw [h, one_mul] at hb
        rw [eq_edgePoint (hab := hab) (h := hP) p.1 ((add_eq_one_iff p.1.2 hab).1 h), hb]
        exact hUs _ hp.1.1
  let ε := min δ (1 / 2) / 2
  have hε : 0 < ε := half_pos (lt_min hδ one_half_pos)
  have hεδ : ε < δ := (half_lt_self (lt_min hδ one_half_pos)).trans_le (min_le_left _ _)
  have hε2 : ε ≤ 1 / 2 := (half_le_self (lt_min hδ one_half_pos).le).trans (min_le_right _ _)
  let C : Set P.Space := Prod.fst '' {p : P.Space × I | (p.2 ∈ Icc s t ∧
    p.1.1 b = (p.1.1 a + p.1.1 b) * p.2) ∧ 1 - ε ≤ p.1.1 a + p.1.1 b}
  have hC : IsClosed C := ((hK.inter (isClosed_le continuous_const
    ((hv a).add (hv b)))).isCompact.image continuous_fst).isClosed
  obtain ⟨H, hH, hHk⟩ := exists_isotopy_edge_near hab hP hkc hk0 hk1 hk hε hε2
  have hHC : {y : P.Space | 1 - ε < y.1 a + y.1 b ∧
      ∃ u : I, y.1 b = (y.1 a + y.1 b) * u ∧ k u ≠ u} ⊆ C := by
    rintro y ⟨h, u, hu, hku⟩
    exact ⟨(y, u), ⟨⟨Ioo_subset_Icc_self (by_contra fun hn => hku (hkr u hn)), hu⟩, h.le⟩, rfl⟩
  have hHx (x) (hx : x ∈ P.lines) : H.slice 1 x = x ∨ ∃ u ∈ Icc s t, x = edgePoint hab hP u := by
    refine or_iff_not_imp_left.2 fun hn => ?_
    by_cases hxS : x ∈ {y : P.Space | 1 - ε < y.1 a + y.1 b ∧
      ∃ u : I, y.1 b = (y.1 a + y.1 b) * u ∧ k u ≠ u}
    · obtain ⟨h, u, hu, hku⟩ := hxS
      have hu' := Ioo_subset_Icc_self (by_contra fun hn => hku (hkr u hn))
      have hσ : 0 < x.1 a + x.1 b := by linarith
      have hb : x.1 b ≠ 0 := fun h => (hs0 u hu').1
        (Subtype.ext ((mul_eq_zero.1 (hu.symm.trans h)).resolve_left hσ.ne'))
      have ha : x.1 a ≠ 0 := fun h => (hs0 u hu').2 (Subtype.ext (mul_left_cancel₀ hσ.ne' (by
        rw [← hu, h, zero_add]; exact (mul_one _).symm)))
      have hxs := (support_eq_of_mem_lines hab hx ha hb).le
      rw [(add_eq_one_iff x.2 hab).2 hxs, one_mul] at hu
      exact ⟨u, hu', hu ▸ eq_edgePoint x hxs⟩
    · exact absurd (H.slice_of_notMem 1 hxS) hn
  refine ⟨C, Manifold3.SmoothUniqueness.supportedIsotopyMono H hHC, hC, ?_, hH, fun x hx => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    by_contra hn
    have := hδU p ⟨hp.1, hn⟩
    linarith [hp.2]
  · change Q.support (g (H.slice 1 x)).1 = _
    rcases hHx x hx with h | ⟨u, hu, rfl⟩
    · rw [h]
    · rw [hHk, hs u hu, hs _ (hkI u hu)]
  -- the linear map on the arc
  · let α : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ) :=
      ((LinearMap.proj b : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight
        (m • (Pi.single b' 1 - Pi.single a' 1 : ℕ → ℝ))).toAffineMap +
        AffineMap.const ℝ (ℕ → ℝ) (Pi.single a' 1 + r • (Pi.single b' 1 - Pi.single a' 1))
    have hα (u) (hu : u ∈ Icc s t) :
        (g (H.slice 1 (edgePoint hab hP u))).1 = α (edgePoint hab hP u).1 := by
      have hqI := (g (edgePoint hab hP (k u))).2
      rw [hHk, hgq _ (hkI u hu), edgePoint_val (hqI.1 b') (by
        linarith [add_le_one hab' (g (edgePoint hab hP (k u))), hqI.1 a'])]
      change (Pi.single a' (1 - q (k u)) + Pi.single b' (q (k u)) : ℕ → ℝ) = _
      rw [hkq u hu]
      ext v
      simp [α, hγb, Pi.single_apply]
      split_ifs <;> ring
    rintro x hx (h | ⟨ha, hb⟩) hx'
    · obtain ⟨N, hN, A, hA⟩ := h hx'
      classical
      refine ⟨N, hN, insert α A, fun y hy => ?_⟩
      change ∃ β ∈ insert α A, (g (H.slice 1 y.1)).1 = β y.1.1
      rcases hHx y.1 y.2 with h | ⟨u, hu, hyu⟩
      · obtain ⟨β, hβ, h'⟩ := hA y hy
        exact ⟨β, Finset.mem_insert_of_mem hβ, h.symm ▸ h'⟩
      · exact ⟨α, Finset.mem_insert_self _ _, hyu ▸ hα u hu⟩
    · refine PL.isAffineSelectionAt_of_eventually_eq_affine α ?_
      have hv' (v : ℕ) : Continuous fun y : P.lines => y.1.1 v :=
        (continuous_apply v).comp (continuous_subtype_val.comp continuous_subtype_val)
      filter_upwards [(hv' a).continuousAt.eventually_ne ha,
        (hv' b).continuousAt.eventually_mem (Ioo_mem_nhds hb.1 hb.2)] with y hya hyb
      have hy := eq_edgePoint (hab := hab) (h := hP) y.1
        (support_eq_of_mem_lines hab y.2 hya (s.2.1.trans_lt hyb.1).ne').le
      exact hy ▸ hα ⟨y.1.1 b, y.1.2.1 b, hyb.2.le.trans t.2.2⟩ ⟨hyb.1.le, hyb.2.le⟩

/-- The lines are closed. -/
theorem isClosed_lines (hP : P.Frontier) : IsClosed P.lines := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨l, hl, -⟩ := exists_labelAt x
  filter_upwards [eventually_support_subset x] with y hxy ⟨r, hr, hr1⟩
  refine hx ⟨l, hl, ?_⟩
  rcases hP hr hxy hl with rfl | h
  · exact hr1
  · exact (Fin.lt_def.1 h).le.trans hr1

/-- **Lines.** An embedding that keeps labels and is piecewise linear along the lines at the points
of a closed set, which contains the vertices and what goes to vertices, becomes piecewise linear
along all lines by a motion of the source that keeps the open simplices and rests near the closed
set. -/
theorem exists_isotopy_isPLOnAt_lines (hP : P.Frontier) {g : P.Space → Q.Space}
    (hgc : Continuous g) (hgi : Injective g) (hg : ∀ x, Q.labelAt (g x) = P.labelAt x)
    {F : Set P.Space} (hF : IsClosed F)
    (hv : ∀ x ∈ P.lines, (P.support x.1).card = 1 ∨ (Q.support (g x).1).card = 1 → x ∈ F)
    (hgF : ∀ x ∈ F, IsPLOnAt g P.lines x) :
    ∃ (V : Set P.Space) (T : SupportedIsotopy P.Space Vᶜ), IsOpen V ∧ F ⊆ V ∧
      (∀ t x, P.support (T.slice t x).1 = P.support x.1) ∧
      ∀ x ∈ P.lines, IsPLOnAt (fun x => g (T.slice 1 x)) P.lines x := by
  have hgl {x} : x ∈ P.lines → g x ∈ Q.lines := fun ⟨l, h, h1⟩ => ⟨l, (hg x).trans h, h1⟩
  -- the points at which the map is not yet piecewise linear
  let B : Set P.Space := {x | x ∈ P.lines ∧ ¬IsPLOnAt g P.lines x}
  have hB : IsClosed B := isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => by
    by_cases hxl : x ∈ P.lines
    · obtain ⟨G, hG⟩ := (isPLOnAt_iff hxl).1 (by_contra fun h => hx ⟨hxl, h⟩)
      filter_upwards [hG.eventually_nhds] with y hy h using h.2 ((isPLOnAt_iff h.1).2 ⟨G, hy⟩)
    · filter_upwards [(isClosed_lines hP).isOpen_compl.mem_nhds hxl] with y hy h using hy h.1)
  let p (S : Set P.Space) : Prop := ∀ f : P.Space → Q.Space, Continuous f → Injective f →
    (∀ x ∈ P.lines, Q.support (f x).1 = Q.support (g x).1) →
    ∃ (C : Set P.Space) (T : SupportedIsotopy P.Space C), IsClosed C ∧ C ⊆ Fᶜ ∧
      (∀ t x, P.support (T.slice t x).1 = P.support x.1) ∧
      (∀ x ∈ P.lines, Q.support (f (T.slice 1 x)).1 = Q.support (f x).1) ∧
      ∀ x ∈ P.lines, (IsPLOnAt f P.lines x ∨ x ∈ S) →
        IsPLOnAt (fun x => f (T.slice 1 x)) P.lines x
  suffices h : p B by
    obtain ⟨C, T, hC, hCF, hT, -, h⟩ := h g hgc hgi fun _ _ => rfl
    exact ⟨Cᶜ, Manifold3.SmoothUniqueness.supportedIsotopyMono T (compl_compl C).ge,
      hC.isOpen_compl, subset_compl_comm.1 hCF, hT,
      fun x hx => h x hx (or_iff_not_imp_left.2 fun h' => ⟨hx, h'⟩)⟩
  refine hB.isCompact.induction_on ?_ ?_ ?_ ?_
  · exact fun f _ _ _ => ⟨∅, .refl, isClosed_empty, empty_subset _, fun _ _ => rfl,
      fun _ _ => rfl, fun x _ h => h.resolve_right (notMem_empty x)⟩
  · intro S S' hS h f hf hfi hfs
    obtain ⟨C, T, hC, hCF, hT, hTs, h⟩ := h f hf hfi hfs
    exact ⟨C, T, hC, hCF, hT, hTs, fun x hx h' => h x hx (h'.imp_right (@hS x))⟩
  · intro S S' h h' f hf hfi hfs
    obtain ⟨C, T, hC, hCF, hT, hTs, h⟩ := h f hf hfi hfs
    obtain ⟨C', T', hC', hCF', hT', hTs', h'⟩ := h' (fun x => f (T.slice 1 x))
      (hf.comp (T.slice 1).continuous) (hfi.comp (T.slice 1).injective)
      fun x hx => (hTs x hx).trans (hfs x hx)
    let T₁ := (Manifold3.SmoothUniqueness.supportedIsotopyMono T' (P := C ∪ C')
      subset_union_right).trans (Manifold3.SmoothUniqueness.supportedIsotopyMono T
        subset_union_left)
    have hT₁ (t x) : T₁.slice t x = T.slice t (T'.slice t x) := SupportedIsotopy.trans_slice ..
    refine ⟨C ∪ C', T₁, hC.union hC', union_subset hCF hCF', fun t x => ?_, fun x hx => ?_,
      fun x hx hx' => ?_⟩
    · rw [hT₁, hT, hT']
    · rw [hT₁, hTs' x hx, hTs x hx]
    · simp only [hT₁]
      refine h' x hx ?_
      rcases hx' with hx' | hx' | hx'
      exacts [.inl (h x hx (.inl hx')), .inl (h x hx (.inr hx')), .inr hx']
  · rintro x ⟨hx, hgx⟩
    have hxF : x ∉ F := fun h => hgx (hgF x h)
    have key {R : StratifiedComplex L c} {y : R.Space} (hy : y ∈ R.lines)
        (h1 : (R.support y.1).card ≠ 1) : ∃ a b, a ≠ b ∧ R.support y.1 = {a, b} :=
      Finset.card_eq_two.1 (by
        have := card_support_le_of_mem_lines hy
        have := Finset.card_pos.2 (nonempty_of_mem_faces y.2.2.2.1)
        omega)
    obtain ⟨a, b, hab, hxs⟩ := key hx fun h => hxF (hv x hx (.inl h))
    obtain ⟨a', b', hab', hgs⟩ := key (hgl hx) fun h => hxF (hv x hx (.inr h))
    have hab₁ : {a, b} ∈ P.faces := hxs ▸ x.2.2.2.1
    have hl (u : ℝ) (h0 : 0 < u) (h1 : u < 1) : edgePoint hab hab₁ u ∈ P.lines := by
      obtain ⟨l, hl, hl1⟩ := hx
      exact ⟨l, by rwa [labelAt, support_edgePoint h0 h1, ← hxs], hl1⟩
    have hxa : x.1 a ≠ 0 := (ne_zero_iff_mem_support x a).2 (by simp [hxs])
    have hxb : x.1 b ≠ 0 := (ne_zero_iff_mem_support x b).2 (by simp [hxs])
    have hxab : x.1 a + x.1 b = 1 := (add_eq_one_iff x.2 hab).2 hxs.le
    have ha0 := (x.2.1 a).lt_of_ne' hxa
    have hb0 := (x.2.1 b).lt_of_ne' hxb
    let u₀ : I := ⟨x.1 b, hb0.le, by linarith⟩
    have hu₀ : edgePoint hab hab₁ u₀ = x := (eq_edgePoint x hxs.le).symm
    have hγ : Continuous fun u : I => edgePoint hab hab₁ u :=
      continuous_edgePoint.comp continuous_subtype_val
    have hγ' (v : ℕ) : Continuous fun u : I => (g (edgePoint hab hab₁ u)).1 v :=
      (continuous_apply v).comp (continuous_subtype_val.comp (hgc.comp hγ))
    have hN : {u : I | edgePoint hab hab₁ u ∈ Fᶜ ∧ (g (edgePoint hab hab₁ u)).1 a' ≠ 0 ∧
        (g (edgePoint hab hab₁ u)).1 b' ≠ 0} ∈ 𝓝 u₀ := by
      filter_upwards [hγ.continuousAt.eventually_mem (hF.isOpen_compl.mem_nhds (hu₀.symm ▸ hxF)),
        (hγ' a').continuousAt.eventually_ne (by
          rw [hu₀]; exact (ne_zero_iff_mem_support _ a').2 (by simp [hgs])),
        (hγ' b').continuousAt.eventually_ne (by
          rw [hu₀]; exact (ne_zero_iff_mem_support _ b').2 (by simp [hgs]))] with u h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨⟨r, r'⟩, ⟨hr, hr'⟩, hrN⟩ := (nhds_basis_Ioo' (a := u₀) ⟨0, hb0⟩
      ⟨1, show x.1 b < 1 by linarith⟩).mem_iff.1 hN
    obtain ⟨s, hs, hs'⟩ := exists_between hr
    obtain ⟨t, ht, ht'⟩ := exists_between hr'
    have hst : Icc s t ⊆ Ioo r r' := Icc_subset_Ioo hs ht'
    refine ⟨{y | y.1 a ≠ 0 ∧ y.1 b ∈ Ioo (s : ℝ) t}, mem_nhdsWithin_of_mem_nhds ?_,
      fun f hf hfi hfs => ?_⟩
    · have hv' (v : ℕ) : Continuous fun y : P.Space => y.1 v :=
        (continuous_apply v).comp continuous_subtype_val
      filter_upwards [(hv' a).continuousAt.eventually_ne hxa,
        (hv' b).continuousAt.eventually_mem (Ioo_mem_nhds hs' ht)] with y h1 h2 using ⟨h1, h2⟩
    · have h0 : 0 < s := bot_le.trans_lt hs
      have h1 : t < 1 := ht'.trans_le le_top
      refine exists_isotopy_isPLOnAt_arc hf hfi hab hab₁ h0 (hs'.trans ht) h1 hab' (fun u hu => ?_)
        hF.isOpen_compl fun u hu => (hrN (hst hu)).1
      have hul := hl u (h0.trans_le hu.1) (hu.2.trans_lt h1)
      exact (hfs _ hul).trans (support_eq_of_mem_lines hab' (hgl hul) (hrN (hst hu)).2.1
        (hrN (hst hu)).2.2)

end DefectTQFT.StratifiedComplex
