import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Vertices

lemma face_circ {t : Finset (Fin (2 + 1) →₀ ℝ)} (ht : t ∈ (stdSimplexBoundary 2).faces) :
    ∃ j : Fin (2 + 1), ∀ y ∈ convexHull ℝ (t : Set (Fin (2 + 1) →₀ ℝ)),
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ y j = 0 := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := ht
  obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
    by_contra h; push Not at h; exact hs2 (Finset.eq_univ_iff_forall.2 h)
  refine ⟨j, fun y hy => ?_⟩
  refine convexHull_min (t := {y : Fin (2 + 1) →₀ ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 ∧ y j = 0})
    ?_ ?_ hy
  · intro z hz
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Finsupp.single_apply]; split_ifs <;> norm_num
    · simp [Finsupp.single_apply]
    · rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hj hk
  · intro a ha b hb p q hp hq hpq
    refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [ha.1 i, hb.1 i]
    · simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, ha.2.1, hb.2.1]; linarith
    · simp [ha.2.2, hb.2.2]

lemma circ_coord (x : stdPLCircle) : (∀ i, 0 ≤ (x : Fin (2 + 1) →₀ ℝ) i) ∧
    ∑ i, (x : Fin (2 + 1) →₀ ℝ) i = 1 ∧ ∃ j, (x : Fin (2 + 1) →₀ ℝ) j = 0 := by
  obtain ⟨t, ht, hx⟩ := mem_space_iff.1 x.2
  obtain ⟨j, hj⟩ := face_circ ht
  exact ⟨(hj _ hx).1, (hj _ hx).2.1, j, (hj _ hx).2.2⟩

lemma triEmb_ne (x : stdPLCircle) : triEmb x ≠ 0 := by
  obtain ⟨h0, h1, j, hj⟩ := circ_coord x
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3) with hω
  have hω3 : ω ^ 3 = 1 := by
    rw [hω, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2; push_cast; ring
  have him : ω.im = Real.sin (2 * Real.pi / 3) := by
    rw [hω, Complex.exp_im]
    have : (2 * Real.pi * Complex.I / 3).re = 0 := by simp
    have h2 : (2 * Real.pi * Complex.I / 3).im = 2 * Real.pi / 3 := by simp
    rw [this, h2, Real.exp_zero, one_mul]
  have hpos : 0 < ω.im := by
    rw [him]; apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    have hne : ω - 1 ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; linarith
    have : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by ring_nf; rw [hω3]; ring
    exact (mul_eq_zero.1 this).resolve_left hne
  set c := (x : Fin (2 + 1) →₀ ℝ)
  have hT : triEmb x = ((c 0 - c 2 : ℝ) : ℂ) + ((c 1 - c 2 : ℝ) : ℂ) * ω := by
    have hexp : ∀ k : Fin (2 + 1),
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / 3) = ω ^ (k : ℕ) := by
      intro k; rw [hω, ← Complex.exp_nat_mul]; congr 1; ring
    simp only [triEmb, hexp, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    have : ω ^ 2 = -1 - ω := by linear_combination hsum
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rw [this]; push_cast; ring
  intro h
  rw [hT] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
    zero_mul, add_zero, Complex.zero_im] at hi
  have h12 : c 1 = c 2 := by
    rcases mul_eq_zero.1 hi with h' | h'
    · linarith
    · linarith
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
    Complex.zero_re, h12, sub_self] at hr
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h1
  fin_cases j <;> simp at hj <;> simp_all; linarith

def lc (t : ℝ) : Fin (2 + 1) →₀ ℝ :=
  if t ≤ 1 / 4 then AffineMap.lineMap (Finsupp.single 0 1) (Finsupp.single 1 1) (4 * t)
  else if t ≤ 1 / 2 then AffineMap.lineMap (Finsupp.single 1 1) (Finsupp.single 2 1) (4 * t - 1)
  else AffineMap.lineMap (Finsupp.single 2 1) (Finsupp.single 0 1) (2 * t - 1)

lemma stdLoop_val (t : unitInterval) : ((stdLoop t : stdPLCircle) : Fin (2 + 1) →₀ ℝ) = lc t := by
  simp only [stdLoop, Path.trans_apply, lc]
  split_ifs <;> first | rfl | (exfalso; linarith) | skip
  all_goals (show AffineMap.lineMap _ _ _ = _; congr 1; ring)

lemma loop_inj (s t : unitInterval) (h : stdLoop s = stdLoop t) (hst : (s : ℝ) < t) :
    (s : ℝ) = 0 ∧ (t : ℝ) = 1 := by
  have h' := congrArg Subtype.val h
  rw [stdLoop_val, stdLoop_val] at h'
  have h0 := DFunLike.congr_fun h' 0
  have h1 := DFunLike.congr_fun h' 1
  have h2 := DFunLike.congr_fun h' 2
  have := s.2.1; have := t.2.2
  simp only [lc] at h0 h1 h2
  split_ifs at h0 h1 h2 <;>
    simp [AffineMap.lineMap_apply_module] at h0 h1 h2 <;>
    constructor <;> linarith

lemma loop_surj (q : stdPLCircle) : ∃ t : unitInterval, stdLoop t = q := by
  obtain ⟨h0, h1, j, hj⟩ := circ_coord q
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two] at h1
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  set c := (q : Fin (2 + 1) →₀ ℝ) with hc
  fin_cases j <;> simp at hj
  · refine ⟨⟨1 / 4 + c 2 / 4, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    rw [stdLoop_val, ← hc]
    ext i; fin_cases i <;> simp only [lc] <;> split_ifs <;>
      simp [AffineMap.lineMap_apply_module] <;> linarith
  · refine ⟨⟨1 / 2 + c 0 / 2, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    rw [stdLoop_val, ← hc]
    ext i; fin_cases i <;> simp only [lc] <;> split_ifs <;>
      simp [AffineMap.lineMap_apply_module] <;> linarith
  · refine ⟨⟨c 1 / 4, ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    rw [stdLoop_val, ← hc]
    ext i; fin_cases i <;> simp only [lc] <;> split_ifs <;>
      simp [AffineMap.lineMap_apply_module] <;> linarith

lemma loop_ext (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : stdLoop.extend r = stdLoop ⟨r, hr⟩ :=
  Path.extend_apply _ hr

lemma circ_compl_preconn (p : stdPLCircle) : _root_.IsPreconnected ({p}ᶜ : Set stdPLCircle) := by
  obtain ⟨t₀, rfl⟩ := loop_surj p
  have hE := stdLoop.continuous_extend.continuousOn (s := univ)
  by_cases ht : 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1
  · have heq : ({stdLoop t₀}ᶜ : Set stdPLCircle) =
        stdLoop.extend '' Ioc (t₀ : ℝ) 1 ∪ stdLoop.extend '' Ico 0 (t₀ : ℝ) := by
      ext q
      constructor
      · intro hq
        obtain ⟨s, rfl⟩ := loop_surj q
        rcases lt_trichotomy (s : ℝ) t₀ with h | h | h
        · exact Or.inr ⟨s, ⟨s.2.1, h⟩, by rw [loop_ext _ s.2]⟩
        · exact (hq (by rw [Subtype.ext h]; rfl)).elim
        · exact Or.inl ⟨s, ⟨h, s.2.2⟩, by rw [loop_ext _ s.2]⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) h
        · have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1, t₀.2.1], hr.2⟩
          rw [loop_ext _ hr'] at h
          linarith [(loop_inj t₀ ⟨r, hr'⟩ h.symm hr.1).1]
        · have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, by linarith [hr.2, t₀.2.2]⟩
          rw [loop_ext _ hr'] at h
          linarith [(loop_inj ⟨r, hr'⟩ t₀ h hr.2).2]
    rw [heq]
    refine IsPreconnected.union (stdLoop.extend 1) ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩
      ⟨0, ⟨le_rfl, ht.1⟩, by simp⟩ (isPreconnected_Ioc.image _ (hE.mono (subset_univ _)))
      (isPreconnected_Ico.image _ (hE.mono (subset_univ _)))
  · have hv : stdLoop t₀ = vtx 0 := by
      rcases not_and_or.1 ht with h | h
      · rw [show t₀ = 0 from Subtype.ext (le_antisymm (not_lt.1 h) t₀.2.1)]; exact stdLoop.source
      · rw [show t₀ = 1 from Subtype.ext (le_antisymm t₀.2.2 (not_lt.1 h))]; exact stdLoop.target
    have heq : ({stdLoop t₀}ᶜ : Set stdPLCircle) = stdLoop.extend '' Ioo 0 1 := by
      ext q
      constructor
      · intro hq
        obtain ⟨s, rfl⟩ := loop_surj q
        refine ⟨s, ⟨lt_of_le_of_ne s.2.1 fun h => hq ?_, lt_of_le_of_ne s.2.2 fun h => hq ?_⟩,
          by rw [loop_ext _ s.2]⟩
        · rw [hv, show s = 0 from Subtype.ext h.symm]; exact stdLoop.source
        · rw [hv, show s = 1 from Subtype.ext h]; exact stdLoop.target
      · rintro ⟨r, hr, rfl⟩ h
        have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le⟩
        rw [loop_ext _ hr', hv] at h
        have h0 : stdLoop ⟨r, hr'⟩ = stdLoop 0 := by rw [h, stdLoop.source]
        linarith [(loop_inj 0 ⟨r, hr'⟩ h0.symm hr.1).2, hr.2]
    rw [heq]
    exact isPreconnected_Ioo.image _ (hE.mono (subset_univ _))

variable {N : ℕ}

lemma space_compact (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hK : K.faces.Finite) :
    IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

def circHom (hp : PLCont) (hc : CircTop) {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    (ψ₀ : PLEquiv K (stdSimplexBoundary 2)) : K.space ≃ₜ stdPLCircle :=
  haveI := isCompact_iff_compactSpace.1 (space_compact K ψ₀.isPLMap_toFun.1)
  haveI := hc.2.1
  (show Continuous ψ₀.toEquiv from continuous_induced_rng.2 (continuous_pi fun j =>
    hp N (2 + 1) K _ ψ₀.isPLMap_toFun j)).homeoOfEquivCompactToT2

lemma circHom_apply (hp : PLCont) (hc : CircTop)
    {K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))} (ψ₀ : PLEquiv K (stdSimplexBoundary 2))
    (x : K.space) : circHom hp hc ψ₀ x = ψ₀.toEquiv x := rfl

lemma not_preconn [DecidableEq (EuclideanSpace ℝ (Fin N))]
    (L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))) (hfin : L.faces.Finite)
    {w a : EuclideanSpace ℝ (Fin N)} (hwa : ({w, a} : Finset _) ∈ L.faces) (hne : w ≠ a)
    (huniq : ∀ t ∈ L.faces, w ∈ t → t ⊆ {w, a}) :
    ∃ x₀ : L.space, ¬ _root_.IsPreconnected ({x₀}ᶜ : Set L.space) := by
  set seg := AffineMap.lineMap (k := ℝ) w a with hseg
  have hinj : Function.Injective seg := AffineMap.lineMap_injective ℝ hne
  have hpair : convexHull ℝ ((({w, a} : Finset _) : Set (EuclideanSpace ℝ (Fin N)))) =
      seg '' Icc 0 1 := by
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, seg r ∈ L.space := fun r hr =>
    mem_space_iff.2 ⟨{w, a}, hwa, by rw [hpair]; exact ⟨r, hr, rfl⟩⟩
  have hcs : Continuous seg := AffineMap.lineMap_continuous
  set T1 := seg '' Icc 0 (1 / 2)
  set T2 := (⋃ t ∈ {t | t ∈ L.faces ∧ w ∉ t}, convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))))
    ∪ seg '' Icc (1 / 2) 1
  have hT1 : IsClosed T1 := (isCompact_Icc.image hcs).isClosed
  have hT2 : IsClosed T2 := (((hfin.subset fun t ht => ht.1).isCompact_biUnion
    fun s _ => s.finite_toSet.isCompact_convexHull ℝ).union (isCompact_Icc.image hcs)).isClosed
  refine ⟨⟨seg (1 / 2), hmem _ ⟨by norm_num, by norm_num⟩⟩, fun h => ?_⟩
  refine (fun key => ?_) (isPreconnected_closed_iff.1 h (Subtype.val ⁻¹' T1)
    (Subtype.val ⁻¹' T2) (hT1.preimage continuous_subtype_val)
    (hT2.preimage continuous_subtype_val) ?_ ?_ ?_)
  · obtain ⟨y, hy0, hy1, hy2⟩ := key
    obtain ⟨r, hr, hry⟩ := hy1
    have hr2 : r ≠ 1 / 2 := by
      rintro rfl; exact hy0 (Subtype.ext hry.symm)
    rcases hy2 with hy2 | ⟨r', hr', hry'⟩
    · simp only [mem_iUnion, mem_ofPred_eq] at hy2
      obtain ⟨t, ⟨ht, hwt⟩, hyt⟩ := hy2
      have hyp : (y : EuclideanSpace ℝ (Fin N)) ∈
          convexHull ℝ ((({w, a} : Finset _) : Set (EuclideanSpace ℝ (Fin N)))) := by
        rw [hpair, ← hry]; exact ⟨r, ⟨hr.1, by linarith [hr.2]⟩, rfl⟩
      have := L.inter_subset_convexHull hwa ht ⟨hyp, hyt⟩
      have hsub : ((({w, a} : Finset _) : Set (EuclideanSpace ℝ (Fin N))) ∩ ↑t) ⊆ {a} := by
        intro z hz
        simp only [Finset.coe_pair, mem_inter_iff, mem_insert_iff,
          mem_singleton_iff, Finset.mem_coe] at hz
        rcases hz with ⟨rfl | rfl, hz⟩
        · exact (hwt hz).elim
        · rfl
      have := convexHull_mono hsub this
      rw [convexHull_singleton, mem_singleton_iff, ← hry] at this
      have := hinj (this.trans (AffineMap.lineMap_apply_one w a).symm)
      linarith [hr.2]
    · have := hinj (hry'.trans hry.symm)
      exact hr2 (le_antisymm hr.2 (this ▸ hr'.1))
  · rintro y -
    obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 y.2
    by_cases hwt : w ∈ t
    · have := convexHull_mono (Finset.coe_subset.2 (huniq t ht hwt)) hyt
      rw [hpair] at this
      obtain ⟨r, hr, hry⟩ := this
      rcases le_total r (1 / 2) with h' | h'
      · exact Or.inl ⟨r, ⟨hr.1, h'⟩, hry⟩
      · exact Or.inr (Or.inr ⟨r, ⟨h', hr.2⟩, hry⟩)
    · exact Or.inr (Or.inl (mem_biUnion ⟨ht, hwt⟩ hyt))
  · have hw : w ∈ L.space := by simpa [hseg] using hmem 0 ⟨le_rfl, zero_le_one⟩
    refine ⟨⟨w, hw⟩, fun h' => ?_, ⟨0, ⟨le_rfl, by norm_num⟩, by simp [hseg]⟩⟩
    have h'' := congrArg Subtype.val (mem_singleton_iff.1 h')
    have : seg 0 = seg (1 / 2) := by simpa [hseg] using h''
    have := hinj this; norm_num at this
  · have ha : a ∈ L.space := by simpa [hseg] using hmem 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨⟨a, ha⟩, fun h' => ?_, Or.inr ⟨1, ⟨by norm_num, le_rfl⟩, by simp [hseg]⟩⟩
    have h'' := congrArg Subtype.val (mem_singleton_iff.1 h')
    have : seg 1 = seg (1 / 2) := by simpa [hseg] using h''
    have := hinj this; norm_num at this

lemma continuous_triEmb : Continuous triEmb :=
  continuous_finsetSum _ fun j _ => (Complex.continuous_ofReal.comp
    ((continuous_apply j).comp continuous_induced_dom)).mul continuous_const

open scoped Classical in
lemma notBd (h1 : ConeMap) (h2 : NotBdCrit) (h3 : PLCont) (h4 : CircTop) (Y : ExtendedSurface)
    (v : EuclideanSpace ℝ (Fin Y.pl.N)) (hv : v ∈ Y.pl.complex.vertices)
    (ψ₀ : PLEquiv (Y.pl.complex.link {v}) (stdSimplexBoundary 2)) (x : Y.pl.complex.space)
    (hx : (x : EuclideanSpace ℝ (Fin Y.pl.N)) = v) : ¬ Bd x := by
  set H := circHom h3 h4 ψ₀
  obtain ⟨St, Ψ, hSt, hΨ, hrep, hex⟩ :=
    h1 Y v hv (fun l => triEmb (H l)) (continuous_triEmb.comp H.continuous)
  obtain ⟨y₀, hy₀St, hy₀eq, hΨy₀⟩ := hex (H.symm (vtx 0)) 0 le_rfl zero_lt_one
  have hy₀x : y₀ = x := Subtype.ext (by rw [hy₀eq, hx]; simp)
  subst hy₀x
  have hΨx : Ψ y₀ = 0 := by rw [hΨy₀]; simp
  refine h2 Y.pl.complex.space y₀ St Ψ hSt hy₀St hΨ (fun y hy => ⟨fun h0 => ?_, ?_⟩) ?_
  · obtain ⟨l, s, hs0, hs1, hyeq⟩ := hrep y hy
    obtain ⟨y', -, hy'eq, hΨy'⟩ := hex l s hs0 hs1
    have : y' = y := Subtype.ext (hy'eq.trans hyeq.symm)
    rw [this, h0] at hΨy'
    have hs : s = 0 := by
      rcases mul_eq_zero.1 hΨy'.symm with h | h
      · exact_mod_cast h
      · exact (triEmb_ne _ h).elim
    exact Subtype.ext (by rw [hyeq, hx, hs]; simp)
  · rintro rfl; exact hΨx
  intro N' hN'
  set ℓ : unitInterval → EuclideanSpace ℝ (Fin Y.pl.N) := fun t => (H.symm (stdLoop t) : _)
  have hℓ : Continuous ℓ :=
    continuous_subtype_val.comp (H.symm.continuous.comp stdLoop.continuous)
  obtain ⟨M, hM⟩ := (isCompact_range ((hℓ.sub continuous_const).norm)).bddAbove
  have hM' : ∀ t, ‖ℓ t - v‖ ≤ max M 0 + 1 := fun t =>
    (hM ⟨t, rfl⟩).trans (by linarith [le_max_left M 0])
  have hMpos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN'
  set ε := min (1 / 2) (δ / (2 * (max M 0 + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεM : ε * (max M 0 + 1) ≤ δ / 2 := by
    have := min_le_right (1 / 2 : ℝ) (δ / (2 * (max M 0 + 1)))
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have hP : ∀ t, ∃ y ∈ St, (y : EuclideanSpace ℝ (Fin Y.pl.N)) = (1 - ε) • v + ε • ℓ t ∧
      Ψ y = ε * triEmb (H (H.symm (stdLoop t))) := fun t => hex _ ε hε0.le hε1
  choose yf hyS hyeq hyΨ using hP
  have hcont : Continuous yf := continuous_induced_rng.2 (by
    have : (fun t => (yf t : EuclideanSpace ℝ (Fin Y.pl.N))) = fun t => (1 - ε) • v + ε • ℓ t :=
      funext hyeq
    simp only [Function.comp_def]
    rw [this]; exact continuous_const.add (hℓ.const_smul ε))
  have hend : yf 1 = yf 0 := Subtype.ext (by
    rw [hyeq, hyeq]; simp only [ℓ, stdLoop.source, stdLoop.target])
  refine ⟨yf 0, ⟨⟨yf, hcont⟩, rfl, hend⟩, ε, hε0, ?_, fun t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨hball ?_, hyS t⟩
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖(yf t : EuclideanSpace ℝ (Fin Y.pl.N)) - y₀‖ < δ
    rw [hyeq, hx, show (1 - ε) • v + ε • ℓ t - v = ε • (ℓ t - v) by module, norm_smul,
      Real.norm_of_nonneg hε0.le]
    have := mul_le_mul_of_nonneg_left (hM' t) hε0.le
    linarith
  · change Ψ (yf t) = _
    rw [hyΨ, H.apply_symm_apply]

open scoped Classical in
lemma notBdry (h3 : PLCont) (h4 : CircTop) (Y : ExtendedSurface)
    (v : EuclideanSpace ℝ (Fin Y.pl.N)) (hv : v ∈ Y.pl.complex.vertices)
    (ψ₀ : PLEquiv (Y.pl.complex.link {v}) (stdSimplexBoundary 2)) :
    v ∉ (Y.pl.complex.boundary 2).space := by
  intro hvb
  set K := Y.pl.complex
  obtain ⟨t, ⟨-, u, huK, htu, hu2, w₀, ⟨hw₀K, huw₀, hw₀3⟩, huniq⟩, hvt⟩ := mem_space_iff.1 hvb
  have hvu : v ∈ u := by
    by_contra hvu
    have := K.inter_subset_convexHull hv huK
      ⟨by simp, convexHull_mono (Finset.coe_subset.2 htu) hvt⟩
    rw [← Finset.coe_inter, Finset.singleton_inter_of_notMem hvu] at this
    simp at this
  obtain ⟨w, hwv, rfl⟩ : ∃ w, w ≠ v ∧ u = {v, w} := by
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hu2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvu
    rcases hvu with rfl | rfl
    · exact ⟨q, hpq.symm, rfl⟩
    · exact ⟨p, hpq, Finset.pair_comm _ _⟩
  obtain ⟨a, haw₀, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({v, w} : Finset _).card < w₀.card by rw [hu2, hw₀3]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have hw₀ : w₀ = {v, w, a} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact huw₀ (by simp)
      · exact huw₀ (by simp)
      · exact haw₀
    · rw [hw₀3, Finset.card_insert_of_notMem (by simp [hwv.symm, Ne.symm ha.1]),
        Finset.card_pair (Ne.symm ha.2)]
  have hL : ({w, a} : Finset _) ∈ (K.link {v}).faces := by
    refine ⟨K.down_closed hw₀K (by rw [hw₀]; intro z; simp; tauto) (by simp), ?_, ?_⟩
    · simp [hwv.symm, Ne.symm ha.1]
    · exact K.down_closed hw₀K (by rw [hw₀]; intro z; simp; tauto) (by simp)
  have huL : ∀ t ∈ (K.link {v}).faces, w ∈ t → t ⊆ {w, a} := by
    rintro t ⟨htK, hdisj, hunion⟩ hwt b hbt
    by_contra hb
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    have hbv : b ≠ v := by
      rintro rfl; exact Finset.disjoint_left.1 hdisj (Finset.mem_singleton_self _) hbt
    have hT : ({v, w, b} : Finset _) ∈ K.faces := K.down_closed hunion
      (by intro z; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; aesop)
      (by simp)
    have hT3 : ({v, w, b} : Finset _).card = 2 + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hwv.symm, Ne.symm hbv]),
        Finset.card_pair (Ne.symm hb.1)]
    have := huniq _ ⟨hT, by intro z; simp; tauto, hT3⟩
    have hb' : b ∈ w₀ := by rw [← this]; simp
    rw [hw₀] at hb'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
    rcases hb' with h | h | h
    · exact hbv h
    · exact hb.1 h
    · exact hb.2 h
  obtain ⟨x₀, hx₀⟩ := not_preconn (K.link {v}) ψ₀.isPLMap_toFun.1 hL (Ne.symm ha.2) huL
  set H := circHom h3 h4 ψ₀
  apply hx₀
  have : ({x₀}ᶜ : Set (K.link {v}).space) = H.symm '' {H x₀}ᶜ := by
    rw [H.symm.image_compl, image_singleton, H.symm_apply_apply]
  rw [this]
  exact (circ_compl_preconn _).image _ H.symm.continuous.continuousOn

end Vertices

namespace Vertices
open scoped Classical in
theorem bdVtxS (h1 : ConeMap) (h2 : NotBdCrit) (h3 : PLCont) (h4 : CircTop) : BdVtxS := by
  intro Y v hv hsph x hx
  obtain ⟨ψ₀⟩ := hsph
  exact ⟨notBd h1 h2 h3 h4 Y v hv ψ₀ x hx, notBdry h3 h4 Y v hv ψ₀⟩

end Vertices

namespace Vertices

lemma std1_mem {x : Fin (1 + 1) →₀ ℝ} (hx : x ∈ (stdSimplex 1).space) :
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  have hconv : Convex ℝ {y : Fin (1 + 1) →₀ ℝ | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 = 1} := by
    intro a ha b hb p q hp hq hpq
    simp only [mem_ofPred_eq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at *
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  refine convexHull_min ?_ hconv hxs
  obtain ⟨t, -, rfl⟩ := hs
  intro y hy
  simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hy
  obtain ⟨i, -, rfl⟩ := hy
  fin_cases i <;> simp

lemma std1_of {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Finsupp.single 0 a + Finsupp.single 1 b ∈ (stdSimplex 1).space := by
  rw [mem_space_iff]
  refine ⟨(Finset.univ : Finset (Fin (1 + 1))).image fun i => Finsupp.single i (1 : ℝ),
    ⟨Finset.univ, Finset.univ_nonempty, rfl⟩, ?_⟩
  have h0 : Finsupp.single (0 : Fin (1 + 1)) (1 : ℝ) ∈ convexHull ℝ
      (((Finset.univ : Finset (Fin (1 + 1))).image fun i => Finsupp.single i (1 : ℝ) :
        Finset _) : Set (Fin (1 + 1) →₀ ℝ)) := subset_convexHull ℝ _ (by simp)
  have h1 : Finsupp.single (1 : Fin (1 + 1)) (1 : ℝ) ∈ convexHull ℝ
      (((Finset.univ : Finset (Fin (1 + 1))).image fun i => Finsupp.single i (1 : ℝ) :
        Finset _) : Set (Fin (1 + 1) →₀ ℝ)) := subset_convexHull ℝ _ (by simp)
  have := convex_convexHull ℝ _ h0 h1 ha hb hab
  simpa [Finsupp.smul_single] using this

def T : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

lemma convex_T : Convex ℝ T := by
  intro a ha b hb p q hp hq hpq
  simp only [T, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at *
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma interior_T : (interior T).Nonempty := by
  refine ⟨⟨1 / 4, 1 / 4⟩, mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset
    (IsOpen.mem_nhds (s := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}) ?_ ?_) ?_)⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im :
        Continuous fun z : ℂ => z.re + z.im) continuous_const))
  · simp only [mem_ofPred_eq]; norm_num
  · intro z hz; exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

lemma not_interior {z : ℂ} (hz : z.im = 0) : z ∉ interior T := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
  have hm : z - (ε / 2 : ℝ) * Complex.I ∈ Metric.ball z ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have := (hb hm).2.1
  simp [hz] at this
  linarith

lemma bd_T (h4 : BdConvex) (p : T) (hp : (p : ℂ).im = 0) : Bd p :=
  h4 T convex_T interior_T p (not_interior hp)

lemma bd_of_chart (h3 : BdLocal) (h4 : BdConvex) {X : Type} [TopologicalSpace X]
    (St C : Set X) (Ψ : X → ℂ) (r : ℝ) (hSt : IsOpen St) (hΨ : ContinuousOn Ψ St)
    (hC : IsCompact C) (hCSt : C ⊆ St) (hSC : ∀ y ∈ St, (Ψ y).re + (Ψ y).im < r → y ∈ C)
    (hT : ∀ y ∈ St, Ψ y ∈ T) (hinj : InjOn Ψ St)
    (hsurj : ∀ z ∈ T, z.re + z.im < r → ∃ y ∈ St, Ψ y = z)
    (y : X) (hy : y ∈ St) (hyr : (Ψ y).re + (Ψ y).im < r) (hy0 : (Ψ y).im = 0) : Bd y := by
  have hre : Continuous fun z : ℂ => z.re + z.im :=
    Complex.continuous_re.add Complex.continuous_im
  set U : Set X := St ∩ Ψ ⁻¹' {z | z.re + z.im < r} with hUdef
  have hU : IsOpen U := hΨ.isOpen_inter_preimage hSt (isOpen_lt hre continuous_const)
  have hUC : U ⊆ C := fun u hu => hSC u hu.1 hu.2
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  let h : C → T := fun c => ⟨Ψ c, hT c (hCSt c.2)⟩
  have hh : Continuous h := (continuousOn_iff_continuous_domRestrict.1 (hΨ.mono hCSt)).subtype_mk _
  have hhi : Function.Injective h := fun a b hab =>
    Subtype.ext (hinj (hCSt a.2) (hCSt b.2) (congrArg Subtype.val hab))
  have hemb : IsEmbedding (h ∘ Set.inclusion hUC) :=
    (hh.isClosedEmbedding hhi).isEmbedding.comp (IsEmbedding.inclusion hUC)
  have hj : IsOpenEmbedding (h ∘ Set.inclusion hUC) := by
    refine ⟨hemb, ?_⟩
    have : range (h ∘ Set.inclusion hUC) = {z : T | (z : ℂ).re + (z : ℂ).im < r} := by
      ext z; constructor
      · rintro ⟨u, rfl⟩; exact u.2.2
      · intro hz
        obtain ⟨y', hy', hz'⟩ := hsurj z z.2 hz
        refine ⟨⟨y', hy', ?_⟩, Subtype.ext hz'⟩
        show (Ψ y').re + (Ψ y').im < r
        rw [hz']; exact hz
    rw [this]
    exact isOpen_lt (hre.comp continuous_subtype_val) continuous_const
  have hyU : y ∈ U := ⟨hy, hyr⟩
  exact (h3 U X Subtype.val hU.isOpenEmbedding_subtypeVal ⟨y, hyU⟩).2
    ((h3 U T _ hj ⟨y, hyU⟩).1 (bd_T h4 _ hy0))

section Psi
variable {E : Type} [AddCommGroup E] [Module ℝ E] {L : SimplicialComplex ℝ E}

def psi (ψ₀ : PLEquiv L (stdSimplex 1)) (l : L.space) : ℂ :=
  (((ψ₀.toEquiv l : Fin (1 + 1) →₀ ℝ) 0 : ℝ) : ℂ) +
    (((ψ₀.toEquiv l : Fin (1 + 1) →₀ ℝ) 1 : ℝ) : ℂ) * Complex.I

lemma psi_re (ψ₀ : PLEquiv L (stdSimplex 1)) (l : L.space) :
    (psi ψ₀ l).re = (ψ₀.toEquiv l : Fin (1 + 1) →₀ ℝ) 0 := by simp [psi]

lemma psi_im (ψ₀ : PLEquiv L (stdSimplex 1)) (l : L.space) :
    (psi ψ₀ l).im = (ψ₀.toEquiv l : Fin (1 + 1) →₀ ℝ) 1 := by simp [psi]

lemma psi_prop (ψ₀ : PLEquiv L (stdSimplex 1)) (l : L.space) :
    0 ≤ (psi ψ₀ l).re ∧ 0 ≤ (psi ψ₀ l).im ∧ (psi ψ₀ l).re + (psi ψ₀ l).im = 1 := by
  rw [psi_re, psi_im]; exact std1_mem (ψ₀.toEquiv l).2

lemma psi_inj (ψ₀ : PLEquiv L (stdSimplex 1)) : Function.Injective (psi ψ₀) := by
  intro a b hab
  apply ψ₀.toEquiv.injective
  apply Subtype.ext
  ext i
  fin_cases i
  · have := congrArg Complex.re hab; simpa [psi_re] using this
  · have := congrArg Complex.im hab; simpa [psi_im] using this

lemma psi_surj (ψ₀ : PLEquiv L (stdSimplex 1)) (w : ℂ) (h0 : 0 ≤ w.re) (h1 : 0 ≤ w.im)
    (h : w.re + w.im = 1) : ∃ l, psi ψ₀ l = w := by
  refine ⟨ψ₀.toEquiv.symm ⟨_, std1_of h0 h1 h⟩, ?_⟩
  apply Complex.ext <;> simp [psi_re, psi_im]

end Psi

lemma psi_cont (h2 : PLCont) {N : ℕ} {L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    (ψ₀ : PLEquiv L (stdSimplex 1)) : Continuous (psi ψ₀) := by
  have h0 := h2 N (1 + 1) L (fun x => (ψ₀.toEquiv x : Fin (1 + 1) →₀ ℝ)) ψ₀.isPLMap_toFun 0
  have h1 := h2 N (1 + 1) L (fun x => (ψ₀.toEquiv x : Fin (1 + 1) →₀ ℝ)) ψ₀.isPLMap_toFun 1
  exact (Complex.continuous_ofReal.comp h0).add
    ((Complex.continuous_ofReal.comp h1).mul continuous_const)

lemma vtx_bdry {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (P : K.space → Prop)
    (hB : ∀ u ∈ K.faces, u.card = 2 ∨ u.card = 3 → ∀ x : K.space, (x : E) ∈ relInt u →
      P x → (x : E) ∈ (K.boundary 2).space)
    (h7 : ∀ u ∈ K.faces, u.card ≤ 3)
    (v : E) (y : K.space) (hBd : P y)
    (hyv : (y : E) ≠ v) (l : E)
    (hl : l ∈ (K.link {v}).space) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hy : (y : E) = (1 - s) • v + s • l) :
    v ∈ (K.boundary 2).space := by
  classical
  obtain ⟨t, ⟨htK, hdis, hw⟩, hlt⟩ := mem_space_iff.1 hl
  have hvt : v ∉ t := Finset.disjoint_singleton_left.1 hdis
  set w : Finset E := {v} ∪ t with hwdef
  have hyw : (y : E) ∈ convexHull ℝ (w : Set E) := by
    rw [hy]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [hwdef]))
      (convexHull_mono (by simp [hwdef]) hlt) (by linarith) hs0 (by ring)
  set S := w.powerset.filter (fun u : Finset E => (y : E) ∈ convexHull ℝ (u : Set E)) with hSdef
  have hSne : S.Nonempty := ⟨w, by simp [hSdef, hyw]⟩
  obtain ⟨u, huS, humin⟩ := S.exists_min_image Finset.card hSne
  simp only [hSdef, Finset.mem_filter, Finset.mem_powerset] at huS humin
  obtain ⟨huw, hyu⟩ := huS
  have hune : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; simp at hyu
  have huK : u ∈ K.faces := K.down_closed hw huw hune
  have hrel : ∀ t' : Finset E, t' ⊂ u → (y : E) ∉ convexHull ℝ (t' : Set E) := by
    intro t' ht' hyt'
    exact absurd (Finset.card_lt_card ht') (not_lt.2 (humin t' ⟨ht'.subset.trans huw, hyt'⟩))
  have hvu : v ∈ u := by
    by_contra hvu
    have hut : u ⊆ t := by
      intro p hp
      have := huw hp
      rw [hwdef, Finset.mem_union, Finset.mem_singleton] at this
      rcases this with rfl | h
      · exact absurd hp hvu
      · exact h
    have hyA : (y : E) ∈ affineSpan ℝ (t : Set E) :=
      convexHull_subset_affineSpan _ (convexHull_mono hut hyu)
    have hlA : l ∈ affineSpan ℝ (t : Set E) := convexHull_subset_affineSpan _ hlt
    have hvA : v ∈ affineSpan ℝ (t : Set E) := by
      have h1s : 1 - s ≠ 0 := by linarith
      have := AffineMap.lineMap_mem (1 / (1 - s)) hlA hyA
      convert this using 1
      rw [AffineMap.lineMap_apply_module, hy, smul_add, smul_smul, smul_smul,
        add_left_comm, ← add_smul]
      have e1 : 1 - 1 / (1 - s) + 1 / (1 - s) * s = 0 := by field_simp; ring
      have e2 : 1 / (1 - s) * (1 - s) = 1 := by field_simp
      rw [e1, e2, zero_smul, add_zero, one_smul]
    have hind := K.indep hw
    have himg : (Subtype.val '' {p : w | (p : E) ∈ t}) = (t : Set E) := by
      ext x
      simp only [mem_image, mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact hp
      · intro hx; exact ⟨⟨x, by simp [hwdef, hx]⟩, hx, rfl⟩
    have := (hind.mem_affineSpan_iff ⟨v, by simp [hwdef]⟩ {p : w | (p : E) ∈ t}).1
      (by rw [himg]; exact hvA)
    exact hvt this
  have hcard2 : 2 ≤ u.card := by
    by_contra hlt2
    have h1 : u.card = 1 := by have := hune.card_pos; omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.mem_singleton] at hvu
    subst hvu
    simp at hyu
    exact hyv hyu
  have hcard3 : u.card ≤ 3 := h7 u huK
  have hrelInt : (y : E) ∈ relInt u := ⟨hyu, hrel⟩
  have hyB : (y : E) ∈ (K.boundary 2).space := by
    exact hB u huK (by omega) y hrelInt hBd
  obtain ⟨t', ht', hyt'⟩ := mem_space_iff.1 hyB
  have hut' : u ⊆ t' := by
    by_contra hn
    have hss : u ∩ t' ⊂ u := Finset.ssubset_iff_subset_ne.2
      ⟨Finset.inter_subset_left, fun h => hn (by rw [← h]; exact Finset.inter_subset_right)⟩
    have := K.inter_subset_convexHull huK ht'.1 ⟨hyu, hyt'⟩
    exact hrel _ hss (by rwa [Finset.coe_inter])
  exact mem_space_iff.2 ⟨t', ht', subset_convexHull ℝ _ (hut' hvu)⟩

end Vertices

namespace Vertices
open scoped Classical in
theorem bdVtxB (h1 : ConeMap) (h2 : PLCont) (h3 : BdLocal) (h4 : BdConvex) (h5 : BdFace 2)
    (h6 : BdFace 3) (h7 : FaceCard) : BdVtxB := by
  intro Y v hv hball x hx
  obtain ⟨ψ₀⟩ := hball
  obtain ⟨St, Ψ, hSt, hΨ, hcov, hex⟩ := h1 Y v hv (psi ψ₀) (psi_cont h2 ψ₀)
  have hval : ∀ y ∈ St, ∀ (l : (Y.pl.complex.link {v}).space) (s : ℝ), 0 ≤ s → s < 1 →
      (y : EuclideanSpace ℝ (Fin Y.pl.N)) =
        (1 - s) • v + s • (l : EuclideanSpace ℝ (Fin Y.pl.N)) →
      Ψ y = s * psi ψ₀ l := by
    intro y hy l s hs0 hs1 he
    obtain ⟨y', -, he', hΨ'⟩ := hex l s hs0 hs1
    rw [show y = y' from Subtype.ext (he.trans he'.symm), hΨ']
  have hlev : ∀ y ∈ St, ∃ (l : (Y.pl.complex.link {v}).space) (s : ℝ), 0 ≤ s ∧ s < 1 ∧
      (y : EuclideanSpace ℝ (Fin Y.pl.N)) =
        (1 - s) • v + s • (l : EuclideanSpace ℝ (Fin Y.pl.N)) ∧
      Ψ y = s * psi ψ₀ l ∧ (Ψ y).re + (Ψ y).im = s := by
    intro y hy
    obtain ⟨l, s, hs0, hs1, he⟩ := hcov y hy
    have hv' := hval y hy l s hs0 hs1 he
    refine ⟨l, s, hs0, hs1, he, hv', ?_⟩
    obtain ⟨-, -, hp⟩ := psi_prop ψ₀ l
    rw [hv', Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add, hp, mul_one]
  have hT : ∀ y ∈ St, Ψ y ∈ T := by
    intro y hy
    obtain ⟨l, s, hs0, hs1, -, hv', hsum⟩ := hlev y hy
    obtain ⟨p0, p1, -⟩ := psi_prop ψ₀ l
    refine ⟨?_, ?_, by rw [hsum]; linarith⟩
    · rw [hv', Complex.re_ofReal_mul]; exact mul_nonneg hs0 p0
    · rw [hv', Complex.im_ofReal_mul]; exact mul_nonneg hs0 p1
  have hinj : InjOn Ψ St := by
    intro y1 hy1 y2 hy2 h
    obtain ⟨l1, s1, a1, b1, e1, v1, sum1⟩ := hlev y1 hy1
    obtain ⟨l2, s2, a2, b2, e2, v2, sum2⟩ := hlev y2 hy2
    have hs : s1 = s2 := by rw [← sum1, ← sum2, h]
    subst hs
    apply Subtype.ext
    rw [e1, e2]
    rcases eq_or_lt_of_le a1 with h0 | h0
    · subst h0; simp
    · have : psi ψ₀ l1 = psi ψ₀ l2 := by
        rw [v1, v2] at h
        exact mul_left_cancel₀ (by exact_mod_cast h0.ne') h
      rw [psi_inj ψ₀ this]
  obtain ⟨l₀, -⟩ := psi_surj ψ₀ 1 (by simp) (by simp) (by simp)
  have hsurj : ∀ z ∈ T, z.re + z.im < 1 / 2 → ∃ y ∈ St, Ψ y = z := by
    rintro z ⟨hz0, hz1, -⟩ hzr
    rcases eq_or_lt_of_le (add_nonneg hz0 hz1) with h0 | h0
    · obtain ⟨y, hy, -, hΨy⟩ := hex l₀ 0 le_rfl one_pos
      refine ⟨y, hy, ?_⟩
      rw [hΨy]
      apply Complex.ext <;> simp <;> linarith
    · obtain ⟨l, hl⟩ := psi_surj ψ₀ ⟨z.re / (z.re + z.im), z.im / (z.re + z.im)⟩
        (div_nonneg hz0 h0.le) (div_nonneg hz1 h0.le)
        (show z.re / (z.re + z.im) + z.im / (z.re + z.im) = 1 by
          rw [← add_div, div_self h0.ne'])
      obtain ⟨y, hy, -, hΨy⟩ := hex l (z.re + z.im) h0.le (by linarith)
      refine ⟨y, hy, ?_⟩
      rw [hΨy, hl]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp
  have hmem : ∀ (l : (Y.pl.complex.link {v}).space) (s : ℝ), 0 ≤ s → s < 1 →
      (1 - s) • v + s • (l : EuclideanSpace ℝ (Fin Y.pl.N)) ∈ Y.pl.complex.space := by
    intro l s a b
    obtain ⟨y, -, he, -⟩ := hex l s a b
    rw [← he]; exact y.2
  have hmemSt : ∀ (l : (Y.pl.complex.link {v}).space) (s : ℝ) (a : 0 ≤ s) (b : s < 1),
      (⟨_, hmem l s a b⟩ : Y.pl.complex.space) ∈ St := by
    intro l s a b
    obtain ⟨y, hy, he, -⟩ := hex l s a b
    have : (⟨_, hmem l s a b⟩ : Y.pl.complex.space) = y := Subtype.ext he.symm
    rw [this]; exact hy
  have hLc : IsCompact (Y.pl.complex.link {v}).space :=
    ψ₀.isPLMap_toFun.1.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  have : CompactSpace (Y.pl.complex.link {v}).space := isCompact_iff_compactSpace.1 hLc
  let F : (Y.pl.complex.link {v}).space × Icc (0 : ℝ) (1 / 2) → Y.pl.complex.space :=
    fun p => ⟨_, hmem p.1 p.2 p.2.2.1 (by linarith [p.2.2.2])⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    fun_prop
  have hCSt : range F ⊆ St := by
    rintro _ ⟨p, rfl⟩
    exact hmemSt p.1 p.2 p.2.2.1 (by linarith [p.2.2.2])
  have hSC : ∀ y ∈ St, (Ψ y).re + (Ψ y).im < 1 / 2 → y ∈ range F := by
    intro y hy hr
    obtain ⟨l, s, a, b, e, -, hsum⟩ := hlev y hy
    exact ⟨(l, ⟨s, a, by linarith⟩), Subtype.ext e.symm⟩
  have hbd := bd_of_chart h3 h4 St (range F) Ψ (1 / 2) hSt hΨ (isCompact_range hF)
    hCSt hSC hT hinj hsurj
  obtain ⟨y0, hy0, he0, hΨ0⟩ := hex l₀ 0 le_rfl one_pos
  have hxy : x = y0 := Subtype.ext (hx.trans (by rw [he0]; simp))
  subst hxy
  have hΨx : Ψ x = 0 := by rw [hΨ0]; simp
  refine ⟨hbd x hy0 (by rw [hΨx]; norm_num) (by rw [hΨx]; simp), ?_⟩
  obtain ⟨y1, hy1, hΨy1⟩ := hsurj (1 / 4 : ℂ) (by refine ⟨?_, ?_, ?_⟩ <;> norm_num)
    (by norm_num)
  have hBd1 := hbd y1 hy1 (by rw [hΨy1]; norm_num) (by rw [hΨy1]; norm_num)
  have hne : (y1 : EuclideanSpace ℝ (Fin Y.pl.N)) ≠ v := by
    intro h
    have : y1 = x := Subtype.ext (h.trans hx.symm)
    rw [this, hΨx] at hΨy1
    norm_num at hΨy1
  obtain ⟨l, s, a, b, e, -, -⟩ := hlev y1 hy1
  exact vtx_bdry Y.pl.complex Bd
    (fun u hu hc z hz hb => hc.elim (fun h => (h5 Y u hu h z hz).1 hb)
      (fun h => (h6 Y u hu h z hz).1 hb))
    (h7 Y) v y1 hBd1 hne l l.2 s a b e

end Vertices

end DijkgraafWitten
