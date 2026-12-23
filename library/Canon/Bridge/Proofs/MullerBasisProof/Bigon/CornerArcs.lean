/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Coordinates
import Canon.Bridge.Proofs.MullerBasisProof.HalfDisc.Arc
import Canon.Lemmas.Skein.TwoPunctures

/-!
# The arcs of the bigon

An arc of the half-plane without the origin with both ends on one edge is trivial, the surface
being simply connected.  An arc with ends on the two edges is not trivial, and it is a corner arc
at the origin: in the half-plane with the origin it cuts off a half-disc, and a shift of this
half-disc along its diameter puts the origin in its centre.

## Main statements

* `Skein.MullerBigon.re_neg_iff_of_isTrivialArc`: the ends of a trivial arc lie on one edge.
* `Skein.MullerBigon.isTrivialArc_of_re_neg_iff`: arcs with ends on one edge are trivial.
* `Skein.MullerBigon.isCornerCurveAt_incl`: arcs with ends on the two edges are corner arcs.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set

noncomputable section

namespace Skein.MullerBigon

open PuncturedHalfPlane

/-- The half-plane is Hausdorff. -/
theorem t2Space_halfPlane : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The half-plane is second countable. -/
theorem secondCountableTopology_halfPlane : SecondCountableTopology (EuclideanHalfSpace 2) :=
  inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The boundary points of a trivial arc lie on one edge. -/
theorem re_neg_iff_of_isTrivialArc {α : Set puncturedHalfPlane} (h : IsTrivialArc (𝓡∂ 2) α)
    {p q : puncturedHalfPlane} (hp : p ∈ α) (hq : q ∈ α)
    (hpb : p ∈ (𝓡∂ 2).boundary puncturedHalfPlane)
    (hqb : q ∈ (𝓡∂ 2).boundary puncturedHalfPlane) : (coord p).re < 0 ↔ (coord q).re < 0 := by
  obtain ⟨ψ, hc, -, hb, rfl⟩ := h
  obtain ⟨x, -, rfl⟩ := hp
  obtain ⟨y, -, rfl⟩ := hq
  have := PuncturedBoundary.val_one_mul_pos hc hb (x.1 1) (y.1 1)
  rw [show bd (x.1 1) = x from ext_val (by simp [bd, (hb x).1 hpb]) (by simp [bd]),
    show bd (y.1 1) = y from ext_val (by simp [bd, (hb y).1 hqb]) (by simp [bd])] at this
  rw [coord_re, coord_re, neg_lt_zero, neg_lt_zero]
  constructor <;> intro h <;> nlinarith

variable {γ : ℝ → puncturedHalfPlane}

/-- A continuous arc as a path. -/
theorem exists_path (hγ : ContinuousOn γ (Icc 0 1)) :
    ∃ P : Path (γ 0) (γ 1), (∀ t : I, P t = γ t) ∧ range P = γ '' Icc 0 1 := by
  refine ⟨⟨⟨fun t => γ t, continuousOn_iff_continuous_domRestrict.1 hγ⟩, by simp, by simp⟩,
    fun t => rfl, ?_⟩
  ext y
  exact ⟨fun ⟨t, ht⟩ => ⟨t, t.2, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩

/-- The edge with sign `ε`, parametrised by the exponential. -/
theorem exists_edge {ε : ℝ} (hε : ε ≠ 0) :
    ∃ β : ℝ → puncturedHalfPlane, Topology.IsEmbedding β ∧
      (∀ s, β s ∈ (𝓡∂ 2).boundary puncturedHalfPlane) ∧
      ∀ s, (β s).1.1 1 = ε * Real.exp s := by
  have hne : ∀ s, bd (ε * Real.exp s) ≠ 0 := fun s =>
    bd_ne_zero (mul_ne_zero hε (Real.exp_pos s).ne')
  have hc : Continuous fun s => incl (bd (ε * Real.exp s)) :=
    contMDiffOn_incl.continuousOn.comp_continuous
      (continuous_bd.comp (continuous_const.mul Real.continuous_exp)) hne
  have hb : ∀ s, incl (bd (ε * Real.exp s)) ∈ (𝓡∂ 2).boundary puncturedHalfPlane := fun s => by
    rw [incl_mem_boundary_iff (hne s), bd, pt_val_zero]
  have hval : ∀ s, (incl (bd (ε * Real.exp s))).1.1 1 = ε * Real.exp s := fun s => by
    rw [coe_incl (hne s), bd, pt_val_one]
  refine ⟨_, Topology.IsEmbedding.of_comp hc (continuous_val_one.comp continuous_subtype_val) ?_,
    hb, hval⟩
  change Topology.IsEmbedding fun s => (incl (bd (ε * Real.exp s))).1.1 1
  rw [funext hval]
  exact
    (Homeomorph.mulLeft₀ ε hε).isEmbedding.comp Real.isOpenEmbedding_exp.isEmbedding

/-- An arc with both ends on one edge is trivial. -/
theorem isTrivialArc_of_re_neg_iff (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1)
    (hside : (coord (γ 0)).re < 0 ↔ (coord (γ 1)).re < 0) :
    IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) := by
  have := t2Space_halfPlane
  have := secondCountableTopology_halfPlane
  have := contractibleSpace_puncturedHalfPlane
  obtain ⟨P, hP, hPr⟩ := exists_path hγ
  set a := (γ 0).1.1 1 with ha
  set b := (γ 1).1.1 1 with hb'
  have h0 := (hb 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)
  have h1 := (hb 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)
  have hab : 0 < a ↔ 0 < b := by simpa [coord_re, ha, hb'] using hside
  have ha0 : a ≠ 0 := val_one_ne_zero_of_mem_boundary h0
  have hb0 : b ≠ 0 := val_one_ne_zero_of_mem_boundary h1
  obtain ⟨ε, hε, hεa, hεb⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ 0 < ε * a ∧ 0 < ε * b := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · exact ⟨-1, by norm_num, by linarith, by
        linarith [lt_of_le_of_ne (not_lt.1 fun e => (h.trans (hab.2 e)).false) hb0]⟩
    · exact ⟨1, one_ne_zero, by linarith, by linarith [hab.1 h]⟩
  obtain ⟨β, hβ, hβb, hβ1⟩ := exists_edge hε
  have hend : ∀ t, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane → 0 < ε * (γ t).1.1 1 →
      β (Real.log ((γ t).1.1 1 / ε)) = γ t := fun t ht hpos => by
    refine Subtype.ext (ext_val ?_ ?_)
    · rw [(PuncturedHalfPlane.mem_boundary_iff _).1 (hβb _),
        (PuncturedHalfPlane.mem_boundary_iff _).1 ht]
    · have hq : 0 < (γ t).1.1 1 / ε := by
        rcases lt_or_gt_of_ne hε with e | e
        · exact div_pos_of_neg_of_neg (by nlinarith) e
        · exact div_pos (by nlinarith) e
      rw [hβ1, Real.exp_log hq, mul_div_cancel₀ _ hε]
  let ρ : Path (γ 0) (γ 1) :=
    { toFun := fun t => β ((1 - (t : ℝ)) * Real.log (a / ε) + (t : ℝ) * Real.log (b / ε))
      continuous_toFun := hβ.continuous.comp (by fun_prop)
      source' := by simpa [ha] using hend 0 h0 hεa
      target' := by simpa [hb'] using hend 1 h1 hεb }
  rw [← hPr]
  refine isTrivialArc_of_homotopic_boundary (γ := P) (ρ := ρ) ?_ (fun t => ?_) hβ hβb
    (range_subset_iff.2 fun t => mem_range_self _) (SimplyConnectedSpace.paths_homotopic P ρ)
  · intro s t h
    rw [hP, hP] at h
    exact Subtype.ext (hi s.2 t.2 h)
  · rw [hP, hb t t.2]
    simp

/-- A shift along the diameter that keeps the standard curve and carries the origin to a point
of the diameter. -/
theorem exists_shift {c : ℝ} (hc : |c| < 1) :
    ∃ sh : EuclideanHalfSpace 2 → EuclideanHalfSpace 2, Continuous sh ∧ Function.Injective sh ∧
      (∀ x, (sh x).1 0 = x.1 0) ∧ sh 0 = bd c ∧ MapsTo sh standardHalfDisc standardHalfDisc ∧
      ∀ x ∈ cornerCurve, sh x = x := by
  set φ : EuclideanHalfSpace 2 → ℝ := fun x => max 0 (1 - |x.1 1| - 4 * x.1 0) with hφ
  let sh : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
    fun x => pt (x.1 0) (x.1 1 + c * φ x) x.2
  have hco : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  have hc0 := hco 0
  have hc1 := hco 1
  refine ⟨sh, ?_, fun x y h => ?_, fun x => pt_val_zero _ _ x.2, ext_val ?_ ?_,
    fun x hx => ?_, fun x hx => ?_⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp [φ] <;> fun_prop
  · have e0 : x.1 0 = y.1 0 := by
      simpa [sh] using congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
    have e1 : x.1 1 + c * φ x = y.1 1 + c * φ y := by
      simpa [sh] using congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    refine ext_val e0 (by_contra fun hne => ?_)
    have hφle : |φ x - φ y| ≤ |x.1 1 - y.1 1| := by
      rw [hφ]
      dsimp only
      rw [e0]
      refine ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      rw [show 1 - |x.1 1| - 4 * y.1 0 - (1 - |y.1 1| - 4 * y.1 0) = |y.1 1| - |x.1 1| by ring,
        abs_sub_comm (x.1 1)]
      exact abs_abs_sub_abs_le_abs_sub _ _
    have h2 : |x.1 1 - y.1 1| = |c| * |φ x - φ y| := by
      rw [← abs_mul, ← abs_neg (c * (φ x - φ y))]
      congr 1
      linarith
    have hpos : 0 < |x.1 1 - y.1 1| := abs_pos.2 (sub_ne_zero.2 hne)
    nlinarith [mul_le_mul_of_nonneg_left hφle (abs_nonneg c)]
  · simp [sh, bd]
    rfl
  · have z0 : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
    have z1 : (0 : EuclideanHalfSpace 2).1 1 = 0 := rfl
    simp [sh, bd, φ, z0, z1]
  · intro k
    fin_cases k
    · simpa [sh] using hx 0
    · change |(pt (x.1 0) (x.1 1 + c * φ x) x.2).1 1| ≤ 3
      rw [pt_val_one]
      rcases le_or_gt (1 - |x.1 1| - 4 * x.1 0) 0 with h | h
      · simp [φ, max_eq_left h, hx 1]
      · have hle : |c * φ x| ≤ 1 - |x.1 1| := by
          rw [abs_mul]
          have : φ x = 1 - |x.1 1| - 4 * x.1 0 := max_eq_right h.le
          rw [this, abs_of_pos h]
          nlinarith [abs_nonneg c, x.2]
        linarith [abs_add_le (x.1 1) (c * φ x)]
  · have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have hx0 : 0 ≤ x.1 0 := x.2
    have h1 : |x.1 1| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    refine ext_val (pt_val_zero _ _ x.2) ?_
    rw [pt_val_one]
    have hle : 1 - |x.1 1| - 4 * x.1 0 ≤ 0 := by nlinarith [sq_abs (x.1 1), abs_nonneg (x.1 1)]
    simp [φ, max_eq_left hle]

/-- **An arc with ends on the two edges is a corner arc at the origin.** -/
theorem isCornerCurveAt_incl (hγ : ContinuousOn γ (Icc 0 1)) (hi : InjOn γ (Icc 0 1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1)
    (hside : ¬((coord (γ 0)).re < 0 ↔ (coord (γ 1)).re < 0)) :
    IsCornerCurveAt (𝓡∂ 2) incl (γ '' Icc 0 1) := by
  have := t2Space_halfPlane
  have := secondCountableTopology_halfPlane
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  obtain ⟨P, hP, hPr⟩ := exists_path hγ
  let Q : Path (γ 0 : EuclideanHalfSpace 2) (γ 1 : EuclideanHalfSpace 2) :=
    P.map continuous_subtype_val
  have hQ : ∀ t : I, Q t = (γ t : EuclideanHalfSpace 2) := fun t => congrArg Subtype.val (hP t)
  have hH : ∀ p : puncturedHalfPlane, (p : EuclideanHalfSpace 2) ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ p ∈ (𝓡∂ 2).boundary puncturedHalfPlane :=
    fun p => by
      rw [PuncturedHalfPlane.mem_boundary_iff, Manifold.mem_boundary_euclideanHalfSpace_iff]
  have hline : Topology.IsEmbedding bd :=
    Function.LeftInverse.isEmbedding (f := fun x : EuclideanHalfSpace 2 => x.1 1)
      (fun t => by simp [bd]) continuous_val_one continuous_bd
  have hbdb : ∀ s, bd s ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun s => by
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff, bd, pt_val_zero]
  have hend : ∀ t, t = 0 ∨ t = 1 → bd ((γ t).1.1 1) = (γ t : EuclideanHalfSpace 2) := by
    intro t ht
    have hmem := (hb t (by rcases ht with rfl | rfl <;> simp)).2 ht
    exact ext_val (by simp [bd, (PuncturedHalfPlane.mem_boundary_iff _).1 hmem]) (by simp [bd])
  let ρ : Path (γ 0 : EuclideanHalfSpace 2) (γ 1 : EuclideanHalfSpace 2) :=
    { toFun := fun t => bd ((1 - (t : ℝ)) * (γ 0).1.1 1 + (t : ℝ) * (γ 1).1.1 1)
      continuous_toFun := continuous_bd.comp (by fun_prop)
      source' := by simpa using hend 0 (Or.inl rfl)
      target' := by simpa using hend 1 (Or.inr rfl) }
  obtain ⟨ψ, hψc, hψi, hψb, himg⟩ := isTrivialArc_of_homotopic_boundary (γ := Q) (ρ := ρ)
    (fun s t h => Subtype.ext (hi s.2 t.2 (Subtype.ext (by rwa [hQ, hQ] at h))))
    (fun t => by rw [hQ, hH, hb t t.2]; simp) hline hbdb
    (range_subset_iff.2 fun t => mem_range_self _) (SimplyConnectedSpace.paths_homotopic Q ρ)
  have himg' : ψ '' cornerCurve = Subtype.val '' (γ '' Icc 0 1) := by
    rw [himg, ← hPr, ← range_comp]
    exact congrArg range (funext fun t => rfl)
  have hcd : cornerCurve ⊆ standardHalfDisc := fun x hx k => by
    have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
    have hx0 : 0 ≤ x.1 0 := x.2
    fin_cases k <;> rw [abs_le] <;> constructor <;> simp <;> nlinarith
  have hbd : ∀ s : ℝ, (ψ (bd s)).1 0 = 0 := fun s =>
    (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 ((hψb (bd s)).2 (by simp [bd]))
  have hbdmem : ∀ s : ℝ, s = -1 ∨ s = 1 →
      ∃ t, (t = 0 ∨ t = 1) ∧ ψ (bd s) = (γ t : EuclideanHalfSpace 2) := by
    intro s hs
    have hmem : ψ (bd s) ∈ Subtype.val '' (γ '' Icc (0 : ℝ) 1) := himg' ▸
      mem_image_of_mem ψ (show bd s ∈ cornerCurve by rcases hs with rfl | rfl <;> simp [bd])
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := hmem
    refine ⟨t, (hb t ht).1 ?_, he.symm⟩
    rw [PuncturedHalfPlane.mem_boundary_iff, he]
    exact hbd s
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, |c| < 1 ∧ ψ (bd c) = 0 := by
    obtain ⟨t, ht, he⟩ := hbdmem (-1) (Or.inl rfl)
    obtain ⟨t', ht', he'⟩ := hbdmem 1 (Or.inr rfl)
    have hne : t ≠ t' := fun e => by
      have := hψi (hcd (show bd (-1) ∈ cornerCurve by simp [bd]))
        (hcd (show bd 1 ∈ cornerCurve by simp [bd])) (by rw [he, he', e])
      have := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) this
      norm_num [bd] at this
    have hsign : (γ t).1.1 1 * (γ t').1.1 1 < 0 := by
      have hnz : ∀ u, (u = 0 ∨ u = 1) → (γ u).1.1 1 ≠ 0 := fun u hu =>
        val_one_ne_zero_of_mem_boundary ((hb u (by rcases hu with rfl | rfl <;> simp)).2 hu)
      rw [coord_re, coord_re, neg_lt_zero, neg_lt_zero] at hside
      have h01 : (γ 0).1.1 1 * (γ 1).1.1 1 < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h => hside ?_)
          (mul_ne_zero (hnz 0 (Or.inl rfl)) (hnz 1 (Or.inr rfl)))
        constructor <;> intro h' <;> nlinarith
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      exacts [absurd rfl hne, h01, by rwa [mul_comm], absurd rfl hne]
    set g := fun s : ℝ => (ψ (bd s)).1 1
    have hg : Continuous g := continuous_val_one.comp (hψc.comp continuous_bd)
    rw [← he, ← he'] at hsign
    obtain ⟨c, hc, hgc⟩ : ∃ c ∈ Icc (-1 : ℝ) 1, g c = 0 := by
      have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1) 1 := uIcc_of_le (by norm_num)
      have := intermediate_value_uIcc (a := (-1 : ℝ)) (b := 1) hg.continuousOn
      rw [huIcc] at this
      refine this ?_
      rcases mul_neg_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
    refine ⟨c, abs_lt.2 ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, ext_val (hbd c) hgc⟩
    · rintro rfl
      rw [show (ψ (bd (-1))).1 1 = 0 from hgc, zero_mul] at hsign
      exact hsign.false
    · rintro rfl
      rw [show (ψ (bd 1)).1 1 = 0 from hgc, mul_zero] at hsign
      exact hsign.false
  obtain ⟨sh, hshc, hshi, hsh0, hshz, hshD, hshC⟩ := exists_shift hc
  let clamp : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x =>
    pt (min (x.1 0) 3) (max (-3) (min 3 (x.1 1))) (le_min x.2 (by norm_num))
  have hclc : Continuous clamp := by
    have hco : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    have hc0 := hco 0
    have hc1 := hco 1
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  have hclD : ∀ x, clamp x ∈ standardHalfDisc := fun x k => by
    have := x.2
    fin_cases k
    · change |(clamp x).1 0| ≤ 3
      rw [pt_val_zero, abs_of_nonneg (le_min x.2 (by norm_num))]
      exact min_le_right _ _
    · change |(clamp x).1 1| ≤ 3
      rw [pt_val_one, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclid : ∀ x ∈ standardHalfDisc, clamp x = x := fun x hx => by
    refine ext_val ?_ ?_
    · rw [pt_val_zero, min_eq_left ((le_abs_self _).trans (hx 0))]
    · rw [pt_val_one, min_eq_right (abs_le.1 (hx 1)).2, max_eq_right (abs_le.1 (hx 1)).1]
  have hcl0 : ∀ x, clamp x = 0 → x = 0 := fun x h => by
    have z0 : (clamp x).1 0 = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 0) h
    have z1 : (clamp x).1 1 = 0 := congrArg (fun z : EuclideanHalfSpace 2 => z.1 1) h
    rw [pt_val_zero] at z0
    rw [pt_val_one] at z1
    refine ext_val ?_ ?_
    · rcases min_choice (x.1 0) 3 with e | e <;> rw [e] at z0
      · exact z0
      · norm_num at z0
    · rcases le_or_gt (x.1 1) 0 with e | e
      · rw [min_eq_right (by linarith)] at z1
        rcases max_choice (-3) (x.1 1) with e' | e' <;> rw [e'] at z1
        · norm_num at z1
        · exact z1
      · rw [max_eq_right (by linarith [lt_min (by norm_num : (0 : ℝ) < 3) e])] at z1
        linarith [lt_min (by norm_num : (0 : ℝ) < 3) e]
  set Φ : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := fun x => ψ (sh (clamp x)) with hΦ
  have hΦc : Continuous Φ := hψc.comp (hshc.comp hclc)
  have hz : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc :=
    mem_of_mem_nhds HalfPlaneBoundary.standardHalfDisc_mem_nhds_zero
  have hΦ0 : Φ 0 = 0 := by rw [hΦ]; dsimp only; rw [hclid 0 hz, hshz, hc0]
  have hΦne : ∀ x, x ≠ 0 → Φ x ≠ 0 := fun x hx h => hx (hcl0 x (hshi (hψi (hshD (hclD x))
    (hshD hz) (by rw [hshz, hc0]; exact h))))
  have hcl0b : ∀ x, (clamp x).1 0 = 0 ↔ x.1 0 = 0 := fun x => by
    rw [pt_val_zero]
    constructor
    · intro h
      rcases min_choice (x.1 0) 3 with e | e <;> rw [e] at h
      · exact h
      · norm_num at h
    · intro h
      simp [h]
  refine ⟨incl ∘ Φ, ⟨contMDiffOn_incl.continuousOn.comp hΦc.continuousOn hΦne, ?_,
    fun x hx => ?_⟩, ?_, ?_⟩
  · have hinj : InjOn Φ standardHalfDisc := fun x hx y hy h => by
      have := hshi (hψi (hshD (hclD x)) (hshD (hclD y)) h)
      rwa [hclid x hx, hclid y hy] at this
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap ?_ ?_ ?_
    · exact (contMDiffOn_incl.continuousOn.comp hΦc.continuousOn fun x hx => hΦne x hx.2)
        |>.domRestrict
    · intro x y h
      have h' := congrArg Subtype.val h
      simp only [domRestrict_apply, Function.comp_apply, coe_incl (hΦne _ x.2.2),
        coe_incl (hΦne _ y.2.2)] at h'
      exact Subtype.ext (hinj x.2.1 y.2.1 h')
    · intro A hA
      obtain ⟨C, hC, rfl⟩ := isClosed_induced_iff.1 hA
      have e : (standardHalfDisc \ {0}).domRestrict (incl ∘ Φ) '' (Subtype.val ⁻¹' C) =
          Subtype.val ⁻¹' (Φ '' (standardHalfDisc ∩ C)) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x, ⟨x.2.1, hx⟩, (coe_incl (hΦne _ x.2.2)).symm⟩
        · rintro ⟨x, ⟨hx, hxC⟩, he⟩
          have hx0 : x ≠ 0 := fun e => y.2 (by rw [← he, e, hΦ0]; exact rfl)
          exact ⟨⟨x, hx, hx0⟩, hxC, Subtype.ext ((coe_incl (hΦne _ hx0)).trans he)⟩
      rw [e]
      exact ((TwoPunctures.isCompact_standardHalfDisc.inter_right hC).image hΦc).isClosed.preimage
        continuous_subtype_val
  · rw [Function.comp_apply, incl_mem_boundary_iff (hΦne x hx),
      ← Manifold.mem_boundary_euclideanHalfSpace_iff, hψb, hsh0, hcl0b]
  · have h : ∀ᶠ x in 𝓝 (0 : EuclideanHalfSpace 2), Φ x ∈ standardHalfDisc :=
      hΦc.continuousAt.preimage_mem_nhds
        (by rw [hΦ0]; exact HalfPlaneBoundary.standardHalfDisc_mem_nhds_zero)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with x hx hx0
    exact ⟨Φ x, ⟨hx, hΦne x hx0⟩, rfl⟩
  · have e : Φ '' cornerCurve = ψ '' cornerCurve := image_congr fun x hx => by
      rw [hΦ]
      dsimp only
      rw [hclid x (hcd hx), hshC x hx]
    rw [image_comp, e, himg', image_image]
    simp only [incl_coe, image_id']

end Skein.MullerBigon
