/-
Exact collars of discs on the circles of the corners.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyMove
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Collar
import Canon.Lemmas.DiscEmbedding.Good.CornerCircles.Gathered
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Exact
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Positive
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CornerCircles.Turned

/-!
# Exact collars on the circles of the corners

Discs leaving the gathered circles of corners turned any numbers of times leave, after an ambient
move supported near the circles, the gathered circles of the corners of discs with turned fibres
exactly: the cores, double points, boxes and filled corners of those are the old ones.  An exact collar meets
discs, filled corners and a closed set missing the open discs and the boxes in the circle only.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_collarRephase_family`: many collars rephased at once.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_notMem_near_rim`: exact collars avoid what is to
  be removed.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.exists_exactCollars_gathered`: the move.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- A framed circle turned any number of times is a framed circle. -/
theorem IsTube.turnCircle {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) (j : ℤ) :
    IsTube J circlePeriods (DiscEmbedding.turnCircle j C) :=
  hC.phase (e := fun z => exp ((2 * Real.pi * (j * z.re) : ℝ) * I))
    ((ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul reCLM.contDiff))).mul
      contDiff_const).cexp (fun _ => exp_ne_zero _) fun z l hl => by
    obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
    rw [show ((2 * Real.pi * (j * (z + n).re) : ℝ) : ℂ) * I =
      ((2 * Real.pi * (j * z.re) : ℝ) : ℂ) * I + ((j * n : ℤ) : ℂ) * (2 * Real.pi * I) by
        simp; ring, exp_periodic.int_mul]

/-- **Rephasing a family of collars.**  The collars of discs on disjoint framed circles are
rephased by one move supported in a compact part of a given neighbourhood of the circles. -/
theorem PlumbedDiscs.exists_collarRephase_family [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]
    {κ : Type*} [Finite κ] (D : PlumbedDiscs J M κ) {T : κ → ℂ × ℂ → M}
    (hT : ∀ k, IsTube J circlePeriods (T k))
    (hdisj : Pairwise fun k l => ∀ s t : ℝ, T k ((s : ℂ), 0) ≠ T l ((t : ℂ), 0))
    {b : κ → ℂ → ℝ} (hbs : ∀ k, ContDiff ℝ ∞ (b k))
    (hbper : ∀ k (z : ℂ) (n : ℤ), b k (z + n) = b k z) {U : Set M} (hU : IsOpen U)
    (hline : ∀ k, ∀ s : ℝ, T k ((s : ℂ), 0) ∈ U) (hcol : ∀ k, D.HasCollar k (T k)) :
    ∃ (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M), IsCompact K ∧ K ⊆ U ∧ (∀ x ∉ K, Φ x = x) ∧
      ∀ k, (D.map Φ).HasCollar k fun p => T k (p.1, exp ((b k p.1 : ℂ) * I) * p.2) := by
  classical
  cases nonempty_fintype κ
  set line : κ → Set M := fun k => range fun s : ℝ => T k ((s : ℂ), 0) with hline'
  have hlinec : ∀ k, IsClosed (line k) := fun k => by
    refine IsCompact.isClosed ?_
    have hc : Continuous fun s : ℝ => T k ((s : ℂ), 0) :=
      (hT k).contMDiff.continuous.comp (continuous_ofReal.prodMk continuous_const)
    exact (show Periodic (fun s : ℝ => T k ((s : ℂ), 0)) 1 from fun s =>
      ((hT k).eq_iff _ _).2 ⟨rfl, mem_circlePeriods.2 ⟨-1, by simp⟩⟩).compact_of_continuous
        one_ne_zero hc
  have hld : ∀ k l, k ≠ l → Disjoint (line k) (line l) := fun k l hkl => by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact hdisj hkl s t ht.symm
  suffices ∀ S : Finset κ, ∃ (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ U ∧ (∀ x ∉ K, Φ x = x) ∧
      (∀ k ∈ S, (D.map Φ).HasCollar k fun p => T k (p.1, exp ((b k p.1 : ℂ) * I) * p.2)) ∧
      ∀ k ∉ S, Disjoint K (line k) by
    obtain ⟨Φ, K, hK, hKU, hΦK, hΦ, -⟩ := this Finset.univ
    exact ⟨Φ, K, hK, hKU, hΦK, fun k => hΦ k (Finset.mem_univ k)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ _ _, ∅, isCompact_empty, empty_subset _, fun x _ => rfl,
      by simp, fun k _ => empty_disjoint _⟩
  | insert a S ha ih =>
    obtain ⟨Φ, K, hK, hKU, hΦK, hΦ, hKline⟩ := ih
    -- near the new circle nothing has moved
    have hcolΦ : (D.map Φ).HasCollar a
        fun p => T a (p.1, (fun _ : ℝ => (1 : ℂ)) p.1.re * p.2) := by
      obtain ⟨δ, hδK, hδ0 : 0 < δ⟩ := (((hT a).eventually_mem hK.isClosed.isOpen_compl fun s hm =>
        disjoint_left.1 (hKline a ha) hm ⟨s, rfl⟩).and self_mem_nhdsWithin).exists
      obtain ⟨δ', hδ', hc⟩ := hcol a
      refine ⟨min δ' (δ / 2), lt_min hδ' (half_pos hδ0), fun s t v ht hv => ?_⟩
      show Φ (D.toFun a _) = _
      rw [hc s t v (ht.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))]
      simp only [one_mul]
      refine hΦK _ (hδK _ _ ?_ ?_)
      · linarith [abs_re_le_norm v, min_le_right δ' (δ / 2)]
      · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
        show |t| + |v.im| < δ
        linarith [abs_im_le_norm v, min_le_right δ' (δ / 2)]
    set others := ⋃ k ∈ (Finset.univ.erase a : Finset κ), line k
    have hothers : IsClosed others := isClosed_biUnion_finset fun k _ => hlinec k
    obtain ⟨D', Ψ, K', hK', hK'W, hΨK, -, hD', -, -, -, hD'col⟩ :=
      (D.map Φ).exists_collarRephase (hT a) (fun _ => norm_one) hcolΦ (hbs a) (hbper a)
        (hU.inter hothers.isOpen_compl) fun s => by
          refine ⟨hline a s, fun hm => ?_⟩
          obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hm
          exact disjoint_left.1 (hld k a (Finset.ne_of_mem_erase hk)) hk' ⟨s, rfl⟩
    have hK'line : ∀ k, k ≠ a → Disjoint K' (line k) := fun k hk =>
      disjoint_left.2 fun x hx hx' => (hK'W hx).1.2
        (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩, hx'⟩)
    refine ⟨Φ.trans Ψ, K ∪ K', hK.union hK', union_subset hKU fun x hx => (hK'W hx).1.1,
      fun x hx => ?_, fun k hk => ?_, fun k hk => ?_⟩
    · show Ψ (Φ x) = x
      rw [hΦK x fun h => hx (Or.inl h), hΨK x fun h => hx (Or.inr h)]
    · rcases eq_or_ne k a with rfl | hka
      · obtain ⟨δ, hδ, hc⟩ := hD'col
        refine ⟨δ, hδ, fun s t v ht hv => ?_⟩
        show Ψ ((D.map Φ).toFun k _) = _
        rw [← hD', hc s t v ht hv]
        simp only [mul_one]
      · have hTk : IsTube J circlePeriods fun p => T k (p.1, exp ((b k p.1 : ℂ) * I) * p.2) :=
          (hT k).phase (e := fun z => exp ((b k z : ℂ) * I))
            ((ofRealCLM.contDiff.comp (hbs k)).mul contDiff_const).cexp
            (fun _ => exp_ne_zero _) fun z l hl => by
              obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
              rw [hbper]
        obtain ⟨δ, hδK, hδ0 : 0 < δ⟩ := ((hTk.eventually_mem hK'.isClosed.isOpen_compl
          fun s hm => disjoint_left.1 (hK'line k hka) hm ⟨s, by simp⟩).and
            self_mem_nhdsWithin).exists
        obtain ⟨δ', hδ', hc⟩ := hΦ k ((Finset.mem_insert.1 hk).resolve_left hka)
        refine ⟨min δ' (δ / 2), lt_min hδ' (half_pos hδ0), fun s t v ht hv => ?_⟩
        show Ψ ((D.map Φ).toFun k _) = _
        rw [hc s t v (ht.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))]
        refine hΨK _ (hδK _ _ ?_ ?_)
        · linarith [abs_re_le_norm v, min_le_right δ' (δ / 2)]
        · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
          show |t| + |v.im| < δ
          linarith [abs_im_le_norm v, min_le_right δ' (δ / 2)]
    · rw [Finset.mem_insert, not_or] at hk
      exact disjoint_union_left.2 ⟨hKline k hk.2, hK'line k hk.1⟩

namespace PlumbedDiscs.CornerPlan

variable [T2Space M] {ι κ : Type*} [Finite ι] {C : PlumbedDiscs J M ι} (P : C.CornerPlan)
  {pq : (ι × ℂ) × (ι × ℂ)} {η : ℝ}

/-- **Exact collars avoid what is to be removed.**  A disc with the exact collar of the
gathered circle of a corner meets discs, filled corners and a closed set missing the open discs and the boxes, near its
rim in the rim only. -/
theorem exists_notMem_near_rim (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale)
    (htube : IsTube J circlePeriods (P.circle η pq)) {D : PlumbedDiscs J M κ} {k : κ}
    (hcol : D.HasCollar k (P.gatheredCircle η pq)) {W X₀ : Set M} (hbox : P.BoxesIn W)
    (hX₀ : IsClosed X₀) (hW : Disjoint W X₀) (hdisc : ∀ i x, ‖x‖ < 1 → C.toFun i (x, 0) ∉ X₀) :
    ∃ r < (1 : ℝ), ∀ x : ℂ, r < ‖x‖ → ‖x‖ < 1 →
      D.toFun k (x, 0) ∉ X₀ ∪ (C.support ∪ P.fins) := by
  obtain ⟨δ, hδ, hδcol⟩ := hcol
  obtain ⟨ε, hε, hoff⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (P.eventually_circle_notMem h hη hηt htube hbox hX₀ hW hdisc)
  refine ⟨1 - min δ ε, by linarith [lt_min hδ hε], fun x hx hx1 => ?_⟩
  have hρ : 1 - ‖x‖ ∈ Ioo 0 ε := ⟨by linarith, by linarith [min_le_right δ ε]⟩
  have he : x = ((1 - (1 - ‖x‖) : ℝ) : ℂ) *
      exp ((2 * Real.pi * (arg x / (2 * Real.pi)) : ℝ) * I) := by
    rw [sub_sub_cancel, show 2 * Real.pi * (arg x / (2 * Real.pi)) = arg x by field_simp,
      norm_mul_exp_arg_mul_I]
  rw [he, hδcol _ _ 0 (by rw [abs_of_pos hρ.1]; linarith [min_le_left δ ε]) (by simpa using hδ)]
  have hg : gatherPlace ⟨arg x / (2 * Real.pi), 0⟩ =
      (cornerGather (arg x / (2 * Real.pi)) : ℂ) := Complex.ext (by simp) (by simp)
  show P.circle η pq (gatherPlace ⟨arg x / (2 * Real.pi), 0⟩, ⟨1 - ‖x‖, 0⟩) ∉ _
  rw [hg]
  exact hoff hρ _

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M] [IsManifold J 1 M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M}

omit [T2Space M] [Finite ι] [FiniteDimensional ℝ EM] in
/-- The gathered circles of the corners of positive discs are positive. -/
theorem preservesAt_gatheredCircle (hC : C.PreservesOrientation ν o)
    (h : pq ∈ C.pairs) (hη : 0 < η) (hηt : η ≤ P.scale) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (P.gatheredCircle η pq ∘ collarSwap) 0 := by
  refine (P.preservesAt_circle hC h hη hηt).congr_of_eventuallyEq ?_
  filter_upwards [((Complex.continuous_re.comp (continuous_fst.comp
    collarSwap.continuous)).abs.continuousAt (x := (0 : ℂ × ℂ))).eventually_lt_const
      (show |(collarSwap (0 : ℂ × ℂ)).1.re| < 1 / 16 by simp)] with p hp
  exact (P.gatheredCircle_eq_circle η (n := 0) (p := collarSwap p) (by simpa using hp.le)).symm

variable [Finite κ]

/-- **Exact collars.**  Discs whose collars are thin gathered circles of corners turned any numbers
of times have, after a move supported in a compact part of a given neighbourhood of the circles,
the exact collars of the gathered circles of corners of discs with turned fibres; these have the
cores, double points, boxes, collars and filled corners of the old ones, and orientations are
kept. -/
theorem exists_exactCollars_gathered :
    ∃ η₀ ∈ Ioc 0 P.scale, ∀ (D : PlumbedDiscs J M κ) (e : κ → C.pairs), Injective e →
    ∀ (j : κ → ℤ) (η : ℝ), η ∈ Ioc 0 η₀ →
    (∀ k, IsTube J circlePeriods (P.circle η (e k).1)) → ∀ (U : Set M), IsOpen U →
    (∀ k, ∀ s : ℝ, P.gatheredCircle η (e k).1 ((s : ℂ), 0) ∈ U) →
    (∀ k, D.HasCollar k (turnCircle (j k) (P.gatheredCircle η (e k).1))) →
    ∃ (C' : PlumbedDiscs J M ι) (P' : C'.CornerPlan) (Φ : M ≃ₘ⟮J, J⟯ M) (K : Set M),
      (C'.pairs = C.pairs ∧ C'.sign = C.sign ∧ C'.radius = 8 * P.scale) ∧
      (P'.move = P.move ∧ P'.start = P.start ∧ P'.len = P.len ∧ P'.scale = P.scale) ∧
      (∀ i x, C'.toFun i (x, 0) = C.toFun i (x, 0)) ∧
      (∀ pq ∈ C.pairs, ∀ a b : ℂ, ‖a‖ < 8 * P.scale →
        C'.toFun pq.1.1 ((pq.1.2, 0) + (a, b)) = C.toFun pq.1.1 ((pq.1.2, 0) + (a, b))) ∧
      (∀ i C₀, C.HasCollar i C₀ → C'.HasCollar i C₀) ∧
      (C'.support = C.support ∧ P'.fins = P.fins) ∧
      (∀ pq ∈ C.pairs, ∀ x : ℝ, P'.loop pq (x, 0) = P.loop pq (x, 0)) ∧
      (IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, Φ x = x) ∧
      (∀ k, IsTube J circlePeriods (P'.circle η (e k).1) ∧
        (D.map Φ).HasCollar k (P'.gatheredCircle η (e k).1)) ∧
      (∀ {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
          {o : Manifold.Orientation J M}, C.PreservesOrientation ν o →
          C'.PreservesOrientation ν o ∧
          (Module.finrank ℝ EM = 4 → (D.map Φ).PreservesOrientation ν o)) ∧
      ∀ (W X₀ : Set M), P.BoxesIn W → IsClosed X₀ → Disjoint W X₀ →
        (∀ i x, ‖x‖ < 1 → C.toFun i (x, 0) ∉ X₀) → ∃ r < (1 : ℝ), ∀ k (x : ℂ), r < ‖x‖ →
          ‖x‖ < 1 → (D.map Φ).toFun k (x, 0) ∉ X₀ ∪ (C.support ∪ P.fins) := by
  classical
  cases nonempty_fintype κ
  obtain ⟨η₀, hη₀, hturned⟩ := P.exists_turned
  refine ⟨η₀, hη₀, fun D e he j η hη htube U hU hline hcol => ?_⟩
  have hηt : η ≤ P.scale := hη.2.trans hη₀.2
  set jj : (ι × ℂ) × (ι × ℂ) → ℤ := fun pq =>
    if hk : ∃ k, (e k).1 = pq then j hk.choose else 0 with hjj
  have hjk : ∀ k, jj (e k).1 = j k := fun k => by
    have hk : ∃ k', (e k').1 = (e k).1 := ⟨k, rfl⟩
    simp only [hjj, dif_pos hk]
    rw [he (Subtype.ext hk.choose_spec)]
  obtain ⟨C', P', ⟨hpairs, hsign, hrad⟩, hdata, hfun, hboxes, hcollars, hgerm, hfins, hloop,
    hturn⟩ := hturned jj
  have hcore : ∀ i x, C'.toFun i (x, 0) = C.toFun i (x, 0) := fun i x => by
    obtain ⟨u, -, hu⟩ := hfun i x
    rw [hu, mul_zero]
  have hsupp : C'.support = C.support := by
    simp only [support, disc, hcore]
  set b : κ → ℂ → ℝ := fun k z => 2 * Real.pi * j k * (P.rowTurn z.re - z.re) with hb
  have hbs : ∀ k, ContDiff ℝ ∞ (b k) := fun k =>
    contDiff_const.mul ((P.contDiff_rowTurn.comp reCLM.contDiff).sub reCLM.contDiff)
  have hbper : ∀ k (z : ℂ) (n : ℤ), b k (z + n) = b k z := fun k z n => by
    simp [hb, P.rowTurn_add_int]
  have hbeq : ∀ k z w, P'.circle η (e k).1 (z, w) =
      turnCircle (j k) (P.circle η (e k).1) (z, exp ((b k z : ℂ) * I) * w) := fun k z w => by
    rw [(hturn η hη _ (e k).2).2 z w, hjk]
    simp only [turnCircle, hb, ← mul_assoc, ← exp_add]
    congr 4
    push_cast
    ring
  set T : κ → ℂ × ℂ → M := fun k => turnCircle (j k) (P.gatheredCircle η (e k).1)
  have hT : ∀ k, IsTube J circlePeriods (T k) := fun k =>
    (P.isTube_gatheredCircle (htube k)).turnCircle (j k)
  set b' : κ → ℂ → ℝ := fun k z =>
    2 * Real.pi * j k * (cornerGather z.re - z.re) + b k (gatherPlace z)
  have hbs' : ∀ k, ContDiff ℝ ∞ (b' k) := fun k =>
    (contDiff_const.mul ((contDiff_cornerGather.comp reCLM.contDiff).sub reCLM.contDiff)).add
      ((hbs k).comp contDiff_gatherPlace)
  have hbper' : ∀ k (z : ℂ) (n : ℤ), b' k (z + n) = b' k z := fun k z n => by
    simp only [b', gatherPlace_add (mem_circlePeriods.2 ⟨n, rfl⟩), hbper, Complex.add_re,
      Complex.intCast_re, cornerGather_add_int]
    ring
  have hfun' : ∀ k, P'.gatheredCircle η (e k).1 =
      fun p => T k (p.1, exp ((b' k p.1 : ℂ) * I) * p.2) := fun k => funext fun p => by
    show P'.circle η (e k).1 (gatherPlace p.1, p.2) = _
    rw [hbeq]
    show P.circle η (e k).1 (_, _) = P.circle η (e k).1 (_, _)
    congr 2
    simp only [b', gatherPlace_re, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have htube' : ∀ k, IsTube J circlePeriods (P'.circle η (e k).1) := fun k => by
    rw [show P'.circle η (e k).1 = fun p => turnCircle (j k) (P.circle η (e k).1)
      (p.1, exp ((b k p.1 : ℂ) * I) * p.2) from funext fun p => hbeq k p.1 p.2]
    exact ((htube k).turnCircle (j k)).phase (e := fun z => exp ((b k z : ℂ) * I))
      ((ofRealCLM.contDiff.comp (hbs k)).mul contDiff_const).cexp
      (fun _ => exp_ne_zero _) fun z l hl => by
        obtain ⟨n, rfl⟩ := mem_circlePeriods.1 hl
        rw [hbper]
  have hTline : ∀ k (s : ℝ), T k ((s : ℂ), 0) = P.gatheredCircle η (e k).1 ((s : ℂ), 0) :=
    fun k s => by simp [T, turnCircle]
  obtain ⟨Φ, K, hK, hKU, hΦK, hΦ'⟩ := D.exists_collarRephase_family hT (fun k l hkl s t h => by
    simp only [hTline, P.gatheredCircle_line] at h
    exact hkl (he (Subtype.ext (P.eq_of_loop_line (e k).2 (e l).2 h).1))) hbs' hbper' hU
    (fun k s => (hTline k s).symm ▸ hline k s) hcol
  have hΦ : ∀ k, (D.map Φ).HasCollar k (P'.gatheredCircle η (e k).1) := fun k => by
    rw [hfun' k]
    exact hΦ' k
  refine ⟨C', P', Φ, K, ⟨hpairs, hsign, hrad⟩, hdata, hcore, hboxes, hcollars, ⟨hsupp, hfins⟩,
    hloop, ⟨hK, hKU, hΦK⟩, fun k => ⟨htube' k, hΦ k⟩, fun {ν o} hC => ?_,
    fun W X₀ hbox hX₀ hW hdisc => ?_⟩
  · have h1 : ∀ _i : ι, ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) (8 * P.scale) :=
      fun _ => ⟨by simp, mem_ball_self (by linarith [P.scale_pos.1])⟩
    have hC' : C'.PreservesOrientation ν o := fun i p hp => by
      rw [hrad] at hp
      refine Manifold.Orientation.PreservesAt.of_isPreconnected
        ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) (8 * P.scale))).isPreconnected
        (fun q hq => ((C'.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (by rw [hrad]; exact hq))).of_le (by simp))
        (fun q hq => C'.bijective_mfderiv i q (by rw [hrad]; exact hq)) (h1 i) ?_ hp
      exact (hC i _ ⟨by simp, mem_ball_self C.radius_pos⟩).congr_of_eventuallyEq (hgerm i).symm
    exact ⟨hC', fun hdim => (D.map Φ).preservesOrientation_of_hasCollar hdim
      (fun k => P'.gatheredCircle η (e k).1) (fun k => P'.isTube_gatheredCircle (htube' k))
      (fun k => P'.preservesAt_gatheredCircle hC' (by rw [hpairs]; exact (e k).2) hη.1
        (by rw [hdata.2.2.2]; exact hηt))
      fun k => ⟨0, by
        rw [turnCircle_zero]
        exact hΦ k⟩⟩
  have hbox' : P'.BoxesIn W := fun pq h a c ha hc => by
    rw [hdata.2.2.2] at ha hc
    rw [hboxes pq (hpairs ▸ h) a c ha]
    exact hbox pq (hpairs ▸ h) a c ha hc
  have hr : ∀ k, ∃ r < (1 : ℝ), ∀ x : ℂ, r < ‖x‖ → ‖x‖ < 1 →
      (D.map Φ).toFun k (x, 0) ∉ X₀ ∪ (C.support ∪ P.fins) := fun k => by
    rw [← hsupp, ← hfins]
    exact P'.exists_notMem_near_rim (by rw [hpairs]; exact (e k).2) hη.1
      (by rw [hdata.2.2.2]; exact hηt) (htube' k) (hΦ k) hbox' hX₀ hW
      fun i x hx => by rw [hcore]; exact hdisc i x hx
  choose r hr1 hr using hr
  obtain ⟨r₀, hle, hr₀ : r₀ < 1⟩ := (((eventually_all.2 fun k =>
    eventually_ge_nhds (hr1 k)).filter_mono (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).and
      self_mem_nhdsWithin).exists
  exact ⟨r₀, hr₀, fun k x hx hx1 => hr k x ((hle k).trans_lt hx) hx1⟩

end PlumbedDiscs.CornerPlan

end DiscEmbedding
