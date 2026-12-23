/-
The charts of the two fingers.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Cut
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SegmentChart
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.GraphParam

/-!
# The charts of the two fingers

From a free circle next to a part of a cut region a chart leads across that part to the core of a
band in the region.  From the tip of the finger in it a chart leads on, off the core, to the other
family, when what remains of the part beyond stays in one piece.

## Main results

* `Sutured.Nice.Stage.exists_coreChart`, `Sutured.Nice.Stage.exists_tipChart`.
-/

noncomputable section

open Set Filter Topology Function Metric Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)
open scoped Manifold ContDiff

namespace Sutured.Nice.Stage

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop} (s : Stage F Q)
  {q : F.Closed} {δ : Canon.SimpleClosedCurve (𝓡 2) F.Closed} {c : Bool}

/-- A chart across a part of the cut region from a free point of a family to the core. -/
theorem exists_coreChart (hsub : closure (s.fine.regionOf q) ⊆ F.surface) {e : ℝ × ℝ → F.Closed}
    (he : IsOrientedBand F.orientation e) (hcore : ∀ t, e (t, (0 : ℝ)) = δ t)
    (hrange : range e ⊆ s.fine.regionOf q) {p : F.Closed}
    (hcl : p ∈ closure (connectedComponentIn (s.fine.off \ δ.range) (e (0, 1))))
    (hp : p ∈ s.fine.union c) (hp' : p ∉ s.fine.union (!c)) (hpa : p ∉ s.addedUnion c) :
    ∃ (χ : OpenPartialHomeomorph F.Closed E2) (t : ℝ), IsPositiveChart F.orientation χ ∧
      χ.target = univ ∧ χ.source ⊆ F.surface ∧
      (∀ i, Disjoint χ.source (range (F.added c i))) ∧
      (∀ z ∈ χ.source, (z ∈ (range fun t => e (t, (0 : ℝ))) ↔ χ z 1 = 1) ∧
        (z ∈ s.fine.union c ↔ χ z 1 = 0) ∧ z ∉ s.fine.union (!c)) ∧
      e (t, 0) ∈ χ.source ∧ ∀ᶠ w in 𝓝[>] 0, χ (e (t, w)) 1 < 1 := by
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  have hK : IsClosed δ.range := δ.isCompact_range.isClosed
  have hec := he.1.contMDiff.continuous
  have hr : (range fun t => e (t, (0 : ℝ))) = δ.range := congrArg range (funext hcore)
  have hRS : s.fine.regionOf q ⊆ F.surface := subset_closure.trans hsub
  have hRoff : range e ⊆ s.fine.off := hrange.trans (connectedComponentIn_subset _ _)
  set O := s.fine.off \ δ.range
  set C := connectedComponentIn O (e (0, 1))
  have hside : e '' (univ ×ˢ Ioi 0) ⊆ O := fun z hz =>
    ⟨hRoff (image_subset_range _ _ hz),
      he.1.image_prod_subset_compl hcore (self_notMem_Ioi (a := (0 : ℝ))) hz⟩
  have he1 : e (0, 1) ∈ e '' (univ ×ˢ Ioi 0) := ⟨_, ⟨trivial, mem_Ioi.2 one_pos⟩, rfl⟩
  have hup : e '' (univ ×ˢ Ioi 0) ⊆ C :=
    ((isPreconnected_univ.prod isPreconnected_Ioi).image _
      hec.continuousOn).subset_connectedComponentIn he1 hside
  have hCR : C ⊆ s.fine.regionOf q :=
    (connectedComponentIn_mono _ sdiff_subset).trans
      (connectedComponentIn_eq (hrange (mem_range_self _))).ge
  -- the box at the core
  obtain ⟨ε', cq, hε', -, hcqp, hcqt, hcqU, hcqc, hcqs⟩ :=
    exists_bandBox he 0 true he.1.isLocalDiffeomorph.isOpen_range (mem_range_self _) one_pos
  simp only [sgn_true, one_mul, zero_add] at hcqs
  -- the box at the family, off a compact part of the band
  set Kb := e '' (Icc (-ε') ε' ×ˢ Icc (-ε') ε')
  have hKb : IsClosed Kb := ((isCompact_Icc.prod isCompact_Icc).image hec).isClosed
  have hpe : p ∉ range e := fun h => s.fine.mem_off_iff.1 (hRoff h) c hp
  set Z := s.fine.union (!c) ∪ F.surfaceᶜ ∪ s.addedUnion c
  obtain ⟨ε, cp, hε, hcpp, hcpt, hcpU, hcpc, -, hcpR⟩ := exists_familyBox s hp hp' hK
    (fun h => hpe (by rw [← hr] at h; obtain ⟨t, rfl⟩ := h; exact mem_range_self _)) hcl
    (((F.isOpen_surface.sdiff (s.fine.isClosed_union !c)).sdiff (s.isClosed_addedUnion c)).sdiff
      (hKb.union hK))
    (show p ∈ _ from ⟨⟨⟨hsub (closure_mono hCR hcl), hp'⟩, hpa⟩, fun h =>
      h.elim (fun h => hpe (image_subset_range _ _ h)) fun h => hpe (by
        rw [← hr] at h; obtain ⟨t, rfl⟩ := h; exact mem_range_self _)⟩)
  have hcompl : (δ.range ∪ s.fine.union c ∪ Z)ᶜ ⊆ O := fun z hz =>
    ⟨s.fine.mem_off_iff.2 fun b => (Bool.eq_or_eq_not b c).elim
      (fun h => h ▸ fun h => hz (Or.inl (Or.inr h)))
      (fun h => h ▸ fun h => hz (Or.inr (Or.inl (Or.inl h)))), fun h => hz (Or.inl (Or.inl h))⟩
  obtain ⟨χ, x₀, x₁, hχp, hχt, hχc, -, -, hx₁, -, h₁, -, hn₁⟩ :=
    Canon.Floer.Heegaard.exists_segmentChart (A := δ.range) (B := s.fine.union c) (Z := Z)
      (R := C) hK (s.fine.isOpen_off.sdiff hK).connectedComponentIn
      isPreconnected_connectedComponentIn
      (fun z hz h => by
        have hzO := connectedComponentIn_subset _ _ hz
        rcases h with (h | h) | ((h | h) | h)
        exacts [hzO.2 h, s.fine.mem_off_iff.1 hzO.1 c h, s.fine.mem_off_iff.1 hzO.1 (!c) h,
          h (hRS (hCR hz)), s.fine.mem_off_iff.1 hzO.1 c (by rw [s.union_eq]; exact Or.inr h)])
      (fun T hT hTs ⟨z, hzT, hzC⟩ => (hT.subset_connectedComponentIn hzT
        (hTs.trans hcompl)).trans (connectedComponentIn_eq hzC).ge)
      hε' hcqp hcqt
      (fun z hz => by
        refine ⟨hr ▸ hcqc z hz, s.fine.mem_off_iff.1 (hRoff (hcqU hz)) c, ?_⟩
        rintro ((h | h) | h)
        exacts [s.fine.mem_off_iff.1 (hRoff (hcqU hz)) _ h, h (hRS (hrange (hcqU hz))),
          s.fine.mem_off_iff.1 (hRoff (hcqU hz)) c (by rw [s.union_eq]; exact Or.inr h)])
      (fun z hz h => by
        have hz' := hcqs _ (cq.map_source hz)
        rw [cq.left_inv hz] at hz'
        exact hup ⟨_, ⟨trivial, mem_Ioi.2 h⟩, hz'.symm⟩)
      hε hcpp hcpt
      (fun z hz => ⟨hcpc z hz, fun h => (hcpU hz).2 (Or.inr h), fun h => h.elim
        (fun h => h.elim (hcpU hz).1.1.2 fun h => h (hcpU hz).1.1.1) (hcpU hz).1.2⟩)
      hcpR
      (fun z hz => fun ⟨w, hw, hwz⟩ => (hcpU hz).2 (Or.inl (hwz ▸ by
        obtain ⟨h0, h1, h2⟩ := hw
        have hwt : w ∈ cq.target := by
          rw [hcqt]; exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
        rw [hcqs w hwt]
        exact mem_image_of_mem e ⟨abs_le.1 (by linarith), by linarith, by linarith⟩)))
  have hmem : ∀ w, (|x₁| < ε' ∧ |w| < ε') → cq.symm !₂[x₁, w] = e (x₁, w) := fun w hw => by
    rw [hcqs _ (by rw [hcqt]; simpa using hw)]
    simp
  refine ⟨χ, x₁, hχp, hχt, fun z hz => ?_, fun i => disjoint_left.2 fun z hz hzi => ?_,
    fun z hz => ⟨hr ▸ (hχc z hz).2.1, (hχc z hz).2.2, fun h => (hχc z hz).1 (Or.inl (Or.inl h))⟩,
    ?_, ?_⟩
  · by_contra h
    exact (hχc z hz).1 (Or.inl (Or.inr h))
  · exact (hχc z hz).1 (Or.inr (mem_iUnion.2 ⟨i, hzi⟩))
  · rw [← hmem 0 ⟨hx₁, by simpa using hε'⟩, ← h₁]
    exact χ.map_target (hχt ▸ mem_univ _)
  · filter_upwards [hn₁, Ioo_mem_nhdsGT hε'] with w hw hw'
    rw [← hmem w ⟨hx₁, by rw [abs_of_pos hw'.1]; exact hw'.2⟩]
    exact hw.2

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] in
/-- The part above the tip of a finger. -/
theorem isPreconnected_above {χ : OpenPartialHomeomorph F.Closed E2} (hχ : χ.target = univ) :
    IsPreconnected (χ.symm '' {v | max 1 (fingerProfile (v 0)) < v 1}) := by
  set g : ℝ × ℝ → E2 := fun w => !₂[w.1, max 1 (fingerProfile w.1) + w.2]
  have hg : Continuous g := by
    have := contDiff_fingerProfile.continuous
    fun_prop
  have h : {v : E2 | max 1 (fingerProfile (v 0)) < v 1} = g '' (univ ×ˢ Ioi 0) := by
    ext v
    constructor
    · intro hv
      refine ⟨(v 0, v 1 - max 1 (fingerProfile (v 0))), ⟨trivial, mem_Ioi.2 (sub_pos.2 hv)⟩, ?_⟩
      ext l; fin_cases l <;> simp [g]
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩
      show max 1 (fingerProfile (g w 0)) < g w 1
      simp only [mem_Ioi] at hw
      have e0 : g w 0 = w.1 := by simp [g]
      have e1 : g w 1 = max 1 (fingerProfile w.1) + w.2 := by simp [g]
      rw [e0, e1]
      linarith
  rw [h]
  exact ((isPreconnected_univ.prod isPreconnected_Ioi).image g hg.continuousOn).image _
    (χ.continuousOn_symm.mono fun v _ => hχ ▸ mem_univ v)

variable {s} {s' : Stage F Q} {χ : OpenPartialHomeomorph F.Closed E2}
  {qq : F.Closed} {K : Set F.Closed}

/-- A chart from the tip of a finger, off a closed set, to the other family. -/
theorem exists_tipChart (hK : IsClosed K) (hpos : IsPositiveChart F.orientation χ)
    (hχ : χ.target = univ) (hχU : χ.source ⊆ F.surface)
    (hadd : ∀ i, Disjoint χ.source (range (F.added c i)))
    (hline : ∀ z ∈ χ.source, (z ∈ K ↔ χ z 1 = 1) ∧ (z ∈ s.fine.union c ↔ χ z 1 = 0) ∧
      z ∉ s.fine.union (!c))
    (hopp : s'.fine.union (!c) = s.fine.union (!c))
    (hgraph : ∀ z ∈ χ.source, z ∈ s'.fine.union c ↔ χ z 1 = fingerProfile (χ z 0))
    (hout : ∀ z ∉ χ.source, z ∈ s'.fine.union c ↔ z ∈ s.fine.union c)
    (hC : closure (connectedComponentIn (s.fine.off \ K) (χ.symm !₂[0, 3])) ⊆ F.surface)
    (hpre : IsPreconnected (connectedComponentIn (s.fine.off \ K) (χ.symm !₂[0, 3]) \ χ.symm ''
      {v | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ max 1 (fingerProfile (v 0))}))
    (hcl : qq ∈ closure (connectedComponentIn (s.fine.off \ K) (χ.symm !₂[0, 3])))
    (hqq : qq ∈ s.fine.union (!c)) (hqq' : qq ∉ s.fine.union c) (hqK : qq ∉ K) :
    ∃ ψ : OpenPartialHomeomorph F.Closed E2, IsPositiveChart F.orientation ψ ∧
      ψ.target = univ ∧ ψ.source ⊆ F.surface ∧
      (∀ i, Disjoint ψ.source (range (F.added c i))) ∧
      (∀ z ∈ ψ.source, z ∉ K ∧ (z ∈ s'.fine.union c ↔ ψ z 1 = 0) ∧
        (z ∈ s'.fine.union (!c) ↔ ψ z 1 = 1)) ∧
      ψ.symm 0 ∈ χ.source ∧ 1 < χ (ψ.symm 0) 1 := by
  have := ChartedSpace.locallyConnectedSpace ℂ F.Closed
  have hχs : ∀ v, χ.symm v ∈ χ.source := fun v => χ.map_target (hχ ▸ mem_univ v)
  have hχv : ∀ v, χ (χ.symm v) = v := fun v => χ.right_inv (hχ ▸ mem_univ v)
  have hχc : Continuous χ.symm := by
    rw [← continuousOn_univ, ← hχ]
    exact χ.continuousOn_symm
  set C := connectedComponentIn (s.fine.off \ K) (χ.symm !₂[0, 3])
  set Fing := χ.symm '' {v : E2 | |v 0| ≤ 3 / 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ max 1 (fingerProfile (v 0))}
  set O₂ := (s'.fine.off \ K) ∩ F.surface
  set top := χ.symm !₂[(0 : ℝ), 3]
  set R := connectedComponentIn O₂ top
  -- the part above the tip
  set T := χ.symm '' {v : E2 | max 1 (fingerProfile (v 0)) < v 1}
  have htopT : top ∈ T := ⟨_, by simp; linarith [fingerProfile_le_two 0], rfl⟩
  have hTC : T ⊆ C := (isPreconnected_above hχ).subset_connectedComponentIn htopT (by
    rintro _ ⟨v, hv, rfl⟩
    have h1 : 1 < v 1 := (le_max_left _ _).trans_lt hv
    refine ⟨s.fine.mem_off_iff.2 fun b => ?_, fun h => ?_⟩
    · rcases Bool.eq_or_eq_not b c with rfl | rfl
      · rw [(hline _ (hχs v)).2.1, hχv]; linarith
      · exact (hline _ (hχs v)).2.2
    · rw [(hline _ (hχs v)).1, hχv] at h; linarith)
  have hTF : Disjoint T Fing := disjoint_left.2 fun z ⟨v, hv, hvz⟩ ⟨w, hw, hwz⟩ => by
    obtain rfl : v = w := by rw [← hχv v, hvz, ← hwz, hχv]
    exact lt_irrefl (max 1 (fingerProfile (v 0))) (lt_of_lt_of_le (show _ < v 1 from hv) hw.2.2)
  have hCO : C \ Fing ⊆ O₂ := fun z ⟨hzC, hzF⟩ => by
    obtain ⟨hzoff, hzK⟩ := connectedComponentIn_subset _ _ hzC
    refine ⟨⟨s'.fine.mem_off_iff.2 fun b => ?_, hzK⟩, hC (subset_closure hzC)⟩
    rcases Bool.eq_or_eq_not b c with rfl | rfl
    swap
    · rw [hopp]; exact s.fine.mem_off_iff.1 hzoff _
    intro hu
    by_cases hz : z ∈ χ.source
    swap
    · exact s.fine.mem_off_iff.1 hzoff _ ((hout z hz).1 hu)
    have hg := (hgraph z hz).1 hu
    refine hzF ⟨χ z, ⟨?_, hg ▸ (fingerProfile_mem_Icc _).1, hg ▸ le_max_right _ _⟩, χ.left_inv hz⟩
    by_contra h
    refine s.fine.mem_off_iff.1 hzoff b ((hline z hz).2.1.2 (hg.trans (fingerProfile_eq_zero ?_)))
    have h' : |(3 / 2 : ℝ)| ≤ |χ z 0| := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; exact (not_le.1 h).le
    linarith [sq_le_sq.2 h']
  have hCR : C \ Fing ⊆ R :=
    hpre.subset_connectedComponentIn ⟨hTC htopT, disjoint_left.1 hTF htopT⟩ hCO
  -- compact parts of the first chart
  set Kt := χ.symm '' ((fun w : ℝ × ℝ => !₂[w.1, w.2]) '' (Icc (-1 : ℝ) 1 ×ˢ Icc (1 : ℝ) 3))
  have hKt : IsClosed Kt :=
    (((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).image hχc).isClosed
  set KF := χ.symm '' ((fun w : ℝ × ℝ => !₂[w.1, w.2]) '' (Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 3))
  have hKF : IsClosed KF :=
    (((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).image hχc).isClosed
  have hFK : Fing ⊆ KF := by
    rintro _ ⟨v, ⟨h0, h1, h2⟩, rfl⟩
    refine ⟨v, ⟨(v 0, v 1), ⟨abs_le.1 (h0.trans (by norm_num)), h1,
      h2.trans (max_le (by norm_num) ((fingerProfile_le_two _).trans (by norm_num)))⟩, ?_⟩, rfl⟩
    ext l; fin_cases l <;> simp
  have hqχ : qq ∉ χ.source := fun h => (hline qq h).2.2 hqq
  have hqA : qq ∉ s'.fine.union c := fun h => hqq' ((hout qq hqχ).1 h)
  have hsrcim : ∀ {A : Set E2}, qq ∉ χ.symm '' A := fun {A} ⟨v, _, hv⟩ => hqχ (hv ▸ hχs v)
  -- the box at the other family
  obtain ⟨ε', cq, hε', hcqp, hcqt, hcqU, hcqc, -, hcqR⟩ := exists_familyBox s hqq
    (by simpa using hqq') hK hqK hcl
    (((F.isOpen_surface.sdiff (s'.fine.isClosed_union c)).sdiff hK).sdiff (hKt.union hKF))
    ⟨⟨⟨hC hcl, hqA⟩, hqK⟩, fun h => h.elim hsrcim hsrcim⟩
  -- the box at the tip
  set B : Set E2 := {w | |w 0| < 1 / 4 ∧ |w 1| < 1 / 4}
  have hBo : IsOpen B :=
    (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
  set cp := (χ ≫ₕ (graphShear fingerProfile contDiff_fingerProfile.continuous
    0).toOpenPartialHomeomorph) ≫ₕ OpenPartialHomeomorph.ofSet B hBo
  have hcpp : IsPositiveChart F.orientation cp :=
    (hpos.trans (isPositiveChart_graphShear contDiff_fingerProfile 0)).trans
      (isPositiveChart_of_det_pos contDiff_id.contDiffOn contDiff_id.contDiffOn fun v _ => by
        show 0 < (fderiv ℝ (id : E2 → E2) v).det
        simp [ContinuousLinearMap.det])
  have hcpa : ∀ z, cp z = !₂[χ z 0, χ z 1 - fingerProfile (χ z 0)] := fun z => by
    show graphShear fingerProfile _ 0 (χ z) = _
    rw [graphShear_apply, sub_zero]
  have hcpt : cp.target = B := by
    ext w
    simp [cp, hχ]
  have hcps : ∀ z ∈ cp.source, z ∈ χ.source ∧ |χ z 0| < 1 / 4 ∧
      |χ z 1 - fingerProfile (χ z 0)| < 1 / 4 ∧ 1 < χ z 1 ∧ χ z 1 < 3 ∧
      max 1 (fingerProfile (χ z 0)) = fingerProfile (χ z 0) := fun z hz => by
    have hzB : cp z ∈ B := hcpt ▸ cp.map_source hz
    rw [hcpa] at hzB
    obtain ⟨h0, h1⟩ : |χ z 0| < 1 / 4 ∧ |χ z 1 - fingerProfile (χ z 0)| < 1 / 4 := by
      simpa [B] using hzB
    have hx : χ z 0 ^ 2 < 1 / 16 := by nlinarith [abs_lt.1 h0]
    have hP : fingerProfile (χ z 0) = 2 - χ z 0 ^ 2 := fingerProfile_eq (by linarith)
    obtain ⟨h2, h3⟩ := abs_lt.1 h1
    exact ⟨hz.1.1, h0, h1, by nlinarith, by nlinarith, max_eq_right (by nlinarith)⟩
  have hZ : ∀ z ∈ cp.source, z ∉ s'.fine.union (!c) ∧ z ∉ F.surfaceᶜ ∪ K ∪ s.addedUnion c :=
    fun z hz => by
      obtain ⟨hzχ, -, -, h1, -, -⟩ := hcps z hz
      refine ⟨hopp ▸ (hline z hzχ).2.2, ?_⟩
      rintro ((h | h) | h)
      · exact h (hχU hzχ)
      · exact h1.ne' ((hline z hzχ).1.1 h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hadd i) hzχ hi
  obtain ⟨ψ, x₀, -, hψp, hψt, hψc, -, hx₀, -, h₀, -, -, -⟩ :=
    Canon.Floer.Heegaard.exists_segmentChart (A := s'.fine.union (!c)) (B := s'.fine.union c)
      (Z := F.surfaceᶜ ∪ K ∪ s.addedUnion c) (R := R) (s'.fine.isClosed_union _)
      (((s'.fine.isOpen_off.sdiff hK).inter F.isOpen_surface).connectedComponentIn)
      isPreconnected_connectedComponentIn
      (fun z hz h => by
        obtain ⟨⟨hzoff, hzK⟩, hzS⟩ := connectedComponentIn_subset _ _ hz
        rcases h with (h | h) | ((h | h) | h)
        exacts [s'.fine.mem_off_iff.1 hzoff _ h, s'.fine.mem_off_iff.1 hzoff c h, h hzS, hzK h,
          s'.fine.mem_off_iff.1 hzoff c (by rw [s'.union_eq]; exact Or.inr h)])
      (fun U hU hUs ⟨z, hzU, hzR⟩ => (hU.subset_connectedComponentIn hzU (fun y hy => by
        have h := hUs hy
        refine ⟨⟨s'.fine.mem_off_iff.2 fun b => ?_, fun h' => h (Or.inr (Or.inl (Or.inr h')))⟩,
          by_contra fun h' => h (Or.inr (Or.inl (Or.inl h')))⟩
        exact (Bool.eq_or_eq_not b c).elim (fun e => e ▸ fun h' => h (Or.inl (Or.inr h')))
          fun e => e ▸ fun h' => h (Or.inl (Or.inl h')))).trans
        (connectedComponentIn_eq hzR).ge)
      hε' hcqp hcqt
      (fun z hz => by
        obtain ⟨⟨⟨hzS, hzA⟩, hzK⟩, -⟩ := hcqU hz
        refine ⟨hopp ▸ hcqc z hz, hzA, ?_⟩
        rintro ((h | h) | h)
        exacts [h hzS, hzK h, hzA (by rw [s'.union_eq]; exact Or.inr h)])
      (fun z hz h => hCR ⟨hcqR z hz h, fun h' => (hcqU hz).2 (Or.inr (hFK h'))⟩)
      (show (0 : ℝ) < 1 / 4 by norm_num) hcpp hcpt
      (fun z hz => ⟨(hgraph z (hcps z hz).1).trans (by rw [hcpa]; simp [sub_eq_zero]), hZ z hz⟩)
      (fun z hz h => by
        obtain ⟨hzχ, -, -, -, -, hmax⟩ := hcps z hz
        have hzT : z ∈ T := ⟨χ z, by
          show max 1 (fingerProfile (χ z 0)) < χ z 1
          rw [hmax]; simpa [hcpa] using h, χ.left_inv hzχ⟩
        exact hCR ⟨hTC hzT, disjoint_left.1 hTF hzT⟩)
      (fun z hz => fun ⟨w, hw, hwz⟩ => by
        obtain ⟨hzχ, h0, -, h1, h3, -⟩ := hcps z hz
        obtain ⟨w0, w1, w2⟩ := hw
        have hwt : w ∈ cq.target := by
          rw [hcqt]; exact ⟨by linarith, by rw [abs_lt]; constructor <;> linarith⟩
        refine (hcqU (hwz ▸ cq.map_target hwt)).2 (Or.inl ⟨χ z, ⟨(χ z 0, χ z 1),
          ⟨abs_le.1 (by linarith), h1.le, h3.le⟩, ?_⟩, χ.left_inv hzχ⟩)
        ext l; fin_cases l <;> simp)
  have h0 : ψ.symm 0 ∈ cp.source ∧ cp (ψ.symm 0) = !₂[x₀, 0] := by
    have hm : (!₂[x₀, 0] : E2) ∈ cp.target := by
      rw [hcpt]; exact ⟨by simpa using hx₀, by norm_num⟩
    rw [show (0 : E2) = !₂[0, 0] by ext l; fin_cases l <;> simp, h₀]
    exact ⟨cp.map_target hm, cp.right_inv hm⟩
  refine ⟨ψ, hψp, hψt, fun z hz => ?_, fun i => disjoint_left.2 fun z hz hzi => ?_,
    fun z hz => ⟨fun h => (hψc z hz).1 (Or.inl (Or.inr h)), (hψc z hz).2.2, (hψc z hz).2.1⟩,
    (hcps _ h0.1).1, (hcps _ h0.1).2.2.2.1⟩
  · by_contra h
    exact (hψc z hz).1 (Or.inl (Or.inl h))
  · exact (hψc z hz).1 (Or.inr (mem_iUnion.2 ⟨i, hzi⟩))

end Sutured.Nice.Stage
