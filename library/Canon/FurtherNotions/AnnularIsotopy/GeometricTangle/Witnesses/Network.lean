/-
Annular tangles without boxes, cut out of planar networks.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle
import Canon.Lemmas.AnnularIsotopy.AnnulusMarks
import Canon.Lemmas.AnnularIsotopy.ClosedCurves
import Canon.Lemmas.AnnularIsotopy.Closing
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Annular tangles cut out of planar networks without boxes

The annular tangles of V. F. R. Jones are cut out of planar networks
(`PlanarAlgebra.PlanarNetwork.IsAnnularTangle`).  When the network has no boxes, it is a system of
closed curves, and the annular tangle is the curve of a `GeometricTangle`.  Conversely, the curve of
a `GeometricTangle` can be closed up outside the annulus to a system of closed curves, so it is cut
out of a planar network without boxes.

* `ComparisonTheorems.AnnularIsotopy.Network.exists_curve_eq_of_isAnnularTangle`.
* `ComparisonTheorems.AnnularIsotopy.Network.exists_curve_eq_iff`.
-/

namespace ComparisonTheorems.AnnularIsotopy.Network

open Set Filter AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-! ### Systems of closed curves -/

section Closed

variable {C : CurveSystem} [IsEmpty (Fin C.m)]

/-- A system without arcs is the union of its closed curves. -/
theorem mem_support_iff {z : ℂ} :
    z ∈ C.support ↔ ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, C.curve (.inr c) t = z := by
  simp [CurveSystem.support]

/-- All points of a closed curve belong to the system. -/
theorem curve_mem_support (c : Fin C.l) (t : ℝ) : C.curve (.inr c) t ∈ C.support := by
  obtain ⟨t', ht', h⟩ := (C.periodic c).exists_mem_Ico one_pos t 0
  exact mem_support_iff.2 ⟨c, t', ⟨ht'.1, by simpa using ht'.2.le⟩, h.symm⟩

/-- Near a point of a closed curve of a system without arcs there are only the points of the curve
with nearby parameters. -/
theorem eventually_mem_image_of_isEmpty (c : Fin C.l) {t₀ : ℝ} {W : Set ℝ} (hW : W ∈ 𝓝 t₀) :
    ∀ᶠ y in 𝓝 (C.curve (.inr c) t₀), y ∈ C.support → y ∈ C.curve (.inr c) '' W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  set δ := min ε (1 / 3)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ' : δ ≤ 1 / 3 := min_le_right _ _
  set K : Set ℂ := (⋃ c' ∈ {c' | c' ≠ c}, C.curve (.inr c') '' Icc 0 1) ∪
    C.curve (.inr c) '' Icc (t₀ + δ) (t₀ + 1 - δ) with hK
  have hKc : IsClosed K := by
    refine IsClosed.union ((toFinite _).isClosed_biUnion fun c' _ => ?_) ?_ <;>
      exact (isCompact_Icc.image (C.smooth _).continuous).isClosed
  have hp : C.curve (.inr c) t₀ ∉ K := by
    rintro (h | ⟨t, ht, h⟩)
    · obtain ⟨c', hc', t, ht, h⟩ := mem_iUnion₂.1 h
      obtain ⟨t', ht', h'⟩ := (C.periodic c).exists_mem_Ico one_pos t₀ 0
      refine Set.disjoint_left.1 (C.disjoint (i := .inr c') (j := .inr c)
        fun hcc => hc' (Sum.inr.inj hcc)) ⟨t, ht, h⟩ ⟨t', ⟨ht'.1, by simpa using ht'.2.le⟩, h'.symm⟩
    · have hfr : ∀ s : ℝ, C.curve (.inr c) (Int.fract s) = C.curve (.inr c) s := fun s => by
        rw [Int.fract, ← (C.periodic c).sub_zsmul_eq ⌊s⌋ (x := s)]
        simp
      have h1 := C.injOn_loop c ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
        ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩ (by rw [hfr, hfr, h])
      obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 h1
      have h2 : (0 : ℝ) < n := by rw [← hn]; linarith [ht.1]
      have h3 : (n : ℝ) < 1 := by rw [← hn]; linarith [ht.2]
      have h4 : 0 < n := by exact_mod_cast h2
      have h5 : n < 1 := by exact_mod_cast h3
      omega
  filter_upwards [hKc.isOpen_compl.mem_nhds hp] with y hy hyC
  obtain ⟨c', t, ht, rfl⟩ := mem_support_iff.1 hyC
  obtain rfl : c' = c := by
    by_contra hne
    exact hy (Or.inl (mem_iUnion₂.2 ⟨c', hne, t, ht, rfl⟩))
  obtain ⟨t', ht', h⟩ := (C.periodic c').exists_mem_Ico one_pos t (t₀ - δ)
  refine ⟨t', hεW ?_, h.symm⟩
  by_contra hne
  refine hy (Or.inr ⟨t', ⟨?_, by linarith [ht'.2]⟩, h.symm⟩)
  by_contra hlt
  push Not at hlt
  refine hne ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  have := min_le_left ε (1 / 3 : ℝ)
  exact ⟨by linarith [ht'.1], by linarith⟩

/-- A system of closed curves has a real equation near each of its points; the vectors killed by
the derivative of the equation are those along the curve. -/
theorem exists_isLocalEquation_support (c : Fin C.l) (t₀ : ℝ) :
    ∃ (d : ℕ) (F : ℂ → Fin d → ℝ), d + 1 = Module.finrank ℝ ℂ ∧
      IsLocalEquation C.support (C.curve (.inr c) t₀) F ∧
      ∀ r : ℝ, fderiv ℝ F (C.curve (.inr c) t₀) (r • deriv (C.curve (.inr c)) t₀) = 0 := by
  have hF : IsLocalEquation (univ : Set ℝ) t₀ (fun _ : ℝ => (0 : Fin 0 → ℝ)) :=
    ⟨contDiff_const, fun v => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, mem_univ _, by simp⟩
  have hd := ((C.smooth (.inr c)).differentiable (by simp) t₀).hasDerivAt
  obtain ⟨d, F, h1, h2, h3⟩ := hF.exists_image (M' := C.support) (C.smooth (.inr c))
    (fun r s h => by
      rw [hd.hasFDerivAt.fderiv] at h
      exact smul_left_injective ℝ (C.regular (.inr c) t₀) (by simpa using h))
    (Eventually.of_forall fun t _ => curve_mem_support c t)
    (fun W hW => by simpa using eventually_mem_image_of_isEmpty c hW)
  refine ⟨d, F, by simpa using h1, h2, fun r => (h3 _).2 ⟨r, Subsingleton.elim _ _, ?_⟩⟩
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- A system of closed curves is a smooth curve. -/
theorem isSubmanifold_support : IsSubmanifold 1 C.support := by
  intro p hp
  obtain ⟨c, t, -, rfl⟩ := mem_support_iff.1 hp
  obtain ⟨d, F, h1, h2, -⟩ := exists_isLocalEquation_support c t
  exact ⟨d, F, h1, h2⟩

/-- Where a closed curve is not horizontal, the height is regular on the system. -/
theorem isSubmersiveOnAt_support {c : Fin C.l} {t : ℝ}
    (h : (deriv (C.curve (.inr c)) t).im ≠ 0) :
    IsSubmersiveOnAt 1 C.support Complex.imLm ⊤ (C.curve (.inr c) t) := by
  obtain ⟨d, F, h1, h2, h3⟩ := exists_isLocalEquation_support c t
  refine ⟨curve_mem_support c t, d, F, h1, h2, fun _ _ => trivial, fun w _ =>
    ⟨_, h3 (w / (deriv (C.curve (.inr c)) t).im), ?_⟩⟩
  simp [h]

/-- The union of the curves of a system is compact. -/
theorem isCompact_support (C : CurveSystem) : IsCompact C.support :=
  isCompact_iUnion fun s => isCompact_Icc.image (C.smooth s).continuous

end Closed

/-! ### Networks without boxes -/

variable {N : PlanarNetwork}

/-- A planar network without boxes has no arcs. -/
theorem isEmpty_arcs (hN : N.b = 0) : IsEmpty (Fin N.curves.m) := by
  refine ⟨fun a => ?_⟩
  obtain ⟨i, -⟩ := N.ends.mapsTo (mem_univ (a, true))
  exact (Fin.cast hN i).elim0

/-- A planar network without boxes consists of its curves. -/
theorem boxUnion_eq_empty (hN : N.b = 0) : boxUnion N.size N.chart = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, -⟩ := mem_iUnion.1 hz
  exact (Fin.cast hN i).elim0

/-- **Annular tangles without boxes.**  The annular tangle that a planar network without boxes cuts
out is the curve of an annular tangle whose boundaries have unshaded distinguished intervals. -/
theorem exists_curve_eq_of_isAnnularTangle (hN : N.b = 0) {a b : ShadedObj}
    (ha : markShade a = false) (hb : markShade b = false) {T : Set ℂ}
    (hT : N.IsAnnularTangle a.weight b.weight T) : ∃ G : GeometricTangle a b, G.curve = T := by
  classical
  have := isEmpty_arcs hN
  obtain ⟨hT, hfr, hmarks, hcross, P, ⟨hPsub, hPcomp, hPside⟩, hPb, hPa⟩ := hT
  have hcar : N.carrier = N.curves.support := by
    rw [PlanarNetwork.carrier, boxUnion_eq_empty hN, union_empty]
  rw [boxUnion_eq_empty hN, union_empty] at hPsub hPcomp hPside
  rw [hcar] at hT hfr
  set M := N.curves.support
  set A := annulus a.weight b.weight
  have hA : IsClosed A := isClosed_annulus _ _
  have hM : IsCompact M := isCompact_support _
  have hsub : ∀ p ∈ annulusMarks a.weight b.weight, ∃ c t, N.curves.curve (.inr c) t = p ∧
      (deriv (N.curves.curve (.inr c)) t).im ≠ 0 := fun p hp => by
    obtain ⟨c, t, ht, rfl⟩ := mem_support_iff.1 (hmarks hp).1
    exact ⟨c, t, rfl, hcross _ t ht hp⟩
  -- both shades occur near the points of the curve inside the annulus
  let s : ℂ → Bool := fun z => decide (z ∉ P)
  have hin : ∀ p ∈ M ∩ interior A, ∀ c, p ∈ closure {q ∈ A \ T | s q = c} := by
    rintro p ⟨hpM, hpA⟩ c
    obtain ⟨i, t, ht, rfl⟩ := mem_support_iff.1 hpM
    have hside := hPside (.inr i) t ht (by rintro ⟨x, -⟩; exact this.elim x.1)
    set v := deriv (N.curves.curve (.inr i)) t
    have hlim : ∀ e : ℝ, Tendsto (fun r : ℝ => N.curves.curve (.inr i) t + e * (r * Complex.I * v))
        (𝓝[>] 0) (𝓝 (N.curves.curve (.inr i) t)) := fun e => by
      have h1 : Continuous fun r : ℝ =>
        N.curves.curve (.inr i) t + e * (r * Complex.I * v) := by fun_prop
      have h2 := h1.tendsto 0
      simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hint := fun e => (hlim e).eventually (isOpen_interior.mem_nhds hpA)
    cases c
    · refine mem_closure_of_tendsto (hlim 1) ?_
      filter_upwards [hint 1, hside] with r hr hr'
      have h1 : N.curves.curve (.inr i) t + (1 : ℝ) * (r * Complex.I * v) ∈ P := by
        simpa using hr'.1
      refine ⟨⟨interior_subset hr, fun h => hPsub h1 (hT ▸ h).1⟩, ?_⟩
      simpa [s] using h1
    · refine mem_closure_of_tendsto (hlim (-1)) ?_
      filter_upwards [hint (-1), hside] with r hr hr'
      have h1 : N.curves.curve (.inr i) t + (-1 : ℝ) * (r * Complex.I * v) ∈ Mᶜ \ P := by
        have := hr'.2
        convert this using 1
        push_cast
        ring
      refine ⟨⟨interior_subset hr, fun h => h1.1 (hT ▸ h).1⟩, ?_⟩
      simpa [s] using h1.2
  refine ⟨⟨T, ⟨M, isSubmanifold_support, hT.symm, by rw [inter_comm, hfr], fun p hp => ?_⟩,
    ⟨s, ⟨fun z hz => ?_, fun p hp c => ?_⟩, ?_, ?_⟩, hT ▸ hM.inter_right hA⟩, rfl⟩
  · obtain ⟨c, t, rfl, h⟩ := hsub p hp
    exact isSubmersiveOnAt_support h
  · -- the shading is locally constant
    have hzM : z ∈ Mᶜ := fun h => hz.2 (hT ▸ ⟨h, hz.1⟩)
    have hnhds : connectedComponentIn Mᶜ z ∈ 𝓝 z :=
      (hM.isClosed.isOpen_compl.connectedComponentIn).mem_nhds (mem_connectedComponentIn hzM)
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_const (y := s z)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with w hw
    have heq := connectedComponentIn_eq hw
    by_cases hzP : z ∈ P
    · have hwP := hPcomp z hzP hw
      simp [s, hzP, hwP]
    · have hwP : w ∉ P := fun h => hzP (hPcomp w h (heq ▸ mem_connectedComponentIn hzM))
      simp [s, hzP, hwP]
  · -- both shades occur near every point of the curve
    rw [hT] at hp
    by_cases hpi : p ∈ interior A
    · exact hin p ⟨hp.1, hpi⟩ c
    · have hpm : p ∈ annulusMarks a.weight b.weight :=
        hfr ▸ ⟨⟨subset_closure hp.2, hpi⟩, hp.1⟩
      refine closure_minimal (fun q hq => hin q hq c) isClosed_closure ?_
      obtain ⟨L, hL, hLA⟩ := eventually_mem_annulus_iff hpm
      obtain ⟨i, t, rfl, ht⟩ := hsub p hpm
      obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hLA
      have hd := ((N.curves.smooth (.inr i)).differentiable (by simp) t).hasDerivAt
      have hd' : HasDerivAt (fun r => L (N.curves.curve (.inr i) r))
          (L (deriv (N.curves.curve (.inr i)) t)) t := L.hasFDerivAt.comp_hasDerivAt t hd
      have hfreq : ∃ᶠ r in 𝓝 t, L (N.curves.curve (.inr i) t) < L (N.curves.curve (.inr i) r) := by
        intro h
        have h0 := IsLocalMax.hasDerivAt_eq_zero (h.mono fun r hr => not_lt.1 hr) hd'
        rcases hL with rfl | rfl
        · exact ht h0
        · exact ht (by simpa using h0)
      rw [mem_closure_iff_frequently]
      refine hd.continuousAt.tendsto.frequently ((hfreq.and_eventually (hd.continuousAt.eventually
        (hUo.mem_nhds hpU))).mono fun r hr => ⟨curve_mem_support i r, ?_⟩)
      exact mem_interior.2 ⟨U ∩ {q | L (N.curves.curve (.inr i) t) < L q},
        fun q hq => (hU q hq.1).2 (le_of_lt hq.2),
        hUo.inter (isOpen_lt continuous_const L.continuous), hr.2, hr.1⟩
  · simp [s, hPa, ha]
  · simp [s, hPb, hb]

/-! ### Networks through a given tangle -/

/-- The shading of the complement of a smooth curve that crosses the boundary of the annulus
transversally restricts to a shading of what the curve leaves of the annulus. -/
theorem isShading_inter_annulus {j k : ℕ} {X : Set ℂ} {s : ℂ → Bool} (hs : IsShading univ X s)
    (hX : IsSubmanifold 1 X) (hfr : X ∩ frontier (annulus j k) ⊆ annulusMarks j k)
    (hm : ∀ p ∈ annulusMarks j k, IsSubmersiveOnAt 1 X Complex.imLm ⊤ p) :
    IsShading (annulus j k) (X ∩ annulus j k) s := by
  refine ⟨hs.1.mono fun z hz => ⟨trivial, fun h => hz.2 ⟨h, hz.1⟩⟩, fun p hp c => ?_⟩
  obtain ⟨g, v, hg, hv, hXg, hU⟩ : ∃ (g : ℂ → ℝ) (v : ℂ), ContDiff ℝ ∞ g ∧ fderiv ℝ g p v ≠ 0 ∧
      (∀ᶠ z in 𝓝 p, z ∈ X ↔ g z = 0) ∧ ∀ᶠ t : ℝ in 𝓝 0, p + t • v ∈ annulus j k := by
    by_cases hpi : p ∈ interior (annulus j k)
    · obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmanifold hX hp.1
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g p v ≠ 0 := by
        by_contra h
        push Not at h
        exact hd (ContinuousLinearMap.ext h)
      refine ⟨g, v, hg, hv, hXg, ?_⟩
      have h1 : Continuous fun t : ℝ => p + t • v := by fun_prop
      exact (h1.tendsto 0).eventually (by simpa using mem_interior_iff_mem_nhds.1 hpi)
    · have hpm := hfr ⟨hp.1, subset_closure hp.2, hpi⟩
      obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmersiveOnAt (hm p hpm)
      refine ⟨g, 1, hg, hd, hXg, ?_⟩
      filter_upwards [eventually_add_mem_frontier hpm] with t ht
      exact (isClosed_annulus j k).frontier_subset (by simpa using ht)
  have hd : fderiv ℝ g p ≠ 0 := fun h => hv (by rw [h]; rfl)
  obtain ⟨V, hV, hVs⟩ := exists_nhds_shading univ_mem hg hd hXg
  obtain ⟨e, he⟩ := hVs s hs.1 (hs.2 p hp.1)
  have hline : Tendsto (fun t : ℝ => p + t • v) (𝓝 0) (𝓝 p) := by
    have h1 : Continuous fun t : ℝ => p + t • v := by fun_prop
    simpa using h1.tendsto 0
  have hcl := mem_closure_pos_and_neg (U := annulus j k ∩ {z ∈ V | z ∈ X ↔ g z = 0})
    (hg.differentiable (by simp) p) (hXg.self_of_nhds.1 hp.1) hv
    (hU.and (hline.eventually (Filter.inter_mem hV hXg)))
  have hsub : ∀ P : ℝ → Prop, ¬P 0 → (∀ x, P x → (e ^^ decide (0 < x)) = c) →
      {q ∈ annulus j k ∩ {z ∈ V | z ∈ X ↔ g z = 0} | P (g q)} ⊆
        {q ∈ annulus j k \ (X ∩ annulus j k) | s q = c} := fun P h0 hP q hq => by
    have h1 : q ∉ X := fun h => h0 ((hq.1.2.2.1 h) ▸ hq.2)
    exact ⟨⟨hq.1.1, fun h => h1 h.1⟩, (he q ⟨hq.1.2.1, h1⟩).2.trans (hP _ hq.2)⟩
  rcases Bool.eq_false_or_eq_true (e ^^ c) with h | h
  · refine closure_mono (hsub (0 < ·) (lt_irrefl 0) fun x hx => ?_) hcl.1
    cases e <;> cases c <;> simp_all
  · refine closure_mono (hsub (· < 0) (lt_irrefl 0) fun x hx => ?_) hcl.2
    cases e <;> cases c <;> simp_all [hx.not_gt]

/-- A regular curve on a smooth curve `X` is not horizontal where `X` is not. -/
theorem deriv_im_ne_zero {X : Set ℂ} {γ : ℝ → ℂ} {t : ℝ}
    (hX : IsSubmersiveOnAt 1 X Complex.imLm ⊤ (γ t)) (hγ : DifferentiableAt ℝ γ t)
    (h0 : deriv γ t ≠ 0) (hγX : ∀ t, γ t ∈ X) : (deriv γ t).im ≠ 0 := by
  obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmersiveOnAt hX
  have h1 := (hg.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have h2 : HasDerivAt (g ∘ γ) 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (by filter_upwards [hγ.continuousAt.eventually hXg] with r hr using hr.1 (hγX r))
  intro him
  have h3 : deriv γ t = (deriv γ t).re • (1 : ℂ) := by apply Complex.ext <;> simp [him]
  have h4 := h1.unique h2
  rw [h3, map_smul, smul_eq_mul, mul_eq_zero, or_iff_left hd] at h4
  exact h0 (by rw [h3, h4, zero_smul])

/-- **Every tangle comes from a network.**  A set is the curve of an annular tangle whose boundaries
have unshaded distinguished intervals exactly when it is the annular tangle that some planar network
without boxes cuts out. -/
theorem exists_curve_eq_iff {a b : ShadedObj} (ha : markShade a = false) (hb : markShade b = false)
    {T : Set ℂ} : (∃ G : GeometricTangle a b, G.curve = T) ↔
      ∃ N : PlanarNetwork, N.b = 0 ∧ N.IsAnnularTangle a.weight b.weight T := by
  refine ⟨?_, fun ⟨N, hN, hT⟩ => exists_curve_eq_of_isAnnularTangle hN ha hb hT⟩
  rintro ⟨G, rfl⟩
  have hj : (0 : ℝ) ≤ a.weight := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ b.weight := Nat.cast_nonneg _
  obtain ⟨M, hM, hMT, hMfr, hMs⟩ := G.smooth
  obtain ⟨s, hs, hs0, hs1⟩ := G.shaded
  obtain ⟨X, hXc, hX, hXA, hXs⟩ := exists_isCompact_extension hM (hMT ▸ G.isCompact) hMfr hMs
  rw [hMT] at hXA
  set A := annulus a.weight b.weight
  have hA : IsClosed A := isClosed_annulus _ _
  have hXfr : X ∩ frontier A = annulusMarks a.weight b.weight := by
    rw [← hMfr, ← inter_eq_self_of_subset_right hA.frontier_subset, ← inter_assoc, ← inter_assoc,
      hXA, hMT]
  -- a shading of the plane that extends the one of the annulus
  obtain ⟨t, ht, hts⟩ : ∃ t, IsShading univ X t ∧ ∀ z ∈ A \ G.curve, t z = s z := by
    obtain ⟨t, ht⟩ := exists_isShading_of_isCompact hXc hX
    have htA := isShading_inter_annulus ht hX hXfr.le hXs
    rw [hXA] at htA
    obtain ⟨O, hOA, hO, hOc, hAO⟩ := exists_isPreconnected_annulus a.weight b.weight
    rcases eq_or_ne_of_shadings hO hOc hOA hAO G.isCompact.isClosed (fun p hp => by
      obtain ⟨g, hg, hd, hXg⟩ := exists_scalar_of_isSubmanifold hX (hXA.ge hp.1).1
      refine ⟨g, hg, hd, ?_⟩
      filter_upwards [hXg, hO.mem_nhds hp.2] with z hz hzO
      rw [← hz, ← hXA]
      exact and_iff_left (hOA hzO)) htA.1 hs.1 htA.2 hs.2 with h | h
    · exact ⟨t, ht, h⟩
    · have hnot : Continuous Bool.not := continuous_of_discreteTopology
      refine ⟨fun z => !t z, ⟨hnot.comp_continuousOn ht.1, fun p hp c => ?_⟩,
        fun z hz => (Bool.eq_not.2 (h z hz).symm).symm⟩
      simpa only [Bool.not_eq_eq_eq_not] using ht.2 p hp !c
  obtain ⟨C, hC, hCX, hcoh⟩ := exists_curveSystem hXc hX ht
  have hCm : IsEmpty (Fin C.m) := hC ▸ Fin.isEmpty
  have hend : range C.endpoint = ∅ := range_eq_empty_iff.2 ⟨fun x => hCm.elim x.1⟩
  have hbox : boxUnion (fun i : Fin 0 => i.elim0) (fun i => i.elim0) = ∅ := boxUnion_fin_zero _ _
  let N : PlanarNetwork :=
    { b := 0
      size := fun i => i.elim0
      chart := fun i => i.elim0
      chart_diffeo := fun i => i.elim0
      disjoint := fun i => i.elim0
      curves := C
      interior := hbox ▸ disjoint_empty _
      transversal := fun x => hCm.elim x.1
      ends := ⟨fun x => hCm.elim x.1, fun x => hCm.elim x.1, fun _ ⟨i, _⟩ => i.elim0⟩
      exits := fun a => hCm.elim a
      coherent := ⟨_, hbox ▸ hcoh⟩ }
  have hN : N.carrier = X := by
    rw [PlanarNetwork.carrier, boxUnion_eq_empty rfl, union_empty]
    exact hCX
  have hcorner : ∀ z ∈ frontier A, z ∉ annulusMarks a.weight b.weight → s z = false →
      z ∈ {z | z ∉ X ∧ t z = false} := fun z hz hzm hsz => by
    have hzX : z ∉ X := fun h => hzm (hXfr.le ⟨h, hz⟩)
    exact ⟨hzX, by rw [hts z ⟨hA.frontier_subset hz, fun h => hzX (hXA.ge h).1⟩, hsz]⟩
  refine ⟨N, rfl, by rw [hN, hXA], by rw [hN, inter_comm, hXfr], fun p hp => ⟨?_, ?_⟩, ?_,
    {z | z ∉ X ∧ t z = false}, hbox ▸ hcoh, ?_, ?_⟩
  · exact hCX.ge (hXfr.ge hp).1
  · exact hend ▸ notMem_empty p
  · rintro (i | i) t - hp
    · exact hCm.elim i
    · exact deriv_im_ne_zero (hXs _ hp) ((C.smooth _).differentiable (by simp) t) (C.regular _ t)
        fun t => hCX.le (curve_mem_support i t)
  · refine hcorner _ (mem_frontier_annulus.2 (Or.inl ?_)) (fun h => ?_) (hs1.trans hb)
    · norm_num
      constructor <;> nlinarith
    · rcases mem_annulusMarks.1 h with ⟨⟨i, -, -, h3⟩, -⟩ | ⟨⟨i, h1, -, h3⟩, -⟩
      · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        norm_num at h3
        linarith
      · have : (1 : ℝ) ≤ i := by exact_mod_cast h1
        norm_num at h3
        nlinarith
  · refine hcorner _ (mem_frontier_annulus.2 (Or.inr ?_)) (fun h => ?_) (hs0.trans ha)
    · norm_num
      linarith
    · rcases mem_annulusMarks.1 h with ⟨⟨i, h1, -, h3⟩, -⟩ | ⟨-, h4⟩
      · have : (1 : ℝ) ≤ i := by exact_mod_cast h1
        norm_num at h3
        linarith
      · norm_num at h4
        linarith

end ComparisonTheorems.AnnularIsotopy.Network
