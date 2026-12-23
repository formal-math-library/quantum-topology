/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BoundaryEdgeOrder
import Canon.Lemmas.Skein.Closure.SideOrder
import Canon.Lemmas.Skein.ClosedDomain.NormalCable
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Parts
import Canon.Bridge.Proofs.MullerBasisProof.Normal.StraightSimple
import Canon.Lemmas.Skein.MullerBasisProof.Straighten.FanInput
import Canon.Lemmas.Surface.NormalCurveNull
import Canon.Lemmas.Surface.NormalSign.FaceSign
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# The part in the surface of a normal curve is a simple diagram in positive position

Let `C` be a curve in normal position in the closure of a glued space `S` of ideal triangles.
Its part in `S` is a simple diagram: a loop of it in `S` bounds no disc, as it bounds none in
the closure, and an arc of it is not trivial, as it crosses the triangles without turning back.
A tangle over it at the heights of a function which increases along the edges of the closure
stands vertically and is positively ordered.

## Main statements

* `Surface.ClosurePattern.exists_homotopic_sideSet_of_isTrivialArc`: a trivial arc is homotopic
  with fixed ends into a boundary side.
* `Surface.ClosurePattern.isSimpleDiagram_preimage_incl`: the diagram.
* `Surface.ClosurePattern.isPositivelyOrdered_of_preimage_incl`: the tangle.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein Skein.PuncturedHalfPlane Topology

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e}

/-- **A trivial arc is homotopic with fixed ends into a boundary side.** -/
theorem exists_homotopic_sideSet_of_isTrivialArc (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {g : ℝ → IdealRealization side₀} (hg : ContinuousOn g (Icc 0 1))
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1,
      g s ∈ (𝓡∂ 2).boundary (IdealRealization side₀) ↔ s = 0 ∨ s = 1)
    (h : IsTrivialArc (𝓡∂ 2) (g '' Icc 0 1)) :
    ∃ (c ρ : Path (g 0) (g 1)) (B : BoundarySide side₀),
      (∀ s : unitInterval, c s = g s) ∧ c.Homotopic ρ ∧ ∀ s, ρ s ∈ sideSet B := by
  classical
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  obtain ⟨G, hG, hG0, hG1, hGe⟩ := h.exists_homotopy_boundary hg (mapsTo_image g _)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb0 := (hbd 0 hI0).2 (Or.inl rfl)
  let c : Path (g 0) (g 1) := ⟨⟨fun s => g s, hg.comp_continuous continuous_subtype_val
    fun s => s.2⟩, by simp, by simp⟩
  let ρ : Path (g 0) (g 1) := ⟨⟨fun s => G (1, s), hG.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) fun s => ⟨hI1, s.2⟩⟩,
    by simpa using hGe 1 hI1 0 hI0 hb0,
    by simpa using hGe 1 hI1 1 hI1 ((hbd 1 hI1).2 (Or.inr rfl))⟩
  obtain ⟨B, hB⟩ := mem_iUnion.1 (boundary_eq_iUnion_sideSet.subset hb0)
  refine ⟨c, ρ, B, fun s => rfl, ⟨?_⟩, fun s => ?_⟩
  · refine
      { toFun := fun p => G (p.1, p.2)
        continuous_toFun := hG.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
        map_zero_left := fun u => hG0 u u.2
        map_one_left := fun u => rfl
        prop' := fun r u hu => hGe r r.2 u u.2 ((hbd u u.2).2 ?_) }
    rcases hu with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rw [← connectedComponentIn_boundary_eq_sideSet hsurj hB]
    exact (isPreconnected_range ρ.continuous).subset_connectedComponentIn
      ⟨0, ρ.source⟩ (range_subset_iff.2 fun u => hG1 u u.2) (mem_range_self s)

variable {C : Set (IdealRealization P.side)}

/-- **The part in the surface of a normal curve is a simple diagram.** -/
theorem isSimpleDiagram_preimage_incl {k : P.Label → ℤ}
    (hC : (P.triangulation hsurj).IsNormalCurve C k) :
    IsSimpleDiagram (𝓡∂ 2) (P.incl ⁻¹' C) := by
  classical
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have := (P.triangulation hsurj).t2Space
  have := (P.triangulation hsurj).secondCountableTopology
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have := Fintype.ofFinite P.Face
  obtain ⟨N, U, hn, rfl, -⟩ := hC
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hm : IsSmoothMulticurve (⋃ i, range (U i)) := ⟨N, fun i => range (U i), fun i =>
    ⟨hn.toIsCurveSystem.isSmoothSimpleClosedCurve i, hn.not_boundsSmoothDisk_range hlam i⟩,
    hn.toIsCurveSystem.pairwise_disjoint_range, rfl⟩
  choose m τ f a b y hcut using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hlam (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  replace hcut : ∀ i, (P.triangulation hsurj).IsCutStructure (U i) (m i) (τ i) (f i) (a i) (b i)
    (y i) := hcut
  have hab : ∀ i j, b i j ≠ a i j := fun i j => ((hcut i).a_ne_b (hn.hasNoReturn i) j).symm
  have hinj : ∀ i s s', U i s = U i s' → ∃ K : ℤ, s' = s + K := fun i s s' h =>
    (hn.eq_imp i i s s' h).2
  -- the loops in the surface and the starts of the arcs
  let L := {i : Fin N // ∀ j, ∃ f₀, f i j = Sum.inl f₀}
  let A := {x : Σ i : Fin N, Fin (m i) //
    (∃ f₀, f x.1 (x.2 : ℕ) = Sum.inl f₀) ∧ ∀ g, f x.1 (((x.2 : ℕ) : ℤ) - 1) ≠ Sum.inl g}
  choose q g hpq hq1 hrun hq hg hgc hgb hgi hgn using fun x : A =>
    exists_arc_of_isCutStructure (hcut x.1.1) (hab x.1.1) (hinj x.1.1) x.2.1.choose_spec x.2.2
  have hloop : ∀ (l : L) (s : ℝ), U l.1 s ∈ range P.incl := fun l s => by
    obtain ⟨j, hj⟩ := (hcut l.1).exists_mem_Ico s
    exact mem_range_incl_of_eq_inl (hcut l.1) (l.2 j).choose_spec (Ico_subset_Icc_self hj)
  -- the parts cover
  have hcover : P.incl ⁻¹' (⋃ i, range (U i)) =
      (⋃ l : L, P.incl ⁻¹' range (U l.1)) ∪ ⋃ x : A, g x '' Icc 0 1 := by
    ext w
    simp only [mem_preimage, mem_iUnion, mem_union, mem_range]
    constructor
    · rintro ⟨i, s, hs⟩
      by_cases hl : ∀ j, ∃ f₀, f i j = Sum.inl f₀
      · exact Or.inl ⟨⟨i, hl⟩, s, hs⟩
      push Not at hl
      obtain ⟨j₁, hj₁⟩ := hl
      obtain ⟨j₀, hj₀⟩ := (hcut i).exists_mem_Ico s
      obtain ⟨j, f₀, hj, hsj⟩ := exists_inl_of_mem_range_incl (hcut i) hj₀ ⟨w, hs.symm⟩
      -- the run of the piece `j` starts after the last piece in a fan before it
      have hm0 := (hcut i).pos
      have hper : ∀ K : ℤ, ∀ g, f i (j₁ + K * m i) ≠ Sum.inl g := fun K g => by
        rw [(hcut i).f_add_mul]
        exact hj₁ g
      obtain ⟨p, ⟨hpj, hp⟩, hmax⟩ := Int.exists_greatest_of_bdd
        (P := fun p : ℤ => p ≤ j ∧ ∀ g, f i p ≠ Sum.inl g) ⟨j, fun p hp => hp.1⟩
        ⟨j₁ + (-(j₁ - j).natAbs : ℤ) * m i, by
          have h1 : ((j₁ - j).natAbs : ℤ) * 1 ≤ ((j₁ - j).natAbs : ℤ) * (m i : ℤ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hm0) (Int.natCast_nonneg _)
          rw [neg_mul]
          omega, hper _⟩
      have hpj' : p < j := lt_of_le_of_ne hpj fun e => hp f₀ (e ▸ hj)
      have hp1 : ∃ f₁, f i (p + 1) = Sum.inl f₁ := by
        by_contra hne
        have := hmax (p + 1) ⟨by omega, fun g e => hne ⟨g, e⟩⟩
        omega
      have hmz : (0 : ℤ) < m i := by exact_mod_cast hm0
      obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (p + 1) hmz.ne')
      have hdec : (r : ℤ) + (p + 1) / m i * m i = p + 1 := by
        rw [← hr, add_comm]
        exact Int.ediv_mul_add_emod _ _
      set K := (p + 1) / (m i : ℤ)
      have hrm : r < m i := by
        have := Int.emod_lt_of_pos (p + 1) hmz
        omega
      let x : A := ⟨⟨i, ⟨r, hrm⟩⟩, by
        obtain ⟨f₁, hf₁⟩ := hp1
        refine ⟨⟨f₁, ?_⟩, fun g => ?_⟩
        · have := (hcut i).f_add_mul r K
          rw [hdec, hf₁] at this
          exact this.symm
        · have := (hcut i).f_add_mul ((r : ℤ) - 1) K
          rw [show (r : ℤ) - 1 + K * m i = p by linarith] at this
          exact fun e => hp g (this.trans e)⟩
      have hjq : j < q x + K * m i := by
        by_contra hge
        rw [not_lt] at hge
        have h2 : ∀ g', f i (q x + K * m i) ≠ Sum.inl g' := fun g' => by
          rw [(hcut i).f_add_mul]
          exact hq x g'
        have h3 := hmax _ ⟨hge, h2⟩
        have := hpq x
        simp only [x] at this
        linarith
      right
      refine ⟨x, ?_⟩
      have hlt : (τ i) r < τ i (q x) := (hcut i).strictMono (hpq x)
      have hlo : τ i r + K ≤ s := by
        rw [← (hcut i).t_add_mul, hdec]
        exact ((hcut i).strictMono.monotone (by omega)).trans hsj.1
      have hhi : s ≤ τ i (q x) + K := by
        rw [← (hcut i).t_add_mul]
        exact hsj.2.trans ((hcut i).strictMono.monotone (by omega))
      refine ⟨(s - K - τ i r) / (τ i (q x) - τ i r),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      refine P.incl_injective ?_
      rw [hg x _ ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩]
      change U i (τ i r + (s - K - τ i r) / (τ i (q x) - τ i r) * (τ i (q x) - τ i r)) = _
      rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel, ← hs]
      simpa using (hn.periodic i).sub_int_mul_eq K (x := s)
    · rintro (⟨l, s, hs⟩ | ⟨x, s, hs, rfl⟩)
      · exact ⟨l.1, s, hs⟩
      · exact ⟨x.1.1, _, (hg x s hs).symm⟩
  -- the loops miss the boundary
  have hLint : ∀ l : L, Disjoint (P.incl ⁻¹' range (U l.1))
      ((𝓡∂ 2).boundary (IdealRealization side₀)) := fun l => by
    refine disjoint_left.2 fun w hw hb => ?_
    obtain ⟨s, hs⟩ := hw
    obtain ⟨j, hj⟩ := (hcut l.1).exists_mem_Ico s
    obtain ⟨f₀, hf₀⟩ := l.2 j
    rcases hj.1.eq_or_lt with e | e
    · exact (cut_time_mem_boundary_iff (hcut l.1) hf₀ (hs.symm.trans (congrArg _ e.symm))).1 hb _
        (l.2 (j - 1)).choose_spec
    · exact notMem_boundary_of_mem_Ioo (hcut l.1) hf₀ ⟨e, hj.2⟩ hs.symm hb
  -- the parts are disjoint
  have hdL : Pairwise (Function.onFun Disjoint fun l : L => P.incl ⁻¹' range (U l.1)) :=
    fun l l' hne => (hn.toIsCurveSystem.pairwise_disjoint_range
      fun h => hne (Subtype.ext h)).preimage _
  have hdA : Pairwise (Function.onFun Disjoint fun x : A => g x '' Icc 0 1) := by
    rintro ⟨⟨i, p⟩, hx⟩ ⟨⟨i', p'⟩, hx'⟩ hne
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', he⟩
    set x : A := ⟨⟨i, p⟩, hx⟩
    set x' : A := ⟨⟨i', p'⟩, hx'⟩
    have e : U i' _ = U i _ := ((hg x' s' hs').symm.trans (congrArg P.incl he)).trans (hg x s hs)
    obtain ⟨rfl, K, hK⟩ := hn.eq_imp _ _ _ _ e
    refine hne (Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
    have hK' := hK
    -- two runs with a common time start together
    have h1 := (hcut i').strictMono (hpq x)
    have h2 := (hcut i').strictMono (hpq x')
    simp only [x, x'] at h1 h2
    set u := τ i' (p : ℕ) + s * (τ i' (q x) - τ i' (p : ℕ))
    set u' := τ i' (p' : ℕ) + s' * (τ i' (q x') - τ i' (p' : ℕ))
    have hu : u ∈ Icc (τ i' (p : ℕ)) (τ i' (q x)) :=
      ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hu' : u + (0 : ℤ) ∈ Icc (τ i' (((p' : ℕ) : ℤ) + K * m i')) (τ i' (q x' + K * m i')) := by
      rw [(hcut i').t_add_mul, (hcut i').t_add_mul, hK']
      push_cast
      exact ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩
    rw [Int.cast_zero, add_zero] at hu'
    set p₁ := ((p' : ℕ) : ℤ) + K * m i' with hp₁
    have hle1 := (hcut i').strictMono.le_iff_le.1 (hu.1.trans hu'.2)
    have hle2 := (hcut i').strictMono.le_iff_le.1 (hu'.1.trans hu.2)
    have hfan₁ : ∀ g, f i' (p₁ - 1) ≠ Sum.inl g := fun g => by
      rw [hp₁, show ((p' : ℕ) : ℤ) + K * m i' - 1 = ((p' : ℕ) : ℤ) - 1 + K * m i' by ring,
        (hcut i').f_add_mul]
      exact hx'.2 g
    have heq : ((p : ℕ) : ℤ) = p₁ := by
      rcases lt_trichotomy ((p : ℕ) : ℤ) p₁ with h | h | h
      · obtain ⟨f₁, hf₁⟩ := hrun x (p₁ - 1) ⟨by simp only [x]; omega, by omega⟩
        exact absurd hf₁ (hfan₁ f₁)
      · exact h
      · obtain ⟨f₁, hf₁⟩ := hrun x' (((p : ℕ) : ℤ) - 1 - K * m i') ⟨by simp only [x']; omega,
          by omega⟩
        have := (hcut i').f_add_mul (((p : ℕ) : ℤ) - 1 - K * m i') K
        rw [sub_add_cancel, hf₁] at this
        exact absurd this (hx.2 f₁)
    have hK0 := IdealTriangulation.eq_of_eq_add_mul (Int.natCast_nonneg _)
      (by exact_mod_cast p'.2) (Int.natCast_nonneg _) (by exact_mod_cast p.2) heq
    rw [hp₁, hK0, zero_mul, add_zero] at heq
    exact_mod_cast heq
  have hdLA : ∀ (l : L) (x : A), Disjoint (P.incl ⁻¹' range (U l.1)) (g x '' Icc 0 1) := by
    intro l x
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs⟩ ⟨s', hs', rfl⟩
    obtain ⟨h, -⟩ := hn.eq_imp _ _ _ _ (hs.trans (hg x s' hs'))
    obtain ⟨⟨i, r⟩, hx⟩ := x
    obtain rfl : l.1 = i := h
    obtain ⟨f₁, hf₁⟩ := l.2 (((r : ℕ) : ℤ) - 1)
    exact hx.2 f₁ hf₁
  -- the parts as curves
  let cI : L → Set (IdealRealization side₀) := fun l => P.incl ⁻¹' range (U l.1)
  let γI : A → unitInterval → IdealRealization side₀ := fun x s => g x s
  have hrg : ∀ x, range (γI x) = g x '' Icc 0 1 := fun x => by
    ext w
    simp [γI]
  have hγc : ∀ x, Continuous (γI x) := fun x =>
    (hgc x).comp_continuous continuous_subtype_val fun s => s.2
  have hemb := P.isClosedEmbedding_incl hsurj
  have hcirc : ∀ l : L, IsSimpleClosedCurve (cI l) ∧ ¬ BoundsDisk (cI l) := fun l => by
    refine ⟨?_, fun hd => ?_⟩
    · obtain ⟨⟨γ, hγ, hγr⟩, -⟩ :=
        (hn.toIsCurveSystem.isSmoothSimpleClosedCurve l.1).isSimpleClosedCurve, trivial
      have hmem : ∀ z, γ z ∈ range P.incl := fun z => by
        obtain ⟨s, hs⟩ := hγr.subset (mem_range_self z)
        exact hs ▸ hloop l s
      choose γ₀ hγ₀ using hmem
      have hγe : P.incl ∘ γ₀ = γ := funext hγ₀
      refine ⟨γ₀, IsEmbedding.of_comp (hemb.toIsEmbedding.continuous_iff.2 (hγe ▸ hγ.continuous))
        hemb.continuous (hγe ▸ hγ), ?_⟩
      rw [← hemb.injective.preimage_image (range γ₀), ← range_comp, hγe, hγr]
    · obtain ⟨D, hD, hDc⟩ := hd
      have hd' : BoundsDisk (range (U l.1)) := by
        refine ⟨P.incl ∘ D, hemb.toIsEmbedding.comp hD, ?_⟩
        rw [image_comp, hDc, image_preimage_eq_iff.2]
        rintro _ ⟨s, rfl⟩
        exact hloop l s
      obtain ⟨γ, hγ, hγr, x₀, ⟨H⟩⟩ := hd'.isContractibleCurve
      have hmem : ∀ s, U l.1 s ∈ range γ := fun s => hγr.ge (mem_range_self s)
      choose φ hφ using hmem
      have hφc : Continuous φ :=
        hγ.continuous_iff.2 ((hn.contMDiff l.1).continuous.congr fun s => (hφ s).symm)
      refine hn.toIsCurveSystem.not_nullHomotopic orientation hm l.1 x₀
        ⟨fun p => H (projIcc 0 1 zero_le_one p.1, φ p.2), H.continuous.comp
          ((continuous_projIcc.comp continuous_fst).prodMk (hφc.comp continuous_snd)),
          fun s => ?_, fun s => ?_, fun u s => ?_⟩
      · simp [hφ s]
      · simp
      · have : φ (s + 1) = φ s := hγ.injective (by rw [hφ, hφ, hn.periodic l.1 s])
        simp only [this]
  -- the diagram
  obtain ⟨n₁, ⟨eL⟩⟩ := Finite.exists_equiv_fin L
  obtain ⟨n₂, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨⟨n₁, n₂, fun l => cI (eL.symm l), fun x => γI (eA.symm x),
    fun l => ⟨(hcirc _).1, (hcirc _).2, hLint _⟩,
    fun x => ⟨((hγc _).isClosedEmbedding fun s s' h => Subtype.ext
      (hgi _ s.2 s'.2 h)).isEmbedding, fun s => (hgb _ s s.2).trans
        (or_congr Set.Icc.coe_eq_zero Set.Icc.coe_eq_one)⟩,
    fun l l' hne => hdL fun h => hne (eL.symm.injective h),
    fun x x' hne => by
      rw [Function.onFun, hrg, hrg]
      exact hdA fun h => hne (eA.symm.injective h),
    fun l x => by rw [hrg]; exact hdLA _ _, ?_, ?_⟩, fun w hw => ?_⟩
  · rw [hcover]
    refine congrArg₂ (· ∪ ·) (eL.symm.surjective.iUnion_comp fun l => cI l).symm ?_
    rw [eA.symm.surjective.iUnion_comp fun x => range (γI x)]
    simp only [hrg]
  · rw [hcover]
    ext w
    constructor
    · rintro ⟨hw | hw, hb⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hw
        exact absurd hb (disjoint_left.1 (hLint l) hl)
      · obtain ⟨x, s, hs, rfl⟩ := mem_iUnion.1 hw
        refine ⟨eA x, ?_⟩
        rcases (hgb x s hs).1 hb with rfl | rfl
        · left; simp [γI]
        · right; simp [γI]
    · rintro ⟨x, hx⟩
      have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      rcases hx with rfl | rfl
      · exact ⟨Or.inr (mem_iUnion.2 ⟨eA.symm x, 0, hI0, rfl⟩), (hgb _ _ hI0).2 (Or.inl rfl)⟩
      · exact ⟨Or.inr (mem_iUnion.2 ⟨eA.symm x, 1, hI1, rfl⟩), (hgb _ _ hI1).2 (Or.inr rfl)⟩
  · -- no component is a trivial arc
    by_cases hwD : w ∈ P.incl ⁻¹' ⋃ i, range (U i)
    swap
    · rw [connectedComponentIn_eq_empty hwD] at hw
      obtain ⟨ψ, -, -, -, hψ⟩ := hw
      exact (Set.Nonempty.image ψ ⟨_, TwoPunctures.cornerCurve_eq_image_arch.ge
        (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩).ne_empty hψ
    let K : L ⊕ A → Set (IdealRealization side₀) := Sum.elim cI fun x => g x '' Icc 0 1
    have hK : ∀ j, _root_.IsClosed (K j) ∧ IsConnected (K j) := by
      rintro (l | x)
      · obtain ⟨γ, hγ, hγr⟩ := (hcirc l).1
        change _root_.IsClosed (cI l) ∧ IsConnected (cI l)
        rw [← hγr]
        exact ⟨(isCompact_range hγ.continuous).isClosed, isConnected_range hγ.continuous⟩
      · exact ⟨(isCompact_Icc.image_of_continuousOn (hgc x)).isClosed,
          (isConnected_Icc zero_le_one).image _ (hgc x)⟩
    have hd : Pairwise (Function.onFun Disjoint K) := by
      rintro (l | x) (l' | x') hne
      · exact hdL fun h => hne (congrArg Sum.inl h)
      · exact hdLA l x'
      · exact (hdLA l' x).symm
      · exact hdA fun h => hne (congrArg Sum.inr h)
    have hU : P.incl ⁻¹' (⋃ i, range (U i)) = ⋃ j, K j := by
      rw [hcover, iUnion_sum]
      rfl
    rw [hU] at hw hwD
    obtain ⟨j, hj⟩ := mem_iUnion.1 hwD
    rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint (fun j => (hK j).2)
      (fun j => (hK j).1) hd hj] at hw
    rcases j with l | x
    · obtain ⟨ψ, -, -, hψb, hψ⟩ := hw
      have h0 : arch (fun t => 2 * t - 1) 0 ∈ cornerCurve := by
        rw [TwoPunctures.cornerCurve_eq_image_arch]
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      exact disjoint_left.1 (hLint l) (hψ.subset (mem_image_of_mem ψ h0))
        ((hψb _).2 (by simp [arch_val_zero]))
    · obtain ⟨c, ρ, B, hc, hcρ, hρ⟩ :=
        exists_homotopic_sideSet_of_isTrivialArc hsurj (hgc x) (hgb x) hw
      exact hgn x c ρ B hc hcρ hρ

omit [Finite F] in
/-- **A tangle over the part in the surface of a curve of the closure**, at heights within `1`
of a function which increases by more than `2` along every boundary side, stands vertically. -/
theorem ordConnected_of_preimage_incl {gC : IdealRealization P.side → ℝ}
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hT : T.1.1 = {p | P.incl p.1 ∈ C ∧ |p.2 - gC (P.incl p.1)| ≤ 1})
    (z : IdealRealization side₀) : {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
  rw [hT]
  refine ⟨fun h₁ h1 h₂ h2 h hh => ⟨h1.1, ?_⟩⟩
  have a1 := abs_le.1 h1.2
  have a2 := abs_le.1 h2.2
  exact abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩

/-- **The positive order.**  A tangle over the part in the surface of a curve of the closure, at
heights within `1` of a function which increases by more than `2` along every boundary side in
the order of its parameter, is positively ordered. -/
theorem isPositivelyOrdered_of_preimage_incl (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {gC : IdealRealization P.side → ℝ}
    (hmono : ∀ e, ∀ p ∈ C ∩ (P.triangulation hsurj).edgeSet e,
      ∀ q ∈ C ∩ (P.triangulation hsurj).edgeSet e,
        P.sidePos hsurj e p < P.sidePos hsurj e q → gC p + 2 < gC q)
    {T : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀)}
    (hT : T.1.1 = {p | P.incl p.1 ∈ C ∧ |p.2 - gC (P.incl p.1)| ≤ 1}) :
    T.IsPositivelyOrdered (IdealRealization.orientation (side := side₀)) := by
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  intro p hp q hq hpr
  rw [hT] at hp hq
  obtain ⟨ψ, hψ, v, -, w, -, hv, hw, hlt, hvp, hwq⟩ := id hpr
  set B := (𝓡∂ 2).boundary (IdealRealization side₀)
  have hpB : p.1 ∈ B := hvp ▸ (hψ.2.2.2 _).2 hv
  have hqc : q.1 ∈ connectedComponentIn B p.1 := by
    refine (isPreconnected_range (hψ.1.continuous.comp
      HalfPlaneBoundary.continuous_bpt)).subset_connectedComponentIn
      ⟨v.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hv, hvp]⟩ ?_
      ⟨w.1 1, by rw [Function.comp_apply, ← HalfPlaneBoundary.eq_bpt hw, hwq]⟩
    rintro _ ⟨s, rfl⟩
    exact (hψ.2.2.2 _).2 (HalfPlaneBoundary.bpt_val_zero s)
  obtain ⟨b, hb⟩ := mem_iUnion.1 (boundary_eq_iUnion_sideSet.subset hpB)
  rw [connectedComponentIn_boundary_eq_sideSet hsurj hb] at hqc
  obtain ⟨X, hX, hXe⟩ := hb
  obtain ⟨Y, hY, hYe⟩ := hqc
  have hnc : ¬ IsCompact (connectedComponentIn B p.1) := by
    rw [connectedComponentIn_boundary_eq_sideSet hsurj ⟨X, hX, hXe⟩, sideSet_eq]
    exact not_isCompact_of_sideSet_subset (r := 0) one_pos fun z hz _ => hz
  have hasymm := BoundaryDirection.not_boundaryPrecedes_symm hnc hpr
  rcases lt_trichotomy ((X : Fin 3 → ℝ) (b.1.2 + 1)) ((Y : Fin 3 → ℝ) (b.1.2 + 1)) with h | h | h
  · have hedge : ∀ (Z : idealTriangle) (z : IdealRealization side₀ × ℝ),
        (Z : Fin 3 → ℝ) (b.1.2 + 2) = 0 → IdealRealization.mk side₀ b.1.1 Z = z.1 →
        P.incl z.1 ∈ C → P.incl z.1 ∈
          C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ b.1.1 b.1.2)) := by
      intro Z z hZ hZe hz
      refine ⟨hz, ?_⟩
      rw [← hZe]
      exact (P.triangulation hsurj).faceMap_mem_edgeSet (f := Sum.inl b.1.1) (k := b.1.2) hZ
    have hg := hmono _ _ (hedge X p hX hXe hp.1) _ (hedge Y q hY hYe hq.1) (by
      rw [← hXe, ← hYe, P.sidePos_incl_mk hsurj b hX, P.sidePos_incl_mk hsurj b hY]
      exact h)
    have a1 := abs_le.1 hp.2
    have a2 := abs_le.1 hq.2
    linarith
  · have hXY : X = Y := DiagonalExchange.ext_at b.1.2
      (by linarith [idealTriangle_sum X.2 b.1.2, idealTriangle_sum Y.2 b.1.2]) h
      (hX.trans hY.symm)
    refine absurd ?_ hasymm
    rw [hXY, hYe] at hXe
    rw [← hXe] at hpr ⊢
    exact hpr
  · refine absurd ?_ hasymm
    rw [← hXe, ← hYe]
    exact MullerSmoothing.boundaryPrecedes_of_param_lt hsurj b hX hY h

end Surface.ClosurePattern
