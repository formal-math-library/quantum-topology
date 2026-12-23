/-
A collar of a bordered diagram in which the arcs are radial.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.BorderedFloer.CompactDiagram.Basic
import Canon.Lemmas.BorderedFloer.CompactDiagram.EndGraph
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Straightening
import Canon.Lemmas.Surface.TypeCompact

/-!
# Radial collars

The arcs of a bordered diagram on a compact surface end transversely on the boundary.  In a suitable
collar they are rays there, and the circles stay out of it.

## Main definitions

* `BorderedFloer.CompactBorderedDiagram.IsRadialCollar`: the collar.

## Main results

* `BorderedFloer.CompactBorderedDiagram.exists_isRadialCollar`: it exists.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace BorderedFloer.CompactBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (D : CompactBorderedDiagram Z)

instance : T2Space D.Surface := D.isOfType.t2Space

instance : CompactSpace D.Surface := D.isOfType.compactSpace

/-- The image of an arc. -/
def arcSet (i : Fin (2 * k)) : Set D.Surface :=
  D.arc i '' Icc 0 1

/-- Images of arcs are compact. -/
theorem isCompact_arcSet (i : Fin (2 * k)) : IsCompact (D.arcSet i) :=
  isCompact_Icc.image_of_continuousOn (D.arc_spec.1 i).1.continuousOn

/-- **The end of an arc in a collar** is the graph of a smooth function of the height. -/
theorem exists_endGraph_arc {c : EuclideanHalfSpace 1 × Circle → D.Surface}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c) {z : Circle}
    (hz : (𝓡∂ 2).IsBoundaryPoint (c (halfLineMk 0, z))) {i : Fin (2 * k)}
    (hi : c (halfLineMk 0, z) ∈ D.arcSet i) :
    ∃ σ : ℝ → Circle, (∃ V ∈ 𝓝 (0 : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ σ V) ∧ σ 0 = z ∧
      ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), 0 ≤ p.1 →
        (c (halfLineMk p.1, p.2) ∈ D.arcSet i ↔ p.2 = σ p.1) := by
  obtain ⟨hγ, hγi, hb, hout0, hout1, -⟩ := D.arc_spec.1 i
  obtain ⟨t, ht, htz⟩ := hi
  rcases ((hb t ht).2.1 (htz ▸ hz)) with rfl | rfl
  · exact exists_endGraph hc hci hγ hγi htz hout0
  -- the arc run through backwards
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have himg : (fun t => D.arc i (1 - t)) '' Icc 0 1 = D.arcSet i := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hrev ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨1 - t, hrev ht, by simp⟩
  rw [← himg]
  refine exists_endGraph hc hci (γ := fun t => D.arc i (1 - t))
    (hγ.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hrev)
    (fun s hs t ht h => by simpa using hγi (hrev hs) (hrev ht) h) (by simpa using htz) ?_
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.arc i) (Icc 0 1) 1
  have h1 : ∀ a : ℝ, a = 1 → HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (D.arc i) (Icc 0 1) a T := by
    rintro _ rfl
    exact ((hγ 1 ht).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 1 - t) (Icc 0 1) 0
      (-ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_sub 1).hasFDerivWithinAt.hasMFDerivWithinAt
  have h3 := ((h1 (1 - 0) (sub_zero 1)).comp 0 h2 hrev).mfderivWithin
    (uniqueDiffOn_Icc one_pos 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt
  obtain ⟨hb1, hneg⟩ := (isOutwardPointing_iff_apply_zero_neg _ _).1 hout1
  refine (isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨by simpa using hb1, ?_⟩
  let V : EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => D.arc i (1 - t)) (Icc 0 1) 0 (1 : ℝ)
  have h4 : V = -T 1 := (DFunLike.congr_fun h3 (1 : ℝ)).trans (by
    show T ((-ContinuousLinearMap.id ℝ ℝ) 1) = _
    simp)
  have h5 : -V = T 1 := by rw [h4, neg_neg]
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h5).trans_lt hneg

/-- The map `c` is a collar of the boundary, against the orientation, which misses the circles, has
the basepoint in the direction `1` and the arcs as the rays in the directions `foot`. -/
structure IsRadialCollar (foot : Fin (4 * k) → ℝ) (c : EuclideanHalfSpace 1 × Circle → D.Surface) :
    Prop where
  /-- The collar is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c
  /-- The collar is injective. -/
  injective : Injective c
  /-- The collar reverses orientation. -/
  reverses : (BordismB.halfLine.prod _root_.Surface.circleOrientation).Reverses D.orientation c
  /-- The basepoint is in the direction `1`. -/
  basepoint_eq : c (halfLineMk 0, 1) = D.basepoint
  /-- The collar begins at the boundary. -/
  isBoundaryPoint_iff : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ ∃ z, c (halfLineMk 0, z) = x
  /-- The collar misses the α-circles. -/
  alpha_ne : ∀ i t p, D.alpha i t ≠ c p
  /-- The collar misses the β-circles. -/
  beta_ne : ∀ j t p, D.beta j t ≠ c p
  /-- The directions follow one another. -/
  strictMono : StrictMono foot
  /-- The directions come after the basepoint. -/
  foot_mem : ∀ q, foot q ∈ Ioo 0 (2 * π)
  /-- The arcs are rays. -/
  mem_arcSet : ∀ i p, c p ∈ D.arcSet i ↔ ∃ q, Z.matching q = i ∧ p.2 = Circle.exp (foot q)

/-- **A radial collar exists.** -/
theorem exists_isRadialCollar : ∃ foot c, D.IsRadialCollar foot c := by
  classical
  obtain ⟨rim, foot, hrim, hbd, hbase, hmono, hfoot, harc⟩ := D.boundary_spec
  have hrev : ∀ c : EuclideanHalfSpace 1 × Circle → D.Surface,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c → (∀ z, c (halfLineMk 0, z) = rim z) →
      (BordismB.halfLine.prod _root_.Surface.circleOrientation).Reverses D.orientation c :=
    let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) D.Surface := D.chartedSpace
    have : IsManifold (𝓡∂ (1 + 1)) ∞ D.Surface := D.isManifold
    fun c hc hc0 => Orientation.IsBoundary.reverses_collar (m := 1) hbd hc hc0
  obtain ⟨c₀, hc₀, hc₀i, hc₀0⟩ : ∃ c : EuclideanHalfSpace 1 × Circle → D.Surface,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Injective c ∧
      ∀ z, c (halfLineMk 0, z) = rim z := by
    let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) D.Surface := D.chartedSpace
    have : IsManifold (𝓡∂ (1 + 1)) ∞ D.Surface := D.isManifold
    obtain ⟨c, h1, h2, h3, -⟩ := Orientation.IsBoundary.exists_collar_reverses (m := 1) hbd hrim
    exact ⟨c, h1, h2, h3⟩
  have hrimb : ∀ z, (𝓡∂ 2).IsBoundaryPoint (rim z) := fun z =>
    hbd.2.2.1.subset (mem_range_self z)
  set feet : Fin (2 * k) → Set Circle := fun i =>
    {z | ∃ q, Z.matching q = i ∧ z = Circle.exp (foot q)}
  set P : Set Circle := range fun q => Circle.exp (foot q)
  set K : Set D.Surface := ⋃ i, D.arcSet i
  have hP : P.Finite := finite_range _
  have hfeet : ∀ z i, rim z ∈ D.arcSet i ↔ z ∈ feet i := fun z i => by
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      obtain ⟨s, hs, hst⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos t
      rw [hst] at h ⊢
      obtain ⟨q, hq, rfl⟩ := (harc i s hs).1 h
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (harc i _ (Ioo_subset_Ico_self (hfoot q))).2 ⟨q, hq, rfl⟩
  have hfeetP : ∀ i, feet i ⊆ P := by
    rintro i z ⟨q, -, rfl⟩
    exact mem_range_self q
  have hPfeet : ∀ z ∈ P, ∃ i, z ∈ feet i := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, q, rfl, rfl⟩
  -- next to a point of one arc there are no others
  have honly : ∀ {i : Fin (2 * k)} {x : D.Surface}, x ∈ D.arcSet i →
      ∀ᶠ y in 𝓝 x, y ∈ K ↔ y ∈ D.arcSet i := fun {i x} hx => by
    have h1 : ∀ᶠ y in 𝓝 x, ∀ i', i' ≠ i → y ∉ D.arcSet i' := by
      refine eventually_all.2 fun i' => ?_
      by_cases h : i' = i
      · exact Eventually.of_forall fun y h' => absurd h h'
      · filter_upwards [(D.isCompact_arcSet i').isClosed.isOpen_compl.mem_nhds fun h' =>
          disjoint_left.1 (D.arc_spec.2 h) h' hx] with y hy _ using hy
    filter_upwards [h1] with y hy
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩
    obtain ⟨i', hi'⟩ := mem_iUnion.1 h
    by_contra h2
    exact hy i' (fun h3 => h2 (h3 ▸ hi')) hi'
  have hKc : IsClosed K := isClosed_iUnion_of_finite fun i => (D.isCompact_arcSet i).isClosed
  have hK : ∀ z, rim z ∈ K ↔ z ∈ P := fun z => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hfeetP i ((hfeet z i).1 hi)
    · obtain ⟨i, hi⟩ := hPfeet z h
      exact mem_iUnion.2 ⟨i, (hfeet z i).2 hi⟩
  have hc₀t : ∀ z, Tendsto (fun p : ℝ × Circle => c₀ (halfLineMk p.1, p.2)) (𝓝 (0, z))
      (𝓝 (rim z)) := fun z => by
    have h := (hc₀.contMDiff.continuous.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
      continuous_snd)).tendsto ((0 : ℝ), z)
    rw [← hc₀0 z]
    exact h
  have hgraph : ∀ z ∈ P, ∃ σ : ℝ → Circle,
      (∃ V ∈ 𝓝 (0 : ℝ), ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ σ V) ∧ σ 0 = z ∧
      ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), 0 ≤ p.1 → (c₀ (halfLineMk p.1, p.2) ∈ K ↔ p.2 = σ p.1) := by
    intro z hz
    obtain ⟨i, hi⟩ := hPfeet z hz
    have hzi := (hfeet z i).2 hi
    rw [← hc₀0] at hzi
    obtain ⟨σ, h1, h2, h3⟩ := D.exists_endGraph_arc hc₀ hc₀i (by rw [hc₀0]; exact hrimb z) hzi
    refine ⟨σ, h1, h2, ?_⟩
    rw [hc₀0] at hzi
    filter_upwards [h3, (hc₀t z).eventually (honly hzi)] with p hp hp' h0
    rw [hp', hp h0]
  choose! σ hσV hσ0 hσg using hgraph
  have hsep : ∀ z, ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), ∀ z' ∈ P, z' ≠ z → p.2 ≠ σ z' p.1 := fun z => by
    refine (eventually_all_finite hP).2 fun z' hz' => ?_
    by_cases h : z' = z
    · exact Eventually.of_forall fun p hp => absurd h hp
    obtain ⟨V, hV, hVs⟩ := hσV z' hz'
    have h1 : Tendsto (fun p : ℝ × Circle => σ z' p.1) (𝓝 (0, z)) (𝓝 z') := by
      have h2 := (hVs.continuousOn.continuousAt hV).tendsto.comp
        (continuous_fst.tendsto ((0 : ℝ), z))
      rwa [hσ0 z' hz'] at h2
    filter_upwards [((continuous_snd.tendsto ((0 : ℝ), z)).prodMk_nhds h1).eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds (show (z, z') ∉ diagonal Circle from Ne.symm h))]
      with p hp _ using hp
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hΦΨ, hΦ0, hW⟩ :=
    FurtherProofs.InstantonKnot.exists_straightening (I := 𝓡 1) hP (a := 0)
      (W := {p : ℝ × Circle | (0 ≤ p.1 ∧ c₀ (halfLineMk p.1, p.2) ∈ K) ∨
        (p.1 < 0 ∧ ∃ z ∈ P, p.2 = σ z p.1)}) (fun z hz => by
        obtain ⟨V, hV, hVs⟩ := hσV z hz
        refine ⟨V, hV, σ z, hVs, hσ0 z hz, ?_⟩
        filter_upwards [hσg z hz, hsep z] with p hp hp'
        rcases le_or_gt 0 p.1 with h0 | h0
        · exact ⟨fun h => (hp h0).1 (h.resolve_right fun h' => h0.not_gt h'.1).2,
            fun h => .inl ⟨h0, (hp h0).2 h⟩⟩
        · refine ⟨fun h => ?_, fun h => .inr ⟨h0, z, hz, h⟩⟩
          obtain ⟨-, z', hz', h⟩ := h.resolve_left fun h' => h0.not_ge h'.1
          by_contra h2
          exact hp' z' hz' (fun h3 => h2 (h3 ▸ h)) h) (fun z hz => by
        filter_upwards [hsep z, (hc₀t z).eventually (hKc.isOpen_compl.mem_nhds (mt (hK z).1 hz))]
          with p hp hp'
        rintro (h | ⟨-, z', hz', h⟩)
        · exact hp' h.2
        · exact hp z' hz' (fun h3 => hz (h3 ▸ hz')) h)
  -- the straightened collar
  have hpush : ∀ {F : ℝ × Circle → Circle}, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ F →
      ContMDiff ((𝓡∂ 1).prod (𝓡 1)) ((𝓡∂ 1).prod (𝓡 1)) ∞
        fun p : EuclideanHalfSpace 1 × Circle => (p.1, F (halfLineCoord p.1, p.2)) := fun hF =>
    contMDiff_fst.prodMk (hF.comp ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk
      contMDiff_snd))
  let T : (EuclideanHalfSpace 1 × Circle) ≃ₘ⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
      (EuclideanHalfSpace 1 × Circle) :=
    ⟨⟨fun p => (p.1, Φ (halfLineCoord p.1, p.2)), fun p => (p.1, Ψ (halfLineCoord p.1, p.2)),
      fun p => Prod.ext rfl (hΨΦ _ _), fun p => Prod.ext rfl (hΦΨ _ _)⟩, hpush hΦ, hpush hΨ⟩
  have hc₁ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c₀ ∘ T) := fun p =>
    (T.isLocalDiffeomorph p).comp _ _ (hc₀ (T p))
  have hc₁i : Injective (c₀ ∘ T) := hc₀i.comp T.injective
  have hc₁0 : ∀ z, (c₀ ∘ T) (halfLineMk 0, z) = rim z := fun z => by
    show c₀ (halfLineMk 0, Φ (halfLineCoord (halfLineMk 0), z)) = rim z
    rw [halfLineCoord_mk_of_nonneg le_rfl, hΦ0, hc₀0]
  have hc₁t : ∀ z, Tendsto (fun p : ℝ × Circle => (c₀ ∘ T) (halfLineMk p.1, p.2)) (𝓝 (0, z))
      (𝓝 (rim z)) := fun z => by
    have h := (hc₁.contMDiff.continuous.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
      continuous_snd)).tendsto ((0 : ℝ), z)
    rw [← hc₁0 z]
    exact h
  have hc₁K : ∀ᶠ t : ℝ in 𝓝 0, ∀ z, 0 ≤ t → ((c₀ ∘ T) (halfLineMk t, z) ∈ K ↔ z ∈ P) := by
    filter_upwards [hW] with t ht z h0
    have h1 : (c₀ ∘ T) (halfLineMk t, z) = c₀ (halfLineMk t, Φ (t, z)) := by
      show c₀ (halfLineMk t, Φ (halfLineCoord (halfLineMk t), z)) = _
      rw [halfLineCoord_mk_of_nonneg h0]
    rw [h1, ← ht z]
    exact ⟨fun h => .inl ⟨h0, h⟩, fun h => (h.resolve_right fun h' => h0.not_gt h'.1).2⟩
  -- the circles are closed and inside
  set C : Set D.Surface := (⋃ i, range (D.alpha i)) ∪ ⋃ j, range (D.beta j)
  have hC : IsClosed C := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.circle_spec.2.1 i).1.contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j =>
        (isCompact_range (D.circle_spec.1 j).1.contMDiff.continuous).isClosed)
  have hCrim : ∀ z, rim z ∉ C := fun z h => by
    have h1 : rim z ∈ (𝓡∂ 2).interior D.Surface := by
      rcases h with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · exact (D.circle_spec.2.1 i).2 hi
      · exact (D.circle_spec.1 i).2 hi
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 h1 (hrimb z)
  have hfin : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ (univ : Set Circle), 0 ≤ t →
      (c₀ ∘ T) (halfLineMk t, z) ∉ C ∧
        ∀ i, (c₀ ∘ T) (halfLineMk t, z) ∈ D.arcSet i ↔ z ∈ feet i := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
    have h1 : ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), p.2 ∈ P → p.2 = z := by
      have h2 := (hP.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds
        (show z ∈ (P \ {z})ᶜ from fun h => h.2 rfl)
      filter_upwards [(continuous_snd.tendsto ((0 : ℝ), z)).eventually h2] with p hp hpP
      by_contra h
      exact hp ⟨hpP, h⟩
    have h3 : ∀ i, ∀ᶠ p : ℝ × Circle in 𝓝 (0, z), 0 ≤ p.1 →
        ((c₀ ∘ T) (halfLineMk p.1, p.2) ∈ D.arcSet i ↔ p.2 ∈ feet i) := fun i => by
      by_cases hi : rim z ∈ D.arcSet i
      · filter_upwards [h1, (hc₁t z).eventually (honly hi),
          (continuous_fst.tendsto ((0 : ℝ), z)).eventually hc₁K] with p hp hp' hp'' h0
        rw [← hp', hp'' _ h0]
        exact ⟨fun h => (hp h).symm ▸ (hfeet z i).1 hi, fun h => hfeetP i h⟩
      · filter_upwards [h1, (hc₁t z).eventually
          ((D.isCompact_arcSet i).isClosed.isOpen_compl.mem_nhds hi)] with p hp hp' _
        exact iff_of_false hp' fun h => hi ((hfeet z i).2 (hp (hfeetP i h) ▸ h))
    filter_upwards [eventually_all.2 h3, (hc₁t z).eventually (hC.isOpen_compl.mem_nhds (hCrim z))]
      with p hp hp' h0 using ⟨hp', fun i => hp i h0⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hfin
  have hlow : ∀ p : EuclideanHalfSpace 1 × Circle, ∃ x : EuclideanHalfSpace 1,
      shrunkCollar (c₀ ∘ T) δ p = (c₀ ∘ T) (x, p.2) ∧ (c₀ ∘ T) (x, p.2) ∉ C ∧
        ∀ i, (c₀ ∘ T) (x, p.2) ∈ D.arcSet i ↔ p.2 ∈ feet i := fun p => by
    have h1 := halfLineCoord_halfLineMap_shrink_lt hδ p.1
    have h2 := hball (y := halfLineCoord (halfLineMap (SmoothReparam.shrink δ) p.1)) (by
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]) p.2 (mem_univ _)
      (halfLineCoord_nonneg _)
    rw [halfLineMk_coord] at h2
    exact ⟨_, rfl, h2⟩
  have hc0 : ∀ z, shrunkCollar (c₀ ∘ T) δ (halfLineMk 0, z) = rim z := fun z => by
    rw [shrunkCollar_of_lt hδ, hc₁0]
    show halfLineCoord (halfLineMk 0) < δ / 4
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    positivity
  have hcd := isLocalDiffeomorph_shrunkCollar hc₁ hδ
  refine ⟨foot, shrunkCollar (c₀ ∘ T) δ, hcd, injective_shrunkCollar hc₁i hδ, hrev _ hcd hc0,
    (hc0 1).trans hbase, fun x => ?_, fun i t p h => ?_, fun j t p h => ?_, hmono, hfoot,
    fun i p => ?_⟩
  · have h1 : x ∈ range rim ↔ (𝓡∂ 2).IsBoundaryPoint x := by
      rw [hbd.2.2.1]
      rfl
    rw [← h1]
    exact exists_congr fun z => by rw [hc0]
  · obtain ⟨x, hx, hC', -⟩ := hlow p
    exact hC' (.inl (mem_iUnion.2 ⟨i, t, h.trans hx⟩))
  · obtain ⟨x, hx, hC', -⟩ := hlow p
    exact hC' (.inr (mem_iUnion.2 ⟨j, t, h.trans hx⟩))
  · obtain ⟨x, hx, -, h⟩ := hlow p
    rw [hx]
    exact h i

end BorderedFloer.CompactBorderedDiagram

end
