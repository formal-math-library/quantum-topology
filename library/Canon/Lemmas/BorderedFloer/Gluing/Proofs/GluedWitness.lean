/-
A chart of a glued manifold at a point of the first surface, with its sides and its sign.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.PieceCuts
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CutBall
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold.Orientation.LocalSignPush
import Canon.Lemmas.RiemannSurface.Sewing.Holomorphic

/-!
# The side witness of a glued manifold

Near a point of the punctured surface of a piece, the surface and a vector into the second body
give a positive differentiable chart in which the first body lies below the horizontal plane and
the second above.  Composed with the inclusion it is such a chart of the glued manifold, and in
the plane it follows the chart of the glued surface.

## Main results

* `BorderedFloer.Gluing.IsPiece.exists_planeMap`: the chart of the piece.
* `BorderedFloer.Gluing.exists_gluedWitness`: the chart of the glued manifold.
-/

noncomputable section

open scoped Manifold ContDiff
open BoundaryCoordinates (ConformalSewing)
open Set Metric Function Topology Filter Module BorderedFloer.PointedMatchedCircle

namespace BorderedFloer.Gluing

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The horizontal coordinates as a complex number. -/
private def horizontal : E3 →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1))

private theorem horizontal_apply (v : E3) : horizontal v = ⟨v 0, v 1⟩ :=
  Complex.ext (by simp [horizontal]) (by simp [horizontal])

/-- The horizontal plane in space. -/
private def plane (w : ℂ) : E3 := !₂[w.re, w.im, 0]

private theorem continuous_plane : Continuous plane :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)

private theorem horizontal_plane (w : ℂ) : horizontal (plane w) = w := by
  rw [horizontal_apply]
  exact Complex.ext (by simp [plane]) (by simp [plane])

/-- Multiplication by a number of the plane, extended by the identity of the vertical line. -/
private theorem exists_turn {a : ℂ} (ha : a ≠ 0) :
    ∃ R : E3 ≃ₗ[ℝ] E3, 0 < LinearMap.det R.toLinearMap ∧
      ∀ v : E3, R v 0 = (a * ⟨v 0, v 1⟩).re ∧ R v 1 = (a * ⟨v 0, v 1⟩).im ∧ R v 2 = v 2 := by
  let ε := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![a.re, -a.im, 0; a.im, a.re, 0; 0, 0, 1]
  have hdet : LinearMap.det (Matrix.toLin ε ε K) = Complex.normSq a := by
    rw [LinearMap.det_toLin, Matrix.det_fin_three]
    simp [K, Complex.normSq_apply]
  have hpos : 0 < LinearMap.det (Matrix.toLin ε ε K) := hdet ▸ Complex.normSq_pos.2 ha
  have happ : ∀ (v : E3) i, Matrix.toLin ε ε K v i = ∑ l, K i l * v l := fun v i => by
    fin_cases i <;>
      simp [ε, Matrix.toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨(Matrix.toLin ε ε K).equivOfDetNeZero hpos.ne', by simpa using hpos, fun v => ?_⟩
  have he : ∀ i, (Matrix.toLin ε ε K).equivOfDetNeZero hpos.ne' v i =
      Matrix.toLin ε ε K v i := fun i => rfl
  simp only [he, happ]
  simp [K, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {e : H.Surface → Y} {A B : Set Y} {turn : ℝ → ℝ}

/-- An interior point of both bodies is a point of the punctured surface. -/
private theorem mem_image_of_interior (h : IsPiece H o φ e A B turn) {y : Y}
    (hy : (𝓡∂ 3).IsInteriorPoint y) (hA : y ∈ A) (hB : y ∈ B) : y ∈ e '' {H.puncture}ᶜ := by
  rcases h.inter_eq.le ⟨hA, hB⟩ with hm | ⟨t, rfl⟩
  · exact hm
  · exact absurd hy ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
      (h.bordered.isEmbedding_boundary.2.le (mem_range_self _)))

/-- A connected set of interior points off the surface is in one of the bodies. -/
private theorem subset_or_subset (h : IsPiece H o φ e A B turn) (hA : IsClosed A)
    (hB : IsClosed B) {P : Set Y} (hP : IsPreconnected P)
    (hi : ∀ y ∈ P, (𝓡∂ 3).IsInteriorPoint y) (hn : Disjoint P (e '' {H.puncture}ᶜ)) :
    P ⊆ A ∨ P ⊆ B := by
  by_contra hne
  simp only [not_or, not_subset] at hne
  obtain ⟨⟨a, ha, haA⟩, b, hb, hbB⟩ := hne
  have hor : ∀ y, y ∈ A ∨ y ∈ B := fun y => h.union_eq.ge (mem_univ y)
  obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.1 hP A B hA hB (fun y _ => hor y)
    ⟨b, hb, (hor b).resolve_right hbB⟩ ⟨a, ha, (hor a).resolve_left haA⟩
  exact disjoint_left.1 hn hy (mem_image_of_interior h (hi y hy) hyA hyB)

/-- **A chart of a piece across its surface.**  In it the surface is the horizontal plane, with
a given coordinate, and the first body is below. -/
theorem IsPiece.exists_planeMap (h : IsPiece H o φ e A B turn) {G : E3 → Y} {ι : Type*}
    {c : ι → Set Y} {d : ι × Bool → E2 → E3}
    (hA : IsBallCut A (e '' {H.puncture}ᶜ ∪ φ '' Surface.markedComplement Z) c G d)
    {x : H.Surface} (hx : x ≠ H.puncture) {σ : ℂ → H.Surface} (hσ0 : σ 0 = x)
    (hσc : ContinuousAt σ 0) {a : ℂ} (ha : a ≠ 0)
    (hd : HasDerivAt (fun z => chartAt ℂ x (σ z)) a 0)
    (hs : ContDiffAt ℂ 1 (fun z => chartAt ℂ x (σ z)) 0) :
    ∃ (g : E3 → Y) (U : Set E3), IsOpen U ∧ (0 : E3) ∈ U ∧ ContinuousOn g U ∧ InjOn g U ∧
      (∀ v ∈ U, (𝓡∂ 3).IsInteriorPoint (g v) ∧ (g v ∈ A ↔ v 2 ≤ 0) ∧ (g v ∈ B ↔ 0 ≤ v 2)) ∧
      (∀ v ∈ U, v 2 = 0 → σ ⟨v 0, v 1⟩ ≠ H.puncture ∧ g v = e (σ ⟨v 0, v 1⟩)) ∧
      MDifferentiableAt (𝓡 3) (𝓡∂ 3) g 0 ∧
      (Manifold.Orientation.euclidean 3).PreservesAt o g 0 := by
  set a₀ := e x with ha₀
  obtain ⟨hint, hsm, -⟩ := h.regular x hx
  obtain ⟨γ, b, hγ0, hγB, hγd, hb2, hb0, hb1, hbo⟩ := h.cooriented x hx
  set P := extChartAt (𝓡∂ 3) a₀
  set u : E3 := mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ)
  set D : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x with hD
  -- the surface in the two coordinates
  set τ : ℂ → ℂ := fun z => chartAt ℂ x (σ z) with hτ
  set c₁ := chartAt ℂ x x with hc₁
  have hτ0 : τ 0 = c₁ := by simp [hτ, hσ0, hc₁]
  set E' : ℂ → E3 := fun z => P (e ((chartAt ℂ x).symm z)) with hE'
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) (𝓡∂ 3) x e = E' := by
    funext z
    simp [writtenInExtChartAt, hE', P, a₀, Function.comp_def]
  have hE'd : HasFDerivAt E' D c₁ := by
    have := (hsm.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [hw] at this
    simp only [mfld_simps] at this
    exact hasFDerivWithinAt_univ.1 this
  have hE's : ContDiffAt ℝ 1 E' c₁ := by
    have := (contMDiffAt_iff.1 (hsm.of_le (show (1 : WithTop ℕ∞) ≤ _ by simp))).2
    simpa [hE', P, a₀, Function.comp_def, hc₁, contDiffWithinAt_univ] using this
  -- the map in the coordinate
  let L : E3 → E3 := fun v => E' (τ (horizontal v)) + v 2 • u
  let M' : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) a
  let L' : E3 →L[ℝ] E3 :=
    (D.comp (M'.comp horizontal)) + (EuclideanSpace.proj 2).smulRight u
  have hz0 : horizontal 0 = 0 := map_zero _
  have hLd : HasFDerivAt L L' 0 := by
    have h1 : HasFDerivAt τ M' 0 := by
      refine (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
      ext z; simp [M', mul_comm]
    have h2 := (hτ0.symm ▸ hE'd : HasFDerivAt E' D (τ 0)).comp 0 h1
    have h3 := (hz0.symm ▸ h2 : HasFDerivAt (E' ∘ τ) _ (horizontal 0)).comp (0 : E3)
      horizontal.hasFDerivAt
    have h4 : HasFDerivAt (fun v : E3 => v 2 • u)
        ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight u) 0 :=
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.smul_const u
    exact h3.add h4
  have hLs : ContDiffAt ℝ 1 L 0 := by
    have h2 := (hτ0.symm ▸ hE's : ContDiffAt ℝ 1 E' (τ 0)).comp 0 (hs.restrict_scalars ℝ)
    have h4 : ContDiffAt ℝ 1 (fun v : E3 => v 2 • u) 0 :=
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.smul contDiff_const).contDiffAt
    exact ((hz0.symm ▸ h2 : ContDiffAt ℝ 1 (E' ∘ τ) (horizontal 0)).comp (0 : E3)
      horizontal.contDiff.contDiffAt).add h4
  -- its differential is positive
  obtain ⟨R, hR, hRv⟩ := exists_turn ha
  let ε' : Basis (Fin (finrank ℝ E3)) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
    (finCongr finrank_euclideanSpace_fin.symm)
  let Ab : E3 ≃ₗ[ℝ] E3 := ε'.equiv b (Equiv.refl _)
  let T : E3 ≃ₗ[ℝ] E3 := R.trans Ab
  have hAb : ∀ w : E3, Ab w = D ⟨w 0, w 1⟩ + w 2 • u := fun w => by
    have hsum : w = ∑ i : Fin 3, w i • ε' (i.cast finrank_euclideanSpace_fin.symm) := by
      ext l; fin_cases l <;> simp [ε', Fin.sum_univ_three]
    have hz : (⟨w 0, w 1⟩ : ℂ) = w 0 • (1 : ℂ) + w 1 • Complex.I := Complex.ext (by simp) (by simp)
    have he : ∀ i : Fin 3, Ab (ε' (i.cast finrank_euclideanSpace_fin.symm)) =
        b (i.cast finrank_euclideanSpace_fin.symm) := fun i =>
      (Basis.equiv_apply _ _ _ _).trans rfl
    rw [hz, map_add, map_smul, map_smul]
    conv_lhs => rw [hsum]
    rw [map_sum, Fin.sum_univ_three, map_smul, map_smul, map_smul, he, he, he]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ hb0) (congrArg _ hb1)) (congrArg _ hb2)
  have hL' : ∀ v, L' v = T v := fun v => by
    obtain ⟨r0, r1, r2⟩ := hRv v
    show _ = Ab (R v)
    rw [hAb, r0, r1, r2]
    simp [L', M', horizontal_apply]
    exact congrArg D (Complex.ext (by simp) (by simp))
  let Tc : E3 ≃L[ℝ] E3 := T.toContinuousLinearEquiv
  have hTc : (Tc : E3 →L[ℝ] E3) = L' := ContinuousLinearMap.ext fun v => (hL' v).symm
  have hstrict : HasStrictFDerivAt L (Tc : E3 →L[ℝ] E3) 0 :=
    hTc ▸ hLs.hasStrictFDerivAt' hLd one_ne_zero
  set Φ := hstrict.toOpenPartialHomeomorph L with hΦ
  have hΦc : (Φ : E3 → E3) = L := rfl
  -- the chart
  have hL0 : L 0 = P a₀ := by
    simp [L, hz0, hτ0, hE', hc₁, a₀, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
  have hPt : P.target ∈ 𝓝 (P a₀) :=
    (nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)) ▸
      extChartAt_target_mem_nhdsWithin a₀
  have h0s : (0 : E3) ∈ Φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  set U₀ := Φ.source ∩ L ⁻¹' interior P.target
  have hU₀ : IsOpen U₀ := Φ.isOpen_inter_preimage isOpen_interior
  have h00 : (0 : E3) ∈ U₀ := ⟨h0s, by rw [mem_preimage, hL0, mem_interior_iff_mem_nhds]; exact hPt⟩
  let g : E3 → Y := fun v => P.symm (L v)
  have hgc : ContinuousOn g U₀ := (continuousOn_extChartAt_symm a₀).comp
    (Φ.continuousOn.mono inter_subset_left) fun v hv => interior_subset hv.2
  have hgi : InjOn g U₀ := fun v hv w hw he => Φ.injOn hv.1 hw.1
    (P.symm.injOn (interior_subset hv.2) (interior_subset hw.2) he)
  have hg0 : g 0 = a₀ := by
    show P.symm (L 0) = a₀
    rw [hL0]
    exact P.left_inv (mem_extChartAt_source a₀)
  have hgt : Tendsto g (𝓝 0) (𝓝 a₀) := hg0 ▸ (hgc.continuousAt (hU₀.mem_nhds h00))
  have hgint : ∀ᶠ v in 𝓝 (0 : E3), (𝓡∂ 3).IsInteriorPoint (g v) :=
    hgt.eventually (((𝓡∂ 3).isOpen_interior (n := ∞) (by simp)).mem_nhds hint)
  have hpl : ∀ᶠ v : E3 in 𝓝 0, v 2 = 0 → σ ⟨v 0, v 1⟩ ≠ H.puncture ∧
      g v = e (σ ⟨v 0, v 1⟩) := by
    have hσh : Tendsto (fun v : E3 => σ (horizontal v)) (𝓝 0) (𝓝 x) := by
      have := (hz0.symm ▸ hσc : ContinuousAt σ (horizontal 0)).comp
        horizontal.continuous.continuousAt
      simp only [ContinuousAt, Function.comp_def, hz0, hσ0] at this
      exact this
    have he : Tendsto (fun v : E3 => e (σ (horizontal v))) (𝓝 0) (𝓝 a₀) :=
      hsm.continuousAt.tendsto.comp hσh
    filter_upwards [hσh.eventually (isOpen_compl_singleton.mem_nhds hx),
      hσh.eventually ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)),
      he.eventually ((isOpen_extChartAt_source (I := 𝓡∂ 3) a₀).mem_nhds (mem_extChartAt_source a₀))]
      with v h1 h2 h3 hv
    rw [← horizontal_apply]
    refine ⟨h1, ?_⟩
    simp only [g, L, hE', hτ, hv, zero_smul, add_zero, (chartAt ℂ x).left_inv h2]
    exact P.left_inv h3
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.1
    ((hU₀.eventually_mem h00).and (hgint.and hpl))
  -- the surface is the plane
  have hplane : ∀ᶠ v : E3 in 𝓝 0, g v ∈ e '' {H.puncture}ᶜ → v 2 = 0 := by
    have hmap : Filter.map τ (𝓝 0) = 𝓝 c₁ := by
      rw [← hτ0]
      exact (hs.hasStrictDerivAt' hd one_ne_zero).map_nhds_eq ha
    have hW : {w : ℂ | plane w ∈ ball (0 : E3) r₁ ∧ σ w ∈ (chartAt ℂ x).source} ∈ 𝓝 0 := by
      refine Eventually.and ?_ (hσc.eventually ((chartAt ℂ x).open_source.mem_nhds
        (hσ0.symm ▸ mem_chart_source ℂ x)))
      refine continuous_plane.continuousAt.eventually (isOpen_ball.mem_nhds ?_)
      rw [mem_ball_zero_iff]
      convert hr₁
      rw [norm_eq_zero]
      ext i; fin_cases i <;> simp [plane]
    have hV : (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' (τ ''
        {w : ℂ | plane w ∈ ball (0 : E3) r₁ ∧ σ w ∈ (chartAt ℂ x).source}) ∈ 𝓝 x :=
      inter_mem ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
        ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x) (hmap ▸ image_mem_map hW))
    have hV' : (Subtype.val ⁻¹' _ : Set ({H.puncture}ᶜ : Set H.Surface)) ∈
        𝓝 (⟨x, hx⟩ : ({H.puncture}ᶜ : Set H.Surface)) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hV
    rw [h.isEmbedding.nhds_eq_comap, Filter.mem_comap] at hV'
    obtain ⟨N, hN, hNV⟩ := hV'
    filter_upwards [hgt.eventually hN, Metric.ball_mem_nhds (0 : E3) hr₁] with v hv hvb
    rintro ⟨x', hx', he⟩
    obtain ⟨hs', w, ⟨hwb, hws⟩, hwe⟩ := hNV (show (⟨x', hx'⟩ : ({H.puncture}ᶜ : Set H.Surface)) ∈
      ({H.puncture}ᶜ : Set H.Surface).domRestrict e ⁻¹' N from (he.symm ▸ hv : e x' ∈ N))
    have hxw : x' = σ w := (chartAt ℂ x).injOn hs' hws hwe.symm
    obtain ⟨hwu, -, hwp⟩ := hball₁ _ hwb
    obtain ⟨-, hwe'⟩ := hwp (by simp [plane])
    rw [← horizontal_apply, horizontal_plane, ← hxw, he] at hwe'
    rw [← hgi hwu (hball₁ v hvb).1 hwe']
    simp [plane]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((isOpen_ball (x := (0 : E3))).eventually_mem (mem_ball_self hr₁)).and hplane)
  have hgU : ∀ v ∈ ball (0 : E3) r, v ∈ U₀ ∧ (𝓡∂ 3).IsInteriorPoint (g v) :=
    fun v hv => ⟨(hball₁ v (hball v hv).1).1, (hball₁ v (hball v hv).1).2.1⟩
  have hAc : IsClosed A := h.isCompact_fst.isClosed
  have hBc : IsClosed B := h.isCompact_snd.isClosed
  have hS : ∀ v ∈ ball (0 : E3) r, v 2 = 0 → g v ∈ A ∧ g v ∈ B := fun v hv h2 => by
    obtain ⟨hne, he⟩ := (hball₁ v (hball v hv).1).2.2 h2
    exact h.inter_eq.ge (.inl ⟨_, hne, he.symm⟩)
  have hS' : ∀ v ∈ ball (0 : E3) r, g v ∈ A → g v ∈ B → v 2 = 0 := fun v hv hA' hB' =>
    (hball v hv).2 (mem_image_of_interior h (hgU v hv).2 hA' hB')
  -- each half is in one body
  have hhalf : ∀ {p : ℝ → Prop}, Convex ℝ {v : E3 | p (v 2)} → (∀ s, p s → s ≠ 0) →
      g '' (ball 0 r ∩ {v | p (v 2)}) ⊆ A ∨ g '' (ball 0 r ∩ {v | p (v 2)}) ⊆ B := by
    intro p hc hp
    refine subset_or_subset h hAc hBc (((convex_ball _ _).inter hc).isPreconnected.image g
      (hgc.mono fun v hv => (hgU v hv.1).1)) ?_ (disjoint_left.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩
      exact (hgU v hv.1).2
    · rintro _ ⟨v, hv, rfl⟩ hm
      exact hp _ hv.2 ((hball v hv.1).2 hm)
  have hlin : IsLinearMap ℝ fun v : E3 => v 2 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  -- the upper half: the velocity
  have hup : ∃ v ∈ ball (0 : E3) r, 0 < v 2 ∧ g v ∈ B := by
    set η : ℝ → E3 := fun t => Φ.symm (P (γ t))
    have hPγ : HasDerivAt (fun t => P (γ t)) u 0 := by
      have h1 := hγd.hasMFDerivAt.2
      simp only [writtenInExtChartAt, hγ0] at h1
      simp only [mfld_simps, chartAt_self_eq, Function.comp_def] at h1
      let Dγ : ℝ →L[ℝ] E3 := mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0
      have h2 : HasFDerivAt (fun t => P (γ t)) Dγ 0 := hasFDerivWithinAt_univ.1 h1
      exact h2.hasDerivAt
    have hinv : HasFDerivAt Φ.symm (Tc.symm : E3 →L[ℝ] E3) (P (γ 0)) := by
      rw [hγ0, ← hL0]
      exact hstrict.to_localInverse.hasFDerivAt
    have hη : HasDerivAt η (Tc.symm u) 0 := by
      have := HasFDerivAt.comp_hasDerivAt (l := Φ.symm) (0 : ℝ) hinv hPγ
      exact this
    have hTu : Tc.symm u = EuclideanSpace.single 2 1 := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      refine ((hL' _).symm.trans ?_).symm
      have h0 : (⟨0, 0⟩ : ℂ) = 0 := rfl
      simp [L', horizontal_apply, h0]
    have hη0 : η 0 = 0 := by
      show Φ.symm (P (γ 0)) = 0
      rw [hγ0, ← hL0]
      exact Φ.left_inv h0s
    have h2 : HasDerivAt (fun t => η t 2) 1 0 := by
      have := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt 0 hη
      simpa [hTu, Function.comp_def] using this
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < η t 2 := by
      have := (hasDerivAt_iff_tendsto_slope.1 h2).mono_left
        (nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ht.ne')
      filter_upwards [this.eventually (eventually_gt_nhds one_pos), self_mem_nhdsWithin]
        with t ht ht0
      rw [slope_def_field, sub_zero, hη0] at ht
      have : 0 < (η t 2 - (0 : E3) 2) / t * t := mul_pos ht ht0
      rwa [div_mul_cancel₀ _ (ne_of_gt ht0), PiLp.zero_apply, sub_zero] at this
    have hPc : ContinuousAt (fun t => P (γ t)) 0 := hPγ.continuousAt
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), η t ∈ ball (0 : E3) r ∧ P (γ t) ∈ Φ.target ∧
        γ t ∈ P.source := by
      refine (Eventually.and ?_ (Eventually.and ?_ ?_)).filter_mono nhdsWithin_le_nhds
      · exact hη.continuousAt.eventually
          (isOpen_ball.mem_nhds (by rw [hη0]; exact mem_ball_self hr))
      · refine hPc.eventually (Φ.open_target.mem_nhds ?_)
        show P (γ 0) ∈ Φ.target
        rw [hγ0, ← hL0]
        exact Φ.map_source h0s
      · exact hγd.continuousAt.eventually ((isOpen_extChartAt_source a₀).mem_nhds
          (hγ0 ▸ mem_extChartAt_source a₀))
    obtain ⟨t, ⟨hb, ht, hsrc⟩, hp, hB'⟩ := (hnear.and (hpos.and hγB)).exists
    refine ⟨η t, hb, hp, ?_⟩
    have : g (η t) = γ t := by
      show P.symm (Φ (Φ.symm (P (γ t)))) = _
      rw [Φ.right_inv ht, P.left_inv hsrc]
    rwa [this]
  have hupper : ∀ v ∈ ball (0 : E3) r, 0 < v 2 → g v ∈ B := by
    rcases hhalf (p := fun s => 0 < s) (convex_halfSpace_gt hlin 0) (fun s hs => hs.ne') with
      hh | hh
    · obtain ⟨v, hv, hp, hB'⟩ := hup
      exact absurd (hS' v hv (hh (mem_image_of_mem g ⟨hv, hp⟩)) hB') hp.ne'
    · exact fun v hv hp => hh (mem_image_of_mem g ⟨hv, hp⟩)
  -- the lower half: the cut ball
  have hlower : ∀ v ∈ ball (0 : E3) r, v 2 < 0 → g v ∈ A := by
    rcases hhalf (p := fun s => s < 0) (convex_halfSpace_lt hlin 0) (fun s hs => hs.ne) with
      hh | hh
    · exact fun v hv hp => hh (mem_image_of_mem g ⟨hv, hp⟩)
    exfalso
    have hall : ∀ v ∈ ball (0 : E3) r, g v ∈ B := fun v hv => by
      rcases lt_trichotomy (v 2) 0 with hlt | heq | hgt
      exacts [hh (mem_image_of_mem g ⟨hv, hlt⟩), (hS v hv heq).2, hupper v hv hgt]
    have h0A : a₀ ∈ G '' closedBall 0 1 := by
      rw [hA.image_eq, ← hg0]
      exact (hS 0 (mem_ball_self hr) rfl).1
    obtain ⟨y, hy, hGy⟩ := h0A
    have hnhds : g '' ball 0 r ∈ 𝓝 a₀ := by
      have hN : Φ '' ball (0 : E3) r ∈ 𝓝 (P a₀) := by
        rw [← hL0, ← hΦc, ← Φ.map_nhds_eq h0s]
        exact image_mem_map (ball_mem_nhds _ hr)
      filter_upwards [(continuousAt_extChartAt (I := 𝓡∂ 3) a₀).preimage_mem_nhds hN,
        (isOpen_extChartAt_source (I := 𝓡∂ 3) a₀).mem_nhds (mem_extChartAt_source a₀)]
        with y ⟨v, hv, he⟩ hys
      refine ⟨v, hv, ?_⟩
      show P.symm (Φ v) = y
      rw [he]
      exact P.left_inv hys
    have : (𝓝[ball (0 : E3) 1] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
      rwa [closure_ball _ one_ne_zero])
    obtain ⟨z, hz, v, hv, hgv⟩ := ((eventually_mem_nhdsWithin (a := y) (s := ball (0 : E3) 1)).and
      (((hA.continuousOn_map y hy).mono_left (nhdsWithin_mono _ ball_subset_closedBall))
        (hGy.symm ▸ hnhds))).exists
    have hzA : G z ∈ A := hA.image_eq.le (mem_image_of_mem G (ball_subset_closedBall hz))
    have hF : G z ∈ e '' {H.puncture}ᶜ :=
      hgv ▸ mem_image_of_interior h (hgU v hv).2 (hgv.symm ▸ hzA) (hall v hv)
    have hzs := ((hA.mem_iff (ball_subset_closedBall hz)).1 (.inl hF)).1
    rw [mem_sphere_zero_iff_norm] at hzs
    exact (mem_ball_zero_iff.1 hz).ne hzs
  refine ⟨g, ball 0 r, isOpen_ball, mem_ball_self hr, hgc.mono fun v hv => (hgU v hv).1,
    hgi.mono fun v hv => (hgU v hv).1, fun v hv => ⟨(hgU v hv).2, ⟨fun hA' => ?_, fun hle => ?_⟩,
      ⟨fun hB' => ?_, fun hge => ?_⟩⟩, fun v hv => (hball₁ v (hball v hv).1).2.2, ?_⟩
  · exact not_lt.1 fun hlt => hlt.ne' (hS' v hv hA' (hupper v hv hlt))
  · exact hle.lt_or_eq.elim (hlower v hv) fun he => (hS v hv he).1
  · exact not_lt.1 fun hlt => hlt.ne (hS' v hv (hlower v hv hlt) hB')
  · exact hge.lt_or_eq.elim (hupper v hv) fun he => (hS v hv he.symm).2
  -- the differential
  have hm : HasMFDerivAt (𝓡 3) (𝓡∂ 3) g 0 L' := by
    refine ⟨hgc.continuousAt (hU₀.mem_nhds h00), ?_⟩
    have hw : writtenInExtChartAt (𝓡 3) (𝓡∂ 3) 0 g =ᶠ[𝓝 0] L := by
      filter_upwards [hU₀.mem_nhds h00] with v hv
      show extChartAt (𝓡∂ 3) (g 0) (g ((extChartAt (𝓡 3) (0 : E3)).symm v)) = L v
      rw [hg0, extChartAt_model_space_eq_id]
      exact P.right_inv (interior_subset hv.2)
    simp only [mfld_simps]
    exact (hLd.congr_of_eventuallyEq hw).hasFDerivWithinAt
  refine ⟨hm.mdifferentiableAt, T, fun v => ?_, ?_⟩
  · rw [hm.mfderiv]
    exact (hL' v).symm
  · rw [hg0, ← hbo]
    have hR' : _root_.Orientation.map _ R ε'.orientation = ε'.orientation :=
      (_root_.Orientation.map_eq_iff_det_pos _ R (Fintype.card_fin _)).2 hR
    have hmapT : (ε'.map T).orientation = b.orientation := by
      have : ε'.map T = (ε'.map R).map Ab := DFunLike.ext _ _ fun i => rfl
      rw [this, Basis.orientation_map, Basis.orientation_map, hR', ← Basis.orientation_map]
      exact congrArg _ (DFunLike.ext _ _ fun i => (Basis.equiv_apply _ _ _ _).trans rfl)
    refine Eq.trans ?_ hmapT
    rw [Basis.orientation_map]
    rw [show (Manifold.Orientation.euclidean 3).toFun (0 : E3) = ε'.orientation from
      (Basis.orientation_reindex _ _).symm]
    exact Manifold.Orientation.reindex_finCongr_self _ _

section Glued

variable {k : ℕ} {W : PointedMatchedCircle k} {H₁ : AnalyticBorderedDiagram W.reverse}
  {H₂ : AnalyticBorderedDiagram W} {Y Y' M : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  [TopologicalSpace Y'] [T2Space Y'] [ChartedSpace (EuclideanHalfSpace 3) Y']
  [IsManifold (𝓡∂ 3) ∞ Y'] [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : W.reverse.Surface → Y}
  {o' : Manifold.Orientation (𝓡∂ 3) Y'} {φ' : W.Surface → Y'}
  {oM : Manifold.Orientation (𝓡 3) M} {j : Y → M} {j' : Y' → M}

/-- The image of an interior point of the first piece misses the second. -/
private theorem notMem_image (hj : IsBorderedGluing o φ o' φ' oM j j') {a : Y}
    (ha : (𝓡∂ 3).IsInteriorPoint a) (C : Set Y') : j a ∉ j' '' C := by
  rintro ⟨b, -, he⟩
  obtain ⟨z, rfl, -⟩ := (hj.eq_iff _ _).1 he.symm
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
    (hj.bordered.1.isEmbedding_boundary.2.le (mem_range_self _)) ha

/-- **The witness of the sign of a glued diagram.** -/
theorem exists_gluedWitness (hj : IsBorderedGluing o φ o' φ' oM j j') {e₁ : H₁.Surface → Y}
    {A B : Set Y} {t₁ : ℝ → ℝ} (hP : IsPiece H₁ o φ e₁ A B t₁) {G : E3 → Y} {ι : Type*}
    {c : ι → Set Y} {d : ι × Bool → E2 → E3}
    (hA : IsBallCut A (e₁ '' {H₁.puncture}ᶜ ∪ φ '' Surface.markedComplement W.reverse) c G d)
    (A' B' : Set Y') {θ : GluedSurface H₁ H₂ → M}
    (hθ : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), θ (left H₁ H₂ x) = j (e₁ x)) :
    ∃ (x₀ : GluedSurface H₁ H₂) (f : E3 → M) (U : Set E3), IsOpen U ∧ (0 : E3) ∈ U ∧
      ContinuousOn f U ∧ InjOn f U ∧ oM.HasLocalSign f 0 1 ∧
      (∀ v ∈ U, f v ∈ j '' A ∪ j' '' A' ↔ v 2 ≤ 0) ∧
      (∀ v ∈ U, f v ∈ j '' B ∪ j' '' B' ↔ 0 ≤ v 2) ∧
      ∀ᶠ v : E3 in 𝓝 0, v 2 = 0 →
        f v = θ ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + ⟨v 0, v 1⟩)) := by
  -- a point outside the half disc
  have hn : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by simp
  have ht : ((3 / 4 : ℝ) : ℂ) ∈ H₁.endChart.target :=
    mem_endChart_target H₁ (hn.trans_lt (by norm_num))
  set x₁ := H₁.endChart.symm ((3 / 4 : ℝ) : ℂ)
  have hnd : x₁ ∉ H₁.endChart.symm '' closedBall 0 (1 / 2) := by
    rintro ⟨w, hw, he⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [← H₁.endChart.symm.injOn (mem_endChart_target H₁ (hw.trans_lt (by norm_num))) ht he] at hn
    linarith
  have hx₁ : x₁ ≠ H₁.puncture := fun he => hnd
    (he ▸ image_mono ball_subset_closedBall (puncture_mem H₁ (by norm_num)))
  have hsrc : x₁ ∈ (left H₁ H₂).source :=
    mem_piece H₁ H₂ fun hm => hnd (image_mono ball_subset_closedBall hm)
  set x₀ := left H₁ H₂ x₁ with hx₀
  have hback : (left H₁ H₂).symm x₀ = x₁ := (left H₁ H₂).left_inv hsrc
  have htgt : x₀ ∈ (left H₁ H₂).target := (left H₁ H₂).map_source hsrc
  -- the coordinate
  set c₀ := chartAt ℂ x₀ x₀ with hc₀
  set σ : ℂ → H₁.Surface := fun z => (left H₁ H₂).symm ((chartAt ℂ x₀).symm (c₀ + z)) with hσ
  have hσ0 : σ 0 = x₁ := by
    simp [hσ, hc₀, (chartAt ℂ x₀).left_inv (mem_chart_source ℂ x₀), hback]
  have hc : Tendsto (fun z : ℂ => (chartAt ℂ x₀).symm (c₀ + z)) (𝓝 0) (𝓝 x₀) := by
    have h0 : ContinuousAt (chartAt ℂ x₀).symm (c₀ + 0) := by
      rw [add_zero]
      exact (chartAt ℂ x₀).continuousAt_symm
        ((chartAt ℂ x₀).map_source (mem_chart_source ℂ x₀))
    have h1 : ContinuousAt (fun z : ℂ => (chartAt ℂ x₀).symm (c₀ + z)) 0 :=
      h0.comp (f := fun z : ℂ => c₀ + z) (continuous_const_add c₀).continuousAt
    simpa [ContinuousAt, hc₀, (chartAt ℂ x₀).left_inv (mem_chart_source ℂ x₀)] using h1
  have hσc : ContinuousAt σ 0 := by
    rw [ContinuousAt, hσ0, ← hback]
    exact ((left H₁ H₂).continuousAt_symm htgt).tendsto.comp hc
  have hsm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (left H₁ H₂).symm x₀ :=
    ConformalSewing.contMDiffOn_toLeft.contMDiffAt
      ((left H₁ H₂).open_target.mem_nhds htgt)
  set D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) (left H₁ H₂).symm x₀ with hD
  have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) x₀ (left H₁ H₂).symm =
      fun z => chartAt ℂ x₁ ((left H₁ H₂).symm ((chartAt ℂ x₀).symm z)) := by
    funext z
    simp [writtenInExtChartAt, hback, Function.comp_def]
  have hd0 : HasFDerivAt (fun z => chartAt ℂ x₁ ((left H₁ H₂).symm ((chartAt ℂ x₀).symm z)))
      D c₀ := by
    have := (hsm.mdifferentiableAt (by simp)).hasMFDerivAt.2
    rw [hw] at this
    simp only [mfld_simps] at this
    exact hasFDerivWithinAt_univ.1 this
  have hd : HasDerivAt (fun z => chartAt ℂ x₁ (σ z)) (D 1) 0 := by
    have := hd0.hasDerivAt
    rw [← add_zero c₀] at this
    exact this.comp_const_add c₀ 0
  have hs : ContDiffAt ℂ 1 (fun z => chartAt ℂ x₁ (σ z)) 0 := by
    have := (contMDiffAt_iff.1 (hsm.of_le (show (1 : WithTop ℕ∞) ≤ ω by simp))).2
    have h1 : ContDiffAt ℂ 1
        (fun z => chartAt ℂ x₁ ((left H₁ H₂).symm ((chartAt ℂ x₀).symm z))) (c₀ + 0) := by
      simpa [hback, Function.comp_def, hc₀, contDiffWithinAt_univ] using this
    exact h1.comp (0 : ℂ) (contDiffAt_const.add contDiffAt_id)
  have ha : D 1 ≠ 0 := by
    have hb := (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      (I := 𝓘(ℂ)) (I' := 𝓘(ℂ)) (e := (left H₁ H₂).symm)
      ⟨ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp),
        ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp)⟩ htgt).1
    exact fun h => one_ne_zero (α := ℂ) (hb (h.trans (map_zero D).symm))
  obtain ⟨g, U, hU, h0, hgc, hgi, hsides, hpl, hgd, hgp⟩ :=
    hP.exists_planeMap hA hx₁ hσ0 hσc ha hd hs
  have hg0 : g 0 = e₁ x₁ := by
    rw [(hpl 0 h0 rfl).2, ← hσ0]
    exact congrArg (fun z => e₁ (σ z)) (Complex.ext rfl rfl)
  have hint := (hP.regular x₁ hx₁).1
  refine ⟨x₀, j ∘ g, U, hU, h0, hj.isEmbedding_left.continuous.comp_continuousOn hgc,
    fun v hv w hw he => hgi hv hw (hj.isEmbedding_left.injective he), ?_, ?_, ?_, ?_⟩
  · obtain ⟨hjs, hjp⟩ := hj.left_interior (g 0) (hg0 ▸ hint)
    have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (j ∘ g) 0 :=
      (hjs.mdifferentiableAt (by simp)).comp 0 hgd
    refine (Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ E3) 0
      (by simp)).comp_differentiable (φ := j ∘ g) continuousAt_id
      BoundarylessManifold.isInteriorPoint hfd ?_
      (hjp.comp hgp (hjs.mdifferentiableAt (by simp)) hgd)
    have hsrc' : (j ∘ g) 0 ∈ (extChartAt (𝓡 3) ((j ∘ g) 0)).source := mem_extChartAt_source _
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, id_eq, Function.comp_id]
    filter_upwards [hU.mem_nhds h0, (hj.isEmbedding_left.continuous.continuousAt.comp
      (hgc.continuousAt (hU.mem_nhds h0))).eventually
        ((isOpen_extChartAt_source _).mem_nhds hsrc')] with v hv hv'
    exact ((continuousOn_extChartAt _).continuousAt
      ((isOpen_extChartAt_source _).mem_nhds hv')).comp
        (hj.isEmbedding_left.continuous.continuousAt.comp (hgc.continuousAt (hU.mem_nhds hv)))
  · intro v hv
    rw [comp_apply, mem_union, hj.isEmbedding_left.injective.mem_set_image,
      or_iff_left (notMem_image hj (hsides v hv).1 _)]
    exact (hsides v hv).2.1
  · intro v hv
    rw [comp_apply, mem_union, hj.isEmbedding_left.injective.mem_set_image,
      or_iff_left (notMem_image hj (hsides v hv).1 _)]
    exact (hsides v hv).2.2
  · have hh : Tendsto (fun v : E3 => horizontal v) (𝓝 0) (𝓝 0) := by
      simpa using horizontal.continuous.tendsto 0
    have hcl : IsClosed (H₁.endChart.symm '' closedBall 0 (1 / 2)) :=
      (IsCompact.image_of_continuousOn (isCompact_closedBall _ _)
        (H₁.endChart.continuousOn_symm.mono fun w hw => mem_endChart_target H₁
          ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)))).isClosed
    have hout : ∀ᶠ z : ℂ in 𝓝 0, σ z ∉ H₁.endChart.symm '' ball 0 (1 / 2) ∧
        (chartAt ℂ x₀).symm (c₀ + z) ∈ (left H₁ H₂).target :=
      ((hσc.eventually (hcl.isOpen_compl.mem_nhds (hσ0.symm ▸ hnd))).mono fun z hz hm =>
        hz (image_mono ball_subset_closedBall hm)).and
        (hc.eventually ((left H₁ H₂).open_target.mem_nhds htgt))
    filter_upwards [hh.eventually hout, hU.mem_nhds h0] with v ⟨hv, hv'⟩ hvU h2
    rw [horizontal_apply] at hv hv'
    rw [comp_apply, (hpl v hvU h2).2, ← hθ _ hv, hσ]
    exact congrArg θ ((left H₁ H₂).right_inv hv')

end Glued

end BorderedFloer.Gluing
