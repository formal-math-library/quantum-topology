import Canon.Lemmas.AdditionalLemmas.NormalDiscs.ClosedCurve
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Straight

/-!
# Discs normal to a surface along a closed curve

## Main result

* `AdditionalLemmas.NormalDiscs.exists_discs`: over the points of a closed curve on a surface in a
  four-manifold there are discs normal to the surface, with their real axes in given directions.
  Short discs are straight in charts of the manifold.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W P : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- At an interior point of a surface a spray that spans the normal plane has a unit normal. -/
theorem exists_isUnitNormal [CompleteSpace P] {S : Set W} {F : W × P → W} (hF : IsSpray F) {e : P}
    {x : W} (hi : (𝓡∂ (3 + 1)).IsInteriorPoint x)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W) (hx : x ∈ φ.source)
    (hS : ∀ y ∈ φ.source, y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) (hxS : x ∈ S)
    (hspan : Spans S F x) (he : IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x e)) :
    ∃ m, IsUnitNormal S F e x m := by
  let Φ := Manifold.interiorFlatChart φ hφ
  have hΦs : Φ.source = φ.source ∩ (𝓡∂ (3 + 1)).interior W := Manifold.interiorFlatChart_source hφ
  have hxΦ : x ∈ Φ.source := hΦs.symm.subset ⟨hx, hi⟩
  have hΦS : ∀ y ∈ Φ.source, y ∈ S ↔ Φ y 2 = 0 ∧ Φ y 3 = 0 := fun y hy => hS y (hΦs.subset hy).1
  have hd := hF.mdifferentiableAt x
  have h0 := hF.apply_zero x
  have h := slope_ne_zero ((spans_iff hΦS hd h0 hxΦ hxS).1 hspan)
    ((isNormalVector_velocity_iff hΦS hd h0 hxΦ hxS e).1 he)
  exact ⟨_, (isUnitNormal_iff hΦS hd h0 hxΦ hxS he).2
    ⟨norm_unitNormal h, inner_unitNormal_eq_zero_iff h⟩⟩

/-- The differential of a disc at its centre maps `1` to the velocity of `e`. -/
theorem hasMFDerivAt_disc {F : W × P → W} (hF : IsSpray F) (e : P) (m : W → P) (x : W) :
    ∃ A : ℂ →L[ℝ] E₄, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (disc F e m x) 0 A ∧
      A 1 = velocity F x e := by
  let B : ℂ →L[ℝ] P := Complex.reCLM.smulRight e + Complex.imCLM.smulRight (m x)
  let V : P →L[ℝ] E₄ := mfderiv 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) 0
  have k : ∀ c₀, c₀ = 0 → HasMFDerivAt 𝓘(ℝ, P) (𝓡∂ (3 + 1)) (fun c => F (x, c)) c₀ V := by
    rintro _ rfl
    exact (hF.mdifferentiableAt x).hasMFDerivAt
  refine ⟨V.comp B, (k _ (map_zero B)).comp 0 B.hasMFDerivAt, ?_⟩
  show V (B 1) = V e
  simp [B]

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W] [T2Space W] [CompactSpace W]

/-- **Discs normal to a surface along a closed curve.** -/
theorem exists_discs {S C A U : Set W} (hC : IsClosed C)
    (hi : ∀ x ∈ C, (𝓡∂ (3 + 1)).IsInteriorPoint x)
    (hchart : ∀ x ∈ C, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ W, x ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ S ↔ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0) ∧
        (y ∈ C ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0))
    (hU : IsOpen U) (hCU : C ⊆ U) {V : ∀ x : W, TangentSpace (𝓡∂ (3 + 1)) x}
    (hV : ContMDiffOn (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡∂ (3 + 1)) W)) U)
    (hn : ∀ x ∈ C, IsNormalVector (𝓡∂ (3 + 1)) S x (V x)) (hA : IsClosed A) (hAC : Disjoint A C) :
    ∃ D : W → ℂ → W, (∀ x, D x 0 = x) ∧
      (∀ x ∈ C, ∃ A : ℂ →L[ℝ] E₄, HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (D x) 0 A ∧ A 1 = V x) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ C, (∀ z : ℂ, ‖z‖ < δ → D x z ∉ A) ∧
        ∃ κ, IsStraight S C D δ κ ∧
          ∀ᶠ y in 𝓝 x, y ∈ C → ∀ z : ℂ, ‖z‖ < δ → D y z ∈ κ.source := by
  have hCS : C ⊆ S := fun x hx => by
    obtain ⟨φ, -, hxφ, h⟩ := hchart x hx
    exact (h x hxφ).1.2 ((h x hxφ).2.1 hx).2
  obtain ⟨F₁, hF₁, hF₁V⟩ := exists_isSpray_velocity hC hi hU hCU hV
  obtain ⟨ι, hι, F₂, hF₂, hF₂s⟩ := exists_isSpray_spans hC.isCompact hCS hi fun x hx => by
    obtain ⟨φ, hφ, hxφ, h⟩ := hchart x hx
    exact ⟨φ, hφ, hxφ, fun y hy => (h y hy).1⟩
  have hF := hF₁.comp hF₂ (P := EuclideanSpace ℝ (Unit ⊕ ι)) (restrict Sum.inl) (restrict Sum.inr)
  have hvel := hF₁.velocity_comp hF₂ (P := EuclideanSpace ℝ (Unit ⊕ ι)) (restrict Sum.inl)
    (restrict Sum.inr)
  set F : W × EuclideanSpace ℝ (Unit ⊕ ι) → W :=
    fun p => F₁ (F₂ (p.1, restrict Sum.inr p.2), restrict Sum.inl p.2)
  let e : EuclideanSpace ℝ (Unit ⊕ ι) := WithLp.toLp 2 (Sum.elim 1 0)
  have he : ∀ x ∈ C, velocity F x e = V x := by
    intro x hx
    have h1 : restrict Sum.inl e = EuclideanSpace.single () 1 := by
      rw [show restrict Sum.inl e = WithLp.toLp 2 (1 : Unit → ℝ) from rfl]
      ext
      simp
    have h2 : restrict Sum.inr e = 0 := rfl
    rw [hvel, h1, h2, velocity_zero, add_zero, hF₁V x hx]
  have hspan : ∀ x ∈ C, Spans S F x := by
    intro x hx v
    obtain ⟨c, hc⟩ := hF₂s x hx v
    refine ⟨WithLp.toLp 2 (Sum.elim 0 c), ?_⟩
    have h1 : restrict Sum.inl (WithLp.toLp 2 (Sum.elim (0 : Unit → ℝ) c)) = 0 := rfl
    have h2 : restrict Sum.inr (WithLp.toLp 2 (Sum.elim (0 : Unit → ℝ) c)) = c := rfl
    rwa [hvel, h1, h2, velocity_zero, zero_add]
  have hn' : ∀ x ∈ C, IsNormalVector (𝓡∂ (3 + 1)) S x (velocity F x e) := fun x hx => by
    rw [he x hx]
    exact hn x hx
  have hm : ∀ x, ∃ m, x ∈ C → IsUnitNormal S F e x m := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨φ, hφ, hxφ, h⟩ := hchart x hx
      obtain ⟨m, hm⟩ := exists_isUnitNormal hF (hi x hx) hφ hxφ (fun y hy => (h y hy).1) (hCS hx)
        (hspan x hx) (hn' x hx)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose m hm using hm
  refine ⟨disc F e m, fun x => ?_, fun x hx => ?_, ?_⟩
  · simp [disc, hF.apply_zero]
  · obtain ⟨B, hB, hB1⟩ := hasMFDerivAt_disc hF e m x
    exact ⟨B, hB, hB1.trans (he x hx)⟩
  · have h1 := hC.isCompact.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun δ x => 0 < δ → ∃ κ, IsStraight S C (disc F e m) δ κ ∧
        ∀ᶠ y in 𝓝 x, y ∈ C → ∀ z, ‖z‖ < δ → disc F e m y z ∈ κ.source) fun x hx =>
      eventually_exists_isStraight hF.contMDiff hF.apply_zero hn' hm hx (hi x hx) (hspan x hx)
        (hchart x hx)
    have h2 : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Unit ⊕ ι)), ∀ x ∈ C, F (x, c) ∉ A :=
      hC.isCompact.eventually_forall_of_forall_eventually fun x hx => by
        refine (hF.contMDiff.continuous.comp continuous_swap).continuousAt.eventually
          (hA.isOpen_compl.mem_nhds ?_)
        show F (x, 0) ∉ A
        rw [hF.apply_zero]
        exact fun h => hAC.le_bot ⟨h, hx⟩
    obtain ⟨δ₁, hδ₁, h2'⟩ := Metric.eventually_nhds_iff_ball.1 h2
    have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ * (‖e‖ + 1) < δ₁ :=
      (continuous_id.mul continuous_const).continuousAt.eventually_lt_const (by simpa using hδ₁)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds h3,
      self_mem_nhdsWithin] with δ hδ1 hδ2 hδ0 x hx
    refine ⟨fun z hz => h2' _ (mem_ball_zero_iff.2 ?_) x hx, hδ1 x hx hδ0⟩
    exact (norm_re_smul_add_im_smul_le e (hm x hx).1 z).trans_lt
      ((mul_le_mul_of_nonneg_right hz.le (by positivity)).trans_lt hδ2)

end AdditionalLemmas.NormalDiscs
