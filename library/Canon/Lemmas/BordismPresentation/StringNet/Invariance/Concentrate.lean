import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Collar
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Radial
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Graphs concentrated in a small parallelogram

Finitely many graphs that agree outside a disc and have values on the same legs in it are carried,
with every invariant function unchanged, to graphs that agree outside a parallelogram in any given
open part of the disc and have the same values there.

## Main results

* `BordismPresentation.StringNets.exists_concentrated`: the concentrated graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

theorem convex_insetSquare (η₁ η₂ : ℝ) : Convex ℝ (insetSquare η₁ η₂) :=
  ((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)

/-- The square is carried onto an inset square by a positive affine map. -/
theorem exists_affineEquiv_insetSquare {η₁ η₂ : ℝ} (h₁ : η₁ < 1 / 2) (h₂ : η₂ < 1 / 2) :
    ∃ A : ℂ ≃ᵃ[ℝ] ℂ, 0 < LinearMap.det (A.linear : ℂ →ₗ[ℝ] ℂ) ∧
      A '' unitSquare = insetSquare η₁ η₂ := by
  let a : ℝ := 1 - 2 * η₁
  let b : ℝ := 1 - 2 * η₂
  let L : ℂ →ₗ[ℝ] ℂ := (a • Complex.reLm).smulRight 1 + (b • Complex.imLm).smulRight Complex.I
  have hL : ∀ z, L z = ⟨a * z.re, b * z.im⟩ := fun z => by
    apply Complex.ext <;> simp [L]
  have hdet : 0 < LinearMap.det L := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hL, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, a, b]
    nlinarith
  obtain ⟨A, hA, hAdet⟩ := exists_affineEquiv
    (L.toAffineMap + AffineMap.const ℝ ℂ (⟨η₁, η₂⟩ : ℂ)) (by simpa using hdet)
  have hA' : ∀ z, A z = ⟨a * z.re + η₁, b * z.im + η₂⟩ := fun z => by
    rw [show A z = (L.toAffineMap + AffineMap.const ℝ ℂ (⟨η₁, η₂⟩ : ℂ)) z from
      congrArg (fun F : ℂ →ᵃ[ℝ] ℂ => F z) hA]
    simp [hL]
    apply Complex.ext <;> simp
  refine ⟨A, hAdet, ?_⟩
  ext y
  simp only [mem_image, hA', unitSquare, insetSquare, Complex.mem_reProdIm, mem_Icc]
  constructor
  · rintro ⟨z, ⟨⟨z₀, z₁⟩, z₂, z₃⟩, rfl⟩
    simp only [a, b]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨⟨y₀, y₁⟩, y₂, y₃⟩
    have ha : 0 < a := by simp only [a]; linarith
    have hb : 0 < b := by simp only [b]; linarith
    refine ⟨⟨(y.re - η₁) / a, (y.im - η₂) / b⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith) ha.le
    · exact (div_le_one ha).2 (by simp only [a]; linarith)
    · exact div_nonneg (by linarith) hb.le
    · exact (div_le_one hb).2 (by simp only [b]; linarith)
    · apply Complex.ext <;> simp only <;> field_simp <;> ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {P : Set S} {h : ℂ → S}
  {M : Type w}

/-- **Concentration**: graphs that agree outside a disc, with values on the same legs in it, become
graphs that agree outside a parallelogram in a given open part of the disc, with the same values
there, and no invariant function changes. -/
theorem exists_concentrated (hC : IsUnitCentral C) (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    (hrim : ∀ z ∈ unitSquare, h z ∈ P → z ∈ openUnitSquare) {f : ColouredGraph C σ Pᶜ → M}
    (hinv : IsMoveInvariant σ P h f) {ι : Type*} [Finite ι] (G : ι → ColouredGraph C σ Pᶜ)
    {L : List (Leg C)} {y : ι → (𝟙_ C ⟶ legsObj L)}
    (hagree : ∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare))
    (hval : ∀ i, HasValue (G i).toGraphData h unitSquare L (y i)) {W : Set ℂ} (hW : IsOpen W)
    (hWne : W.Nonempty) (hWsub : W ⊆ openUnitSquare) :
    ∃ (Δ : ι → ColouredGraph C σ Pᶜ) (A : ℂ →ᵃ[ℝ] ℂ) (L' : List (Leg C))
      (e : L.map Leg.colour = L'.map Leg.colour), 0 < LinearMap.det A.linear ∧
      A '' unitSquare ⊆ W ∧ (∀ i, f (G i) = f (Δ i)) ∧
      (∀ i j, (Δ i).AgreeOutside (Δ j).toGraphData (h '' (A '' unitSquare))) ∧
      ∀ i, HasValue (Δ i).toGraphData (h ∘ A) unitSquare L' (y i ≫ castLine e) := by
  classical
  cases nonempty_fintype ι
  choose G' hagree' hval' hf η hη hrad using fun i =>
    exists_radial hC hd hP hrim hinv (G i) (hval i)
  -- a centre that sees no puncture behind a vertex
  let X : Set ℂ := unitSquare ∩ h ⁻¹' ⋃ i, range (G' i).vertex
  have hX : X.Finite := ((finite_iUnion fun i => finite_range (G' i).vertex).image
    (invFunOn h unitSquare)).subset fun x hx => ⟨h x, hx.2, invFunOn_disc_eq hd hx.1⟩
  have hZ := finite_punctures hd hP
  obtain ⟨q, hqW, hqP, hqbad⟩ : ∃ q ∈ W, q ∉ punctures h P ∧ ∀ x ∈ X, ∀ p ∈ punctures h P,
      p ∉ segment ℝ x q := by
    have := hX.to_subtype
    have := hZ.to_subtype
    have hF : ∀ j : (X × punctures h P) ⊕ punctures h P,
        IsClosed (j.elim (fun w => {q : ℂ | cross (w.2.1 - w.1.1) q = cross (w.2.1 - w.1.1) w.1.1})
          fun p => {p.1}) ∧
        interior (j.elim (fun w => {q : ℂ | cross (w.2.1 - w.1.1) q = cross (w.2.1 - w.1.1) w.1.1})
          fun p => {p.1}) = ∅ := by
      rintro (⟨⟨x, -, hxv⟩, ⟨p, hp⟩⟩ | p)
      · refine isClosed_interior_eq_empty_cross (sub_ne_zero.2 ?_) _
        obtain ⟨i, v, hv⟩ := mem_iUnion.1 hxv
        exact fun e : p = x => (G' i).vertex_mem v (hv ▸ e ▸ hp.2)
      · exact ⟨isClosed_singleton, interior_singleton _⟩
    obtain ⟨q, hqW, hq⟩ := exists_mem_forall_notMem hW hWne hF
    refine ⟨q, hqW, fun hqP => hq (.inr ⟨q, hqP⟩) rfl, fun x hx p hp hseg =>
      hq (.inl (⟨x, hx⟩, ⟨p, hp⟩)) ?_⟩
    rw [segment_eq_image'] at hseg
    obtain ⟨t, -, rfl⟩ := hseg
    show cross (x + t • (q - x) - x) q = cross (x + t • (q - x) - x) x
    simp only [cross, add_sub_cancel_left, Complex.smul_re, Complex.smul_im, Complex.sub_re,
      Complex.sub_im, smul_eq_mul]
    ring
  -- the collar
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > (0 : ℝ), ∀ i, η₀ ≤ η i := by
    rcases isEmpty_or_nonempty ι with h0 | h0
    · exact ⟨1, one_pos, fun i => h0.elim i⟩
    · obtain ⟨m, hm⟩ := Finite.exists_min η
      exact ⟨η m, hη m, hm⟩
  obtain ⟨ζ, hζ, hζη, hζhalf, hζq⟩ :
      ∃ ζ > (0 : ℝ), ζ ≤ η₀ ∧ ζ ≤ 1 / 2 ∧ ζ ≤ rimDist q :=
    ⟨min η₀ (min (1 / 2) (rimDist q)),
      lt_min hη₀ (lt_min one_half_pos (rimDist_pos_iff.2 (hWsub hqW))), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hU : MapsTo h unitSquare univ := mapsTo_univ _ _
  choose B hB hcollar using fun i => exists_hasValue_inset hC ((G' i).ofSubset (subset_univ _)) hd
    hU (hval' i) (IsRadial.mono (hrad i) (hζη.trans (hη₀le i)))
  have hBfin : (⋃ i, B i).Finite := finite_iUnion hB
  obtain ⟨η₁, hη₁, η₂, hη₂, hη₁B, hη₂B, hcor⟩ := exists_inset_margins L hBfin hζ hζhalf
  have hR : ∀ i, HasValue (G' i).toGraphData h (insetSquare η₁ η₂)
      (L.map (moveLeg (insetPoint η₁ η₂)))
      (y i ≫ castLine (map_colour_moveLeg (insetPoint η₁ η₂) L).symm) := fun i =>
    hcollar i η₁ η₂ ⟨hη₁.1, hη₁.2.trans_le hζhalf⟩ ⟨hη₂.1, hη₂.2.trans_le hζhalf⟩ hη₁.2 hη₂.2
      (fun hm => hη₁B (mem_iUnion.2 ⟨i, hm⟩)) (fun hm => hη₂B (mem_iUnion.2 ⟨i, hm⟩)) fun x hx =>
        hcor x hx ((hasLegs_of_hasValue (G i) hd (hval i) isPiece_unitSquare).mem_frontier x hx)
  have hinner : ∀ i j, (G' i).AgreeOutside (G' j).toGraphData (h '' innerSquare ζ) := fun i j =>
    agreeOutside_innerSquare (G' i) (G' j) hd (hasLegs_of_hasValue (G' i) hd (hval' i)
      isPiece_unitSquare) (hasLegs_of_hasValue (G' j) hd (hval' j) isPiece_unitSquare) hζ
      (IsRadial.mono (hrad i) (hζη.trans (hη₀le i))) (IsRadial.mono (hrad j) (hζη.trans (hη₀le j)))
      (AgreeOutside.trans (AgreeOutside.trans ⟨(hagree' i).2, (hagree' i).1⟩ (hagree i j))
        (hagree' j))
  -- the shrinking move
  obtain ⟨μ, hμ, hμ₁, hμ₂⟩ : ∃ μ > (0 : ℝ), μ ≤ η₁ ∧ μ ≤ η₂ :=
    ⟨min η₁ η₂, lt_min hη₁.1 hη₂.1, min_le_left _ _, min_le_right _ _⟩
  have hsub : insetSquare η₁ η₂ ⊆ innerSquare μ := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hRsq : insetSquare η₁ η₂ ⊆ unitSquare := hsub.trans (innerSquare_subset hμ.le)
  have hζμ : innerSquare ζ ⊆ insetSquare η₁ η₂ := fun z ⟨⟨a, b⟩, c, d⟩ =>
    ⟨⟨by linarith [hη₁.2], by linarith [hη₁.2]⟩, by linarith [hη₂.2], by linarith [hη₂.2]⟩
  have hqμ : q ∈ innerSquare μ := hsub (hζμ ((mem_innerSquare_iff hζ).2 hζq))
  obtain ⟨c₀, hc₀, hshrink⟩ := exists_linked_shrink hd hP hinv G' hμ hqμ
    (fun i v x hx hv => hsub (hζμ ((mem_innerSquare_iff hζ).2
      ((hζη.trans (hη₀le i)).trans ((hrad i).vertex v x hx hv)))))
    (fun i v x hx hv => hqbad x ⟨hx, mem_iUnion.2 ⟨i, v, hv⟩⟩)
  obtain ⟨r, hr, hrW, hrP⟩ : ∃ r > (0 : ℝ), Metric.ball q r ⊆ W ∧
      ∀ p ∈ punctures h P, 2 * r ≤ dist q p := by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 (hW.sdiff hZ.isClosed) q ⟨hqW, hqP⟩
    refine ⟨r₀ / 2, half_pos hr₀, fun x hx => (hball (Metric.ball_subset_ball (by linarith) hx)).1,
      fun p hp => ?_⟩
    by_contra hlt
    exact (hball (Metric.mem_ball'.2 (by linarith) : p ∈ Metric.ball q r₀)).2 hp
  let c : ℝ := min c₀ (1 / 2)
  have hc0 : 0 < c := lt_min hc₀ one_half_pos
  have hc1 : c ≤ 1 / 2 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / 8 by positivity)
    (show (1 : ℝ) - c < 1 by linarith)
  let t : ℝ := (1 - c) ^ n
  have ht : 0 < t := pow_pos (by linarith) n
  obtain ⟨F, hF, hl, hFe⟩ := hshrink c ⟨hc0, min_le_left _ _⟩ n
  let Λ : ℂ →ᵃ[ℝ] ℂ := AffineMap.homothety q t
  have hΛ : ∀ x, Λ x = q + t • (x - q) := fun x => by
    simp [Λ, AffineMap.homothety_apply, add_comm]
  have hnear : ∀ x ∈ innerSquare μ, dist (F x) q < r / 2 := fun x hx => by
    have h1 : ‖x - q‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [Complex.sub_re, Complex.sub_im]
      linarith [abs_sub_le_iff.2 (⟨by linarith [hx.1.2, hqμ.1.1], by linarith [hx.1.1, hqμ.1.2]⟩ :
          x.re - q.re ≤ 1 ∧ q.re - x.re ≤ 1),
        abs_sub_le_iff.2 (⟨by linarith [hx.2.2, hqμ.2.1], by linarith [hx.2.1, hqμ.2.2]⟩ :
          x.im - q.im ≤ 1 ∧ q.im - x.im ≤ 1)])
    rw [hFe x hx, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    nlinarith [show t < r / 8 from hn]
  obtain ⟨ρ, hρ, v, T, hT, hΔ⟩ := exists_linked_eq hd hP hrim hinv G' hF hl
    (show 0 < r / 4 by positivity)
  choose Δ hΔ hΔf using hΔ
  have hFT : ∀ x ∈ innerSquare μ, F.trans T x = Λ x := fun x hx => by
    rw [Homeomorph.trans_apply, hΛ, ← hFe x hx]
    by_contra hne
    obtain ⟨p, hp, hpx, -⟩ := hT.near _ hne
    linarith [hrP p hp, hnear x hx, dist_le_two_mul_boxDist p (F x), hρ.2,
      dist_triangle_left q p (F x)]
  obtain ⟨φ, hφ, hφe⟩ := exists_surfaceAut_discMap hd (hF.trans hT.aut)
  obtain ⟨A, hA, hAsq⟩ := exists_affineEquiv_insetSquare (η₁ := η₁) (η₂ := η₂)
    (by linarith [hη₁.2]) (by linarith [hη₂.2])
  have himage : Λ.comp (A : ℂ →ᵃ[ℝ] ℂ) '' unitSquare = Λ '' insetSquare η₁ η₂ := by
    rw [← hAsq, ← image_comp]
    rfl
  have hmove : ∀ K ⊆ innerSquare μ, φ '' (h '' K) = h '' (Λ '' K) := fun K hK => by
    rw [← image_comp, ← image_comp]
    exact image_congr fun x hx => by
      simp only [Function.comp_apply, hφe, discMap_apply hd _ (innerSquare_subset hμ.le (hK hx)),
        hFT x (hK hx)]
  refine ⟨Δ, Λ.comp (A : ℂ →ᵃ[ℝ] ℂ), (L.map (moveLeg (insetPoint η₁ η₂))).map (moveLeg A.symm),
    (map_colour_moveLeg _ L).symm.trans (map_colour_moveLeg A.symm _).symm, ?_, ?_,
    fun i => (hf i).trans (hΔf i), fun i j => ?_, fun i => ?_⟩
  · rw [AffineMap.comp_linear, LinearMap.det_comp, AffineMap.homothety_linear, LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    exact mul_pos (pow_pos ht _) hA
  · rw [himage]
    rintro _ ⟨x, hx, rfl⟩
    refine hrW (Metric.mem_ball.2 ?_)
    rw [hΛ, ← hFe x (hsub hx)]
    linarith [hnear x (hsub hx)]
  · rw [hΔ i, hΔ j, ← hφe, himage]
    have hK : φ '' (h '' innerSquare ζ) ⊆ h '' (Λ '' insetSquare η₁ η₂) := by
      rw [hmove _ (hζμ.trans hsub)]
      exact image_mono (image_mono hζμ)
    exact AgreeOutside.of_support (AgreeOutside.mapData (hinner i j))
      (inter_subset_right.trans hK) (inter_subset_right.trans hK)
  · have h1 := hasValue_congr_map (HasValue.mapData φ.injective (hR i))
      ⟨isClosed_Icc.reProdIm isClosed_Icc, convex_insetSquare η₁ η₂, hRsq⟩
      (h' := h ∘ Λ) fun x hx => by
        simp only [Function.comp_apply, hφe, discMap_apply hd _ (hRsq hx), hFT x (hsub hx)]
    rw [← hAsq] at h1
    have h2 := hasValue_of_image_affine A hA h1
    rw [hφe, ← hΔ i] at h2
    simpa [castLine, Category.assoc, Function.comp_assoc] using h2

end BordismPresentation.StringNets
