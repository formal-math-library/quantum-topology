/-
Solutions of the linearised equation of the complex surfaces near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndDecay
import Canon.Lemmas.EmbeddedContact.Nearby.LinearisedBound
import Canon.Lemmas.EmbeddedContact.Nearby.NearDerivative
import Canon.Lemmas.EmbeddedContact.Nearby.NearbyStructures
import Canon.Lemmas.FloerApplications.Taubes.Frames.MetricLength
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Weights

/-!
# Decay of solutions of the linearised equation

The complex surfaces near an immersed holomorphic curve in a symplectisation are graphs over it of
small solutions `h` of an equation `dh(X) + i dh(iX) = R (h, dh)`.  Its derivative at `h` is a
linear equation.  At the punctures the solutions of the linear equation decay exponentially with
their derivatives if they grow less than every exponential, and the rate depends only on the
curve.

## Main results

* `EmbeddedContact.exists_le_metricLength_curveDeriv`: the speed of an immersed curve is bounded
  below.
* `EmbeddedContact.exists_forall_isSmallFunction`: the solutions decay.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Filter HeegaardFloer Manifold3 Metric Set
open Manifold (IsLocalAddition)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

private theorem abs_units (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 s.isUnit, Int.cast_one]

/-- Turned jets as a family of linear maps. -/
private theorem exists_turnJet : ∃ (P : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ)
    (B : ℂ →L[ℝ] ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ), ∀ w q, turnJet w q = P q + B w q := by
  let D₁ : ℂ × ℂ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))
  let D₂ : ℂ × ℂ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))
  exact ⟨(ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)).prod 0, reCLM.smulRight (.prod 0 (D₁.prod D₂)) +
    imCLM.smulRight (.prod 0 (D₂.prod (-D₁))), fun w q => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [turnJet, D₁, D₂, sub_eq_add_neg]⟩

section Surface

variable {M : Type u} {v : Parametrisation M} {X : v.Domain → ℂ} {κ : ℂ → v.Domain} {Ω : Set ℂ}
  {b : ℂ → ℂ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {f k : v.Domain → ℂ} {ζ : ℂ}

/-- The term `R` in a disc of a coordinate. -/
private def discTerm (κ : ℂ → v.Domain) (b : ℂ → ℂ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) (ζ : ℂ)
    (x : ℂ × ℂ × ℂ × ℂ) : ℂ :=
  b (ζ + x.1) * R (κ (ζ + x.1)) (turnJet (conj (b (ζ + x.1)))⁻¹ x.2)

/-- The derivative of the term in a disc, along jets. -/
private theorem fderiv_discTerm {w : ℂ} {q : ℂ × ℂ × ℂ}
    (hd : DifferentiableAt ℝ (discTerm κ b R ζ) (w, q))
    (hR : DifferentiableAt ℝ (R (κ (ζ + w))) (turnJet (conj (b (ζ + w)))⁻¹ q)) (q' : ℂ × ℂ × ℂ) :
    fderiv ℝ (discTerm κ b R ζ) (w, q) (0, q') = b (ζ + w) *
      fderiv ℝ (R (κ (ζ + w))) (turnJet (conj (b (ζ + w)))⁻¹ q)
        (turnJet (conj (b (ζ + w)))⁻¹ q') := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ × ℂ × ℂ →L[ℝ] ℂ × ℂ × ℂ, ⇑L = turnJet (conj (b (ζ + w)))⁻¹ :=
    let ⟨P, B, h⟩ := exists_turnJet
    ⟨P + B _, funext fun q => (h _ q).symm⟩
  have h1 := HasFDerivAt.comp (f := fun q => (w, q)) q hd.hasFDerivAt (hasFDerivAt_prodMk_right w q)
  have h2 := (hR.hasFDerivAt.comp q (hL ▸ L.hasFDerivAt)).const_mul (b (ζ + w))
  rw [← congrFun hL q']
  exact DFunLike.congr_fun (h1.unique h2) q'

/-- The function `f` is a small solution of the equation with the term `R`, and `k` solves the
linearised equation. -/
private def IsLinearised (X : v.Domain → ℂ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) (δ : ℝ)
    (f k : v.Domain → ℂ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k v.interior ∧
    ∀ z ∈ v.interior, ‖fieldJet X f z‖ ≤ δ ∧ surfaceOperator v X 0 f z = R z (fieldJet X f z) ∧
      surfaceOperator v X 0 k z = fderiv ℝ (R z) (fieldJet X f z) (fieldJet X k z)

private theorem IsLinearised.mono {δ δ' : ℝ} (h : IsLinearised X R δ f k) (hδ : δ ≤ δ') :
    IsLinearised X R δ' f k :=
  ⟨h.1, h.2.1, fun z hz => ⟨(h.2.2 z hz).1.trans hδ, (h.2.2 z hz).2⟩⟩

/-- The size of the jet of a function in a coordinate in which the vector field has length one. -/
private theorem norm_fieldJet_comp_le (hκ : IsCoordinate v X κ b Ω) (hζ : ζ ∈ Ω)
    (hb : ‖b ζ‖ = 1) (hk : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (κ ζ)) :
    ‖fieldJet X k (κ ζ)‖ ≤ 3 * (‖k (κ ζ)‖ + ‖fderiv ℝ (k ∘ κ) ζ‖) := by
  rw [fieldJet_comp hκ hζ hk]
  refine (norm_turnJet_le _ _).trans ?_
  rw [norm_inv, RCLike.norm_conj, hb, inv_one]
  have h1 : ‖discJet (k ∘ κ) ζ‖ ≤ ‖k (κ ζ)‖ + ‖fderiv ℝ (k ∘ κ) ζ‖ :=
    max_le (le_add_of_nonneg_right (norm_nonneg _)) ((norm_discJet_snd_le _ _).trans
      (le_add_of_nonneg_left (norm_nonneg _)))
  linarith

end Surface

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {E : TangentBundle (𝓡 3) M → M} {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

section Box

variable {r K₁ : ℝ} {x₀ : M} {κ : ℂ → v.Domain} {Ω : Set ℂ} {b : ℂ → ℂ}

/-- In discs of fixed radius the terms of the equations have bounded derivatives. -/
private theorem IsNormalBox.hasUniformDerivBounds_discTerm
    (h : IsNormalBox α J.1 E v e X r x₀ κ Ω) (hκ : IsCoordinate v X κ b Ω)
    (hb : IsBoundedMap Ω {0}ᶜ b) (hK₁ : ∀ ζ ∈ Ω, ‖(b ζ)⁻¹‖ ≤ K₁) (hK₁0 : 0 ≤ K₁)
    {Z : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hZ : ContDiffOn ℝ ∞ (chartStructure Z x₀) (extChartAt (𝓡 3) x₀).target) {ρ r' : ℝ}
    (hr' : (1 + 2 * K₁) * r' ≤ r) : HasUniformDerivBounds ⊤
      (fun ζ : {ζ // ball ζ ρ ⊆ Ω} => discTerm κ b (graphTerm α J.1 Z E v e X) ζ)
      (ball 0 ρ ×ˢ ball 0 r') := by
  have hu : UniqueDiffOn ℝ (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ × ℂ × ℂ) r') :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hu' : UniqueDiffOn ℝ (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ × ℂ × ℂ) r) :=
    (isOpen_ball.prod isOpen_ball).uniqueDiffOn
  have hm (ζ : {ζ // ball ζ ρ ⊆ Ω}) {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) : ζ + w ∈ Ω :=
    ζ.2 (by simpa using hw)
  have h1 {f : ℂ → ℂ} {O : Set ℂ} (hf : IsBoundedMap Ω O f) : HasUniformDerivBounds ⊤
      (fun (ζ : {ζ // ball ζ ρ ⊆ Ω}) (x : ℂ × ℂ × ℂ × ℂ) => f (ζ + x.1))
        (ball 0 ρ ×ˢ ball 0 r') :=
    (hf.1.comp_index fun _ => ()).comp_affine hκ.isOpen.uniqueDiffOn hu
      (fun _ => ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ × ℂ)) Subtype.val (fun _ => le_rfl)
        fun ζ x hx => hm ζ hx.1
  have h2 : IsBoundedMap Ω univ fun ζ => (conj (b ζ))⁻¹ :=
    hb.comp hκ.isOpen (g := fun z => (conj z)⁻¹) (fun z hz => (conjCLE.contDiff.contDiffAt.inv
      ((map_ne_zero conj).2 hz)).contDiffWithinAt) isOpen_compl_singleton (mapsTo_univ _ _)
  obtain ⟨P, B, hPB⟩ := exists_turnJet
  have h3 : HasUniformDerivBounds ⊤ (fun (_ : {ζ // ball ζ ρ ⊆ Ω}) (x : ℂ × ℂ × ℂ × ℂ) => x)
      (ball 0 ρ ×ˢ ball 0 r') :=
    .of_clm (ContinuousLinearMap.id ℝ _) (isBounded_ball.prod isBounded_ball) hu
  have h4 := h3.clm_comp (.snd ℝ ℂ (ℂ × ℂ × ℂ)) hu
  have h5 : HasUniformDerivBounds ⊤ (fun (ζ : {ζ // ball ζ ρ ⊆ Ω}) (x : ℂ × ℂ × ℂ × ℂ) =>
      turnJet (conj (b (ζ + x.1)))⁻¹ x.2) (ball 0 ρ ×ˢ ball 0 r') :=
    ((h4.clm_comp P hu).add ((h1 h2).bilinear h4 B hu) hu).congr fun ζ x _ => hPB _ _
  have h6 := (h.hasUniformDerivBounds_graphTerm
    (h.hasUniformDerivBounds_normalStructure_of_contDiffOn hZ
      (ι := {ζ // ball ζ ρ ⊆ Ω}))).comp_affine (hκ.isOpen.prod isOpen_ball).uniqueDiffOn hu'
      (fun _ => ContinuousLinearMap.id ℝ _) (fun ζ => ((ζ : ℂ), (0 : ℂ × ℂ × ℂ)))
        (fun _ => le_rfl) fun ζ x hx => ⟨hm ζ hx.1, by simpa using hx.2⟩
  have h7 := h6.comp ((h3.clm_comp (.fst ℝ ℂ (ℂ × ℂ × ℂ)) hu).prodMk h5 hu) hu' hu
    fun ζ x hx => ⟨hx.1, mem_ball_zero_iff.2 ?_⟩
  · refine ((h1 hb).bilinear h7 (ContinuousLinearMap.mul ℝ ℂ) hu).congr fun ζ x _ => ?_
    simp [discTerm]
  · have h8 : ‖(conj (b (ζ + x.1)))⁻¹‖ ≤ K₁ := by
      rw [← map_inv₀, RCLike.norm_conj]
      exact hK₁ _ (hm ζ hx.1)
    refine (norm_turnJet_le _ _).trans_lt (lt_of_lt_of_le ?_ hr')
    calc _ ≤ (1 + 2 * K₁) * ‖x.2‖ := by gcongr
      _ < _ := by
        have := mem_ball_zero_iff.1 hx.2
        gcongr

/-- Solutions of the linearised equation have bounded derivatives in discs of fixed radius. -/
private theorem IsNormalBox.exists_forall_norm_fderiv_comp_le [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J.1 v σ l e X T A) (h : IsNormalBox α J.1 E v e X r x₀ κ Ω) (hr : 0 < r)
    {ρ : ℝ} (hρ : 0 < ρ) : ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∃ C : ℝ, ∀ f k : v.Domain → ℂ,
      IsLinearised X (graphTerm α J.1 (complexStructure α J'.1) E v e X) δ f k →
      ∀ ζ a, ball ζ ρ ⊆ Ω → (∀ w ∈ ball ζ ρ, ‖k (κ w)‖ ≤ a) → ‖fderiv ℝ (k ∘ κ) ζ‖ ≤ C * a := by
  have : T2Space v.Domain := hv.isCurve.2.1
  obtain ⟨ε, hε, h1⟩ := exists_forall_norm_fderiv_le_of_linearised
  obtain ⟨b, hκ, hb⟩ := h.exists_isCoordinate
  obtain ⟨K₁, hK₁0, hK₁⟩ : ∃ K₁ > 0, ∀ ζ ∈ Ω, ‖b ζ‖ ≤ K₁ ∧ ‖(b ζ)⁻¹‖ ≤ K₁ := by
    obtain ⟨B, hB, hB', hbB⟩ := hb.exists_isCompact
    obtain ⟨K, hK⟩ := hB'.exists_bound_of_continuousOn (f := fun z : ℂ => z⁻¹)
      (continuousOn_inv₀.mono hB)
    obtain ⟨K', hK'⟩ := hB'.exists_bound_of_continuousOn (f := fun z : ℂ => z) continuousOn_id
    exact ⟨max 1 (max K K'), by positivity, fun ζ hζ => ⟨(hK' _ (hbB hζ)).trans
      ((le_max_right _ _).trans (le_max_right _ _)), (hK _ (hbB hζ)).trans
        ((le_max_left _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨δ₀, hδ₀, h2⟩ := exists_forall_norm_fderiv_graphTerm_add_le hα hn hE hv
    (show 0 < ε / (2 * K₁ ^ 2) by positivity)
  set c := 1 + 2 * K₁ with hc
  have hc0 : 0 < c := by positivity
  set r' := min r δ₀ / c with hr'
  have hr'0 : 0 < r' := by positivity
  have hcr' : c * r' = min r δ₀ := by
    rw [hr']
    field_simp
  refine ⟨r' / (2 * c), by positivity, h2.mono fun J' h2 => ?_⟩
  set R := graphTerm α J.1 (complexStructure α J'.1) E v e X
  have h3 := h.hasUniformDerivBounds_discTerm hκ hb (fun ζ hζ => (hK₁ ζ hζ).2) hK₁0.le
    ((isStableStructure_of_isContactForm hα J'.2).contDiffOn_chartStructure x₀) (ρ := ρ)
    (hcr'.trans_le (min_le_left _ _))
  obtain ⟨K, -, hK⟩ := h3.exists_forall_le 2 le_top
  obtain ⟨C, hC⟩ := h1 K r' ρ hρ
  refine ⟨C, fun f k ⟨hf, hk, hfk⟩ ζ a hζ hka => ?_⟩
  have hB : IsOpen (ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ × ℂ × ℂ) r') := isOpen_ball.prod isOpen_ball
  have hζw {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) : ζ + w ∈ ball ζ ρ := by simpa using hw
  have hd {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) {w : ℂ}
      (hw : w ∈ ball (0 : ℂ) ρ) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ (ζ + w)) :=
    (hf.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior (hζ (hζw hw))))).mdifferentiableAt
      (by simp)
  have hF {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) {q : ℂ × ℂ × ℂ} (hq : ‖q‖ < r') (q' : ℂ × ℂ × ℂ) :
      fderiv ℝ (discTerm κ b R ζ) (w, q) (0, q') = b (ζ + w) *
        fderiv ℝ (R (κ (ζ + w))) (turnJet (conj (b (ζ + w)))⁻¹ q)
          (turnJet (conj (b (ζ + w)))⁻¹ q') ∧
      ‖fderiv ℝ (R (κ (ζ + w))) (turnJet (conj (b (ζ + w)))⁻¹ q)
          (turnJet (conj (b (ζ + w)))⁻¹ q') + T (κ (ζ + w)) q'.1‖ ≤
        ε / (2 * K₁ ^ 2) * ‖turnJet (conj (b (ζ + w)))⁻¹ q'‖ := by
    have k1 : ‖(conj (b (ζ + w)))⁻¹‖ ≤ K₁ := by
      rw [← map_inv₀, RCLike.norm_conj]
      exact (hK₁ _ (hζ (hζw hw))).2
    have k2 : ‖turnJet (conj (b (ζ + w)))⁻¹ q‖ < δ₀ := by
      refine (norm_turnJet_le _ _).trans_lt (lt_of_lt_of_le ?_
        (hcr'.trans_le (min_le_right r δ₀)))
      calc _ ≤ c * ‖q‖ := by rw [hc]; gcongr
        _ < _ := by gcongr
    obtain ⟨k3, k4⟩ := h2 _ (hκ.mem_interior (hζ (hζw hw))) _ k2
    exact ⟨fderiv_discTerm (((h3.1 ⟨ζ, hζ⟩).contDiffAt (hB.mem_nhds
      ⟨hw, mem_ball_zero_iff.2 hq⟩)).differentiableAt (by simp)) k3 q', k4 _⟩
  have hj (f : v.Domain → ℂ) (w : ℂ) :
      discJet (fun w => f (κ (ζ + w))) w = discJet (f ∘ κ) (ζ + w) := by
    rw [discJet, discJet, ← fderiv_comp_add_left]
    rfl
  have hjr {w : ℂ} (hw : w ∈ ball (0 : ℂ) ρ) : ‖discJet (fun w => f (κ (ζ + w))) w‖ < r' := by
    rw [hj, discJet_comp hκ (hζ (hζw hw)) (hd hf hw)]
    refine (norm_turnJet_le _ _).trans_lt ?_
    rw [RCLike.norm_conj]
    calc _ ≤ c * (r' / (2 * c)) := by
          rw [hc]
          gcongr
          exacts [(hK₁ _ (hζ (hζw hw))).1, (hfk _ (hκ.mem_interior (hζ (hζw hw)))).1]
      _ = r' / 2 := by field_simp
      _ < r' := half_lt_self hr'0
  have ho {f : v.Domain → ℂ} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) {w : ℂ}
      (hw : w ∈ ball (0 : ℂ) ρ) : fderiv ℝ (fun w => f (κ (ζ + w))) w 1 +
        I * fderiv ℝ (fun w => f (κ (ζ + w))) w I =
          b (ζ + w) * surfaceOperator v X 0 f (κ (ζ + w)) := by
    have k1 := hκ.operator_eq (T := 0) (hζ (hζw hw)) (hd hf hw)
    rw [← fderiv_comp_add_left, Pi.zero_apply, zero_apply, sub_zero] at k1
    exact k1
  have h4 := hC (discTerm κ b R ζ) (fun w => f (κ (ζ + w))) (fun w => k (κ (ζ + w))) a
    (h3.1 ⟨ζ, hζ⟩) (fun x hx => ⟨?_, ?_, fun P => ?_⟩) ?_ ?_ fun w hw => ⟨?_, ?_, ?_, ?_⟩
  · have k1 := fderiv_comp_add_left (𝕜 := ℝ) (f := k ∘ κ) (x := 0) ζ
    rw [add_zero] at k1
    rw [← k1]
    exact h4
  · have k1 := hK 1 one_le_two ⟨ζ, hζ⟩ x hx
    rwa [iteratedFDerivWithin_of_isOpen 1 hB hx, norm_iteratedFDeriv_one] at k1
  · have k1 := hK 2 le_rfl ⟨ζ, hζ⟩ x hx
    rwa [iteratedFDerivWithin_of_isOpen 2 hB hx, ← norm_iteratedFDeriv_fderiv,
      norm_iteratedFDeriv_one] at k1
  · have hw := hx.1
    obtain ⟨k1, k2⟩ := hF hw (mem_ball_zero_iff.1 hx.2) (0, P)
    obtain ⟨k3, k4⟩ := hK₁ _ (hζ (hζw hw))
    have k5 : ‖turnJet (conj (b (ζ + x.1)))⁻¹ (0, P)‖ ≤ 2 * K₁ * ‖P‖ := by
      refine max_le (norm_zero.trans_le (by positivity)) ((norm_turnJet_snd_le _ _).trans ?_)
      rw [← map_inv₀, RCLike.norm_conj]
      gcongr
    rw [map_zero, add_zero] at k2
    refine (congrArg norm k1).trans_le ((norm_mul _ _).trans_le ?_)
    calc _ ≤ K₁ * (ε / (2 * K₁ ^ 2) * (2 * K₁ * ‖P‖)) := by
          gcongr
          exact k2.trans (by gcongr)
      _ = ε * ‖P‖ := by field_simp
  · exact (hκ.contDiffOn_comp hf).comp (f := fun w => ζ + w) (by fun_prop) fun w hw => hζ (hζw hw)
  · exact (hκ.contDiffOn_comp hk).comp (f := fun w => ζ + w) (by fun_prop) fun w hw => hζ (hζw hw)
  · exact hjr hw
  · exact hka _ (hζw hw)
  · refine (ho hf hw).trans ?_
    rw [discTerm, hj, ← fieldJet_comp hκ (hζ (hζw hw)) (hd hf hw),
      (hfk _ (hκ.mem_interior (hζ (hζw hw)))).2.1]
  · refine (ho hk hw).trans ?_
    rw [(hF hw (hjr hw) _).1, hj, hj, ← fieldJet_comp hκ (hζ (hζw hw)) (hd hf hw),
      ← fieldJet_comp hκ (hζ (hζw hw)) (hd hk hw), (hfk _ (hκ.mem_interior (hζ (hζw hw)))).2.2]

end Box

/-- At a puncture solutions of the linearised equation that grow slowly decay exponentially. -/
private theorem exists_forall_norm_endMap_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E) (hv : IsFramedCurve α J.1 v σ l e X T A)
    {p : v.Domain} (hp : p ∈ v.punctures) : ∃ δ₁ > 0, ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∀ f k : v.Domain → ℂ,
      IsLinearised X (graphTerm α J.1 (complexStructure α J'.1) E v e X) δ f k →
      (∀ ε > 0, ∃ C, ∀ z ∈ v.interior, ‖k z‖ ≤ C * Real.exp (ε * |(v.map z).1|)) →
        ∃ S C : ℝ, ∀ ζ : ℂ, S < σ p * ζ.re →
          ‖k (endMap v p (σ p) ζ)‖ ≤ C * Real.exp (-δ₁ * |ζ.re|) := by
  have : T2Space v.Domain := hv.isCurve.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.isCurve.2.2.2.1
  obtain ⟨ψ, -, hψ, -⟩ := hv.exists_isLineFrame
  obtain ⟨O, m, hO, -⟩ := hψ.exists_isEnd p hp
  obtain ⟨τ, c, _, _, hτ, -, h3⟩ :=
    exists_end_estimates hα hn J.2 hv.isCurve hv.isSurfaceField hp hO
  have hA := hv.isSurfacePotential.isSymmetricLoop p hp
  obtain ⟨δ₁, hδ₁, ε, hε, h1⟩ := exists_forall_norm_le_exp hA (hv.isNondegeneratePotential p hp)
  obtain ⟨δ, hδ, h2⟩ := exists_forall_norm_fderiv_graphTerm_add_le hα hn hE hv
    (show 0 < ε / 6 by positivity)
  have h4 := (hv.isSurfacePotential.tendsto p hp).norm.eventually_le_const
    (show ‖(0 : ℂ →L[ℝ] ℂ)‖ < ε / 2 by rw [norm_zero]; positivity)
  obtain ⟨S₁, hS₁⟩ := exists_endMap (σ p) (h3.and h4)
  obtain ⟨S₂, hΨ, -⟩ := exists_isCoordinate_end hv.isSurfaceField hp (P := fun _ => True) (by simp)
  obtain ⟨S, hS₁S, hS₂S⟩ : ∃ S, S₁ ≤ S ∧ S₂ ≤ S := ⟨_, le_max_left _ _, le_max_right _ _⟩
  set Ψ := endMap v p (σ p)
  refine ⟨δ₁, hδ₁, δ / 2, by positivity, h2.mono fun J' h2 f k ⟨hf, hk, hfk⟩ hkg => ⟨S, ?_⟩⟩
  have hd (ζ : ℂ) (hζ : S < σ p * ζ.re) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (Ψ ζ) :=
    (hk.contMDiffAt (isOpen_punctured.mem_nhds (hΨ.mem_interior
      (hS₂S.trans_lt hζ)))).mdifferentiableAt (by simp)
  refine h1 (σ p) S (k ∘ Ψ) ((hΨ.contDiffOn_comp hk).mono fun ζ hζ => hS₂S.trans_lt hζ)
    (fun ζ => congrArg k (endMap_add_I v p (σ p) ζ)) (fun ζ hζ => ?_) ?_
  · obtain ⟨k1, -, -, k2⟩ := hS₁ ζ (hS₁S.trans_lt hζ)
    have hζ' : S₂ < σ p * ζ.re := hS₂S.trans_lt hζ
    have hz := hΨ.mem_interior hζ'
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap k1
    have k3 : A p (endCoordinate v p (σ p) (Ψ ζ)).im = A p ζ.im := by
      rw [hn, ← mul_one (n : ℂ)]
      simpa using hA.periodic.sub_int_mul_eq (x := ζ.im) n
    rw [endTurn_endMap (l p) k1, k3] at k2
    set b := exp (2 * Real.pi * l p * ζ.im * I)
    have hb : ‖b‖ = 1 := norm_turn (l p) _
    obtain ⟨k4, -, k5⟩ := hfk _ hz
    have k6 := (h2 _ hz _ (k4.trans_lt (half_lt_self hδ))).2 (fieldJet X k (Ψ ζ))
    have k7 := hΨ.operator_eq (T := 0) hζ' (hd ζ hζ)
    rw [k5, Pi.zero_apply, zero_apply, sub_zero] at k7
    have k8 : ‖fieldJet X k (Ψ ζ)‖ ≤ 3 * (‖(k ∘ Ψ) ζ‖ + ‖fderiv ℝ (k ∘ Ψ) ζ‖) :=
      norm_fieldJet_comp_le hΨ hζ' hb (hd ζ hζ)
    rw [k7]
    set D := fderiv ℝ (graphTerm α J.1 (complexStructure α J'.1) E v e X (Ψ ζ))
      (fieldJet X f (Ψ ζ)) (fieldJet X k (Ψ ζ))
    have k9 : b * D + A p ζ.im ((k ∘ Ψ) ζ) = b * (D + T (Ψ ζ) (fieldJet X k (Ψ ζ)).1) -
        (b • T (Ψ ζ) - A p ζ.im) ((k ∘ Ψ) ζ) := by
      change _ = b * (D + T (Ψ ζ) (k (Ψ ζ))) - (b * T (Ψ ζ) (k (Ψ ζ)) - A p ζ.im (k (Ψ ζ)))
      rw [Function.comp_apply]
      ring
    have k10 := (b • T (Ψ ζ) - A p ζ.im).le_of_opNorm_le k2 ((k ∘ Ψ) ζ)
    rw [k9]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hb, one_mul]
    have k11 : ε / 6 * ‖fieldJet X k (Ψ ζ)‖ ≤
        ε / 6 * (3 * (‖(k ∘ Ψ) ζ‖ + ‖fderiv ℝ (k ∘ Ψ) ζ‖)) := by gcongr
    have k12 : 0 ≤ ε / 2 * ‖fderiv ℝ (k ∘ Ψ) ζ‖ := by positivity
    linarith
  · obtain ⟨C, hC⟩ := hkg (δ₁ / τ) (by positivity)
    refine ⟨|C| * Real.exp (δ₁ / τ * c), fun ζ hζ => ?_⟩
    obtain ⟨k1, -, ⟨k2, -⟩, -⟩ := hS₁ ζ (hS₁S.trans_lt hζ)
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap k1
    have k3 : (endCoordinate v p (σ p) (Ψ ζ)).re = ζ.re := by rw [hn]; simp
    rw [k3] at k2
    have k4 : |(v.map (Ψ ζ)).1| ≤ τ * |ζ.re| + c := by
      have := abs_sub_abs_le_abs_sub (v.map (Ψ ζ)).1 (τ * ζ.re)
      rw [abs_mul, abs_of_pos hτ] at this
      linarith
    refine (hC _ (hΨ.mem_interior (hS₂S.trans_lt hζ))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    have k5 : δ₁ / τ * |(v.map (Ψ ζ)).1| ≤ δ₁ / τ * c + δ₁ * |ζ.re| := by
      calc _ ≤ δ₁ / τ * (τ * |ζ.re| + c) := by gcongr
        _ = _ := by field_simp; ring
    gcongr
    exact le_abs_self C

/-- At a puncture solutions of the linearised equation have derivatives as small as the values. -/
private theorem exists_forall_norm_fderiv_endMap_le [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J.1 v σ l e X T A) {p : v.Domain} (hp : p ∈ v.punctures) :
    ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∃ S C : ℝ, ∀ f k : v.Domain → ℂ,
      IsLinearised X (graphTerm α J.1 (complexStructure α J'.1) E v e X) δ f k →
      ∀ ζ a, S < σ p * ζ.re → ζ.im ∈ Icc (-1) 1 →
        (∀ w ∈ ball ζ 1, ‖k (endMap v p (σ p) w)‖ ≤ a) →
          ‖fderiv ℝ (k ∘ endMap v p (σ p)) ζ‖ ≤ C * a := by
  have hs := abs_units (σ p)
  let P (s : Set ℝ) : Prop := ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∃ S C : ℝ, ∀ f k : v.Domain → ℂ,
    IsLinearised X (graphTerm α J.1 (complexStructure α J'.1) E v e X) δ f k →
      ∀ ζ a, S < σ p * ζ.re → ζ.im ∈ s → (∀ w ∈ ball ζ 1, ‖k (endMap v p (σ p) w)‖ ≤ a) →
        ‖fderiv ℝ (k ∘ endMap v p (σ p)) ζ‖ ≤ C * a
  suffices h : P (Icc (-1) 1) from h
  refine isCompact_Icc.induction_on ?_ ?_ ?_ fun t _ => ?_
  · exact ⟨1, one_pos, .of_forall fun _ => ⟨0, 0, fun _ _ _ _ _ _ h => h.elim⟩⟩
  · rintro s s' hs ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, h.mono fun J' ⟨S, C, h⟩ => ⟨S, C, fun f k hfk ζ a hζ hζs =>
      h f k hfk ζ a hζ (hs hζs)⟩⟩
  · rintro s s' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩
    refine ⟨min δ δ', lt_min hδ hδ', (h.and h').mono ?_⟩
    rintro J' ⟨⟨S, C, h⟩, S', C', h'⟩
    refine ⟨max S S', max C C', fun f k hfk ζ a hζ hζs hka => ?_⟩
    have ha : 0 ≤ a := (norm_nonneg _).trans (hka ζ (mem_ball_self one_pos))
    rcases hζs with hζs | hζs
    · exact (h f k (hfk.mono (min_le_left _ _)) ζ a ((le_max_left _ _).trans_lt hζ) hζs hka).trans
        (by gcongr; exact le_max_left _ _)
    · exact (h' f k (hfk.mono (min_le_right _ _)) ζ a ((le_max_right _ _).trans_lt hζ) hζs
        hka).trans (by gcongr; exact le_max_right _ _)
  · obtain ⟨r, x₀, S, ρ, hr, hρ, h⟩ := exists_isNormalBox_end hα hn J.2 hE hv hp t
    obtain ⟨δ, hδ, h⟩ := h.exists_forall_norm_fderiv_comp_le hα hn hE hv hr
      (show 0 < min (ρ / 2) 1 by positivity)
    refine ⟨ball t (ρ / 2), nhdsWithin_le_nhds (ball_mem_nhds t (by positivity)), δ, hδ,
      h.mono fun J' ⟨C, h⟩ => ⟨S + 1, C, fun f k hfk ζ a hζ hζs hka => ?_⟩⟩
    refine h f k hfk ζ a (fun w hw => ?_) fun w hw => hka w (ball_subset_ball (min_le_right _ _) hw)
    have hw' : ‖w - ζ‖ < min (ρ / 2) 1 := mem_ball_iff_norm.1 hw
    have k1 := (abs_re_le_norm (w - ζ)).trans_lt (hw'.trans_le (min_le_right _ _))
    have k2 := (abs_im_le_norm (w - ζ)).trans_lt (hw'.trans_le (min_le_left _ _))
    have k3 : |ζ.im - t| < ρ / 2 := hζs
    have k4 := neg_abs_le (σ p * (w - ζ).re : ℝ)
    rw [abs_mul, hs, one_mul, sub_re, mul_sub] at k4
    rw [sub_im] at k2
    rw [sub_re] at k1
    refine ⟨by linarith, ?_⟩
    have k5 := abs_add_le (w.im - ζ.im) (ζ.im - t)
    rw [sub_add_sub_cancel] at k5
    linarith

/-- At a puncture solutions of the linearised equation that grow slowly decay exponentially with
their derivatives. -/
private theorem exists_forall_norm_fieldJet_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E) (hv : IsFramedCurve α J.1 v σ l e X T A)
    {p : v.Domain} (hp : p ∈ v.punctures) : ∃ δ₁ > 0, ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∀ f k : v.Domain → ℂ,
      IsLinearised X (graphTerm α J.1 (complexStructure α J'.1) E v e X) δ f k →
      (∀ ε > 0, ∃ C, ∀ z ∈ v.interior, ‖k z‖ ≤ C * Real.exp (ε * |(v.map z).1|)) →
        ∃ C, ∀ᶠ z in 𝓝[≠] p, ‖fieldJet X k z‖ ≤ C * heightWeight v δ₁ z := by
  have : T2Space v.Domain := hv.isCurve.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.isCurve.2.2.2.1
  have hs := abs_units (σ p)
  obtain ⟨ψ, -, hψ, -⟩ := hv.exists_isLineFrame
  obtain ⟨O, m, hO, -⟩ := hψ.exists_isEnd p hp
  obtain ⟨τ, c, _, _, hτ, -, h3⟩ :=
    exists_end_estimates hα hn J.2 hv.isCurve hv.isSurfaceField hp hO
  obtain ⟨δ₁, hδ₁, δ, hδ, h1⟩ := exists_forall_norm_endMap_le hα hn hE hv hp
  obtain ⟨δ', hδ', h2⟩ := exists_forall_norm_fderiv_endMap_le hα hn hE hv hp
  obtain ⟨S₀, hΨ, -⟩ := exists_isCoordinate_end hv.isSurfaceField hp (P := fun _ => True) (by simp)
  refine ⟨δ₁ / τ, by positivity, min δ δ', lt_min hδ hδ', (h1.and h2).mono ?_⟩
  rintro J' ⟨h1, S', C', h2⟩ f k hfk hkg
  obtain ⟨S, C, h1⟩ := h1 f k (hfk.mono (min_le_left _ _)) hkg
  have h2 := h2 f k (hfk.mono (min_le_right _ _))
  have ht := tendsto_re_endCoordinate p (σ p)
  refine ⟨3 * ((1 + |C'|) * (|C| * Real.exp δ₁)) * Real.exp (δ₁ / τ * c), ?_⟩
  filter_upwards [ht.eventually_gt_atTop S₀, ht.eventually_gt_atTop S',
    ht.eventually_gt_atTop (S + 1), h3, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (chart_source_mem_nhds ℂ p)] with z k1 k2 k3 k4 k5 k6
  set ζ := endCoordinate v p (σ p) z
  have hz : endMap v p (σ p) ζ = z := endMap_endCoordinate (σ p) k6 k5
  set a := |C| * Real.exp δ₁ * Real.exp (-δ₁ * |ζ.re|) with ha
  have k7 (w : ℂ) (hw : w ∈ ball ζ 1) : ‖k (endMap v p (σ p) w)‖ ≤ a := by
    have l1 := (abs_re_le_norm (w - ζ)).trans_lt (mem_ball_iff_norm.1 hw)
    have l2 := neg_abs_le (σ p * (w - ζ).re : ℝ)
    rw [abs_mul, hs, one_mul, sub_re, mul_sub] at l2
    rw [sub_re] at l1
    refine (h1 w (by linarith)).trans ?_
    rw [ha, mul_assoc, ← Real.exp_add]
    have l3 : |ζ.re| ≤ |w.re| + 1 := by
      have := abs_sub_abs_le_abs_sub ζ.re w.re
      rw [abs_sub_comm] at this
      linarith
    have l4 : -δ₁ * |w.re| ≤ δ₁ + -δ₁ * |ζ.re| := by nlinarith
    gcongr
    exact le_abs_self C
  have k8 := h2 ζ a k2 ?_ k7
  · have k9 : S₀ < σ p * ζ.re := k1
    have k10 := norm_fieldJet_comp_le (k := k) hΨ k9 (norm_turn (l p) _)
      ((hfk.2.1.contMDiffAt (isOpen_punctured.mem_nhds (hΨ.mem_interior k9))).mdifferentiableAt
        (by simp))
    rw [hz] at k10
    have k11 := k7 ζ (mem_ball_self one_pos)
    rw [hz] at k11
    have k12 : Real.exp (-δ₁ * |ζ.re|) ≤ Real.exp (δ₁ / τ * c) * heightWeight v (δ₁ / τ) z := by
      rw [heightWeight, ← Real.exp_add, Real.exp_le_exp]
      have l1 := abs_sub_abs_le_abs_sub (v.map z).1 (τ * ζ.re)
      rw [abs_mul, abs_of_pos hτ] at l1
      have l2 : δ₁ / τ * |(v.map z).1| ≤ δ₁ / τ * (τ * |ζ.re| + c) := by
        gcongr
        linarith [k4.1]
      have l3 : δ₁ / τ * (τ * |ζ.re| + c) = δ₁ * |ζ.re| + δ₁ / τ * c := by field_simp
      linarith
    have k13 : C' * a ≤ |C'| * a := mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)
    calc _ ≤ 3 * (a + |C'| * a) := by linarith
      _ = 3 * ((1 + |C'|) * (|C| * Real.exp δ₁)) * Real.exp (-δ₁ * |ζ.re|) := by rw [ha]; ring
      _ ≤ 3 * ((1 + |C'|) * (|C| * Real.exp δ₁)) *
          (Real.exp (δ₁ / τ * c) * heightWeight v (δ₁ / τ) z) := by gcongr
      _ = _ := by ring
  · have l1 := im_endCoordinate_mem v p (σ p) z
    exact ⟨by linarith [l1.1], by linarith [l1.2]⟩

/-- The speed of a holomorphic curve in all directions. -/
private theorem metricLength_curveDeriv_mul (hα : IsContactForm o α) (hv : v.IsCurve α J.1)
    {z : v.Domain} (hz : z ∈ v.interior) (a : ℂ) :
    metricLength α J.1 (v.map z).2 (curveDeriv v z (a * X z)) =
      ‖a‖ * metricLength α J.1 (v.map z).2 (curveDeriv v z (X z)) := by
  rw [← metricLength_complexLine hα J.2, curveDeriv_eq_complexLine hα J.2 (hv.2.2.2.2.2.1 z hz),
    curveDeriv_eq_complexLine hα J.2 (hv.2.2.2.2.2.1 z hz) (X z), complexLine_complexLine hα J.2]

/-- The speed of an immersed curve is bounded below. -/
theorem exists_le_metricLength_curveDeriv [CompactSpace M] [T2Space M]
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hv : IsFramedCurve α J.1 v σ l e X T A) : ∃ c > 0, ∀ z ∈ v.interior,
      c ≤ metricLength α J.1 (v.map z).2 (curveDeriv v z (X z)) := by
  obtain ⟨hc, hT2, -, hman, hvs, -⟩ := hv.isCurve
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  suffices h : ∃ c > 0, ∀ z ∈ (univ : Set v.Domain), z ∈ v.interior →
      c ≤ metricLength α J.1 (v.map z).2 (curveDeriv v z (X z)) from
    h.imp fun c h => ⟨h.1, fun z => h.2 z trivial⟩
  refine isCompact_univ.induction_on ⟨1, one_pos, fun z hz => hz.elim⟩
    (fun s t hst ⟨c, hc, h⟩ => ⟨c, hc, fun z hz => h z (hst hz)⟩)
    (fun s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩ => ⟨min c c', lt_min hc hc', fun z hz hzi => hz.elim
      (fun hz => (min_le_left _ _).trans (h z hz hzi))
      fun hz => (min_le_right _ _).trans (h' z hz hzi)⟩) fun p _ => ?_
  rw [nhdsWithin_univ]
  by_cases hp : p ∈ v.interior
  · have h1 := isSmoothAlong_curveDeriv isOpen_punctured hvs hv.isSurfaceField.contMDiffOn
    have h2 := (h1.contMDiffOn_metricForm hα J.2 isOpen_punctured h1).continuousOn.continuousAt
      (isOpen_punctured.mem_nhds hp)
    have h3 := metricForm_self_pos hα J.2 (v.map p).2
      ((map_ne_zero_iff _ (hv.injective_curveDeriv p hp)).2 (hv.isSurfaceField.ne_zero p hp))
    exact ⟨_, h2.eventually_const_le (half_lt_self h3), _, Real.sqrt_pos.2 (half_pos h3),
      fun z hz _ => Real.sqrt_le_sqrt hz⟩
  · obtain ⟨ψ, -, hψ, -⟩ := hv.exists_isLineFrame
    obtain ⟨O, m, hO, -⟩ := hψ.exists_isEnd p (not_not.1 hp)
    obtain ⟨τ, c, δ, K, hτ, hδ, h⟩ :=
      exists_end_estimates hα hn J.2 hv.isCurve hv.isSurfaceField (not_not.1 hp) hO
    have h1 : Tendsto (fun z => K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) (𝓝[≠] p)
        (𝓝 0) := by
      have h2 := (tendsto_abs_atTop_atTop.comp (tendsto_re_endCoordinate p (σ p))).const_mul_atTop
        hδ
      have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul K
      rw [mul_zero] at h3
      refine h3.congr fun z => ?_
      simp [abs_mul, abs_units]
    refine ⟨{z | z ∈ v.interior → τ / 2 ≤ metricLength α J.1 (v.map z).2 (curveDeriv v z (X z))},
      ?_, τ / 2, by positivity, fun z hz => hz⟩
    filter_upwards [eventually_nhdsWithin_iff.1 (h.and (h1.eventually_le_const (half_pos hτ)))]
      with z hz hzi
    obtain ⟨⟨-, h2⟩, h3⟩ := hz fun h => hp (h ▸ hzi)
    have h4 := (abs_fst_le_metricLength hα J.2 _ _).trans (h2.trans h3)
    have h5 := abs_fst_le_metricLength hα J.2 (v.map z).2
      (curveDeriv v z (conj (endTurn v p (σ p) (l p) z) * X z))
    rw [metricLength_curveDeriv_mul hα hv.isCurve hzi, RCLike.norm_conj, norm_endTurn,
      one_mul] at h5
    rw [Prod.fst_sub] at h4
    have h6 := neg_abs_le ((curveDeriv v z (conj (endTurn v p (σ p) (l p) z) * X z)).1 - τ)
    have h7 := le_abs_self (curveDeriv v z (conj (endTurn v p (σ p) (l p) z) * X z)).1
    dsimp only at h4
    linarith

/-- **Solutions of the linearised equation** along a graph that grow slowly decay exponentially with
their derivatives, at a rate that depends only on the curve. -/
theorem exists_forall_isSmallFunction [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J.1 v σ l e X T A) :
    ∃ δ₁ > 0, ∃ δ > 0, ∀ᶠ J' in 𝓝 J, ∀ h k : v.Domain → ℂ,
      let R := graphTerm α J.1 (complexStructure α J'.1) E v e X
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h v.interior → ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k v.interior →
      (∀ z ∈ v.interior, ‖fieldJet X h z‖ ≤ δ ∧
        surfaceOperator v X 0 h z = R z (fieldJet X h z) ∧
        surfaceOperator v X 0 k z = fderiv ℝ (R z) (fieldJet X h z) (fieldJet X k z)) →
      (∀ ε > 0, ∃ C, ∀ z ∈ v.interior, ‖k z‖ ≤ C * Real.exp (ε * |(v.map z).1|)) →
        ∃ C : ℝ, IsSmallFunction α J.1 v (C • heightWeight v δ₁) k := by
  obtain ⟨hc, hT2, -, hman, hvs, -⟩ := hv.isCurve
  have key {g : v.Domain → ℝ} (hg : ∀ p ∈ v.punctures, 0 < g p) :
      ∃ c > 0, ∀ p ∈ v.punctures, c ≤ g p := by
    obtain ⟨c, h1, h2⟩ := (((Finset.eventually_all v.punctures).2 fun p hp =>
      nhdsWithin_le_nhds (eventually_le_nhds (hg p hp))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨c, h2, h1⟩
  choose! δ' hδ' δ hδ h using fun p hp => exists_forall_norm_fieldJet_le hα hn hE hv (p := p) hp
  obtain ⟨δ₁, hδ₁, h1⟩ := key hδ'
  obtain ⟨δ₀, hδ₀, h2⟩ := key hδ
  obtain ⟨c, hc0, h3⟩ := exists_le_metricLength_curveDeriv hα hn hv
  refine ⟨δ₁, hδ₁, δ₀, hδ₀, ((Finset.eventually_all v.punctures).2 h).mono
    fun J' h f k hf hk hfk hkg => ?_⟩
  -- the jets are small everywhere
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ z ∈ (univ : Set v.Domain), z ∈ v.interior →
      ‖fieldJet X k z‖ ≤ C * heightWeight v δ₁ z := by
    have hw (z : v.Domain) : 0 < heightWeight v δ₁ z := Real.exp_pos _
    refine isCompact_univ.induction_on ⟨0, le_rfl, fun z hz => hz.elim⟩
      (fun s t hst ⟨C, hC0, hC⟩ => ⟨C, hC0, fun z hz => hC z (hst hz)⟩)
      (fun s t ⟨C, hC0, hC⟩ ⟨C', hC0', hC'⟩ => ⟨max C C', le_max_of_le_left hC0,
        fun z hz hzi => hz.elim
          (fun hz => (hC z hz hzi).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw z).le))
          fun hz => (hC' z hz hzi).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw z).le)⟩) fun p _ => ?_
    rw [nhdsWithin_univ]
    by_cases hp : p ∈ v.interior
    · have k1 := ((contMDiffOn_fieldJet hv.isSurfaceField hk).continuousOn.continuousAt
        (isOpen_punctured.mem_nhds hp)).norm
      have k2 : ContinuousAt (heightWeight v δ₁) p := ((hvs.continuousOn.continuousAt
        (isOpen_punctured.mem_nhds hp)).fst.abs.const_mul (-δ₁)).rexp
      exact ⟨_, (k1.div k2 (hw p).ne').eventually_le_const (lt_add_one _), _,
        add_nonneg (div_nonneg (norm_nonneg _) (hw p).le) zero_le_one,
        fun z hz _ => (div_le_iff₀ (hw z)).1 hz⟩
    · obtain ⟨C, hC⟩ := h p (not_not.1 hp) f k ⟨hf, hk, fun z hz =>
        ⟨(hfk z hz).1.trans (h2 p (not_not.1 hp)), (hfk z hz).2⟩⟩ hkg
      refine ⟨{z | z ∈ v.interior → ‖fieldJet X k z‖ ≤ |C| * heightWeight v δ₁ z}, ?_, |C|,
        abs_nonneg C, fun z hz => hz⟩
      filter_upwards [eventually_nhdsWithin_iff.1 hC] with z hz hzi
      refine (hz fun h => hp (h ▸ hzi)).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (abs_nonneg C)))
      have k1 := mul_le_mul_of_nonneg_right (h1 p (not_not.1 hp)) (abs_nonneg (v.map z).1)
      linarith
  have hC' (z : v.Domain) (hz : z ∈ v.interior) :
      ‖fieldJet X k z‖ ≤ C * heightWeight v δ₁ z := hC z trivial hz
  have hle (z : v.Domain) : C * heightWeight v δ₁ z ≤ ((C + 2 * C / c) • heightWeight v δ₁) z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  refine ⟨C + 2 * C / c, hk.mono fun z hz => hz.1, fun z hz =>
    ((norm_fst_le _).trans (hC' z hz.1)).trans (hle z), fun z a hz => ?_⟩
  have hX := hv.isSurfaceField.ne_zero z hz.1
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k z := ⟨_, rfl⟩
  have k1 : fieldJet X k z = (k z, L (X z), L (I * X z)) := by
    rw [hL]
    rfl
  have k2 := (norm_snd_le _).trans (hC' z hz.1)
  rw [k1] at k2
  obtain ⟨u, rfl⟩ : ∃ u, a = u * X z := ⟨a / X z, (div_mul_cancel₀ a hX).symm⟩
  rw [metricLength_curveDeriv_mul hα hv.isCurve hz.1, ← hL, map_mul_eq_re_smul_add]
  have hw : 0 ≤ heightWeight v δ₁ z := (Real.exp_pos _).le
  have k3 : ‖u.re • L (X z)‖ ≤ ‖u‖ * (C * heightWeight v δ₁ z) := by
    rw [norm_smul]
    exact mul_le_mul (abs_re_le_norm u) ((norm_fst_le _).trans k2) (norm_nonneg _) (norm_nonneg _)
  have k4 : ‖u.im • L (I * X z)‖ ≤ ‖u‖ * (C * heightWeight v δ₁ z) := by
    rw [norm_smul]
    exact mul_le_mul (abs_im_le_norm u) ((norm_snd_le _).trans k2) (norm_nonneg _) (norm_nonneg _)
  calc _ ≤ 2 * C / c * heightWeight v δ₁ z * (‖u‖ * c) := by
        refine (norm_add_le _ _).trans ((add_le_add k3 k4).trans_eq ?_)
        field_simp
        ring
    _ ≤ _ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0) hw)
          (mul_le_mul_of_nonneg_left (h3 z hz.1) (norm_nonneg u)) (by positivity) ?_
        exact mul_nonneg (by positivity) hw

end EmbeddedContact
