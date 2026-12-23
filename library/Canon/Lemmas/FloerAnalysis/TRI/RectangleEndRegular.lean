/-
The rectangles near two regular rigid triangles are regular.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEquationDerivative
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckEnd
import Canon.Lemmas.FloerAnalysis.TRI.RectanglePairIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Regular rectangles near a pair of triangles

In the chart family glued from those of two regular triangles of index zero, a rectangle of large
height near the pair is a zero at which the linearisation at fixed height is bijective.  So it is
a regular rectangle of index zero (Ozsváth and Szabó, Theorem 8.16).

## Main results

* `FloerAnalysis.Punctured.puncturedMap_congr`: coefficients that agree on the punctured strip.
* `FloerAnalysis.isRegularRectangle_of_bijective`: regularity from a fixed height.
* `FloerAnalysis.MultiAnalyticData.exists_forall_isRegularRectangle_of_pieces`: regularity near
  two pieces.
* `FloerAnalysis.MultiAnalyticData.exists_forall_isRegularRectangle_of_mem_neckEndSet`: the
  regularity.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Topology MeasureTheory HeegaardFloer
open scoped LinearMap.FiniteRangeSetoid

noncomputable section

namespace FloerAnalysis

/-- The equation only sees the coefficients on the punctured strip. -/
theorem Punctured.puncturedMap_congr {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ}
    {hC : IsSpaced C} {P : Type*} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P}
    (ha : ∀ x ∈ puncturedStrip C, a x = a' x) (hb : ∀ x ∈ puncturedStrip C, b x = b' x) :
    puncturedMap (hC := hC) (p := p) a b = puncturedMap a' b' := funext fun z => by
  have he : (fun x => TR.jetExpr a (scaledZero C b) x (z.1,
      (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) =ᵐ[puncturedMeasure C]
      fun x => TR.jetExpr a' (scaledZero C b') x (z.1,
        (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
    filter_upwards [ae_mem_puncturedStrip C] with x hx
    simp only [TR.jetExpr, scaledZero, ha x hx, hb x hx]
  unfold puncturedMap
  split_ifs with h₁ h₂ h₂
  · exact MemLp.toLp_congr h₁ h₂ he
  · exact absurd ((memLp_congr_ae he).1 h₁) h₂
  · exact absurd ((memLp_congr_ae he).2 h₂) h₁
  · rfl

/-- A bijective operator between Banach spaces is Fredholm of index zero. -/
theorem isFredholm_index_eq_zero_of_bijective {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : E →L[ℝ] F} (hL : Function.Bijective L) : L.IsFredholm ∧ L.toLinearMap.index = 0 := by
  set e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hL.1)
    (LinearMap.range_eq_top.2 hL.2) with he
  refine ⟨.of_isQuasiInverse (v := (e.symm : F →L[ℝ] E)) ⟨?_, ?_⟩,
    (LinearEquiv.ofBijective L.toLinearMap hL).index_eq_zero⟩
  · show (e.symm : F →ₗ[ℝ] E) ∘ₗ (L : E →ₗ[ℝ] F) ≈ .id
    rw [show (e.symm : F →ₗ[ℝ] E) ∘ₗ (L : E →ₗ[ℝ] F) = .id from
      LinearMap.ext fun x => e.symm_apply_apply x]
  · show (L : E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] E) ≈ .id
    rw [show (L : E →ₗ[ℝ] F) ∘ₗ (e.symm : F →ₗ[ℝ] E) = .id from
      LinearMap.ext fun x => e.apply_symm_apply x]

open Punctured (gluePunctures eventually_isLongNeck puncturedStrip)

/-- **A zero with bijective linearisation at fixed height is a regular rectangle of index zero.**
The family at the height may be given by any family that agrees with it inside. -/
theorem isRegularRectangle_of_bijective {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c e : Fin d → Circle → S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {σ : Fin 4 → ℝ → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ) {J : RectangleFields S d}
    (hJ : IsMovedRectangleFamily V g P σ J) {x y z v : SymmetricProductSpace S d} {h : ℝ}
    (h5 : 1 / 5 ≤ h) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hsm : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J x y z v h u)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
    (hchart : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : Punctured.PuncturedSections d hC p} {r : ℝ}
    (hr : r < ρ) (hξr : ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hξu : ∀ q ∈ rectangleStrip h, stripForm u q = Φ (q, Punctured.rep ξ q))
    {Jh : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJh : ∀ w, (h, w) ∈ rectangleDomain → J (h, w) = Jh w)
    (hzero : Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh) (0, ξ) = 0)
    (hbij : Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh)) (0, ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (Punctured.PuncturedSections d hC p))))
    (hμ : ∀ (hh : 0 < h) (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * h))
        (torus fun k => range (a k)) (torus fun k => range (b k)) (torus fun k => range (c k))
        (torus fun k => range (e k)) x y z v) u) (μ : ℤ),
      Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) u hu) μ → μ = 0) :
    IsRegularRectangle a b c e p J (h, u) := by
  have hmap : Punctured.puncturedMap (hC := hC) (p := p)
      (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z))
      (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z)) =
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => Jh) := by
    have hdom : ∀ q ∈ puncturedStrip ({0, h} : Finset ℝ),
        J (h, trianglePoint q) = Jh (trianglePoint q) := fun q hq => by
      rw [← rectangleStrip_eq] at hq
      refine hJh _ ⟨by linarith, StripDisc.stripMap_mem_closedBall (by simpa using hq.1.1),
        stripMap_notMem_rectangleCorners hq.1.1 fun hs => ?_⟩
      exact ⟨fun ht => hq.2 (Or.inl (Prod.ext hs ht)), fun ht => hq.2 (Or.inr (Prod.ext hs ht))⟩
    refine Punctured.puncturedMap_congr (fun q hq => funext fun w => ?_)
      fun q hq => funext fun w => ?_
    · simp only [triangleLead, hdom q hq]
    · simp only [triangleZero, hdom q hq]
  have hrad : 0 < bandRadius h := bandRadius_pos (by linarith)
  obtain ⟨R', hab⟩ := hcoef x y z v h h5 Φ Ψ V₀ W₀ ρ R hchart univ _ isOpen_univ
    (hJ.isSmoothRectangleFamilies 0)
  have hmem : (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ) ∈
      Punctured.puncturedDomain (hC := hC) (p := p)
        (univ ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨mk_mem_prod (mem_univ _) ⟨neg_lt_zero.2 hrad, hrad⟩, r, hr, hξr⟩
  have hcd := contDiffAt_rectangleEquation (hC := hC) (p := p) hp hp' hab hmem
  have hd : DifferentiableAt ℝ (rectangleEquation (hC := hC) (p := p) h Φ
      fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ) := hcd.differentiableAt (by simp)
  have hslice := fderiv_rectangleEquation_section hd
  rw [hmap] at hslice
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  obtain ⟨hfred, hind⟩ := isFredholm_index_eq_zero_of_bijective hbij
  refine ⟨x, y, z, v, h, 0, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hsm, hchart, (add_zero h).symm, h5,
    by simpa using hrad,
    isBandSection_zero.2 ⟨⟨r, hr, fun q _ => hξr q⟩, hξu⟩, ?_, ?_, hslice ▸ hfred,
    fun hh hu μ hμ' => ?_⟩
  · rw [rectangleEquation_zero, hmap]
    exact hzero
  · refine surjective_fderiv_rectangleEquation hd fun η => ?_
    rw [hmap]
    obtain ⟨ξ', hξ'⟩ := hbij.2 η
    exact ⟨(0, ξ'), hξ'⟩
  · rw [hμ hh hu μ hμ', hslice, hind]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  {Jij Jjl Jil Jlo Jio : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : ℝ}

/-- **The rectangles near two nondegenerate pieces of index zero in all are regular** for a family
with moved coordinates whose coefficients at large heights tend to theirs.

Route: in the glued chart family the linearisation at fixed height is bijective. -/
theorem exists_forall_isRegularRectangle_of_pieces (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hp : 2 < p) (hp' : p ≠ ⊤)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {ς : Fin 4 → ℝ → ℝ}
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P ς)
    {J : RectangleFields D.Surface D.d}
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
    {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {TJ : ℝ}
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    {Q : Bool → Punctured.PuncturedPiece (CR.realSubspace D.d) isSpaced_zero p (Fin 0 → ℝ)}
    (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
      Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
    {R₀ B : ℝ} (hR₀ : R + 1 ≤ R₀) (hB : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hmid : u₂ (vertexPoint 2) = u₁ (vertexPoint 0))
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    ∃ ε > 0, ∀ a ∈ neckEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) u₁ u₂ ε,
      IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J a.1 := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
  obtain ⟨n, e', he'⟩ := Δ.exists_isStripTarget
  have hρ : ρ / 2 < ρ := half_lt_self h.joined.fst.radius_pos
  obtain ⟨m, hm, hbij⟩ := h.exists_bijective hp hp' hR₀ hB
  obtain ⟨Tb, hTb⟩ := eventually_atTop.1 (hbij.and
    (eventually_isLongNeck fun _ : Bool => ({0} : Finset ℝ)))
  have hsec := h.joined.exists_section_of_rectangle_member (p := p) (r := ρ / 2) hρ hJT
    (he' j i hij.symm) hp' (k := k) fun a => Δ.rectangle_moved_bounds hij hjl hlo hio
      hJ a.2.1 a.2.2.1 hP a.2.2.2.1 (he' j i hij.symm).contMDiff
  obtain ⟨εS, hεS, Ts, hTs⟩ := h.joined.exists_section_of_spliced hρ h.radius_eq h.sol_fst
    h.sol_snd hp hp' hm hsec
  have hL₂ := hasLimits_stripPointIn u₂
  rw [hmid] at hL₂
  obtain ⟨ε₀, hε₀, hspl⟩ := exists_isSplicedAt_of_isNearSplit (hasLimits_stripPointIn u₁) hL₂
    (u₁.continuous.comp GLUB.continuous_stripPointIn)
    (u₂.continuous.comp GLUB.continuous_stripPointIn) hεS
  obtain ⟨εT, hεT, hlarge⟩ := exists_forall_lt_of_mem_neckEndSet
    (ev := fun a : ↥(rectangleModuli J k) => a.1.2) (ℓ := fun a => a.1.1) (U₁ := u₁) (U₂ := u₂)
    (2 * max (max Tb Ts) (max TJ (R + 1)))
  refine ⟨min ε₀ εT, lt_min hε₀ hεT, fun a ha => ?_⟩
  have hbig := hlarge a (ha.mono (lt_min hε₀ hεT) (min_le_right _ _))
  have hsp := hspl _ _ (ha.mono (lt_min hε₀ hεT) (min_le_left _ _))
  obtain ⟨⟨L, u⟩, hL, hu, hf, hcl⟩ := a
  obtain ⟨S, rfl⟩ : ∃ S, L = 2 * S := ⟨L / 2, by ring⟩
  simp only at hbig hsp hL hu hf hcl
  simp only [mul_max_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2), max_lt_iff] at hbig
  obtain ⟨⟨hb₁, hb₂⟩, hb₃, hb₄⟩ := hbig
  have hR := h.joined.fst.time_nonneg
  obtain ⟨hbij', hN⟩ := hTb S (by linarith)
  obtain ⟨ξ, hξr, hξ0, hξm, hξu⟩ := hTs S (by linarith) hN ⟨(2 * S, u), hL, hu, hf, hcl⟩ rfl hsp
  have hS5 : 1 / 5 ≤ 2 * S := by linarith
  -- the same section with the punctures written as a pair
  have hC' : gluePunctures (fun _ : Bool => ({0} : Finset ℝ)) S = {0, 2 * S} := by
    ext c
    simp [gluePunctures]
  have key : ∀ (C : Finset ℝ) (hC : IsSpaced C), C = {0, 2 * S} →
      ∀ ξ : Punctured.PuncturedSections D.d hC p, (∀ q, ‖Punctured.rep ξ q‖ ≤ ρ / 2) →
      Punctured.puncturedMap
        (triangleLead (glueTop S Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => K S)
        (triangleZero (glueTop S Φ₁ Φ₂)
          fun _ : EuclideanSpace ℝ (Fin 0) => K S) (0, ξ) = 0 →
      (∀ q ∈ puncturedStrip C, glueTop S Φ₁ Φ₂ (q, Punctured.rep ξ q) = stripForm u q) →
      Function.Bijective ((fderiv ℝ (Punctured.puncturedMap
          (triangleLead (glueTop S Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K S)
          (triangleZero (glueTop S Φ₁ Φ₂)
            fun _ : EuclideanSpace ℝ (Fin 0) => K S)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
          (Punctured.PuncturedSections D.d hC p))) →
      IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p J (2 * S, u) := by
    rintro _ hC rfl ξ hξr hξ0 hξu hbij
    rw [← rectangleStrip_eq] at hξu
    refine isRegularRectangle_of_bijective hp hp' hcoef hJ hS5 ⟨hL, hu, hf⟩
      (h.joined.isRectangleChart_glue (T := S) (by linarith)) hρ hξr (fun q hq => (hξu q hq).symm)
      (hJT S (by linarith)) hξ0 hbij fun hh hu' μ hμ' => ?_
    exact ((Polygon.existsUnique_isRectangleClassIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
      (D.transverse i j hij) (D.transverse j l hjl) (D.transverse l o hlo)
      (D.transverse i o hio) k).unique hμ ((show rectangleClassAt (tanh_heights hh) u hu' = k from
        hcl) ▸ hμ')).symm
  exact key _ (hN.isSpaced fun _ => isSpaced_zero) hC' ξ hξr hξ0 hξu
    (hbij' hN ξ hξr hξ0 hξm)

/-- **The rectangles near a pair of regular rigid triangles are regular.**

Route: in the glued chart family the linearisation at fixed height is bijective, and the index of
the spliced class is zero. -/
theorem exists_forall_isRegularRectangle_of_mem_neckEndSet (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hlo : l ≠ o) (hio : i ≠ o)
    (hJij : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij)
    (hJjl : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl)
    (hJil : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jil)
    (hJlo : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jlo)
    (hJio : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jio)
    {F₁ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T}
    {F₂ : TriangleFamilySpace (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T}
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef₁ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T)
    (hcoef₂ : HasTriangleCoefficients (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T)
    (hfred₁ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hfred₂ : HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    (hindex₁ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl Jil T p)
    (hindex₂ : HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve l)
      (range ∘ D.curve o) Δ.marked Δ.nearDiagonal Δ.metric Jil Jlo Jio T p)
    {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {σ : ℝ → ℝ}
    (hcoef : HasRectangleCoefficients (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Δ.nearDiagonal Δ.metric P ![fun _ => 0, fun _ => 0, σ, fun _ => 0])
    {Jr : RectangleFields D.Surface D.d}
    (hJr : IsRectangleFamily Δ.nearDiagonal Δ.metric P σ Jr) {TJ : ℝ}
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain →
      Jr (2 * S, z) = rectangleFamily S F₁.1 F₂.1 z)
    {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
    {k₁ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w}
    {k₂ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v}
    (hμ₁ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k₁ 0)
    (hμ₂ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve l) (range ∘ D.curve o) k₂ 0)
    {k : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ y₂ v}
    (hk : spliceFirstPair k₁ k₂ = k)
    {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₁ : u₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₁.1 k₁)
    (hu₂ : u₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₂.1 k₂)
    (hreg₁ : IsRegularTriangle p F₁.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x₁ y₁ w u₁)
    (hreg₂ : IsRegularTriangle p F₂.1 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (torus (range ∘ D.curve o)) w y₂ v u₂)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := he.comapMetricSpace e
    ∃ ε > 0, ∀ a ∈ neckEndSet (fun a : ↥(rectangleModuli Jr k) => a.1.2) (fun a => a.1.1) u₁ u₂ ε,
      IsRegularRectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) p Jr a.1 := by
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, Q, h, hplumb⟩ :=
    Δ.exists_neckPieces hij hjl hil hlo hio hJij hJjl hJil hJlo hJio hp hp' hcoef₁ hcoef₂ hfred₁
      hfred₂ hindex₁ hindex₂ hμ₁ hμ₂ hu₁ hu₂ hreg₁ hreg₂
  obtain ⟨hw₁, -⟩ := id hu₁
  obtain ⟨hw₂, -⟩ := id hu₂
  refine Δ.exists_forall_isRegularRectangle_of_pieces hij hjl hlo hio hp hp' hP hcoef hJr.moved hJT
    h le_rfl (h.hasNeckCoefficients hplumb)
    ((hw₂.1 _ (by simp [vertexPoint])).trans (hw₁.2.2.1 _ (by simp [vertexPoint])).symm) ?_ he
  subst hk
  simpa using Polygon.isRectangleClassIndex_spliceFirstPair (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o)
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil) (D.transverse l o hlo)
    (D.transverse i o hio) hμ₁ hμ₂

end MultiAnalyticData

end FloerAnalysis
