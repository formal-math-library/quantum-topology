/-
The coordinates that orient the regular triangles of index one.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateAgree
import Canon.Lemmas.FloerApplications.Signs.MemberCoordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.TriangleCoordinate
import Canon.Lemmas.FloerApplications.Signs.Triangle.KernelSign
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport.Transition

/-!
# The orientation of the triangles of index one

In a space of triangles of one class let the linearised equation at a triangle be onto with a
kernel of dimension one.  The value of a form at a point of the section is then a coordinate near
the triangle.  The forms whose borders have the sign one in a system for triangles order the
triangles in one way, so their coordinates orient the space.

## Main definitions

* `FarFloer.Signs.IsPositiveTriangleAt`: a function is near a triangle a coordinate of sign one.
* `FarFloer.Signs.positiveTriangleCoordinates`: the coordinates.

## Main results

* `FarFloer.Signs.exists_nhds_triangle_order_iff`: two coordinates of sign one grow together.
* `FarFloer.Signs.exists_positiveTriangleCoordinate`: one exists at each regular triangle.
* `FarFloer.Signs.isOrientingFamily_positiveTriangleCoordinates`: they orient the space.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation triangleOperator triangleSections
  triangleTargets triangleForms)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Tα Tβ} {obc : CoherentOrientation 𝒥bc Tβ Tγ}
  {oac : CoherentOrientation 𝒥ac Tα Tγ} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G : Set ↥(Tα ∩ Tβ)}
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)}
  {A : Type*} [TopologicalSpace A]

/-- Near the triangle `u` the function `c` is the coordinate of a form that completes the linearised
equation at it to a bijection and whose border has the sign one. -/
def IsPositiveTriangleAt (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (ev : A → C(closedBall (0 : ℂ) 1, X)) (c : A → ℝ)
    (u : A) : Prop :=
  ∃ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ)
    (ξ : Punctured.PuncturedSections d isSpaced_zero p) (p₀ : ℝ × ℝ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
    IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
      IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u) ∧ p₀ ∈ ContactIndependence.triangleStrip ∧
      (Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀))) ∧
      o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder p₀ ℓ) = 1 ∧
      c =ᶠ[𝓝 u] fun a => triangleCoordinate Ψ p₀ ℓ (ev a)

/-- The coordinates of the triangles that have sign one at every triangle of their domain. -/
def positiveTriangleCoordinates (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ψ : TriangleClass Tα Tβ Tγ (x : X) y v) (ev : A → C(closedBall (0 : ℂ) 1, X)) :
    Set (Set A × (A → ℝ)) :=
  {c | IsOpen c.1 ∧ ContinuousOn c.2 c.1 ∧ InjOn c.2 c.1 ∧
    ∀ u ∈ c.1, IsPositiveTriangleAt o p K ψ ev c.2 u}

variable {o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
  {ev : A → C(closedBall (0 : ℂ) 1, X)}
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' : ℝ}
  {ξ ξ' : Punctured.PuncturedSections d isSpaced_zero p}
  (hS : IsTriangleSetting Tα Tβ Tγ (x : X) y v Jab Jbc Jac K) (hA : IsTriangleSpace p K ψ ev)
  (hK : K ∈ 𝒦) (hp : 2 < p) (hp' : p ≠ ⊤)
include hS hA hK hp hp'

/-- **Coordinates of sign one order the nearby triangles alike.** -/
theorem exists_nhds_triangle_order_iff (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hc' : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ' Ψ' V' W' ρ' R')
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u))
    (hξ' : IsTriangleSection Φ' ρ' (Punctured.rep ξ') (ev u)) {p₀ p₁ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) (hp₁ : p₁ ∈ ContactIndependence.triangleStrip)
    {ℓ ℓ' : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀)))
    (hb' : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ' K) ξ' w, ℓ' (Punctured.rep w p₁)))
    (he : o.sign ψ K (triangleRep Φ' K (Punctured.rep ξ')) (Continuation.evalBorder p₁ ℓ') =
      o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder p₀ ℓ)) :
    ∃ N ∈ 𝓝 u, ∀ a ∈ N, ∀ b ∈ N,
      triangleCoordinate Ψ p₀ ℓ (ev a) < triangleCoordinate Ψ p₀ ℓ (ev b) ↔
        triangleCoordinate Ψ' p₁ ℓ' (ev a) < triangleCoordinate Ψ' p₁ ℓ' (ev b) := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  obtain ⟨g, η, hg, hg0, hη, hη1, hsec⟩ :=
    exists_triangle_section_inverse hc hS hp hp' hA hξ hp₀ hb
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hgood' := hA.good _ _ _ _ _ _ hc' u ξ' hξ'
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  have hsm' := exists_norm_rep_le_of_isTriangleSection hc' hξ'
  obtain ⟨r, hr, hle⟩ := id hsm
  obtain ⟨r', hr', hle'⟩ := id hsm'
  obtain ⟨hηs, hDη⟩ := kernel_mem_triangleSections hS hp hp' hc hgood.1 hsm
    (isFredholm_of_eval hp hp' hb) hη
  set rr := triangleRep Φ K (Punctured.rep ξ)
  set rr' := triangleRep Φ' K (Punctured.rep ξ')
  have ho : ContactIndependence.IsOverTriangle rr K ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hξ hgood.1 hr (fun q _ => hle q)
  have ho' : ContactIndependence.IsOverTriangle rr' K ψ :=
    hψ ▸ isOverTriangle_of_section hS hp hp' hc' hu hξ' hgood'.1 hr' (fun q _ => hle' q)
  have hm : ∀ q ∈ ContactIndependence.triangleStrip, rr.map q = rr'.map q := fun q hq =>
    ((hξ.2 q hq).symm.trans (hξ'.2 q hq) :)
  have hl := isTriangleLinearization_of_zero hc hS hp hp' hgood.1 hsm hgood.2
  have hl' := isTriangleLinearization_of_zero hc' hS hp hp' hgood'.1 hsm' hgood'.2
  have hfr := isFraming_triangleRep_eval hS hp hp' hc hgood.1 hsm hp₀ hb
  have hfr' := isFraming_triangleRep_eval hS hp hp' hc' hgood'.1 hsm' hp₁ hb'
  -- the second form is positive on the kernel vector
  have hfr'' := isFraming_reframe_triangle ho' ho hS.smooth hm hl' hl hfr'
  rw [evalBorder_transport] at hfr''
  have hpos : 0 < ℓ' (rr'.coframe p₁ (rr.frame p₁ (Punctured.rep η p₁))) :=
    pos_of_triangleSign_eq (o := o) (ψ := ψ) (b := Continuation.evalBorder p₀ ℓ)
      (b' := Continuation.evalBorder p₁ (ℓ'.comp ((rr'.coframe p₁).comp (rr.frame p₁))))
      hK ho hfr rfl rfl hηs hDη hfr'' rfl rfl
      ((sign_evalBorder_reframe o.toTriangleDeterminantOrientation hK ho' ho hm hl' hl hfr'
        hfr'').trans he)
      (i := (0 : Fin 1)) (show 0 < ℓ (Punctured.rep η p₀) from hη1.symm ▸ one_pos) (0 : Fin 1)
  -- the second coordinate as a function of the first
  have hV : (p₁, Punctured.rep ξ p₁) ∈ V :=
    hc.subset_source ⟨hp₁, mem_ball_zero_iff.2 ((hle p₁).trans_lt hr)⟩
  have hV' : (p₁, Punctured.rep ξ' p₁) ∈ V' :=
    hc'.subset_source ⟨hp₁, mem_ball_zero_iff.2 ((hle' p₁).trans_lt hr')⟩
  obtain ⟨hdom, hτ⟩ := GLUA.transition_eq_of_eq hc'.isChartFamily
    (q := (p₁, Punctured.rep ξ p₁)) hV hV' (hm p₁ hp₁).symm
  set D := (fderiv ℝ (GLUA.transition Φ Ψ') (p₁, Punctured.rep ξ p₁)).comp
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hD : HasStrictFDerivAt (fun w => GLUA.transition Φ Ψ' (p₁, w)) D (Punctured.rep ξ p₁) :=
    (((GLUA.contDiffOn_transition hc.isChartFamily hc'.isChartFamily).contDiffAt
      ((GLUA.isOpen_transitionDomain hc.isChartFamily hc'.isChartFamily).mem_nhds hdom)
        ).hasStrictFDerivAt (by simp)).comp _ ((hasStrictFDerivAt_const p₁ _).prodMk
          (hasStrictFDerivAt_id _))
  have hDv : D (Punctured.rep η p₁) = rr'.coframe p₁ (rr.frame p₁ (Punctured.rep η p₁)) := by
    show _ = (GLUB.fibreDeriv Φ' (p₁, Punctured.rep ξ' p₁)).inverse
      (GLUB.fibreDeriv Φ (p₁, Punctured.rep ξ p₁) (Punctured.rep η p₁))
    obtain ⟨e, he'⟩ := hc'.isInvertible _ hV'
    rw [GLUA.fibreDeriv_transition hc.isChartFamily hc'.isChartFamily hdom, hτ, ← he',
      ContinuousLinearMap.inverse_equiv]
    simp [D]
  let G := fun t => ℓ' (GLUA.transition Φ Ψ' (p₁, triangleEval hp hp' p₁ (g t)))
  have hG : HasStrictDerivAt G (ℓ' (D (Punctured.rep η p₁)))
      (triangleCoordinate Ψ p₀ ℓ (ev u)) := by
    have h1 := (triangleEval hp hp' p₁).hasStrictFDerivAt.comp_hasStrictDerivAt _ hg
    have hat : triangleEval hp hp' p₁ (g (triangleCoordinate Ψ p₀ ℓ (ev u))) =
        Punctured.rep ξ p₁ := by rw [hg0]; rfl
    exact (ℓ'.hasStrictFDerivAt.comp _ hD).comp_hasStrictDerivAt_of_eq _ h1 hat.symm
  obtain ⟨N, hN, hmono⟩ := exists_nhds_strictMonoOn hG (hDv.symm ▸ hpos)
  have hev : ∀ᶠ a in 𝓝 u, triangleCoordinate Ψ p₀ ℓ (ev a) ∈ N ∧
      triangleCoordinate Ψ' p₁ ℓ' (ev a) = G (triangleCoordinate Ψ p₀ ℓ (ev a)) := by
    filter_upwards [(continuousAt_triangleCoordinate hc hA.continuous hξ hp₀ ℓ).eventually_mem hN,
      hsec _ univ_mem] with a ha ⟨_, hs⟩
    refine ⟨ha, congrArg (fun z => ℓ' (Ψ' (p₁, z))) ?_⟩
    exact hs.2 p₁ hp₁
  refine ⟨_, hev, fun a ha b hb'' => ?_⟩
  rw [ha.2, hb''.2]
  exact (hmono.lt_iff_lt ha.1 hb''.1).symm

/-- **A coordinate of sign one near a triangle.**  Where a form completes the linearised equation to
a bijection and its border has the sign one, its value is one on an open set around the
triangle. -/
theorem exists_positiveTriangleCoordinate_of_sign (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀)))
    (hs : o.sign ψ K (triangleRep Φ K (Punctured.rep ξ)) (Continuation.evalBorder p₀ ℓ) = 1) :
    ∃ c ∈ positiveTriangleCoordinates o p K ψ ev, u ∈ c.1 := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  obtain ⟨g, η, -, -, -, -, hsec⟩ := exists_triangle_section_inverse hc hS hp hp' hA hξ hp₀ hb
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_bijective_eval hc hS hp hp' (exists_norm_rep_le_of_isTriangleSection hc hξ) hb)
  set U := interior {a : A | g (triangleCoordinate Ψ p₀ ℓ (ev a)) ∈ ball ξ ε ∧
    IsTriangleSection Φ ρ (Punctured.rep (g (triangleCoordinate Ψ p₀ ℓ (ev a)))) (ev a)}
  refine ⟨(U, fun a => triangleCoordinate Ψ p₀ ℓ (ev a)), ⟨isOpen_interior, fun a ha => ?_,
    fun a ha b hb'' hab => ?_, fun a ha => ?_⟩,
    mem_interior_iff_mem_nhds.2 (hsec _ (ball_mem_nhds ξ hε))⟩
  · exact (continuousAt_triangleCoordinate hc hA.continuous (interior_subset ha).2 hp₀
      ℓ).continuousWithinAt
  · have h1 := (interior_subset ha).2
    have h2 := (interior_subset hb'').2
    rw [show triangleCoordinate Ψ p₀ ℓ (ev a) = triangleCoordinate Ψ p₀ ℓ (ev b) from hab] at h1
    exact hA.injective (eq_of_isTriangleSection (hA.class_eq a).1 (hA.class_eq b).1 h1 h2)
  obtain ⟨hζε, hζ⟩ := interior_subset ha
  set ζ := g (triangleCoordinate Ψ p₀ ℓ (ev a))
  obtain ⟨r, hr, hle⟩ := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r', hr', hle'⟩ := exists_norm_rep_le_of_isTriangleSection hc hζ
  refine ⟨Φ, Ψ, V, W, ρ, R, ζ, p₀, ℓ, hc, hζ, hp₀, hball ζ hζε, ?_, .rfl⟩
  subst hψ
  rw [← hs]
  exact sign_eval_segment hS hp hp' hc hu hξ o.toTriangleDeterminantOrientation hK
    (hA.good _ _ _ _ _ _ hc u ξ hξ).1
    (hA.good _ _ _ _ _ _ hc a ζ hζ).1 (max_lt hr hr') (fun q => (hle q).trans (le_max_left _ _))
    (fun q => (hle' q).trans (le_max_right _ _)) hp₀ fun τ hτ =>
      hball _ (convex_ball ξ ε (mem_ball_self hε) hζε (sub_nonneg.2 hτ.2) hτ.1
        (sub_add_cancel 1 τ))

/-- **A coordinate of sign one at every regular triangle of index one.** -/
theorem exists_positiveTriangleCoordinate (u : A)
    (hc : IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R)
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u))
    (hsurj : Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ))
    (hker : Module.finrank ℝ (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).ker = 1) :
    ∃ c ∈ positiveTriangleCoordinates o p K ψ ev, u ∈ c.1 := by
  obtain ⟨hu, hψ⟩ := hA.class_eq u
  have hgood := hA.good _ _ _ _ _ _ hc u ξ hξ
  have hsm := exists_norm_rep_le_of_isTriangleSection hc hξ
  obtain ⟨r, hr, hle⟩ := id hsm
  set L := fderiv ℝ (triangleEquation (p := p) Φ K) ξ
  have : Module.Free ℝ L.ker := Module.Free.of_divisionRing ℝ _
  obtain ⟨⟨η, hη⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hne' : η ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨q, hq, hnz⟩ : ∃ q ∈ ContactIndependence.triangleStrip, Punctured.rep η q ≠ 0 := by
    by_contra h
    push Not at h
    exact hne' (eq_of_eqOn_rep hp hp' fun q hq => by
      rw [puncturedStrip_zero] at hq
      rw [h q hq, map_zero, Pi.zero_apply])
  obtain ⟨ℓ, hℓ⟩ := exists_dual_vector ℝ (Punctured.rep η q) (norm_ne_zero_iff.2 hnz)
  have hℓ0 : ℓ (Punctured.rep η q) ≠ 0 := by rw [hℓ.2]; simpa using hnz
  have hbij : ∀ k : (Fin d → ℂ) →L[ℝ] ℝ, k (Punctured.rep η q) ≠ 0 →
      Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (L w, k (Punctured.rep w q)) := fun k hk =>
    bijective_prod_of_ne_zero L.toLinearMap (k.comp (triangleEval hp hp' q)).toLinearMap hsurj hη
      (fun w hw => (hspan ⟨w, hw⟩).imp fun _ h => congrArg Subtype.val h) hk
  have hℓ' : (-ℓ) (Punctured.rep η q) ≠ 0 := by simpa using hℓ0
  have hF := isFredholm_of_eval hp hp' (hbij ℓ hℓ0)
  obtain ⟨hηs, hDη⟩ := kernel_mem_triangleSections hS hp hp' hc hgood.1 hsm hF hη
  rcases exists_evalBorder_sign_eq_one (o := o) (ψ := ψ) hK
    (hψ ▸ isOverTriangle_of_section hS hp hp' hc hu hξ hgood.1 hr (fun q _ => hle q))
    (isFraming_triangleRep_eval hS hp hp' hc hgood.1 hsm hq (hbij ℓ hℓ0)) hηs hDη rfl
    (isFraming_triangleRep_eval hS hp hp' hc hgood.1 hsm hq (hbij _ hℓ')) hℓ0 with h | h
  · exact exists_positiveTriangleCoordinate_of_sign hS hA hK hp hp' u hc hξ hq (hbij ℓ hℓ0) h
  · exact exists_positiveTriangleCoordinate_of_sign hS hA hK hp hp' u hc hξ hq (hbij _ hℓ') h

/-- **The coordinates of sign one orient the space**, where every triangle is regular with a kernel
of dimension one in some chart family. -/
theorem isOrientingFamily_positiveTriangleCoordinates
    (hreg : ∀ u : A, ∃ Φ Ψ V W ρ R, IsTriangleChart Tα Tβ Tγ (x : X) y v Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) (ev u) ∧
        Function.Surjective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).ker = 1) :
    GLUB.IsOrientingFamily (positiveTriangleCoordinates o p K ψ ev) := by
  refine ⟨fun c hc => hc.1, fun c hc => hc.2.1, fun c hc => hc.2.2.1, fun u => ?_,
    fun c hc c' hc' u hu => ?_⟩
  · obtain ⟨Φ, Ψ, V, W, ρ, R, hch, ξ, hξ, hs, hk⟩ := hreg u
    exact exists_positiveTriangleCoordinate hS hA hK hp hp' u hch hξ hs hk
  obtain ⟨Φ, Ψ, V, W, ρ, R, ξ, p₀, ℓ, hch, hξ, hp₀, hb, hs, he⟩ := hc.2.2.2 u hu.1
  obtain ⟨Φ', Ψ', V', W', ρ', R', ξ', p₁, ℓ', hch', hξ', hp₁, hb', hs', he'⟩ :=
    hc'.2.2.2 u hu.2
  obtain ⟨N, hN, hord⟩ := exists_nhds_triangle_order_iff hS hA hK hp hp' u hch hch' hξ hξ' hp₀
    hp₁ hb hb' (hs'.trans hs.symm)
  refine ⟨_, inter_mem hN (he.and he'), fun a ha b hb'' => ?_⟩
  rw [ha.2.1, ha.2.2, hb''.2.1, hb''.2.2]
  exact hord a ha.1 b hb''.1

end FarFloer.Signs
