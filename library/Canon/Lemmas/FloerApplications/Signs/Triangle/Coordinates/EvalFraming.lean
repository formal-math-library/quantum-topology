/-
Point evaluations that frame the linearised equation along a triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.SectionTriangle
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.SegmentSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepField
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyTransport

/-!
# Framings by an evaluation along a triangle

In a chart family along a triangle let the derivative of the equation at a good section, completed
by a form at a point, be bijective.  Then the border of the form frames the operator of the
representative of the section, the kernel of the derivative consists of good unknowns in the
kernel of the operator, and along a segment of such sections the sign of the border is constant.

## Main definitions

* `FarFloer.Signs.IsTriangleSetting`: what the family of structures satisfies.
* `FarFloer.Signs.triangleEquation`: the equation of a section.

## Main results

* `FarFloer.Signs.isOverTriangle_of_section`: the representative of a good section.
* `FarFloer.Signs.isFraming_triangleRep_eval`: bijectivity with an evaluation frames.
* `FarFloer.Signs.bijOn_triangleRep_of_bijective`: rigid sections.
* `FarFloer.Signs.kernel_mem_triangleSections`: the kernel.
* `FarFloer.Signs.sign_eval_segment`: constancy along a segment.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FarFloer.ContactIndependence (triangleOperator triangleSections
  triangleTargets triangleForms cornerPoint IsOverTriangle IsTriangleLinearization)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The family `K` is smooth on the disc without its three vertices, squares to `-1`, is late at
the three vertices the three paths, and has coefficients in every chart family along a triangle
with the vertices `x`, `y`, `v`. -/
structure IsTriangleSetting (Tα Tβ Tγ : Set X) (x y v : X)
    (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  mem_left : x ∈ Tα ∩ Tβ
  mem_middle : y ∈ Tβ ∩ Tγ
  mem_right : v ∈ Tα ∩ Tγ
  almostComplex_ab : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jab
  almostComplex_bc : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc
  almostComplex_ac : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jac
  smooth : IsSmoothTriangleFamily K
  sq : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    K z q (K z q w) = -w
  late : ∃ T₀ : ℝ, (∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint q) = Jab q.1) ∧
    (∀ q ∈ HeegaardFloer.strip, T₀ ≤ q.2 → K (stripPoint q) = Jac q.1) ∧
    ∀ q ∈ HeegaardFloer.strip, q.2 ≤ -T₀ → K (stripPoint (cornerPoint q)) = Jbc q.1
  coeff : ∀ (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W : Set ((ℝ × ℝ) × X)) (ρ R : ℝ),
    IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R →
      ∃ R', Punctured.IsPuncturedCoeff {(0 : ℝ)} univ ρ R'
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)

/-- The equation of the family `K` for a section in the chart family `Φ`. -/
abbrev triangleEquation {p : ℝ≥0∞} [Fact (1 ≤ p)] (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)
    (ξ : Punctured.PuncturedSections d isSpaced_zero p) :
    Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) :=
  Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
    (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)

variable {Tα Tβ Tγ : Set X} {x y v : X} {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {ξ : Punctured.PuncturedSections d isSpaced_zero p}
  (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
include hS hp hp' hc

/-- The equation is smooth at small sections, and its derivative is the part in the sections of
that of the map of parameters and sections. -/
theorem contDiffAt_triangleEquation (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    ContDiffAt ℝ ∞ (triangleEquation (p := p) Φ K) ξ ∧
      fderiv ℝ (triangleEquation (p := p) Φ K) ξ =
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
            ((0 : EuclideanSpace ℝ (Fin 0)), ξ)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0))
            (Punctured.PuncturedSections d isSpaced_zero p)) := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  have hd := (Punctured.contDiffOn_puncturedMap (hC := isSpaced_zero) hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ Punctured.puncturedDomain univ ρ from
        ⟨mem_univ _, hξ⟩))
  exact ⟨hd.comp ξ (contDiff_prodMk_right _).contDiffAt,
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right _ ξ)).fderiv⟩

/-- A Fredholm derivative at a good section realises the operator of its representative. -/
theorem realises_triangleEquation (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm) :
    (triangleRealisation hp hp').Realises (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K)
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ) := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨T₀, hab', hac', hbc'⟩ := hS.late
  obtain ⟨r, hr, hle⟩ := id hξ
  have he : triangleSectionEmb (p := p) hp hp' ⟨Punctured.rep ξ, hf⟩ = ξ :=
    eq_of_rep_eq hp hp' (rep_triangleSectionEmb hp hp' _)
  rw [(contDiffAt_triangleEquation hS hp hp' hc hξ).2] at hF ⊢
  have h := realises_triangleRep hc hab hab' hac' hbc' hS.almostComplex_ab hS.almostComplex_bc
    hS.almostComplex_ac hr hp hp' ⟨Punctured.rep ξ, hf⟩ (fun q _ => hle q)
    (by rwa [he])
  rwa [he] at h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hS hc in
/-- Bijectivity with an evaluation makes the derivative Fredholm. -/
theorem isFredholm_of_eval {p₀ : ℝ × ℝ} {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀))) :
    (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  refine Orientation.isFredholm_of_bordered (e := fun j : Fin 0 => j.elim0)
    (ℓ := fun _ : Fin 1 => ℓ.comp (triangleEval hp hp' p₀)) (M := 0) ?_
  exact Continuation.bijective_bordered_of_equations _ _ _
    (Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, fun _ : Fin 1 => z.2))
      ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) ℝ).symm).bijective hb)

/-- **Bijectivity with an evaluation frames.** -/
theorem isFraming_triangleRep_eval (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
      (fderiv ℝ (triangleEquation (p := p) Φ K) ξ w, ℓ (Punctured.rep w p₀))) :
    (Continuation.evalBorder p₀ ℓ).IsFraming
      (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hF := isFredholm_of_eval hp hp' hb
  refine ((triangleRealisation hp hp').isFraming_iff (realises_triangleEquation hS hp hp' hc hf hξ
    hF) hF (Continuation.evalBorder p₀ ℓ) (fun j => j.elim0) (fun _ => ⟨p₀, ℓ, hp₀, rfl⟩)
    (fun _ => ℓ.comp (triangleEval hp hp' p₀)) fun _ u => ?_).2 ?_
  · show ℓ ((u : ℝ × ℝ → Fin d → ℂ) p₀) =
      ℓ (Punctured.rep (triangleSectionEmb (p := p) hp hp' u) p₀)
    rw [rep_triangleSectionEmb]
  exact Continuation.bijective_bordered_of_equations _ _ _
    (Function.Bijective.comp (g := fun z : _ × ℝ => (z.1, fun _ : Fin 1 => z.2))
      ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) ℝ).symm).bijective hb)

/-- **Rigid sections.**  Where the derivative of the equation is a bijection, the operator of the
representative carries the good unknowns bijectively to the good right-hand sides. -/
theorem bijOn_triangleRep_of_bijective (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hb : Function.Bijective (fderiv ℝ (triangleEquation (p := p) Φ K) ξ)) :
    BijOn (triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K) (triangleSections d)
      (triangleTargets d) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_zero) hp hp'
  have hR := realises_triangleEquation hS hp hp' hc hf hξ (Orientation.isFredholm_of_bordered
    (Continuation.bijective_bordered_of_equations (n := 0) Fin.elim0 (fun i => i.elim0) 0
      ⟨fun a b e => hb.1 (congrArg Prod.fst e), fun z => (hb.2 z.1).imp fun w hw =>
        Prod.ext hw (funext fun i => i.elim0)⟩))
  refine ⟨fun η hη => hR.mapsTo ⟨η, hη⟩, fun η hη η' hη' e => ?_, fun g hg => ?_⟩
  · refine congrArg Subtype.val ((triangleRealisation hp hp').emb_injective
      (a₁ := ⟨η, hη⟩) (a₂ := ⟨η', hη'⟩) (hb.1 ?_))
    rw [hR.comm ⟨η, hη⟩, hR.comm ⟨η', hη'⟩]
    exact congrArg _ (Subtype.ext e)
  · obtain ⟨w, hw⟩ := hb.2 ((triangleRealisation hp hp').tgt ⟨g, hg⟩)
    obtain ⟨η, rfl⟩ := hR.regular w ⟨g, hg⟩ hw
    exact ⟨η, η.2, congrArg Subtype.val
      ((triangleRealisation hp hp').tgt_injective ((hR.comm η).symm.trans hw))⟩

/-- **The kernel** of a Fredholm derivative at a good section consists of good unknowns that the
operator kills. -/
theorem kernel_mem_triangleSections (hf : Punctured.rep ξ ∈ triangleSections d)
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hF : (fderiv ℝ (triangleEquation (p := p) Φ K) ξ).IsFredholm)
    {η : Punctured.PuncturedSections d isSpaced_zero p}
    (hη : fderiv ℝ (triangleEquation (p := p) Φ K) ξ η = 0) :
    Punctured.rep η ∈ triangleSections d ∧
      triangleOperator (triangleRep Φ K (Punctured.rep ξ)) K (Punctured.rep η) = 0 := by
  have hR := realises_triangleEquation hS hp hp' hc hf hξ hF
  obtain ⟨u, hu⟩ := hR.regular η 0 (hη.trans (map_zero _).symm)
  obtain rfl : triangleSectionEmb (p := p) hp hp' u = η := hu
  rw [rep_triangleSectionEmb]
  refine ⟨u.2, ?_⟩
  have h0 : (triangleRealisation (d := d) hp hp').tgt ⟨_, hR.mapsTo u⟩ =
      (triangleRealisation (d := d) hp hp').tgt 0 := by
    rw [← hR.comm, map_zero]
    exact hη
  exact congrArg Subtype.val ((triangleRealisation (d := d) hp hp').tgt_injective h0)

variable {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
  {ξ₀ : ℝ × ℝ → Fin d → ℂ} (hu₀ : IsTriangleSection Φ ρ ξ₀ u)
include hu hu₀

/-- **The representative of a small good section lies over the class** of the triangles with
sections in the chart family. -/
theorem isOverTriangle_of_section {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d) {r : ℝ}
    (hr : r < ρ) (hfr : ∀ q ∈ FloerAnalysis.triangleStrip, ‖f q‖ ≤ r) :
    IsOverTriangle (triangleRep Φ K f) K (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨T₀, hab', hac', hbc'⟩ := hS.late
  have hrep : Punctured.rep (triangleSectionEmb (p := p) hp hp' ⟨f, hf⟩) = f :=
    rep_triangleSectionEmb hp hp' _
  obtain ⟨w, hw, hwf⟩ := exists_whitneyTriangle_of_section hp hp' hc hS.mem_left hS.mem_middle
    hS.mem_right (r := max r 0) (max_lt hr hc.radius_pos)
    (ξ := triangleSectionEmb (p := p) hp hp' ⟨f, hf⟩) fun q => by
      rw [hrep]
      by_cases hq : q ∈ FloerAnalysis.triangleStrip
      · exact (hfr q hq).trans (le_max_left _ _)
      · rw [show f q = 0 from hf.1.1 q hq, norm_zero]
        exact le_max_right _ _
  rw [mk_eq_of_isTriangleSection hc hu hw hu₀ hwf]
  refine isOverTriangle_triangleRep hc (fun q hq => (hfr q hq).trans_lt hr) hf hab
    hS.almostComplex_ab hS.almostComplex_bc hS.almostComplex_ac hab' hac' hbc' hw fun q hq => ?_
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hrep ▸ hwf.2 q hq).symm

omit [Fact (1 ≤ p)] hp hp' in
/-- The constant family of the zero section is continuous. -/
theorem isContinuousTriangleFamily_zero_section :
    ContactIndependence.IsContinuousTriangleFamily (fun _ => triangleRep Φ K fun _ => 0)
      (fun _ => K) x y v := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨T₀, hab', hac', hbc'⟩ := hS.late
  obtain ⟨w, hw, hwf, -⟩ := hc.exists_zero_triangle hu hu₀
  refine isContinuousTriangleFamily_triangleRep (u := w) hc
    (fun q _ => by simpa using hc.radius_pos)
    (triangleSectionSubmodule d).zero_mem hab hS.almostComplex_ab hS.almostComplex_bc
    hS.almostComplex_ac hab' hac' hbc' hw fun q hq => ?_
  rw [Orientation.stripPoint_eq_stripMap]
  exact (hwf q hq).symm

/-- **Constancy along a segment.**  Where a form completes the derivative to a bijection along a
segment of good sections, the sign of its border is constant. -/
theorem sign_eval_segment {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    (o : ContactIndependence.TriangleDeterminantOrientation Tα Tβ Tγ 𝒦) (hK : K ∈ 𝒦)
    {ξ₁ ξ₂ : Punctured.PuncturedSections d isSpaced_zero p}
    (hf₁ : Punctured.rep ξ₁ ∈ triangleSections d) (hf₂ : Punctured.rep ξ₂ ∈ triangleSections d)
    {r : ℝ} (hr : r < ρ) (hr₁ : ∀ q, ‖Punctured.rep ξ₁ q‖ ≤ r)
    (hr₂ : ∀ q, ‖Punctured.rep ξ₂ q‖ ≤ r) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ ContactIndependence.triangleStrip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : ∀ τ ∈ Icc (0 : ℝ) 1,
      Function.Bijective fun w : Punctured.PuncturedSections d isSpaced_zero p =>
        (fderiv ℝ (triangleEquation (p := p) Φ K) ((1 - τ) • ξ₁ + τ • ξ₂) w,
          ℓ (Punctured.rep w p₀))) :
    o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
        (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (Punctured.rep ξ₂))
        (Continuation.evalBorder p₀ ℓ) =
      o.sign (x := ⟨x, hS.mem_left⟩) (y := ⟨y, hS.mem_middle⟩) (v := ⟨v, hS.mem_right⟩)
        (Quot.mk _ ⟨u, hu⟩) K (triangleRep Φ K (Punctured.rep ξ₁))
        (Continuation.evalBorder p₀ ℓ) := by
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  have hseg : ∀ τ : ℝ, Punctured.rep ((1 - τ) • ξ₁ + τ • ξ₂) =
      fun q => (1 - τ) • Punctured.rep ξ₁ q + τ • Punctured.rep ξ₂ q := fun τ => by
    funext q; simp
  have hgood : ∀ τ ∈ Icc (0 : ℝ) 1,
      Punctured.rep ((1 - τ) • ξ₁ + τ • ξ₂) ∈ triangleSections d ∧
        ∃ r' < ρ, ∀ q, ‖Punctured.rep ((1 - τ) • ξ₁ + τ • ξ₂) q‖ ≤ r' := fun τ hτ => by
    rw [hseg]
    refine ⟨(segment_mem_triangleSections hf₁ hf₂ (fun q _ => hr₁ q) (fun q _ => hr₂ q) hτ).1,
      r, hr, fun q => ?_⟩
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hτ.2), abs_of_nonneg hτ.1]
    nlinarith [hr₁ q, hr₂ q, hτ.1, hτ.2]
  have hfr : ∀ τ ∈ Icc (0 : ℝ) 1, (Continuation.evalBorder p₀ ℓ).IsFraming
      (triangleOperator (triangleRep Φ K fun q => (1 - τ) • Punctured.rep ξ₁ q +
        τ • Punctured.rep ξ₂ q) K) (triangleSections d) (triangleTargets d) (triangleForms d) :=
    fun τ hτ => by
      rw [← hseg]
      exact isFraming_triangleRep_eval hS hp hp' hc (hgood τ hτ).1 (hgood τ hτ).2 hp₀ (hb τ hτ)
  refine sign_triangleRep_segment o hp hp' hK hc hab
    (isContinuousTriangleFamily_zero_section hS hc hu hu₀) hf₁ hf₂
    ((norm_nonneg _).trans (hr₁ p₀)) hr (fun q _ => hr₁ q) (fun q _ => hr₂ q)
    (fun f hf hfr' => isOverTriangle_of_section hS hp hp' hc hu hu₀ hf hr hfr')
    (L := fun τ => fderiv ℝ (triangleEquation (p := p) Φ K) ((1 - τ) • ξ₁ + τ • ξ₂))
    (fun τ hτ => ?_) (fun τ hτ => isFredholm_of_eval hp hp' (hb τ hτ)) (fun τ hτ => ?_) hfr
  · rw [← hseg]
    exact realises_triangleEquation hS hp hp' hc (hgood τ hτ).1 (hgood τ hτ).2
      (isFredholm_of_eval hp hp' (hb τ hτ))
  · exact (((contDiffAt_triangleEquation hS hp hp' hc (hgood τ hτ).2).1.continuousAt_fderiv
      (by simp)).comp (f := fun τ : ℝ => (1 - τ) • ξ₁ + τ • ξ₂)
      (by fun_prop : Continuous fun τ : ℝ => (1 - τ) • ξ₁ + τ • ξ₂).continuousAt).continuousWithinAt

end FarFloer.Signs
