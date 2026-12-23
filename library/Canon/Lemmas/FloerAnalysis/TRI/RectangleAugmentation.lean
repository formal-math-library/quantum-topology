/-
Finitely many directions make the equation of a rectangle with free height onto.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FloerAnalysis.TRI.AugmentedTriangle
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedParameter
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCovering
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Perturbations at a rectangle

At a rectangle whose height `h` is one at which the directions of perturbation reach the circle,
some of them complete the range of the linearisation with the height fixed: the values on the
circle lie in the tori, off the closure of the set where the fields are zero.  So the equation of
a family in these directions has an onto derivative, and so has that of every family in more
directions, at the sections of the rectangles of the piece near it, whatever their heights.

## Main results

* `FloerAnalysis.exists_rectangle_directions`: directions at one rectangle.
* `FloerAnalysis.exists_finset_surjective_rectangle`: near a rectangle of a piece.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

section General

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {h δ ρ : ℝ} {hC : IsSpaced ({0, h} : Finset ℝ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ξ : PuncturedSections d hC p}
  {u : C(closedBall (0 : ℂ) 1, X)}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- The values of a section are bounded by less than `ρ` on the whole plane. -/
theorem IsBandSection.exists_norm_le (hs : IsBandSection h Φ ρ δ (Punctured.rep ξ) u) :
    ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r := by
  obtain ⟨r, hr, hle⟩ := hs.1
  have hmem : ((1 : ℝ), (0 : ℝ)) ∈ rectangleStrip h :=
    ⟨⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩, by simp [Prod.ext_iff]⟩
  refine ⟨r, hr, fun q => ?_⟩
  by_cases hq : q ∈ rectangleStrip h
  · exact hle q hq
  · rw [Punctured.rep_of_notMem ξ (rectangleStrip_eq h ▸ hq), norm_zero]
    exact (norm_nonneg _).trans (hle _ hmem)

/-- The open strip lies in the strip without the punctures. -/
theorem openStrip_subset_rectangleStrip (h : ℝ) : openStrip ⊆ rectangleStrip h :=
  rectangleStrip_eq h ▸ Punctured.openStrip_subset_puncturedStrip

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {x y z v : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The section of a rectangle is smooth in the open strip when the rectangle is. -/
theorem IsRectangleChart.contDiffOn_rep
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hsec : IsRectangleSection h Φ ρ (Punctured.rep ξ) u)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) openStrip) :
    ContDiffOn ℝ ∞ (Punctured.rep ξ) openStrip :=
  contMDiffOn_iff_contDiffOn.1 ((hc.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hs)
    fun _ hq => (hc.inverse_stripForm hsec (openStrip_subset_rectangleStrip h hq)).1).congr
      fun _ hq => (hc.inverse_stripForm hsec (openStrip_subset_rectangleStrip h hq)).2.symm)

variable {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
  TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A rectangle is not constant when three of the tori have no common point. -/
theorem IsSmoothRectangle.exists_ne (hu : IsSmoothRectangle Ta Tb Tc Td J x y z v h u)
    (htriple : Ta ∩ Tb ∩ Tc = ∅) : ∃ w w', u w ≠ u w' := by
  by_contra hne
  push Not at hne
  obtain ⟨hh, hB, -⟩ := hu
  have h1 := hB ⟨-Complex.I, by simp⟩ (by simp)
  have h2 := hB ⟨-1, by simp⟩ (by simp)
  rw [hne ⟨-1, by simp⟩ ⟨-Complex.I, by simp⟩] at h2
  have hm : u ⟨-Complex.I, by simp⟩ ∈ Ta ∩ Tb ∩ Tc :=
    ⟨⟨h1.2.2.2.2.1 (by simp), h1.2.2.2.2.2.1 (by simp) (by simp)⟩,
      h2.2.2.2.2.2.2.1 (by simp) (by simp) (by simpa using (tanh_heights hh).2.1.le)⟩
  rw [htriple] at hm
  exact hm

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the circle the values of a rectangle lie in the four tori. -/
theorem IsSmoothRectangle.notMem_of_norm_eq (hu : IsSmoothRectangle Ta Tb Tc Td J x y z v h u)
    {Cs : Set X} (hd : Disjoint Cs (Ta ∪ Tb ∪ Tc ∪ Td)) {w : ℂ} (hw : ‖w‖ = 1) :
    diskExtension u w ∉ Cs := by
  obtain ⟨-, hB, -⟩ := hu
  have hm : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
  rw [show diskExtension u w = u ⟨w, hm⟩ by simp [diskExtension, hm]]
  obtain ⟨-, -, -, -, ha, hb, hc, hd'⟩ := hB ⟨w, hm⟩ hw
  refine fun hC => disjoint_left.1 hd hC ?_
  rcases le_total 0 w.re with hr | hr
  · exact Or.inl (Or.inl (Or.inl (ha hr)))
  · rcases le_total w.im 0 with hi | hi
    · exact Or.inl (Or.inl (Or.inr (hb hr hi)))
    · rcases le_total w.im (Real.tanh (π * h)) with hj | hj
      · exact Or.inl (Or.inr (hc hr hi hj))
      · exact Or.inr (hd' hr hj)

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}

variable {𝒥 : Type*} [TopologicalSpace 𝒥] {fam : 𝒥 → RectangleFields S d} {O : Set (ℝ × ℂ)}

/-- The members of a space with directions are families over rectangles in moved coordinates. -/
theorem RectangleDirections.isMovedRectangleFamily (D : RectangleDirections V g P σ fam O) (J : 𝒥) :
    IsMovedRectangleFamily V g P σ (fam J) := by
  obtain ⟨U, -, h0, hs⟩ := D.smooth J (Fin.elim0 : Fin 0 → D.Direction)
  simpa only [D.family_zero] using hs.1 0 h0

variable {h : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced ({0, h} : Finset ℝ)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ} {x y z v : SymmetricProductSpace S d}

/-- At the height of a chart family a smooth family of families gives coefficients. -/
theorem HasRectangleCoefficients.exists_fixed_height
    (hcoef : HasRectangleCoefficients a b c e V g P σ) (hh : 1 / 5 ≤ h)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
    (hJ : IsSmoothRectangleFamilies V g P σ U J) :
    ∃ R', IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R' (triangleLead Φ fun r w => J r (h, w))
      (triangleZero Φ fun r w => J r (h, w)) := by
  obtain ⟨R', hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U J hU hJ
  refine ⟨R', ?_⟩
  have h1 := hab.comp_parameter (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)
  have hpre : (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ) ⁻¹'
      (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) = U := by
    ext r
    simp [bandRadius_pos hc.height_pos]
  have el : (fun x (q : EuclideanSpace ℝ (Fin m) × (Fin d → ℂ)) => rectangleLead h Φ J x
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ q.1, q.2)) =
      triangleLead Φ fun r w => J r (h, w) := funext₂ fun x q => by
    simpa using rectangleLead_zero h Φ J x q.1 q.2
  have ez : (fun x (q : EuclideanSpace ℝ (Fin m) × (Fin d → ℂ)) => rectangleZero h Φ J x
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ q.1, q.2)) =
      triangleZero Φ fun r w => J r (h, w) := funext₂ fun x q => by
    simpa using rectangleZero_zero h Φ J x q.1 q.2
  rwa [hpre, el, ez] at h1

/-- At small translations the equation of a smooth family of families is differentiable. -/
theorem HasRectangleCoefficients.differentiableAt (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ) (hh : 1 / 5 ≤ h)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
    (hJ : IsSmoothRectangleFamilies V g P σ U J) {r : EuclideanSpace ℝ (Fin m)} (hr : r ∈ U)
    {δ : ℝ} (hδ : |δ| < bandRadius h) {ξ : PuncturedSections d hC p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) :
    DifferentiableAt ℝ (rectangleEquation h Φ J) ((r, δ), ξ) := by
  obtain ⟨R', hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U J hU hJ
  exact (contDiffAt_rectangleEquation hp hp' hab
    (z := ((r, δ), ξ)) ⟨⟨hr, abs_lt.1 hδ⟩, hξ⟩).differentiableAt (by simp)

/-- At the section of a rectangle the equation of a smooth family of families through its family
has a linearisation with finite dimensional kernel. -/
theorem finiteDimensional_ker_rectangleSlice (hp : 2 < p) (hp' : p ≠ ⊤)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p) (hh : 1 / 5 ≤ h)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {J₀ : RectangleFields S d} (hJ₀ : IsMovedRectangleFamily V g P σ J₀)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) J₀ x y z v h u)
    {ξ : PuncturedSections d hC p} (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u)
    {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (h0 : 0 ∈ U)
    {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
    (hJ : IsSmoothRectangleFamilies V g P σ U J) (hJ0 : J 0 = J₀) :
    FiniteDimensional ℝ ((fderiv ℝ (rectangleEquation h Φ J) ((0, 0), ξ)).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m) × ℝ)
        (PuncturedSections d hC p))).ker := by
  subst hJ0
  have hb := (isBandSection_zero.2 hξ).exists_norm_le
  have hd := hcoef.differentiableAt hp hp' hh hc hU hJ h0
    (δ := 0) (by simpa using bandRadius_pos hc.height_pos) hb
  obtain ⟨R₀, hab₀⟩ := hcoef.exists_fixed_height hh hc hU hJ
  obtain ⟨R₁, hab₁⟩ :=
    hcoef.exists_fixed_height hh hc isOpen_univ (hJ₀.isSmoothRectangleFamilies 0)
  have hm₀ : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ puncturedDomain (p := p) U ρ := ⟨h0, hb⟩
  have hm₁ : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      puncturedDomain (p := p) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ := ⟨mem_univ _, hb⟩
  have hd₀ := ((Punctured.contDiffOn_puncturedMap (hC := hC) (p := p) hp hp' hab₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' hU ρ).mem_nhds hm₀)).differentiableAt (by simp)
  have hd₁ := ((Punctured.contDiffOn_puncturedMap (hC := hC) (p := p) hp hp' hab₁).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hm₁)).differentiableAt
      (by simp)
  have e₁ := fderiv_rectangleEquation_section hd
  have e₂ := fderiv_puncturedMap_const Φ (fun r w => J r (h, w)) 0
    (0 : EuclideanSpace ℝ (Fin 0)) ξ hd₀ hd₁
  rw [e₁, ← e₂]
  exact (hfred (J 0) hJ₀ x y z v h hC u hh hu Φ Ψ V₀ W₀ ρ R hc ξ hξ).1.finite_ker

variable [T2Space (SymmetricProductSpace S d)]

/-- **Directions at a rectangle.**  Some directions give the equation with the height free an
onto derivative at the section of a rectangle. -/
theorem exists_rectangle_directions (D : RectangleDirections V g P σ fam O) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hO : IsOpen O)
    (hdisj : Disjoint (closure V) ((torus fun k => range (a k)) ∪ (torus fun k => range (b k)) ∪
      (torus fun k => range (c k)) ∪ (torus fun k => range (e k))))
    (htriple : (torus fun k => range (a k)) ∩ (torus fun k => range (b k)) ∩
      (torus fun k => range (c k)) = ∅)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p) (hh : 1 / 5 ≤ h)
    (hpt : ∃ w : ℂ, ‖w‖ = 1 ∧ w ∈ closure {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O})
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {J : 𝒥} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) (fam J) x y z v h u)
    {ξ : PuncturedSections d hC p} (hξ : IsRectangleSection h Φ ρ (Punctured.rep ξ) u) :
    ∃ (n : ℕ) (Y₀ : Fin n → D.Direction), Function.Surjective (fderiv ℝ
      (rectangleEquation h Φ fun r => fam (D.family J Y₀ r))
      ((0, 0), ξ) : (EuclideanSpace ℝ (Fin n) × ℝ) × PuncturedSections d hC p →L[ℝ] _) := by
  have hJF := D.isMovedRectangleFamily J
  set f := diskExtension u with hf_def
  set Jh : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) :=
    fun w => fam J (h, w) with hJh
  have hball : ∀ w ∈ ball (0 : ℂ) 1, (h, w) ∈ rectangleDomain := fun w hw =>
    ⟨hu.1, ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  have hJs : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun q : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨q.2.1, Jh q.1 q.2.1 q.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (ball 0 1 ×ˢ univ) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
        (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
        (fun q : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          ((h, q.1), q.2)) (ball 0 1 ×ˢ univ) :=
      (((contDiff_prodMk_right h).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffOn
    exact hJF.smooth.comp hmap fun q hq => ⟨hball _ hq.1, mem_univ _⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f (ball 0 1) :=
    hu.2.2.smooth.mono fun w hw => ⟨ball_subset_closedBall hw,
      disjoint_left.1 (disjoint_ball_rectangleCorners h) hw⟩
  have hrep := (isBandSection_zero.2 hξ).exists_norm_le
  have hV₀ : ∀ q ∈ openStrip, (q, Punctured.rep ξ q) ∈ V₀ := fun q hq => by
    obtain ⟨r, hr, hle⟩ := hrep
    exact hc.subset_source ⟨openStrip_subset_rectangleStrip h hq,
      mem_ball_zero_iff.2 ((hle q).trans_lt hr)⟩
  have hrepd := hc.contDiffOn_rep hξ (contMDiffOn_stripForm_openStrip hsm)
  obtain ⟨R₀, hab⟩ := hcoef.exists_fixed_height hh hc isOpen_univ
    (hJF.isSmoothRectangleFamilies 0)
  have hF := (hfred (fam J) hJF x y z v h hC u hh hu Φ Ψ V₀ W₀ ρ R hc ξ hξ).1
  -- an open set of directions with values off the closed set
  have hOh : IsOpen {w : ℂ | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O} :=
    isOpen_ball.inter (hO.preimage (by fun_prop))
  set O' : Set ℂ := {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O} ∩ f ⁻¹' (closure V)ᶜ with hO'
  have hO'o : IsOpen O' := (hsm.continuousOn.mono fun _ hw => hw.1).isOpen_inter_preimage hOh
    isClosed_closure.isOpen_compl
  have hO'n : O'.Nonempty := by
    obtain ⟨w, hw1, hwc⟩ := hpt
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hsub : MapsTo f {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O} (closure V) := fun q hq => by
      by_contra hq'
      exact (eq_empty_iff_forall_notMem.1 hne q) ⟨hq, hq'⟩
    have hcont : ContinuousWithinAt f {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O} w :=
      ((StripDisc.continuousOn_diskExtension (u := u)) w
        (mem_closedBall_zero_iff.2 hw1.le)).mono fun q hq => ball_subset_closedBall hq.1
    refine hu.notMem_of_norm_eq hdisj hw1 ?_
    simpa using hcont.mem_closure hwc hsub
  obtain ⟨n, ψ, Y, hYs, hY0, hψs, hψI, hψc, hψO, hm, hspan⟩ :=
    exists_polygon_directions_span hp hp' hJs hu.2.2.sq hsm hu.2.2.holomorphic
      (exists_ne_on_ball (hu.exists_ne htriple)) hO'o hO'n (fun w hw => hw.1.1)
      isClosed_closure (fun w hw => hw.2)
      (fun q hq => hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds (hV₀ q hq)))
      (fun q hq => hc.isInvertible _ (hV₀ q hq))
      (fun q hq => ((hξ.2 q (openStrip_subset_rectangleStrip h hq)).symm.trans
        (congrFun (stripForm_eq_cornerForm u) q)))
      hrepd hrep hab hF
  choose Y₀ hY₀c hY₀f using fun i => D.exists_direction h (ψ i) (Y i) (hψs i) (hψI i) (hψc i)
    (fun w hw => (hψO i hw).1) (hYs i) fun q hq => hY0 i q (subset_closure hq)
  obtain ⟨U, hU, h0, hJt⟩ := D.smooth J Y₀
  obtain ⟨R', habF⟩ := hcoef.exists_fixed_height hh hc hU hJt
  have hfix : Function.Surjective (fderiv ℝ (puncturedMap (hC := hC) (p := p)
      (triangleLead Φ fun r w => fam (D.family J Y₀ r) (h, w))
      (triangleZero Φ fun r w => fam (D.family J Y₀ r) (h, w))) (0, ξ)) := by
    refine surjective_fderiv_polygonFamily (J := Jh) hp hp'
      (fun q hq => (hc.contMDiffOn.contMDiffAt
        (hc.isOpen_source.mem_nhds (hV₀ q hq))).mdifferentiableAt (by simp))
      (fun q hq => ((hξ.2 q (openStrip_subset_rectangleStrip h hq)).symm.trans
        (congrFun (stripForm_eq_cornerForm u) q)))
      hrepd hrep hab (ψ' := fun i w => D.cutoff (Y₀ i) (h, w)) (Y' := fun i => D.field (Y₀ i))
      (fun i => ⟨i, fun q hq => hY₀c i _ (mem_ball_zero_iff.2 ?_), hY₀f i⟩) hm hspan h0
      (by funext w; simp [hJh, D.family_zero]) habF fun q hq r => ?_
    · exact norm_stripMap_lt (by rw [re_coord]; exact hq.1.1) (by rw [re_coord]; exact hq.1.2)
    · refine D.hasDerivAt J Y₀ _ ((h, trianglePoint q), _) ⟨hball _ (mem_ball_zero_iff.2 ?_),
        mem_extChartAt_target _⟩ r
      exact norm_stripMap_lt (by rw [re_coord]; exact hq.1.1) (by rw [re_coord]; exact hq.1.2)
  have hd := hcoef.differentiableAt (hC := hC) hp hp' hh hc hU hJt h0
    (δ := 0) (by simpa using bandRadius_pos hc.height_pos) hrep
  exact ⟨n, Y₀, surjective_fderiv_rectangleEquation hd hfix⟩

omit [T2Space (SymmetricProductSpace S d)] in
/-- The derivative of a family in directions that contain those of another is onto where that of
the other is. -/
theorem surjective_fderiv_rectangleDirections_of_subset (D : RectangleDirections V g P σ fam O)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hh : 1 / 5 ≤ h)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    (J : 𝒥) {m₀ m : ℕ} {Y₀ : Fin m₀ → D.Direction} {Y : Fin m → D.Direction}
    (hcov : ∀ i, ∃ j, Y j = Y₀ i) {δ : ℝ} (hδ : |δ| < bandRadius h)
    {ξ : PuncturedSections d hC p} (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ (rectangleEquation h Φ fun r => fam (D.family J Y₀ r))
      ((0, δ), ξ) : (EuclideanSpace ℝ (Fin m₀) × ℝ) × PuncturedSections d hC p →L[ℝ] _)) :
    Function.Surjective (fderiv ℝ (rectangleEquation h Φ fun r => fam (D.family J Y r))
      ((0, δ), ξ) : (EuclideanSpace ℝ (Fin m) × ℝ) × PuncturedSections d hC p →L[ℝ] _) := by
  classical
  obtain ⟨U, hU, h0, hJt⟩ := D.smooth J Y₀
  obtain ⟨U', hU', h0', hJt'⟩ := D.smooth J Y
  obtain ⟨R₁, hF⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U _ hU hJt
  obtain ⟨R₂, hG⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U' _ hU' hJt'
  choose s hs using hcov
  have hδI : δ ∈ Ioo (-bandRadius h) (bandRadius h) := abs_lt.1 hδ
  refine surjective_fderiv_rectangleEquation_of_covering hp hp' hF hG ⟨h0, hδI⟩ ⟨h0', hδI⟩
    (by simp only [D.family_zero])
    (fun r => WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (s · = j), r i)
    (fun r w hw q => ?_) hξ hsurj
  have hwd : rectanglePoint h δ w ∈ rectangleDomain := by
    have hlt : ‖trianglePoint (bandPoint h δ w)‖ < 1 :=
      norm_stripMap_lt (by rw [re_coord]; exact hw.1.1) (by rw [re_coord]; exact hw.1.2)
    refine ⟨?_, mem_closedBall_zero_iff.2 hlt.le,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) (mem_ball_zero_iff.2 hlt)⟩
    show 0 < h + δ
    linarith [abs_lt.1 hδ, bandRadius_le h, hc.height_pos]
  have hwq : (rectanglePoint h δ w, extChartAt 𝓘(ℝ, Fin d → ℂ) q q) ∈
      rectangleDomain ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).target :=
    ⟨hwd, mem_extChartAt_target q⟩
  have hself : ∀ K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
      GLUB.flatPath K w.1 q = coefficients K q (w.1, extChartAt 𝓘(ℝ, Fin d → ℂ) q q) :=
    fun K => (PathCoefficients.coefficients_self K w.1 q).symm
  refine ⟨_, (D.hasDerivAt J Y₀ q _ hwq r).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hself _),
    ((D.hasDerivAt J Y q _ hwq _).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hself _)).congr_deriv ?_⟩
  set A : D.Direction → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun Z =>
    D.cutoff Z (rectanglePoint h δ w) •
      ((coefficients (D.field Z) q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)).comp
          (coefficients (fun _ => fam J (rectanglePoint h δ w)) q
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)) -
        (coefficients (fun _ => fam J (rectanglePoint h δ w)) q
            (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)).comp
          (coefficients (D.field Z) q (0, extChartAt 𝓘(ℝ, Fin d → ℂ) q q)))
  simp only [mul_smul]
  show (∑ j, (∑ i ∈ Finset.univ.filter (s · = j), r i) • A (Y j)) = ∑ i, r i • A (Y₀ i)
  rw [← Finset.sum_fiberwise Finset.univ s fun i => r i • A (Y₀ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_smul (f := fun i => r i) (x := A (Y j))).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hs i, (Finset.mem_filter.1 hi).2]

/-- **Near a rectangle of a piece.**  Finitely many directions give, at the sections of the
rectangles of the piece near it, an onto derivative in every family in directions containing
them. -/
theorem exists_finset_surjective_rectangle (D : RectangleDirections V g P σ fam O) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hO : IsOpen O)
    (hdisj : Disjoint (closure V) ((torus fun k => range (a k)) ∪ (torus fun k => range (b k)) ∪
      (torus fun k => range (c k)) ∪ (torus fun k => range (e k))))
    (htriple : (torus fun k => range (a k)) ∩ (torus fun k => range (b k)) ∩
      (torus fun k => range (c k)) = ∅)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p)
    {piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hsec : HasNearbyRectangleSections a b c e p fam piece) (hh : 1 / 5 ≤ h)
    (hpt : ∃ w : ℂ, ‖w‖ = 1 ∧ w ∈ closure {w | w ∈ ball (0 : ℂ) 1 ∧ (h, w) ∈ O})
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {J : 𝒥} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hup : (h, u) ∈ piece J)
    (hu : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) (fam J) x y z v h u)
    {ξ₀ : PuncturedSections d hC p} (hξ₀ : IsRectangleSection h Φ ρ (Punctured.rep ξ₀) u)
    {N : Set (ℝ × PuncturedSections d hC p)} (hN : N ∈ 𝓝 (0, ξ₀)) :
    ∃ Ys : Finset D.Direction, ∀ᶠ q in 𝓝 (h, u), q ∈ piece J →
      IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
        (torus fun k => range (c k)) (torus fun k => range (e k)) (fam J) x y z v q.1 q.2 →
        ∃ ξ : PuncturedSections d hC p, |q.1 - h| < bandRadius h ∧ (q.1 - h, ξ) ∈ N ∧
          IsBandSection h Φ ρ (q.1 - h) (Punctured.rep ξ) q.2 ∧
          ∀ {m : ℕ} (Y : Fin m → D.Direction), ↑Ys ⊆ range Y →
            Function.Surjective (fderiv ℝ (rectangleEquation h Φ fun r => fam (D.family J Y r))
              ((0, q.1 - h), ξ) :
                (EuclideanSpace ℝ (Fin m) × ℝ) × PuncturedSections d hC p →L[ℝ] _) := by
  classical
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  obtain ⟨n, Y₀, hs₀⟩ :=
    exists_rectangle_directions D hp hp' hO hdisj htriple hcoef hfred hh hpt hc hu hξ₀
  obtain ⟨U, hU, h0, hJt⟩ := D.smooth J Y₀
  obtain ⟨R', hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U _ hU hJt
  have hr0 := bandRadius_pos hc.height_pos
  set f₀ := rectangleEquation (hC := hC) (p := p) h Φ fun r => fam (D.family J Y₀ r)
  have hopen := Punctured.isOpen_puncturedDomain (d := d) (hC := hC) hp hp' hab.isOpen ρ
  have hz₀ : (((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)), ξ₀) ∈
      puncturedDomain (p := p) (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨h0, by simp [hr0]⟩, (isBandSection_zero.2 hξ₀).exists_norm_le⟩
  have hι : Continuous fun w : ℝ × PuncturedSections d hC p =>
      (((0 : EuclideanSpace ℝ (Fin n)), w.1), w.2) := by fun_prop
  have hfd : ContinuousAt (fun w : ℝ × PuncturedSections d hC p =>
      fderiv ℝ f₀ (((0 : EuclideanSpace ℝ (Fin n)), w.1), w.2)) (0, ξ₀) :=
    (((contDiffOn_rectangleEquation hp hp' hab).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hz₀)).comp_of_eq hι.continuousAt rfl
  have := finiteDimensional_ker_rectangleSlice hp hp' hcoef hfred hh hc (D.isMovedRectangleFamily J) hu
    hξ₀ hU h0 hJt (congrArg fam (D.family_zero J Y₀))
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ ((0, 0), ξ₀))
  have hev : ∀ᶠ w : ℝ × PuncturedSections d hC p in 𝓝 (0, ξ₀),
      Function.Surjective (fderiv ℝ f₀ ((0, w.1), w.2)) ∧ |w.1| < bandRadius h :=
    (hfd.eventually (eventually_surjective_of_closedComplemented hs₀
      (Submodule.ClosedComplemented.of_finiteDimensional _))).and
      ((continuous_fst.abs.continuousAt (x := ((0 : ℝ), ξ₀))).eventually
        (Iio_mem_nhds (by simpa using hr0)))
  have hF := (hfred (fam J) (D.isMovedRectangleFamily J) x y z v h hC u hh hu Φ Ψ V₀ W₀ ρ R hc ξ₀
    hξ₀).1
  rw [← fderiv_rectangleEquation_section (hcoef.differentiableAt hp hp' hh hc isOpen_univ
    ((D.isMovedRectangleFamily J).isSmoothRectangleFamilies 0) (mem_univ _)
    (δ := 0) (by simpa using hr0) (isBandSection_zero.2 hξ₀).exists_norm_le)] at hF
  have hnear := hsec J x y z v h 0 hC u (by rwa [add_zero]) hh (by simpa using hr0)
    (by rwa [add_zero]) Φ Ψ V₀ W₀ ρ R hc ξ₀ (isBandSection_zero.2 hξ₀) hF _ (inter_mem hev hN)
  rw [add_zero, nhds_prod_eq] at hnear
  refine ⟨Finset.univ.image Y₀, hnear.curry.self_of_nhds.mono fun q hq hqp hqs => ?_⟩
  obtain ⟨ξ, hξO, hξ, -⟩ := hq hqp hqs
  obtain ⟨⟨hs, hδ⟩, hξN⟩ := hξO
  exact ⟨ξ, hδ, hξN, hξ, fun {m} Y hY => surjective_fderiv_rectangleDirections_of_subset D hp hp'
    hcoef hh hc J (fun i => hY (Finset.mem_image_of_mem Y₀ (Finset.mem_univ i))) hδ
    hξ.exists_norm_le hs⟩

end FloerAnalysis
