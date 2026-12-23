/-
Orientations of the normal forms on the triangle with given ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.ConvexSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorFredholm
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleRegularity

/-!
# Orientations of the normal forms on the triangle

With generic ends the normal forms are realised by their maps, and the maps of the potentials with
given ends form a convex set of Fredholm operators.  So the normal forms have framings and are
oriented by transport of one of them, an orientation is constant along a path that one border
frames, and two orientations for the same ends differ by one sign.

## Main results

* `FarFloer.Signs.realises_triangleModelMap`: the normal forms are realised.
* `FarFloer.Signs.exists_isTriangleModelSign`: orientations exist.
* `FarFloer.Signs.IsTriangleModelSign.eq_of_framing`: constancy along a framed path.
* `FarFloer.Signs.IsTriangleModelSign.exists_eq_mul`: two orientations differ by one sign.
-/

open Set Filter MeasureTheory Complex SingularInstanton FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The sections of class `W^{1,4}` of the triangle are complete. -/
instance instCompleteTriangleW : CompleteSpace (TriangleW d) :=
  Punctured.completeSpace_puncturedSections two_lt_four four_ne_top

variable (d) in
/-- The Banach spaces of the triangle for the exponent four. -/
abbrev triangleSpaces : Realisation (triangleSectionSubmodule d) (triangleTargetSubmodule d)
    (triangleForms d) (TriangleW d) (TriangleE d) :=
  triangleRealisation two_lt_four four_ne_top

/-- **The normal forms are realised by their maps.** -/
theorem realises_triangleModelMap (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hS : IsTrianglePotential a b c S) :
    (triangleSpaces d).Realises (triangleModelOperator S) (triangleModelMap d S) := by
  rw [← triangleFieldOperator_mulI]
  exact realises_triangleFieldOperator two_lt_four four_ne_top hS.isTriangleField
    (isFredholm_triangleModelMap hS ha hb hc) (coeFn_triangleModelMap hS)

/-- The map is affine in the potential. -/
theorem triangleModelMap_combination (hS : IsTrianglePotential a b c S)
    (hS' : IsTrianglePotential a b c S') {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    triangleModelMap d (u • S + v • S') = u • triangleModelMap d S + v • triangleModelMap d S' := by
  refine ContinuousLinearMap.ext fun η => Lp.ext ?_
  filter_upwards [coeFn_triangleModelMap (convex_isTrianglePotential a b c hS hS' hu hv huv) η,
    coeFn_triangleModelMap hS η, coeFn_triangleModelMap hS' η,
    Lp.coeFn_add (u • triangleModelMap d S η) (v • triangleModelMap d S' η),
    Lp.coeFn_smul u (triangleModelMap d S η), Lp.coeFn_smul v (triangleModelMap d S' η)]
    with x h h₁ h₂ h₃ h₄ h₅
  simp only [h, add_apply, smul_apply, h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, h₁, h₂]
  rw [show v = 1 - u by linarith]
  module

/-- The normal forms with given generic ends have framings. -/
theorem exists_isTriangleFraming (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (hS : IsTrianglePotential a b c S) : ∃ f : StripBorder d, IsTriangleFraming f S :=
  (triangleSpaces d).exists_framing (realises_triangleModelMap ha hb hc hS)
    (isFredholm_triangleModelMap hS ha hb hc)

/-- **Orientations for given generic ends.** -/
theorem exists_isTriangleModelSign (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c) :
    ∃ sgn, IsTriangleModelSign a b c sgn := by
  obtain ⟨sgn, h₁, h₂, h₃⟩ := exists_orientation_of_convex (R := triangleSpaces d)
    (K := {S | IsTrianglePotential a b c S}) (D := triangleModelOperator)
    (L := triangleModelMap d) (fun S hS => realises_triangleModelMap ha hb hc hS)
    (fun S hS => isFredholm_triangleModelMap hS ha hb hc) (by
      rintro - ⟨S, hS, rfl⟩ - ⟨S', hS', rfl⟩ u v hu hv huv
      exact ⟨u • S + v • S', convex_isTrianglePotential a b c hS hS' hu hv huv,
        triangleModelMap_combination hS hS' hu hv huv⟩)
  exact ⟨sgn, fun S f => h₁ S f, fun S f g => h₂ S f g,
    fun S f g σ hS hc' => h₃ S f g σ hS (continuousOn_triangleModelMap hS hc')⟩

/-- A path of potentials carries every border to every other by some sign. -/
theorem exists_triangleTransportSign (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (S τ))
    (hSc : IsTriangleSupContinuous S (Icc 0 1)) (f g : StripBorder d) :
    ∃ s : ℤ, TransportSign (fun τ => triangleModelOperator (S τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) f g s :=
  (triangleSpaces d).exists_transportSign
    (fun τ hτ => realises_triangleModelMap ha hb hc (hS τ hτ))
    (fun τ hτ => isFredholm_triangleModelMap (hS τ hτ) ha hb hc)
    (continuousOn_triangleModelMap hS hSc) f g

variable {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **Constancy.**  Along a path of potentials that one border frames an orientation is
constant. -/
theorem IsTriangleModelSign.eq_of_framing (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (h : IsTriangleModelSign a b c sgn) {S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u v : ℝ}
    (hS : ∀ τ ∈ uIcc u v, IsTrianglePotential a b c (S τ))
    (hSc : IsTriangleSupContinuous S (uIcc u v)) {f : StripBorder d}
    (hf : ∀ τ ∈ uIcc u v, IsTriangleFraming f (S τ)) :
    sgn (S v) f = sgn (S u) f := by
  set g : ℝ → ℝ := fun τ => u + τ * (v - u) with hg
  have hgm : MapsTo g (Icc 0 1) (uIcc u v) := fun τ hτ => by
    rcases le_total u v with hle | hle
    · rw [uIcc_of_le hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.1], by simp only [hg]; nlinarith [hτ.2]⟩
    · rw [uIcc_of_ge hle]
      exact ⟨by simp only [hg]; nlinarith [hτ.2], by simp only [hg]; nlinarith [hτ.1]⟩
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (S (g τ)) := fun τ hτ => hS _ (hgm hτ)
  have hgc : ContinuousOn g (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have hsc : IsTriangleSupContinuous (fun τ => S (g τ)) (Icc 0 1) := fun τ₀ hτ₀ ε hε =>
    ((hgc τ₀ hτ₀).tendsto_nhdsWithin hgm).eventually (hSc (g τ₀) (hgm hτ₀) ε hε)
  have key := orientation_eq_of_framing (R := triangleSpaces d)
    (fun τ hτ => realises_triangleModelMap ha hb hc (hP τ hτ))
    (fun τ hτ => isFredholm_triangleModelMap (hP τ hτ) ha hb hc)
    (continuousOn_triangleModelMap hP hsc) (f := f) (fun τ hτ => hf _ (hgm hτ))
    (s₀ := sgn (S (g 0)) f) (s₁ := sgn (S (g 1)) f) fun σ hσ =>
      h.transport (fun τ => S (g τ)) f f σ hP hsc (hf _ (hgm (left_mem_Icc.2 zero_le_one)))
        (hf _ (hgm (right_mem_Icc.2 zero_le_one))) hσ
  simpa [hg] using key

/-- **Uniqueness.**  Two orientations for the same ends differ by one sign. -/
theorem IsTriangleModelSign.exists_eq_mul (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    (h : IsTriangleModelSign a b c sgn) (h' : IsTriangleModelSign a b c sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ S f, IsTrianglePotential a b c S → IsTriangleFraming f S →
      sgn' S f = η * sgn S f := by
  obtain ⟨R, S₀, hS₀, -⟩ := exists_static_trianglePotential a b c
  obtain ⟨f₀, hf₀⟩ := exists_isTriangleFraming ha hb hc hS₀
  refine ⟨sgn S₀ f₀ * sgn' S₀ f₀, ?_, fun S f hS hf => ?_⟩
  · rcases h.eq_one_or _ _ hS₀ hf₀ with e | e <;>
      rcases h'.eq_one_or _ _ hS₀ hf₀ with e' | e' <;> simp [e, e']
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ p => (1 - τ) • S₀ p + τ • S p
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (γ τ) := fun τ hτ =>
    convex_isTrianglePotential a b c hS₀ hS (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hγc : IsTriangleSupContinuous γ (Icc 0 1) :=
    isTriangleSupContinuous_segment continuousOn_id hS₀ hS
  have e0 : γ 0 = S₀ := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S := funext fun p => by simp only [γ]; module
  obtain ⟨σ, hσ⟩ := exists_triangleTransportSign ha hb hc hγ hγc f₀ f
  have a1 := h.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  have a2 := h'.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  rw [e0, e1] at a1 a2
  rw [a1, a2]
  rcases h.eq_one_or _ _ hS₀ hf₀ with e | e <;> simp [e] <;> ring

end FarFloer.Signs
