/-
The image of a system of orientations at one path of almost complex structures gives it at all.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.ContactIndependence.PointStrips
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio

/-!
# One path of almost complex structures is enough

The signs of a coherent system of orientations are carried along continuous paths of almost complex
structures.  So two systems that give the same signs at one path of structures give the same signs
at every path that is joined to it, and a system that is the image of another one at one pair of
paths is its image at every pair that is joined to the first.  In a Heegaard diagram any two of the
paths in question are joined.

## Main results

* `Supplements.ContactIndependence.sign_eq_of_joined`: the signs at joined paths.
* `Supplements.ContactIndependence.isImageOrientation_of_joined`: the image at joined pairs of
  paths.
* `Supplements.ContactIndependence.sign_eq_of_sign_eq_diagram`: one path is enough in a diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FarFloer.Signs FarFloer.ContactIndependence

noncomputable section

namespace Supplements.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 𝒥₁ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o : CoherentOrientation 𝒥 Tα Tβ} {o₁ : CoherentOrientation 𝒥₁ Tα Tβ}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Joined paths.**  Two systems that give the framings of one operator the same signs do so after
a deformation of the almost complex structures. -/
theorem sign_eq_of_joined (hT : HasTransports (𝒥 ∩ 𝒥₁) Tα Tβ)
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥 ∩ 𝒥₁) (hKc : ContinuousOn K (Icc 0 1)) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {r : StripRep d X} (hr : r.IsOver φ)
    (h : ∀ b : StripBorder d,
      b.IsFraming (r.operator (K 0)) (stripSections d) (stripTargets d) (stripForms d) →
        o₁.sign φ (K 0) r b = o.sign φ (K 0) r b) {b : StripBorder d}
    (hb : b.IsFraming (r.operator (K 1)) (stripSections d) (stripTargets d) (stripForms d)) :
    o₁.sign φ (K 1) r b = o.sign φ (K 1) r b := by
  have key : IsRatioAt (restrictPaths o inter_subset_left) (restrictPaths o₁ inter_subset_right)
      φ (K 0) r 1 := fun b hb => (h b hb).trans (one_mul _).symm
  exact ((isRatioAt_iff_of_family hT (J := K) (r := fun _ => r) (fun τ hτ => ⟨hK τ hτ, hr⟩) hKc
    (isContinuousFamily_const hr)).1 key b hb).trans (one_mul _)

variable {X' : Type*} [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {Tα' Tβ' : Set X'} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- **Joined pairs of paths.**  A system that is the image of another one at one pair of paths of
structures is its image at every pair that a deformation of such pairs joins to it. -/
theorem isImageOrientation_of_joined (h : IsImageOrientation Φ (K 0) (K' 0) o o')
    (hT : HasTransports 𝒥 Tα Tβ) (hK : ∀ τ ∈ Icc (0 : ℝ) 1, K τ ∈ 𝒥 ∧ K' τ ∈ 𝒥')
    (hKc : ContinuousOn K (Icc 0 1)) (hKc' : ContinuousOn K' (Icc 0 1))
    (hi : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : Fin d → ℂ),
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (K τ s x v) =
        K' τ s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) :
    IsImageOrientation Φ (K 1) (K' 1) o o' where
  dim_eq := rfl
  image_lower := h.image_lower
  image_upper := h.image_upper
  mem := (hK 1 (right_mem_Icc.2 zero_le_one)).1
  mem' := (hK 1 (right_mem_Icc.2 zero_le_one)).2
  intertwines := hi 1 (right_mem_Icc.2 zero_le_one)
  sign_eq x y x' y' φ φ' r b hr hr' hb := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hop : ∀ τ ∈ Icc (0 : ℝ) 1, (imageRep Φ rfl r).operator (K' τ) = r.operator (K τ) :=
      fun τ hτ => operator_imageRep (hi τ hτ) r
    obtain ⟨b₀, b₁, σ, hb₀, hb₁, hσ⟩ := hT φ K (fun _ => r) (fun τ hτ => ⟨(hK τ hτ).1, hr⟩) hKc
      (isContinuousFamily_const hr)
    have e := o.sign_transport φ K (fun _ => r) b₀ b₁ σ (fun τ hτ => ⟨(hK τ hτ).1, hr⟩) hKc
      (isContinuousFamily_const hr) hb₀ hb₁ hσ
    have e' := o'.sign_transport φ' K' (fun _ => imageRep Φ rfl r) b₀ b₁ σ
      (fun τ hτ => ⟨(hK τ hτ).2, hr'⟩) hKc' (isContinuousFamily_const hr') ((hop 0 h0).symm ▸ hb₀)
      ((hop 1 h1).symm ▸ hb₁) (transportSign_congr (fun τ hτ u _ => by rw [hop τ hτ]) hσ)
    have hm := o.sign_mul_relSign φ (K 1) r b₁ b (hK 1 h1).1 hr hb₁ hb
    have hm' := o'.sign_mul_relSign φ' (K' 1) (imageRep Φ rfl r) b₁ b (hK 1 h1).2 hr'
      ((hop 1 h1).symm ▸ hb₁) ((hop 1 h1).symm ▸ hb)
    rw [hop 1 h1] at hm'
    exact hm'.trans ((congrArg (· * _) (e'.trans ((congrArg (σ * ·)
      (h.sign_eq φ φ' r b₀ hr hr' hb₀)).trans e.symm))).trans hm.symm)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {p : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram p}

/-- **In a Heegaard diagram one path is enough**: two systems of orientations that give the framings
of an operator the same signs for one nearly symmetric path do so for all of them. -/
theorem sign_eq_of_sign_eq_diagram (hg : 0 < D.genus) {o o₁ : D.Orientations}
    {J J' : D.StructurePath} (hJ : J ∈ diagramPaths D) (hJ' : J' ∈ diagramPaths D)
    {x y : D.Generator} {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y} {r : StripRep (D.genus + 1 - 1) D.SymProduct} (hr : r.IsOver φ)
    (h : ∀ b : StripBorder (D.genus + 1 - 1), b.IsFraming (r.operator J)
      (stripSections _) (stripTargets _) (stripForms _) →
        CoherentOrientation.sign o₁ φ J r b = CoherentOrientation.sign o φ J r b)
    {b : StripBorder (D.genus + 1 - 1)}
    (hb : b.IsFraming (r.operator J') (stripSections _) (stripTargets _) (stripForms _)) :
    CoherentOrientation.sign o₁ φ J' r b = CoherentOrientation.sign o φ J' r b := by
  obtain ⟨K, hK, hKc, rfl, rfl⟩ := exists_joiningPath D hg hJ hJ'
  refine sign_eq_of_joined ?_ (fun τ hτ => ⟨hK τ hτ, hK τ hτ⟩) hKc hr h hb
  rw [inter_self]
  exact hasTransports_of_analyticDiagram D

end Supplements.ContactIndependence

end
