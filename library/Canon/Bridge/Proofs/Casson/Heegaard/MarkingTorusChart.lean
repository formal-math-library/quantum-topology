/-
Markings of a Heegaard splitting whose generators fit a positive torus in the surface.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingPuncture
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Crossing

/-!
# Fitting generators for a positive torus

A Heegaard surface of positive genus contains a punctured torus with fitting generators whose
chart is positive for the orientation as the boundary of the first handlebody. With any free
generators of the handlebodies these generators are a marking, as the circles of the torus cross
positively.

## Main results

* `Bridge.exists_positive_torusGenerators`
* `Bridge.exists_crossing_of_torus`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate unitInterval
open Path.Homotopic.Quotient (mk)
open FundamentalGroup (fromPath)
open Canon.CassonHeegaard (torusBase torusChart reflectTorus HasTorusGenerators sideOrientation)

namespace Bridge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {H₁ H₂ : Set M} {g : ℕ}

/-- A surface of positive genus has a positive punctured torus with fitting generators. -/
theorem exists_positive_torusGenerators (hs : Canon.IsHeegaardSplitting g H₁ H₂) (hg : 0 < g) :
    ∃ ι : Circle × Circle → ↥(H₁ ∩ H₂),
      IsOpenEmbedding (fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z) ∧
      (sideOrientation o.toOther hs).IsPositiveAt (ι ∘ torusChart) 0 ∧
      HasTorusGenerators g ι := by
  obtain ⟨ι₀, hι₀, hgen₀⟩ := Canon.CassonHeegaard.exists_handleEmbedding hg
  obtain ⟨f⟩ := hs.nonempty_homeomorph_surface
  have hι : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => f.symm (ι₀ z) :=
    f.symm.isOpenEmbedding.comp hι₀
  have hgen : HasTorusGenerators g (f.symm ∘ ι₀) := hgen₀.comp_homeomorph f.symm fun z _ => rfl
  rcases Canon.SurfaceOrientation.isPositiveAt_or_conj (sideOrientation o.toOther hs)
    (Canon.CassonHeegaard.isOpenEmbedding_comp_torusChart (ι := f.symm ∘ ι₀) hι) with h | h
  · exact ⟨f.symm ∘ ι₀, hι, h 0, hgen⟩
  · have hne : ∀ z : Circle × Circle, z ≠ 1 → reflectTorus z ≠ 1 := fun z hz e => hz (by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 (inv_eq_one.1 e2))
    let R : ({1}ᶜ : Set (Circle × Circle)) ≃ₜ ({1}ᶜ : Set (Circle × Circle)) :=
      { toFun := fun z => ⟨reflectTorus z, hne _ z.2⟩
        invFun := fun z => ⟨reflectTorus z, hne _ z.2⟩
        left_inv := fun z => Subtype.ext (by simp [reflectTorus])
        right_inv := fun z => Subtype.ext (by simp [reflectTorus])
        continuous_toFun := (by unfold reflectTorus; fun_prop)
        continuous_invFun := (by unfold reflectTorus; fun_prop) }
    refine ⟨(f.symm ∘ ι₀) ∘ reflectTorus, hι.comp R.isOpenEmbedding, ?_, hgen.reflect hι⟩
    refine (congrArg (fun k => (sideOrientation o.toOther hs).IsPositiveAt k 0) ?_).mp (h 0)
    refine funext fun z => congrArg (f.symm ∘ ι₀) (Prod.ext rfl ?_)
    show Circle.exp _ = (Circle.exp _)⁻¹
    rw [Complex.conj_im, Real.arctan_neg, ← Circle.exp_neg]
    exact Canon.CassonHeegaard.exp_eq_of_sub_eq 1 (by push_cast; ring)

/-- The circles of a positive torus that fits generators cross positively in a chart of the
manifold, as a marking asks. -/
theorem exists_crossing_of_torus (hs : Canon.IsHeegaardSplitting g H₁ H₂)
    {ι : Circle × Circle → ↥(H₁ ∩ H₂)}
    (hι : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z)
    (hpos : (sideOrientation o.toOther hs).IsPositiveAt (ι ∘ torusChart) 0)
    {a b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) (ι torusBase)}
    (hpq : ∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path (ι torusBase) (ι torusBase),
      fromPath (mk p) = a i ∧ fromPath (mk q) = b i ∧
      (∀ t : I, p t = ι (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) ∧
      ∀ t : I, q t = ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t))) :
    ∀ i : Fin g, (i : ℕ) = 0 →
      ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (p q : Path (ι torusBase) (ι torusBase)),
        IsOpenEmbedding φ ∧
        Canon.IsTopologicallyOrientationPreserving (Canon.standardOrientation 3) o.toOther φ ∧
        φ ⁻¹' H₁ = {v | v 2 ≤ 0} ∧ φ ⁻¹' H₂ = {v | 0 ≤ v 2} ∧ φ 0 = ι torusBase ∧
        fromPath (mk p) = a i ∧ fromPath (mk q) = b i ∧
        InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {ι torusBase} ∧
        ∀ᶠ t : I in 𝓝[≠] 0,
          (∃ s > 0, (p t : M) = φ (EuclideanSpace.single 0 s)) ∧
          (∃ s < 0, (p (unitInterval.symm t) : M) = φ (EuclideanSpace.single 0 s)) ∧
          (∃ s > 0, (q t : M) = φ (EuclideanSpace.single 1 s)) ∧
          (∃ s < 0, (q (unitInterval.symm t) : M) = φ (EuclideanSpace.single 1 s)) := by
  intro i hi
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq i hi
  have hf := Canon.CassonHeegaard.isOpenEmbedding_comp_torusChart hι
  have hf0 : (ι ∘ torusChart) 0 = ι torusBase := by simp [torusChart, torusBase]
  have hax : ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s : ℝ, 0 < s ∧ p t = (ι ∘ torusChart) s) ∧
      (∃ s : ℝ, s < 0 ∧ p (σ t) = (ι ∘ torusChart) s) ∧
      (∃ s : ℝ, 0 < s ∧ q t = (ι ∘ torusChart) (s * Complex.I)) ∧
      ∃ s : ℝ, s < 0 ∧ q (σ t) = (ι ∘ torusChart) (s * Complex.I) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_const.mul continuous_subtype_val).tendsto' (0 : I) 0 (mul_zero (2 * Real.pi))
        (Iio_mem_nhds (Real.pi_div_two_pos)))] with t (ht : t ≠ 0) ht'
    have ht0 : 0 < 2 * Real.pi * (t : ℝ) :=
      mul_pos Real.two_pi_pos (lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm))
    set u := 2 * Real.pi * (t : ℝ)
    have htan : 0 < Real.tan u := Real.tan_pos_of_pos_of_lt_pi_div_two ht0 ht'
    have hat : Real.arctan (Real.tan u) = u :=
      Real.arctan_tan (by linarith [Real.pi_pos]) ht'
    have hσ : Circle.exp (Real.pi + 2 * Real.pi * (σ t : ℝ)) = Circle.exp (Real.pi + -u) :=
      Canon.CassonHeegaard.exp_eq_of_sub_eq 1 (by rw [unitInterval.coe_symm_eq]; push_cast; ring)
    refine ⟨⟨Real.tan u, htan, ?_⟩, ⟨-Real.tan u, neg_lt_zero.2 htan, ?_⟩, ⟨Real.tan u, htan, ?_⟩,
      ⟨-Real.tan u, neg_lt_zero.2 htan, ?_⟩⟩
    · rw [hpt]; simp [torusChart, hat, u, -Complex.ofReal_tan]
    · rw [hpt, hσ]; simp [torusChart, hat, Real.arctan_neg, -Complex.ofReal_tan]
    · rw [hqt]; simp [torusChart, hat, u, -Complex.ofReal_tan]
    · rw [hqt, hσ]; simp [torusChart, hat, Real.arctan_neg, -Complex.ofReal_tan]
  obtain ⟨φ, hφ, -, hφ0, hφax⟩ := Canon.CassonHeegaard.exists_isSideChart_crossing p q hf hpos hf0
    hax isOpen_univ (mem_univ _)
  have hinj : ∀ {z w : Circle × Circle}, z ≠ 1 → w ≠ 1 → ι z = ι w → z = w := fun hz hw e =>
    congrArg Subtype.val (hι.injective (a₁ := ⟨_, hz⟩) (a₂ := ⟨_, hw⟩) e)
  have hne : ∀ a : ℝ, ((Circle.exp a, Circle.exp Real.pi) : Circle × Circle) ≠ 1 ∧
      ((Circle.exp Real.pi, Circle.exp a) : Circle × Circle) ≠ 1 := fun a =>
    ⟨Canon.CassonHeegaard.ne_one_of_mem_outerTorus
        (Canon.CassonHeegaard.circle_mem_outerTorus a).1,
      Canon.CassonHeegaard.ne_one_of_mem_outerTorus
        (Canon.CassonHeegaard.circle_mem_outerTorus a).2⟩
  have hcancel : ∀ s t : I, Circle.exp (Real.pi + 2 * Real.pi * s) =
      Circle.exp (Real.pi + 2 * Real.pi * t) →
      Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) := fun s t h => by
    simpa [Circle.exp_add] using h
  refine ⟨φ, p, q, hφ.isOpenEmbedding, hφ.orientation, hφ.preimage_left, hφ.preimage_right, hφ0,
    hp, hq, fun s hs t ht h => ?_, fun s hs t ht h => ?_, ?_, hφax⟩
  · rw [hpt, hpt] at h
    exact Canon.CassonHeegaard.GenusOne.injOn_exp_unit hs ht
      (hcancel s t (Prod.ext_iff.1 (hinj (hne _).1 (hne _).1 h)).1)
  · rw [hqt, hqt] at h
    exact Canon.CassonHeegaard.GenusOne.injOn_exp_unit hs ht
      (hcancel s t (Prod.ext_iff.1 (hinj (hne _).2 (hne _).2 h)).2)
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, p.source⟩, ⟨0, q.source⟩⟩)
    rintro x ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rw [hqt, hpt] at ht
    have h := Prod.ext_iff.1 (hinj (hne _).2 (hne _).1 ht)
    show p s = ι torusBase
    rw [hpt]
    exact congrArg ι (Prod.ext h.1.symm rfl)

end Bridge
