/-
Tests for biholomorphic maps between the complex points of algebras.
-/
import Canon.FurtherTheory.BiholomorphicMap
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Lemmas.FurtherTheory.BiholomorphicMap
import Canon.Lemmas.FurtherTheory.HolomorphicMaps
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Tests for biholomorphic maps

Biholomorphic maps identify the algebras of holomorphic functions, are homeomorphisms, and form a
groupoid that contains the isomorphisms of varieties.  Between affine spaces they are the complex
analytic diffeomorphisms, and on the line the biholomorphisms of Riemann surfaces.  Maps with an
exponential are examples that no isomorphism of algebras gives.  Complex conjugation is not
biholomorphic, and neither is the bijective map `t ↦ (t², t³)` onto the cuspidal cubic, although
it is holomorphic.
-/

noncomputable section

namespace FurtherTheory.BiholomorphicMapSanity

open Algebra Polynomial FurtherTheory.HolomorphicMaps
open scoped Manifold ContDiff

section General

variable {A B C : Type*} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing C]
  [Algebra ℂ C] {φ : (A →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ)} {ψ : (B →ₐ[ℂ] ℂ) ≃ (C →ₐ[ℂ] ℂ)}

/-- A bijection is biholomorphic exactly when composing with it is an isomorphism of the algebras
of holomorphic functions. -/
theorem isBiholomorphic_iff_pullback : IsBiholomorphic φ ↔
    ∃ e : holomorphicFunctions B ≃ₐ[ℂ] holomorphicFunctions A, ∀ f χ, (e f).1 χ = f.1 (φ χ) := by
  rw [isBiholomorphic_iff_comp_mem]
  constructor
  · intro h
    exact ⟨AlgEquiv.ofBijective
      { toFun := fun f => ⟨f.1 ∘ φ, (h f.1).1 f.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
      ⟨fun f g hfg => Subtype.ext (φ.surjective.injective_comp_right (congrArg Subtype.val hfg)),
        fun g => ⟨⟨g.1 ∘ φ.symm, (h _).2 (by
          rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
          exact g.2)⟩, Subtype.ext (by
            show (g.1 ∘ φ.symm) ∘ φ = g.1
            rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id])⟩⟩,
      fun _ _ => rfl⟩
  · rintro ⟨e, he⟩ f
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · have h : (e ⟨f, hf⟩).1 = f ∘ φ := funext (he ⟨f, hf⟩)
      exact h ▸ (e ⟨f, hf⟩).2
    · have h : (e.symm ⟨f ∘ φ, hf⟩).1 = f := φ.surjective.injective_comp_right (funext fun χ => by
        have h' := he (e.symm ⟨f ∘ φ, hf⟩) χ
        rw [e.apply_symm_apply] at h'
        exact h'.symm)
      exact h ▸ (e.symm ⟨f ∘ φ, hf⟩).2

/-- It is enough that the coordinates of the map and of its inverse are holomorphic. -/
theorem isBiholomorphic_iff_generators {ι κ : Type*} {a : ι → A} {b : κ → B}
    (ha : adjoin ℂ (Set.range a) = ⊤) (hb : adjoin ℂ (Set.range b) = ⊤) :
    IsBiholomorphic φ ↔ (∀ k, (fun χ => φ χ (b k)) ∈ holomorphicFunctions A) ∧
      ∀ i, (fun χ => φ.symm χ (a i)) ∈ holomorphicFunctions B :=
  ⟨fun h => ⟨fun _ => h.1 _, fun _ => h.2 _⟩, fun h =>
    ⟨HolomorphicPoints.mem_of_generators hb h.1, HolomorphicPoints.mem_of_generators ha h.2⟩⟩

/-- An isomorphism of algebras gives a biholomorphic map of the points. -/
theorem isBiholomorphic_arrowCongr (e : A ≃ₐ[ℂ] B) :
    IsBiholomorphic (e.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)) :=
  ⟨fun b => (toHolomorphic A (e.symm b)).2, fun a => (toHolomorphic B (e a)).2⟩

/-- The inverse of a biholomorphic map is biholomorphic. -/
theorem isBiholomorphic_symm (h : IsBiholomorphic φ) : IsBiholomorphic φ.symm :=
  ⟨h.2, h.1⟩

/-- A composite of biholomorphic maps is biholomorphic. -/
theorem isBiholomorphic_trans (h : IsBiholomorphic φ) (h' : IsBiholomorphic ψ) :
    IsBiholomorphic (φ.trans ψ) :=
  ⟨fun c => HolomorphicPoints.comp_mem h.1 (h'.1 c),
    fun a => HolomorphicPoints.comp_mem h'.2 (h.2 a)⟩

/-- A biholomorphic map is a homeomorphism for the topology of pointwise convergence. -/
theorem isHomeomorph_of_isBiholomorphic (h : IsBiholomorphic φ) :
    letI : TopologicalSpace (A →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
    letI : TopologicalSpace (B →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
    IsHomeomorph φ := by
  let _ : TopologicalSpace (A →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
  let _ : TopologicalSpace (B →ₐ[ℂ] ℂ) := .induced (fun χ a => χ a) inferInstance
  exact (Homeomorph.mk φ (HolomorphicPoints.continuous h.1)
    (HolomorphicPoints.continuous h.2)).isHomeomorph

end General

/-! ### Manifolds -/

/-- Between affine spaces the biholomorphic maps are the complex analytic diffeomorphisms. -/
theorem isBiholomorphic_affine_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : (MvPolynomial ι ℂ →ₐ[ℂ] ℂ) ≃ (MvPolynomial κ ℂ →ₐ[ℂ] ℂ)) :
    IsBiholomorphic φ ↔ ∃ F : (ι → ℂ) ≃ₘ^ω⟮𝓘(ℂ, ι → ℂ), 𝓘(ℂ, κ → ℂ)⟯ (κ → ℂ),
      ∀ z, φ (MvPolynomial.aeval z) = MvPolynomial.aeval (F z) := by
  have key : ∀ F : (ι → ℂ) ≃ (κ → ℂ), IsBiholomorphic (affineMap F) ↔
      AnalyticOnNhd ℂ F Set.univ ∧ AnalyticOnNhd ℂ F.symm Set.univ := fun F =>
    and_congr (holomorphic_affine_iff F) (holomorphic_affine_iff F.symm)
  constructor
  · intro h
    let F := ((affinePoints ι).trans φ).trans (affinePoints κ).symm
    have hF : affineMap F = φ := Equiv.ext fun χ => by simp [affineMap, F]
    rw [← hF, key] at h
    exact ⟨⟨F, h.1.contDiff.contMDiff, h.2.contDiff.contMDiff⟩,
      fun z => ((affinePoints κ).apply_symm_apply (φ (affinePoints ι z))).symm⟩
  · rintro ⟨F, hF⟩
    have h : affineMap F.toEquiv = φ := Equiv.ext fun χ => by
      obtain ⟨z, rfl⟩ := (affinePoints ι).surjective χ
      exact (congrArg (fun w => affinePoints κ (F w)) ((affinePoints ι).symm_apply_apply z)).trans
        (hF z).symm
    rw [← h, key]
    exact ⟨(contMDiff_iff_contDiff.1 F.contMDiff).analyticOnNhd,
      (contMDiff_iff_contDiff.1 F.symm.contMDiff).analyticOnNhd⟩

/-- On the line the biholomorphic maps are the biholomorphisms of Riemann surfaces. -/
theorem isBiholomorphic_line_iff (φ : (ℂ[X] →ₐ[ℂ] ℂ) ≃ (ℂ[X] →ₐ[ℂ] ℂ)) :
    IsBiholomorphic φ ↔
      ∃ β : RiemannSurface.Biholomorph ℂ ℂ, ∀ z, φ (aeval z) = aeval (β.toEquiv z) := by
  constructor
  · intro h
    exact ⟨⟨(linePoints.trans φ).trans linePoints.symm,
      mdifferentiable_iff_differentiable.2 ((holomorphic_line_iff _).1 h.1),
      mdifferentiable_iff_differentiable.2 ((holomorphic_line_iff _).1 h.2)⟩,
      fun z => (linePoints.apply_symm_apply (φ (linePoints z))).symm⟩
  · rintro ⟨β, hβ⟩
    have hφ : ∀ z, φ (linePoints z) = linePoints (β.toEquiv z) := hβ
    have hφ' : ∀ z, φ.symm (linePoints z) = linePoints (β.toEquiv.symm z) := fun z => by
      rw [Equiv.symm_apply_eq, hφ, Equiv.apply_symm_apply]
    refine ⟨(holomorphic_line_iff φ).2 ?_, (holomorphic_line_iff φ.symm).2 ?_⟩
    · simp only [hφ, Equiv.symm_apply_apply]
      exact mdifferentiable_iff_differentiable.1 β.mdifferentiable_toFun
    · simp only [hφ', Equiv.symm_apply_apply]
      exact mdifferentiable_iff_differentiable.1 β.mdifferentiable_invFun

/-! ### Examples -/

/-- The map `(z, w) ↦ (z, w + eᶻ)` of the plane is biholomorphic, and no isomorphism of the
polynomial ring gives it. -/
theorem exists_isBiholomorphic_shear :
    ∃ φ : (MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) ≃ (MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ),
      (∀ z w, φ (MvPolynomial.aeval ![z, w]) = MvPolynomial.aeval ![z, w + Complex.exp z]) ∧
      IsBiholomorphic φ ∧ ∀ e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ,
        e.arrowCongr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) ≠ φ := by
  have h : ∀ z w, affineMap shear (MvPolynomial.aeval ![z, w]) =
      MvPolynomial.aeval ![z, w + Complex.exp z] := fun z w => by
    simp [affineMap, affinePoints, shear]
  refine ⟨affineMap shear, h, ⟨(holomorphic_affine_iff shear).2 analyticOnNhd_shear.1,
    (holomorphic_affine_iff shear.symm).2 analyticOnNhd_shear.2⟩, fun e he => ?_⟩
  obtain ⟨χ, hχ⟩ := exists_ne_of_shear h (e.symm (MvPolynomial.X 1))
  exact hχ (DFunLike.congr_fun (Equiv.congr_fun he χ) (MvPolynomial.X 1)).symm

/-- The maps `(y, k) ↦ (y, eᵗʸ k)` of the product of a line and a punctured line are
biholomorphic. -/
theorem exists_isBiholomorphic_torus (t : ℂ) :
    ∃ φ : (LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) ≃ (LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ),
      (∀ χ, φ χ (LaurentPolynomial.C X) = χ (LaurentPolynomial.C X) ∧
        φ χ (LaurentPolynomial.T 1) =
          Complex.exp (t * χ (LaurentPolynomial.C X)) * χ (LaurentPolynomial.T 1)) ∧
      IsBiholomorphic φ :=
  ⟨torusMap t, fun χ => ⟨torusFun_C t χ, torusFun_T t χ⟩, torusFun_mem t, torusFun_mem (-t)⟩

/-- Complex conjugation of the line is not biholomorphic. -/
theorem exists_not_isBiholomorphic_conj :
    ∃ φ : (ℂ[X] →ₐ[ℂ] ℂ) ≃ (ℂ[X] →ₐ[ℂ] ℂ),
      (∀ z, φ (aeval z) = aeval (starRingEnd ℂ z)) ∧ ¬ IsBiholomorphic φ := by
  have h : ∀ z, ((linePoints.symm.trans Complex.conjAe.toEquiv).trans linePoints) (aeval z) =
      aeval (starRingEnd ℂ z) := fun z =>
    congrArg (fun w => linePoints (starRingEnd ℂ w)) (linePoints.symm_apply_apply z)
  exact ⟨_, h, fun h' => conj_not_mem h (h'.1 X)⟩

/-- The map `t ↦ (t², t³)` from the line onto the cuspidal cubic `y² = x³` is bijective, but neither
it nor its inverse is biholomorphic. -/
theorem exists_not_isBiholomorphic_cusp :
    ∃ φ : (ℂ[X] →ₐ[ℂ] ℂ) ≃ (adjoin ℂ ({X ^ 2, X ^ 3} : Set ℂ[X]) →ₐ[ℂ] ℂ),
      (∀ χ, φ χ = χ.comp (Subalgebra.val _)) ∧ ¬ IsBiholomorphic φ ∧ ¬ IsBiholomorphic φ.symm := by
  have h : ∀ χ, (Equiv.ofBijective _ bijective_comp_cusp).symm (χ.comp cusp.val) = χ :=
    (Equiv.ofBijective _ bijective_comp_cusp).symm_apply_apply
  exact ⟨Equiv.ofBijective _ bijective_comp_cusp, fun _ => rfl,
    fun h' => cusp_not_mem h (h'.2 X), fun h' => cusp_not_mem h (h'.1 X)⟩

end FurtherTheory.BiholomorphicMapSanity

end
