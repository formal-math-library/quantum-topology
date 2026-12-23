/-
The diagrams of genus one of a lens space with either orientation.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensDegrees
import Canon.Lemmas.Manifold3.LensSpace.Chirality

/-!
# A lens space with either orientation

A projection of the three-sphere onto `L(p, 1)` preceded by `(z, w) ↦ (z̄, w)` is a projection onto
`L(p, -1)` for the opposite orientation, and the two diagrams of genus one have the same circles
and basepoint in the manifold.  So the same generators belong to a structure on both.

## Main results

* `FloerAnalysis.LensReversal.isLensSpaceProjection`, `FloerAnalysis.LensReversal.preserves`: the
  second projection.
* `FloerAnalysis.LensReversal.mem_spinGenerators`: the generators of a structure.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensReversal

open FramedUnknot LensDiagram FurtherNotions

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- `ℝ⁴` has dimension `3 + 1`. -/
theorem fact_finrank_four : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_four

/-! ### The reflection -/

/-- The reflection `(z, w) ↦ (z̄, w)`. -/
def conjFst (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ComplexSphere.swap (ComplexSphere.conjSnd (ComplexSphere.swap x))

/-- Reflected twice a point comes back. -/
theorem conjFst_conjFst (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    conjFst (conjFst x) = x := by
  simp [conjFst]

/-- The reflection conjugates the first angle. -/
theorem conjFst_sphereTorusPoint (u v : Circle) :
    conjFst (LensTorus.sphereTorusPoint u v) = LensTorus.sphereTorusPoint u⁻¹ v := by
  have hu : (starRingEnd ℂ) (u : ℂ) = (u : ℂ)⁻¹ :=
    (Circle.coe_inv_eq_conj u).symm.trans (Circle.coe_inv u)
  exact ComplexSphere.ext (by simp [conjFst, LensTorus.sphereTorusPoint, hu])
    (by simp [conjFst, LensTorus.sphereTorusPoint])

/-- The reflection of `ℝ⁴` in the second coordinate. -/
def mirror : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 4) (1 : ℝ)})ᗮ.reflection

/-- It is the reflection of `ℂ²` in real coordinates. -/
theorem sphereEquiv_mirror (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Manifold.sphereEquiv mirror (coordSphere x) = coordSphere (conjFst x) := by
  apply Subtype.ext
  change mirror (coordSphere x : EuclideanSpace ℝ (Fin 4)) = _
  rw [coe_coordSphere, coe_coordSphere]
  ext i
  fin_cases i <;>
    simp [mirror, conjFst, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left]
  ring

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
  {o : Manifold.Orientation (𝓡 3) M}

omit [T2Space M] in
/-- **The second projection.** -/
theorem isLensSpaceProjection (h : IsLensSpaceProjection (𝓡 3) p 1 f) :
    IsLensSpaceProjection (𝓡 3) p (-1) (f ∘ conjFst) :=
  ((h.comp_swap (q' := 1) rfl).comp_conjSnd (q' := -1) rfl).comp_swap (q' := -1) rfl

omit [T2Space M] in
/-- It preserves the opposite orientation. -/
theorem preserves (h : IsLensSpaceProjection (𝓡 3) p 1 f)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    (Manifold.sphereOrientation 3).Preserves (-o) ((f ∘ conjFst) ∘ coordSphere.symm) := by
  have hr : (Manifold.sphereOrientation 3).Reverses (Manifold.sphereOrientation 3)
      (Manifold.sphereEquiv mirror) := by
    rw [Manifold.reverses_sphereEquiv_iff]
    have hv : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ≠ 0 := by simp
    have h1 := (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 4) (1 : ℝ)})ᗮ.det_reflection
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
    have h2 : LinearMap.det (mirror.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 := h1
    rw [h2]
    norm_num
  have e : (f ∘ conjFst) ∘ coordSphere.symm =
      (f ∘ coordSphere.symm) ∘ Manifold.sphereEquiv mirror := funext fun x => by
    obtain ⟨y, rfl⟩ := coordSphere.toEquiv.surjective x
    refine congrArg f (Eq.trans (congrArg conjFst (coordSphere.toEquiv.symm_apply_apply y)) ?_)
    exact ((congrArg coordSphere.symm (sphereEquiv_mirror y)).trans
      (coordSphere.toEquiv.symm_apply_apply _)).symm
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ coordSphere.symm) :=
    h.1.contMDiff.comp coordSphere.symm.contMDiff
  intro x
  rw [e]
  exact (ho (Manifold.sphereEquiv mirror x)).neg_neg.comp (hr x)
    ((hf _).mdifferentiableAt (by simp))
    ((Manifold.contMDiff_sphereEquiv mirror x).mdifferentiableAt (by simp))

/-! ### The diagrams -/

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The solid tori are the same. -/
theorem lowerBody_eq : lowerBody (f ∘ conjFst) = lowerBody f ∧
    upperBody (f ∘ conjFst) = upperBody f := by
  have h : ∀ P : ℝ → ℝ → Prop, (f ∘ conjFst) '' {x | P ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} = f '' {x | P ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖} := fun P => by
    have e : ∀ x, ‖(conjFst x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ∧
        ‖(conjFst x : EuclideanSpace ℂ (Fin 2)) 1‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := fun x =>
      ⟨by simp [conjFst], by simp [conjFst]⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨conjFst x, by simpa only [mem_ofPred_eq, e] using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨conjFst x, by simpa only [mem_ofPred_eq, e] using hx,
        congrArg f (conjFst_conjFst x)⟩
  exact ⟨h (· ≤ ·), h (fun a b => b ≤ a)⟩

variable (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
  (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))

include h hp ho in
/-- The torus of the second diagram is that of the first with the first angle reversed. -/
theorem inclusion_eq (x y : ℝ) :
    inclusion (lensMap (f ∘ conjFst) p (-1)) (AngleTorus.proj ⟨x, y⟩) =
      inclusion (lensMap f p 1) (AngleTorus.proj ⟨-x, y⟩) := by
  rw [inclusion_lensMap (isPlaneCollar_lensMap (s := -1) (isLensSpaceProjection h) hp (by rfl)
      (preserves h ho)),
    inclusion_lensMap (isPlaneCollar_lensMap (s := 1) h hp (by rfl) ho), Function.comp_apply,
    conjFst_sphereTorusPoint, ← Circle.exp_neg]
  congr 3
  push_cast
  ring

include h hp ho in
/-- The circles of the second diagram are those of the first. -/
theorem range_eq (i : Fin 1) :
    range (inclusion (lensMap (f ∘ conjFst) p (-1)) ∘ curveA i) =
        range (inclusion (lensMap f p 1) ∘ curveA i) ∧
      range (inclusion (lensMap (f ∘ conjFst) p (-1)) ∘ curveC p i) =
        range (inclusion (lensMap f p 1) ∘ curveC (-p) i) := by
  have key : ∀ {a b : Circle → AngleTorus} {g : ℝ → ℝ},
      (∀ θ : ℝ, a (Circle.exp θ) = AngleTorus.proj ⟨θ, g θ⟩) →
      (∀ θ : ℝ, b (Circle.exp θ) = AngleTorus.proj ⟨θ, g (-θ)⟩) →
      range (inclusion (lensMap (f ∘ conjFst) p (-1)) ∘ a) =
        range (inclusion (lensMap f p 1) ∘ b) := fun {a b g} ha hb => by
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      refine ⟨Circle.exp (-θ), ?_⟩
      rw [Function.comp_apply, Function.comp_apply, ha, hb, inclusion_eq h hp ho, neg_neg]
    · rintro ⟨u, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      refine ⟨Circle.exp (-θ), ?_⟩
      rw [Function.comp_apply, Function.comp_apply, ha, hb, inclusion_eq h hp ho, neg_neg]
  have hA : ∀ θ : ℝ, curveA i (Circle.exp θ) = AngleTorus.proj ⟨θ, 0⟩ := fun θ => by
    simp [curveA, TorusCircles.meridianCurve, AngleTorus.proj]
  have hC : ∀ (m : ℤ) (θ : ℝ), curveC m i (Circle.exp θ) = AngleTorus.proj ⟨θ, π / 2 + m * θ⟩ :=
    fun m θ => (TorusCircles.graphCurve_exp (framing_exp m) i θ).trans
      (congrArg AngleTorus.proj (Complex.ext (by simp) (by simp)))
  exact ⟨key (g := fun _ => 0) hA hA, key (g := fun θ => π / 2 + (p : ℤ) * θ) (hC p) fun θ => by
    rw [hC]
    congr 2
    push_cast
    ring⟩

omit [T2Space M] in
/-- The class of a tuple of points depends on the circles as sets. -/
theorem isGeneratorSpinClass_of_range_eq {g : ℕ} {H₁ H₂ : Set M} {α α' β β' : Fin g → Circle → M}
    {z : M} {x : Fin g → M} {t : Manifold.VectorFieldClass (𝓡 3) M}
    (hα : ∀ i, range (α i) = range (α' i)) (hβ : ∀ i, range (β i) = range (β' i))
    (hx : IsGeneratorSpinClass H₁ H₂ α β z x t) : IsGeneratorSpinClass H₁ H₂ α' β' z x t := by
  obtain ⟨w, ⟨hw, a₀, b₀, a, b, φ, c, hc⟩, hr⟩ := hx
  exact ⟨w, ⟨hw, a₀, b₀, a, b, φ, c, by simpa only [hα, hβ] using hc⟩, hr⟩

/-- **The same generators belong to a structure** on the two diagrams. -/
theorem mem_spinGenerators {t : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (hk : ReversedLens.generator (isLensSpaceProjection h) hp (preserves h ho) k ∈
      (ReversedLens.diagram (isLensSpaceProjection h) hp (preserves h ho)).spinGenerators t) :
    lensGenerator h hp ho k ∈ (lensDiagram h hp ho).spinGenerators t := by
  obtain ⟨q, hq, hc⟩ := hk
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q fun _ => ReversedLens.corner p k).1 hq
  obtain rfl : q = fun _ => ReversedLens.corner p k := funext fun i => by
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact (congrFun hσ j).symm
  have h1 := isGeneratorSpinClass_of_range_eq (fun i => (range_eq h hp ho i).1)
    (fun i => (range_eq h hp ho i).2) hc
  have hz : inclusion (lensMap (f ∘ conjFst) p (-1)) point = inclusion (lensMap f p 1) point := by
    refine (inclusion_eq h hp ho π π).trans (congrArg (inclusion (lensMap f p 1)) ?_)
    exact Prod.ext (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩) rfl
  have hx : inclusion (lensMap (f ∘ conjFst) p (-1)) (ReversedLens.corner p k) =
      inclusion (lensMap f p 1) (lensPoint p k) := by
    refine (inclusion_eq h hp ho _ 0).trans (congrArg (inclusion (lensMap f p 1)) ?_)
    exact congrArg AngleTorus.proj (Complex.ext (neg_neg _) rfl)
  refine ⟨fun _ => lensPoint p k, rfl, ?_⟩
  have h2 := lowerBody_eq (f := f)
  change IsGeneratorSpinClass (lowerBody (f ∘ conjFst)) (upperBody (f ∘ conjFst)) _ _
    (inclusion (lensMap (f ∘ conjFst) p (-1)) point)
    (fun _ => inclusion (lensMap (f ∘ conjFst) p (-1)) (ReversedLens.corner p k)) t at h1
  rwa [h2.1, h2.2, hz, hx] at h1

end FloerAnalysis.LensReversal

end
