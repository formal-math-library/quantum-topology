/-
Nearly symmetric paths on the symmetric product of any Riemann surface are tamed.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Nearly symmetric paths are tamed

Off the open set `V` the form of the metric, summed over the factors, tames every member of a
nearly symmetric path and vanishes on the tangent spaces of the tori of smooth circles; in `V`
the members are `i`, which the standard form tames.  So the paths are tamed for two tori that do
not meet `V`, on any Riemann surface.

## Main results

* `FloerAnalysis.Orientation.isTamedPath_of_isNearlySymmetricPathFor`: the statement.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily FloerAnalysis.IndexBridge

noncomputable section

namespace FloerAnalysis.Orientation

/-- The standard form of `ℂ^d`. -/
def standardForm (d : ℕ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  ∑ k, (innerSL ℝ (E := ℂ)).bilinearComp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ContinuousLinearMap.proj k))
    (ContinuousLinearMap.proj k)

/-- The standard form is a taming form. -/
theorem isTamingForm_standardForm (d : ℕ) : IsTamingForm (standardForm d) := by
  have h : ∀ v w, standardForm d v w = ∑ k, inner ℝ (Complex.I * v k) (w k) := fun v w => by
    simp [standardForm]
  refine ⟨fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩
  · rw [h, h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [Complex.inner]; ring
  · rw [h, h]
    exact Finset.sum_congr rfl fun k _ => by simp [Complex.inner]
  · rw [h]
    obtain ⟨k₀, hk₀⟩ : ∃ k, v k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hv (funext hc)
    exact Finset.sum_pos' (fun k _ => real_inner_self_nonneg)
      ⟨k₀, Finset.mem_univ _, real_inner_self_pos.2 (mul_ne_zero Complex.I_ne_zero hk₀)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The form at a point off `V`.** It is a taming form, tames every member of the path and is
the sum of the forms of the metric over the factors of the point. -/
theorem exists_productForm
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    {z : SymmetricProductSpace S d} (hz : z ∉ V) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 → 0 < β v (GLUB.flatPath J s z v)) ∧
      ∀ p : Fin d → S, SymmetricProductSpace.mk p = z → ∀ v w : Fin d → ℂ,
        β (quotientDeriv SymmetricProductSpace.mk p v) (quotientDeriv SymmetricProductSpace.mk p w)
          = ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
  have hinj : Function.Injective p := by
    by_contra h
    exact hz (hV ⟨p, h, rfl⟩)
  set L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := quotientDeriv SymmetricProductSpace.mk p with hL
  let e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofBijective (L : _ →ₗ[ℂ] _) (SymmetricProductSpace.bijective_mfderiv_mk hinj)
  let R : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := e.symm.toLinearMap.toContinuousLinearMap
  have hLR : ∀ a, L (R a) = a := e.apply_symm_apply
  have hRL : ∀ a, R (L a) = a := e.symm_apply_apply
  let P : Fin d → ((Fin d → ℂ) →L[ℝ] ℂ) := fun k =>
    ((ContinuousLinearMap.proj k).comp R).restrictScalars ℝ
  let G : Fin d → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun k => g.inner (p k)
  let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
    ∑ k, (G k).bilinearComp ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (P k)) (P k)
  have hB : ∀ a b, B a b = ∑ k, g.inner (p k) (Complex.I * R a k) (R b k) := fun a b => by
    simp [B, G, P]
    rfl
  have hskew : ∀ (x : S) (v w : ℂ), g.inner x (Complex.I * v) w =
      -g.inner x (Complex.I * w) v := fun x v w => by
    let Gx : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner x
    have hs : ∀ a b, Gx a b = Gx b a := fun a b => g.symm x a b
    have hi : ∀ a b, Gx (Complex.I * a) (Complex.I * b) = Gx a b := fun a b => hg x a b
    show Gx (Complex.I * v) w = -Gx (Complex.I * w) v
    have h := hi (Complex.I * v) w
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_apply] at h
    rw [← h, hs (Complex.I * w) v]
  have hRI : ∀ (a : Fin d → ℂ) k, R (Complex.I • a) k = Complex.I * R a k := fun a k => by
    rw [map_smul]; rfl
  refine ⟨B, ⟨fun a b => ?_, fun a b => ?_, fun a ha => ?_⟩, fun s hs a ha => ?_,
    fun p' hp' v w => ?_⟩
  · rw [hB, hB, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => hskew _ _ _
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun k _ => by rw [hRI, hRI, hg]
  · obtain ⟨k₀, hk₀⟩ : ∃ k, R a k ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (by rw [← hLR a, show R a = 0 from funext h, map_zero])
    rw [hB]
    simp only [hRI]
    have hn : ∀ c : ℂ, c ≠ 0 → Complex.I * c ≠ 0 := fun c hc => mul_ne_zero Complex.I_ne_zero hc
    refine Finset.sum_pos' (fun k _ => ?_)
      ⟨k₀, Finset.mem_univ _, g.pos (p k₀) _ (hn _ hk₀)⟩
    by_cases hc : R a k = 0
    · rw [hc, mul_zero]
      exact le_of_eq (map_zero _).symm
    · exact (g.pos (p k) _ (hn _ hc)).le
  · set b := GLUB.flatPath J s (SymmetricProductSpace.mk p) a with hb
    rw [hB]
    refine hJ.2.2 s hs p hz (R a) (R b) (fun h => ha (by rw [← hLR a, h, map_zero])) ?_
    rw [ComplexStructurePath.mfderiv_mk_real, ComplexStructurePath.mfderiv_mk_real]
    exact (hLR b).trans (congrArg (GLUB.flatPath J s (SymmetricProductSpace.mk p)) (hLR a).symm)
  · obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p p').1 hp'.symm
    have key : ∀ u : Fin d → ℂ,
        R (quotientDeriv SymmetricProductSpace.mk p' u) = u ∘ π.symm := fun u => by
      have h := quotientDeriv_comp_perm (fun q => SymmetricProductSpace.mdifferentiable_mk q)
        SymmetricProductSpace.mk_eq_mk_iff p π (u ∘ π.symm)
      rw [show (u ∘ π.symm) ∘ π = u from funext fun k => by simp, ← hπ] at h
      rw [h, ← hL]
      exact hRL _
    rw [hB, key, key, hπ, ← Equiv.sum_comp π]
    simp

/-- The tangent vectors of a torus are isotropic for the form of the metric. -/
theorem isotropic_torus
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {z : SymmetricProductSpace S d} (hz : z ∈ torus (range ∘ c))
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hβ : ∀ p : Fin d → S, SymmetricProductSpace.mk p = z → ∀ v w : Fin d → ℂ,
      β (quotientDeriv SymmetricProductSpace.mk p v) (quotientDeriv SymmetricProductSpace.mk p w)
        = ∑ k, g.inner (p k) (Complex.I * v k) (w k))
    {v w : Fin d → ℂ} (hv : v ∈ tangentVectors (torus (range ∘ c)) z)
    (hw : w ∈ tangentVectors (torus (range ∘ c)) z) : β v w = 0 := by
  obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hz
  rw [← hσ, tangentVectors_torus hc hcs] at hv hw
  obtain ⟨a, rfl⟩ := hv
  obtain ⟨b, rfl⟩ := hw
  simp only [torusVector]
  rw [hβ _ hσ]
  refine Finset.sum_eq_zero fun k _ => ?_
  let Gx : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner (c k (σ k))
  set e : ℂ := velocity (c k) (σ k)
  show Gx (Complex.I * ((a k : ℂ) * e)) ((b k : ℂ) * e) = 0
  have hs : ∀ u v, Gx u v = Gx v u := fun u v => g.symm _ u v
  have h : Gx (Complex.I * e) e = 0 := by
    have h1 : Gx (Complex.I * (Complex.I * e)) (Complex.I * e) = Gx (Complex.I * e) e :=
      hg _ (Complex.I * e) e
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg, neg_apply, hs] at h1
    linarith
  rw [show Complex.I * ((a k : ℂ) * e) = a k • (Complex.I * e) by rw [Complex.real_smul]; ring,
    show (b k : ℂ) * e = b k • e from (Complex.real_smul).symm]
  simp only [map_smul, smul_apply, h, smul_zero]

/-- **A nearly symmetric path is tamed** for the tori of two families of smooth circles that do
not meet the open set. -/
theorem isTamedPath_of_isNearlySymmetricPathFor
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hg : ∀ (p : S) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hVT : Disjoint V (torus (range ∘ a) ∪ torus (range ∘ b)))
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J := by
  refine ⟨hJ.1, fun z => ?_⟩
  by_cases hz : z ∈ V
  · refine ⟨standardForm d, isTamingForm_standardForm d, fun s hs v hv => ?_,
      fun h => absurd (Or.inl h) (disjoint_left.1 hVT hz),
      fun h => absurd (Or.inr h) (disjoint_left.1 hVT hz)⟩
    rw [show GLUB.flatPath J s z v = Complex.I • v from hJ.2.1 s hs z hz v]
    exact (isTamingForm_standardForm d).pos v hv
  · obtain ⟨β, hβ, hpos, hf⟩ := exists_productForm hV hg hJ hz
    exact ⟨β, hβ, hpos, fun h v hv w hw => isotropic_torus hg ha has h hf hv hw,
      fun h v hv w hw => isotropic_torus hg hb hbs h hf hv hw⟩

end FloerAnalysis.Orientation
