/-
The equation of a triangle with moved parameters of a path and the time as parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GenericFamily
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyColumns
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyTimeDerivative
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedReparam

/-!
# Moved parameters and the time together

For a perturbed path of families over the triangle finitely many moved parameters and the time
together are the parameters of one smooth equation in a chart family.  Restricted to one time it
is the equation of the moved members, and restricted to the unmoved parameters that of the path.
So moving more parameters keeps its derivative onto, and its derivative is onto where that of
either restriction is.

## Main definitions and results

* `FloerAnalysis.TriangleHomotopy.jointMember`: the members.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.exists_isPuncturedCoeff_jointMember`: the
  coefficients.
* `FloerAnalysis.TriangleHomotopy.IsPerturbation.surjective_jointMember_of_subset`: more
  parameters keep ontoness.
-/

open MeasureTheory Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal
open FloerAnalysis.Continuation FloerAnalysis.FamilySpace

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

/-- If a map composed with another has onto derivative then so has the map. -/
theorem surjective_fderiv_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {k : E → G} {z : E} (hf : DifferentiableAt ℝ f (g z))
    (hg : DifferentiableAt ℝ g z) (heq : ∀ e, f (g e) = k e)
    (hk : Function.Surjective (fderiv ℝ k z)) : Function.Surjective (fderiv ℝ f (g z)) := by
  intro w
  obtain ⟨e, he⟩ := hk w
  refine ⟨fderiv ℝ g z e, ?_⟩
  have h : fderiv ℝ k z = (fderiv ℝ f (g z)).comp (fderiv ℝ g z) :=
    ((hf.hasFDerivAt.comp z hg.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun e => (heq e).symm)).fderiv
  rw [← he, h]
  rfl

namespace TriangleHomotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a₁ a₂ a₃ : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {T : ℝ} {m : ℕ}

/-- The members of the moved parameters, with the motion and the time as parameters. -/
def jointMember (J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d))
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
    (h : ℕ → ℂ × ℝ → ℝ) (θ : ℕ → Fin m → ℝ) {n : ℕ} (ys : Fin n → ℕ × Fin m)
    (b : EuclideanSpace ℝ (Fin n) × ℝ) : Family (Fin d → ℂ) (SymmetricProductSpace S d) :=
  member J Y h (movedFamily θ ys b.1) b.2

variable {J : ℝ → Family (Fin d → ℂ) (SymmetricProductSpace S d)}
  {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {δ : ℝ} {h : ℕ → ℂ × ℝ → ℝ} {O : Set (SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}

/-- At the unmoved parameters the joint equation is that of the path. -/
theorem puncturedMap_jointMember_zero (θ : ℕ → Fin m → ℝ) {n : ℕ} (ys : Fin n → ℕ × Fin m)
    (z : ℝ × PuncturedSections d isSpaced_zero p) :
    puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ (jointMember J Y h θ ys))
        (triangleZero Φ (jointMember J Y h θ ys)) ((0, z.1), z.2) =
      puncturedMap (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ)) z := by
  have e : jointMember J Y h θ ys (0, z.1) = member J Y h θ z.1 := by
    rw [jointMember, movedFamily_zero]
  rw [← puncturedMap_const Φ (jointMember J Y h θ ys) (0, z.1) (0 : ℝ) z.2, e]
  exact puncturedMap_const Φ (member J Y h θ) z.1 0 z.2

namespace IsPerturbation

variable (H : IsPerturbation a₁ a₂ a₃ B V g Jab Jbc Jac T J Y δ h O)

include H

/-- In a chart family the moved members with the time give coefficients of the equation. -/
theorem exists_isPuncturedCoeff_jointMember (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    (ys : Fin n → ℕ × Fin m) :
    ∃ R', IsPuncturedCoeff ({0} : Finset ℝ) (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ρ R'
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)) := by
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hf : ContDiff ℝ ∞ fun b : EuclideanSpace ℝ (Fin (n + 1)) × (ℂ × (Fin d → ℂ)) =>
      (((fun i => (e.symm b.1).1 i), (e.symm b.1).2), b.2) :=
    ((contDiff_pi.2 fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_fst.comp (e.symm.contDiff.comp contDiff_fst))).prodMk
      (contDiff_snd.comp (e.symm.contDiff.comp contDiff_fst))).prodMk contDiff_snd
  obtain ⟨R', hR⟩ := hcoef x y v Φ Ψ V₀ W₀ ρ R hc univ
    (fun c : EuclideanSpace ℝ (Fin (n + 1)) => ⟨jointMember J Y h θ ys (e.symm c),
      H.isTriangleFamily_member _ _⟩) isOpen_univ fun x₀ =>
    ((H.contDiffOn_member_moved θ ys x₀).comp hf.contDiffOn
      fun b (hb : b ∈ univ ×ˢ _) => ⟨mem_univ _, hb.2⟩).congr fun _ _ => rfl
  refine ⟨R', ?_⟩
  have h' := hR.comp_clm e.toContinuousLinearMap
  simp only [preimage_univ] at h'
  convert h' using 3 with q z q z <;> simp [triangleLead, triangleZero]

/-- The joint equation is differentiable at bounded sections. -/
theorem differentiableAt_jointMember (hp : 2 < p) (hp' : p ≠ ⊤) (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    (ys : Fin n → ℕ × Fin m) {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (b : EuclideanSpace ℝ (Fin n) × ℝ) :
    DifferentiableAt ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
      (b, ξ) := by
  obtain ⟨R', hab⟩ := H.exists_isPuncturedCoeff_jointMember θ hcoef hc ys
  have hdom : (b, ξ) ∈ puncturedDomain (hC := isSpaced_zero) (p := p)
      (univ : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ρ := ⟨mem_univ _, hξ⟩
  exact ((Punctured.contDiffOn_puncturedMap hp hp' hab).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)

/-- The joint derivative is onto where that of the moved members at one time is. -/
theorem surjective_jointMember_of_movedMember (hp : 2 < p) (hp' : p ≠ ⊤) (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    {ys : Fin n → ℕ × Fin m} {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {τ : ℝ}
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (movedMember J Y h θ ys τ)) (triangleZero Φ (movedMember J Y h θ ys τ)))
      (0, ξ))) :
    Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
      ((0, τ), ξ)) := by
  have hg : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin n) ×
      PuncturedSections d isSpaced_zero p => (((e.1, τ) : EuclideanSpace ℝ (Fin n) × ℝ), e.2) :=
    (differentiable_fst.prodMk (differentiable_const τ)).prodMk differentiable_snd
  refine surjective_fderiv_of_comp (g := fun e : EuclideanSpace ℝ (Fin n) ×
      PuncturedSections d isSpaced_zero p => (((e.1, τ) : EuclideanSpace ℝ (Fin n) × ℝ), e.2))
    (H.differentiableAt_jointMember hp hp' θ hcoef hc ys hξ _) (hg _) (fun e => ?_) hsurj
  rw [← puncturedMap_const Φ (jointMember J Y h θ ys) (e.1, τ) (0 : ℝ) e.2,
    ← puncturedMap_const Φ (movedMember J Y h θ ys τ) e.1 (0 : ℝ) e.2]
  rfl

/-- The joint derivative is onto where that of the path is. -/
theorem surjective_jointMember_of_member (hp : 2 < p) (hp' : p ≠ ⊤) (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n : ℕ}
    (ys : Fin n → ℕ × Fin m) {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {τ : ℝ}
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (member J Y h θ)) (triangleZero Φ (member J Y h θ))) (τ, ξ))) :
    Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
      ((0, τ), ξ)) := by
  have hg : Differentiable ℝ fun e : ℝ × PuncturedSections d isSpaced_zero p =>
      ((((0 : EuclideanSpace ℝ (Fin n)), e.1) : EuclideanSpace ℝ (Fin n) × ℝ), e.2) :=
    ((differentiable_const _).prodMk differentiable_fst).prodMk differentiable_snd
  exact surjective_fderiv_of_comp (g := fun e : ℝ × PuncturedSections d isSpaced_zero p =>
      ((((0 : EuclideanSpace ℝ (Fin n)), e.1) : EuclideanSpace ℝ (Fin n) × ℝ), e.2))
    (H.differentiableAt_jointMember hp hp' θ hcoef hc ys hξ _) (hg _)
    (fun e => puncturedMap_jointMember_zero θ ys e) hsurj

/-- **Moving more parameters keeps the joint derivative onto.** -/
theorem surjective_jointMember_of_subset (hp : 2 < p) (hp' : p ≠ ⊤) (θ : ℕ → Fin m → ℝ)
    (hcoef : HasTriangleCoefficients a₁ a₂ a₃ B V g Jab Jbc Jac T)
    (hc : IsTriangleChart (torus a₁) (torus a₂) (torus a₃) x y v Φ Ψ V₀ W₀ ρ R) {n₀ n : ℕ}
    {ys₀ : Fin n₀ → ℕ × Fin m} {ys : Fin n → ℕ × Fin m} (hcov : ∀ i, ∃ b, ys b = ys₀ i)
    {ξ : PuncturedSections d isSpaced_zero p}
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) {τ : ℝ}
    (hsurj : Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys₀)) (triangleZero Φ (jointMember J Y h θ ys₀)))
      ((0, τ), ξ))) :
    Function.Surjective (fderiv ℝ (puncturedMap (hC := isSpaced_zero) (p := p)
      (triangleLead Φ (jointMember J Y h θ ys)) (triangleZero Φ (jointMember J Y h θ ys)))
      ((0, τ), ξ)) := by
  classical
  choose σ hσ using hcov
  let L : EuclideanSpace ℝ (Fin n₀) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun a => ∑ i, a i • EuclideanSpace.single (σ i) (1 : ℝ)
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
  have hmoved : ∀ a, movedFamily θ ys (L a) = movedFamily θ ys₀ a := fun a => by
    funext k j
    simp only [movedFamily, moved]
    refine congrArg (θ k j + ·) ?_
    have hl : ∀ l, (L a) l = ∑ i, if σ i = l then a i else 0 := fun l => by
      simp [L, Pi.single_apply, eq_comm]
    calc ∑ l, (if ys l = (k, j) then (L a) l else 0)
        = ∑ l, ∑ i, if σ i = l then (if ys l = (k, j) then a i else 0) else 0 :=
          Finset.sum_congr rfl fun l _ => by
            rw [hl]
            split_ifs <;> simp
      _ = ∑ i, ∑ l, if σ i = l then (if ys l = (k, j) then a i else 0) else 0 := Finset.sum_comm
      _ = ∑ i, if ys₀ i = (k, j) then a i else 0 :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), hσ]
  set G : (EuclideanSpace ℝ (Fin n₀) × ℝ) × PuncturedSections d isSpaced_zero p →L[ℝ]
      (EuclideanSpace ℝ (Fin n) × ℝ) × PuncturedSections d isSpaced_zero p :=
    ((L.toContinuousLinearMap).prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap
      (ContinuousLinearMap.id ℝ (PuncturedSections d isSpaced_zero p)) with hG
  have hG0 : G ((0, τ), ξ) = ((0, τ), ξ) := by simp [hG]
  rw [← hG0]
  refine surjective_fderiv_of_comp (g := G)
    (by rw [hG0]; exact H.differentiableAt_jointMember hp hp' θ hcoef hc ys hξ _)
    G.differentiableAt (fun e => ?_) hsurj
  have e₁ : jointMember J Y h θ ys (L e.1.1, e.1.2) = jointMember J Y h θ ys₀ e.1 := by
    simp only [jointMember, hmoved]
  show puncturedMap (hC := isSpaced_zero) (p := p) (triangleLead Φ (jointMember J Y h θ ys))
    (triangleZero Φ (jointMember J Y h θ ys)) ((L e.1.1, e.1.2), e.2) = _
  rw [← puncturedMap_const Φ (jointMember J Y h θ ys) (L e.1.1, e.1.2) (0 : ℝ) e.2, e₁]
  exact puncturedMap_const Φ (jointMember J Y h θ ys₀) e.1 0 e.2

end IsPerturbation

end TriangleHomotopy

end FloerAnalysis
