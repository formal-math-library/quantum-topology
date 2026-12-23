/-
Essential curves on the cusp tori have non-trivial holonomy.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.CirclePath
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Peripheral.Injective

/-!
# Essential curves

A curve on a cusp torus with trivial holonomy is null-homotopic there as a based loop, and such
a homotopy descends to one of maps of the circle.

## Main results

* `SpineCalculus.Peripheral.homotopicWith_const_of_circlePath`: descent of a based null-homotopy.
* `SpineCalculus.Peripheral.holonomy_ne_one_of_essential`: the holonomy is non-trivial.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Hyperbolic
open Set Topology unitInterval Matrix
open scoped MatrixGroups

namespace SpineCalculus.Peripheral

/-- A based null-homotopy of a map of the circle inside a subset is a homotopy to a constant map
through maps into the subset. -/
theorem homotopicWith_const_of_circlePath {M : Type*} [TopologicalSpace M] {A : Set M}
    {μ : C(Circle, M)} (hμ : ∀ θ, μ θ ∈ A)
    (η : Path (⟨μ 1, hμ 1⟩ : A) ⟨μ 1, hμ 1⟩) (hη : ∀ s, (η s : M) = circlePath μ s)
    (h : η.Homotopic (Path.refl _)) :
    μ.HomotopicWith (ContinuousMap.const Circle (μ 1)) fun l => ∀ θ, l θ ∈ A := by
  obtain ⟨F⟩ := h
  let e : C(I × I, I × Circle) :=
    ⟨fun p => (p.1, Circle.exp (2 * Real.pi * p.2)), by fun_prop⟩
  have hsurj : Function.Surjective e := by
    rintro ⟨τ, θ⟩
    obtain ⟨x, rfl⟩ := Circle.exp_surjective θ
    refine ⟨(τ, ⟨Int.fract (x / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩),
      Prod.ext rfl ?_⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
    simp only [Int.fract, Int.cast_neg]
    field_simp [Real.pi_ne_zero]
    ring
  let G : C(I × I, M) := ⟨fun p => F p, continuous_subtype_val.comp F.continuous⟩
  have hG : ∀ p q, e p = e q → G p = G q := by
    rintro ⟨τ, u⟩ ⟨τ', v⟩ hpq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
    subst h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
    have hm' : (u : ℝ) = v + m := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) ?_
      linarith
    have hend : ∀ w : I, w = 0 ∨ w = 1 → G (τ, w) = μ 1 := fun w hw => by
      show (F (τ, w) : M) = μ 1
      rcases hw with rfl | rfl <;> simp
    rcases eq_or_ne u v with rfl | huv
    · rfl
    have hm0 : m ≠ 0 := fun e0 => huv (Subtype.ext (by simpa [e0] using hm'))
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · have h1' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [hend u (Or.inl (Subtype.ext (by show (u : ℝ) = 0; linarith [u.2.1, v.2.2]))),
        hend v (Or.inr (Subtype.ext (by show (v : ℝ) = 1; linarith [u.2.1, v.2.2])))]
    · have h1' : (1 : ℝ) ≤ m := by exact_mod_cast hgt
      rw [hend u (Or.inr (Subtype.ext (by show (u : ℝ) = 1; linarith [v.2.1, u.2.2]))),
        hend v (Or.inl (Subtype.ext (by show (v : ℝ) = 0; linarith [v.2.1, u.2.2])))]
  have hq : IsQuotientMap e :=
    e.continuous.isClosedMap.isQuotientMap e.continuous hsurj
  have hlift : ∀ p, hq.lift G (fun _ _ h => hG _ _ h) (e p) = G p :=
    DFunLike.congr_fun (hq.lift_comp G fun _ _ h => hG _ _ h)
  refine ⟨⟨⟨hq.lift G (fun _ _ h => hG _ _ h), fun θ => ?_, fun θ => ?_⟩, fun τ θ => ?_⟩⟩
  · obtain ⟨⟨τ, s⟩, hs⟩ := hsurj (0, θ)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    refine (hlift (0, s)).trans ?_
    show (F (0, s) : M) = _
    rw [F.apply_zero]
    exact hη s
  · obtain ⟨⟨τ, s⟩, hs⟩ := hsurj (1, θ)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    refine (hlift (1, s)).trans ?_
    show (F (1, s) : M) = _
    rw [F.apply_one]
    rfl
  · obtain ⟨p, hp⟩ := hsurj (τ, θ)
    show hq.lift G (fun _ _ h => hG _ _ h) (τ, θ) ∈ A
    rw [← hp, hlift]
    exact (F p).2

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} (hI : ∀ t a, T.ideal t a)
variable (S : CompleteStructure (Interior T)) {x₀ : Interior T}
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

include hI in
/-- **An essential curve on a cusp torus has non-trivial holonomy.** -/
theorem holonomy_ne_one_of_essential (hvol : S.volume < ⊤)
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map incl x₀))) {h : T.Cusp}
    (hfix : ∀ (y : M) (c : Path.Homotopic.Quotient (x₀ : M) y), y ∈ T.cuspTorus h →
      ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ η : Path y y, (∀ u, η u ∈ T.cuspTorus h) →
        ∀ A : SL(2, ℂ), (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
            ρ (conjugateLoop c η) →
          (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = w ∨ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w = -w)
    {μ : C(Circle, M)} (hμ : ∀ θ, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, l θ ∈ T.cuspTorus h)
    (d : Path.Homotopic.Quotient (x₀ : M) (μ 1)) :
    ρ (conjugateLoop d (circlePath μ)) ≠ 1 := by
  intro hone
  let η : Path (⟨μ 1, hμ 1⟩ : T.cuspTorus h) ⟨μ 1, hμ 1⟩ :=
    { toFun := fun s => ⟨circlePath μ s, hμ _⟩
      continuous_toFun := (circlePath μ).continuous.subtype_mk _
      source' := Subtype.ext (circlePath μ).source
      target' := Subtype.ext (circlePath μ).target }
  exact hess ⟨μ 1, homotopicWith_const_of_circlePath hμ η (fun _ => rfl)
    (homotopic_refl_of_holonomy_eq_one hI S ρ hvol hρ hfix η d hone)⟩

end SpineCalculus.Peripheral

end
