/-
Slides over caps from slides over cups.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidReflection
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeReflection
import Canon.Lemmas.FloerLinks.Webster.Moves.SlideFrames
import Canon.Lemmas.FloerLinks.Webster.Moves.TorFlip

/-!
# Slides over caps

A cap is its cup turned upside down and `B_τ` is `B_τ⁻¹` turned upside down. Turning upside down
exchanges the two factors of a product and of the higher `Tor`, so a slide over a cup at the moved
row, by the inverse permutation, is a slide over a cap.

## Main results

* `FloerLinks.Webster.isSlidingCap_of_isSlidingCup`: caps from cups.
* `FloerLinks.Webster.hasSlidingArcs_of_isSlidingCup`: the slides of all arcs from those of
  cups.
-/

noncomputable section

namespace FloerLinks.Webster

universe u v

open CategoryTheory MulOpposite RightGradedModuleCat.GradedBimodule
open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ}

section Generic

variable {R : Type v} [CommRing R] {A B E : Type u} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  [Ring E] [Algebra R E] {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra ℬ]
  {ℰ : ℤ → Submodule R E} {sA : A → A} {sB : B → B} {sE : E → E}
  {G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ}
  {G' : RightGradedModuleCat.GradedBimodule ℬ 𝒜 ℤ}
  {H : RightGradedModuleCat.GradedBimodule ℬ ℰ ℤ}
  {H' : RightGradedModuleCat.GradedBimodule ℰ ℬ ℤ}
  {P : RightGradedModuleCat.GradedBimodule 𝒜 ℰ ℤ}
  {P' : RightGradedModuleCat.GradedBimodule ℰ 𝒜 ℤ}

/-- A product without higher `Tor`, isomorphic to `P`, reflects to one isomorphic to the
reflection of `P`. -/
theorem slide_of_isReflection (hG : IsReflection sA sB G G') (hH : IsReflection sB sE H H')
    (hP : IsReflection sA sE P P') (hA : ∀ a, sA (sA a) = a) (hB : ∀ b, sB (sB b) = b)
    (hE : ∀ c, sE (sE c) = c) (hmul : ∀ b b', sB (b * b') = sB b' * sB b)
    (hadd : ∀ b b', sB (b + b') = sB b + sB b') (hT : IsTorAcyclic B G.carrier H.carrier)
    (hI : Nonempty (prodBimodule G H ≅ P)) :
    IsTorAcyclic B H'.carrier G'.carrier ∧ Nonempty (prodBimodule H' G' ≅ P') := by
  refine ⟨?_, (hG.prod hH hA hB hE).nonempty_iso hP hA hE hI⟩
  obtain ⟨eG, hG⟩ := hG
  obtain ⟨eH, hH⟩ := hH
  let φ : B ≃+* Bᵐᵒᵖ :=
    { toFun := fun a => op (sB a)
      invFun := fun b => sB b.unop
      left_inv := hB
      right_inv := fun b => unop_injective (hB b.unop)
      map_mul' := fun a a' => (congrArg op (hmul a a')).trans (op_mul _ _)
      map_add' := fun a a' => (congrArg op (hadd a a')).trans (op_add _ _) }
  exact IsTorAcyclic.of_antiEquiv φ eG (fun a m => hG.2.1 a m) eH (fun a x => hH.1 a x) hT

end Generic

/-- A slide read for equal rows and blocks. -/
theorem slide_castBimodule {n m : ℕ} {Λ₀ Λ₁ : Fin n → I → ℕ} {L M : Fin m → I → ℕ}
    {ν N N' : Multiset I} (e : Λ₁ = Λ₀) (hN : N' = N)
    (G : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₁ ν) (grading C Q D L N') ℤ)
    (B : ∀ P, RightGradedModuleCat.GradedBimodule (grading C Q D L P) (grading C Q D M P) ℤ)
    (R : RightGradedModuleCat.GradedBimodule (grading C Q D Λ₀ ν) (grading C Q D M N) ℤ)
    [∀ P, GradedAlgebra (grading C Q D L P)]
    (hT : IsTorAcyclic (TensorProductAlgebra Q L N') G.carrier (B N').carrier)
    (hI : Nonempty (prodBimodule G (B N') ≅ castBimodule e.symm rfl rfl hN.symm R)) :
    IsTorAcyclic (TensorProductAlgebra Q L N) (castBimodule e rfl rfl hN G).carrier
        (B N).carrier ∧
      Nonempty (prodBimodule (castBimodule e rfl rfl hN G) (B N) ≅ R) := by
  subst e hN
  exact ⟨hT, hI⟩

variable [Fintype I] [DecidableEq I] [NeZero D] [Fact (IsParameterPolynomials C Q)] {w : List I}
  {l : ℕ}

/-- The slide over a cup, for the moved row read as `lam`. -/
theorem isSlidingCup_cast {lam lam' : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)}
    {ρ : Equiv.Perm (Fin (l + 2))} (er : lam' ∘ ⇑ρ⁻¹ = lam)
    (hS : IsSlidingCup C Q w D lam' j' j ρ) (e : lam ∘ gapSkip j = lam' ∘ gapSkip j')
    (hμ : lam j.castSucc = lam' j'.castSucc) (ν : Multiset I) :
    let G := castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
      (cupBimodule C Q D w lam' j' ν)
    let B := castBimodule rfl rfl er rfl
      (braidingGradedBimodule C D Q lam' ρ (ν + capContent C w lam j))
    IsTorAcyclic (TensorProductAlgebra Q lam' (ν + capContent C w lam j)) G.carrier B.carrier ∧
      Nonempty (prodBimodule G B ≅ cupBimodule C Q D w lam j ν) := by
  subst er
  obtain ⟨hT, hI⟩ := hS e.symm hμ.symm ν
  exact slide_castBimodule e.symm (congrArg (fun μ => ν + content C w μ) hμ.symm) _
    (fun P => braidingGradedBimodule C D Q lam' ρ P) _ hT hI

/-- **Caps from cups**: a slide over a cup of the moved row, by the inverse permutation, is a
slide over a cap. -/
theorem isSlidingCap_of_isSlidingCup {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)}
    {τ ρ : Equiv.Perm (Fin (l + 2))} (hρ : ρ = τ⁻¹)
    (hS : IsSlidingCup C Q w D (lam ∘ ⇑τ⁻¹) j' j ρ) : IsSlidingCap C Q w D lam j j' τ := by
  intro e hμ ν
  have er : (lam ∘ ⇑τ⁻¹) ∘ ⇑ρ⁻¹ = lam := funext fun a => by simp [hρ]
  obtain ⟨hT, hI⟩ := isSlidingCup_cast er hS e hμ ν
  have hinv : ∀ {n : ℕ} (ls : Fin n → I → ℕ) {P : Multiset I}
      (a : TensorProductAlgebra Q ls P),
      TensorProductAlgebra.flip Q ls (TensorProductAlgebra.flip Q ls a) = a :=
    fun ls _ a => TensorProductAlgebra.flip_flip Q ls a
  -- the reflection of `B_τ`
  obtain ⟨eX, hX⟩ := isReflection_braiding (C := C) (Q := Q) (D := D) lam hρ er
    (ν + capContent C w lam j)
  exact slide_of_isReflection
    (isReflection_castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
      (isReflection_cup_cap (C := C) (Q := Q) (D := D) w (lam ∘ ⇑τ⁻¹) j' ν))
    ⟨eX.symm, hX.symm (hinv _) (hinv _)⟩
    (isReflection_cup_cap (C := C) (Q := Q) (D := D) w lam j ν) (hinv _) (hinv _) (hinv _)
    (fun b b' => TensorProductAlgebra.flip_mul Q _ b b') (fun b b' => map_add _ b b') hT hI

/-- **The slides of all arcs from those of cups.** -/
theorem hasSlidingArcs_of_isSlidingCup
    (h : ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)) (i₁ i₂ : Fin (l + 2 - 1)),
      ((i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
        (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) →
      lam j.succ = dualWeight C w (lam j.castSucc) →
      IsSlidingCup C Q w D lam j j' (crossingPerm i₂ * crossingPerm i₁)) :
    HasSlidingArcs C Q w D := by
  intro l lam j j' i₁ i₂ hij hlab
  refine ⟨h lam j j' i₁ i₂ hij hlab, fun hj => ?_⟩
  have hτ := movesGap_crossingPerm hij
  have h₁ : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j := by omega
  refine isSlidingCap_of_isSlidingCup (ρ := crossingPerm i₁ * crossingPerm i₂) ?_
    (h _ j' j i₂ i₁ (.inr ⟨by omega, by omega, by omega⟩) ?_)
  · rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  · rw [Function.comp_apply, Function.comp_apply, ← hτ.second, ← hτ.first,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hlab

/-- **The slides of all arcs** from the single steps and the two ends. -/
theorem hasSlidingArcs_of_steps (hprod : HasReducedProducts k Q) (hstep : HasSlideSteps C Q w D)
    (hend : HasEndAcyclicity C Q w D) : HasSlidingArcs C Q w D :=
  hasSlidingArcs_of_isSlidingCup fun _ _ _ _ _ hij hlab =>
    isSlidingCup_of_steps hprod hstep hend hij hlab

end FloerLinks.Webster

end
