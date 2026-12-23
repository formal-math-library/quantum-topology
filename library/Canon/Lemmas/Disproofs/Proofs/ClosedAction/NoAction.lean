/-
The mapping class group of a closed surface of genus two does not act on the moduli space of flat
SU(2) connections of odd degree.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Vertex.Proofs.ReferenceTwists
import Canon.Lemmas.QuantisationTheory.ModuliPush.Moves
import Canon.Lemmas.Disproofs.Proofs.ClosedAction.Realisation
import Canon.QuantumRep.SUn.Representation.Proofs.ModuliKernelValue

/-!
# The closed mapping class group and the moduli space of odd degree

A class fixing the puncture acts on the moduli space of flat `SU(n)` connections with central
holonomy round the puncture.  The classes over the identity of the closed surface are pushes of the
puncture, and for `d ≠ 0` they act by translations, so a class of the closed surface acts only up
to those.  For `(g, n, d) = (2, 2, 1)` no choice of a translation for each class gives an action.

The hyperelliptic class `H` is central.  A class over it inverts each generator up to a conjugation
and a sign, and commutes with the action of every twist.  The trace of a twisted generator at a
point where it does not vanish shows that the signs at the first circles of both handles are
trivial, by the twists on these circles, and that they differ, by the twist on the curve that joins
the two handles.

Route: hand-built from the realisation in `Realisation` and the centre of the mapping class group.

## Main results

* `Disproofs.ClosedAction.exists_apply_of_hyperelliptic`: classes over a hyperelliptic one.
* `Disproofs.ClosedAction.not_exists_action`: there is no action.
-/

open FlatConnection Surface
open Surface.PunctureMarking (centre_mem_center freeToExtension freeToExtension_word pairIndex)
open QuantisationTheory.HyperellipticKernel QuantisationTheory.ModuliPush
open FloerTheory.AbsoluteGrading QuantumRep.SUn
open Surface.Johnson (wordStabilizer)
open scoped Manifold ContDiff

noncomputable section

namespace Disproofs.ClosedAction

/-! ### Traces at a point -/

section Trace

variable (ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 (1 : ZMod 2)))

/-- The trace of the value of an element at a point of odd degree. -/
def traceAt (y : SurfaceGroupExtension 2) : ℂ :=
  Matrix.trace (PresentedGroup.toGroup ρ.2.1 y).1

/-- Powers of the central generator change the trace by signs. -/
theorem traceAt_mul_zpow (y : SurfaceGroupExtension 2) (m : ℤ) :
    traceAt ρ (y * SurfaceGroupExtension.centre 2 ^ m) = (-1) ^ m * traceAt ρ y := by
  have hJ : PresentedGroup.toGroup ρ.2.1 (SurfaceGroupExtension.centre 2) = sign 1 :=
    (PresentedGroup.toGroup.of ρ.2.1).trans ρ.2.2
  have h2 : sign 1 ^ 2 = 1 := by
    rw [sq, ← sign_add, show (1 : ZMod 2) + 1 = 0 from rfl, sign_zero]
  rw [traceAt, map_mul, map_zpow, hJ]
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [zpow_mul, zpow_ofNat, h2, one_zpow, mul_one, (even_two_mul k).neg_one_zpow, one_mul]
    rfl
  · rw [zpow_add_one, zpow_mul, zpow_ofNat, h2, one_zpow, one_mul,
      (odd_two_mul_add_one k).neg_one_zpow, Submonoid.coe_mul, coe_sign_one]
    simp [traceAt]

/-- Inverse elements have equal traces. -/
theorem traceAt_inv (y : SurfaceGroupExtension 2) : traceAt ρ y⁻¹ = traceAt ρ y := by
  rw [traceAt, traceAt, map_inv]
  generalize PresentedGroup.toGroup ρ.2.1 y = M
  have hd := (Matrix.mem_specialUnitaryGroup_iff.1 M.2).2
  have h : (M⁻¹).1 = M.1.adjugate := by
    have h1 : M.1 * (M⁻¹).1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    rw [← Matrix.inv_eq_right_inv h1, Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  rw [h, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

/-- Conjugate elements have equal traces. -/
theorem traceAt_conj (c y : SurfaceGroupExtension 2) : traceAt ρ (c * y * c⁻¹) = traceAt ρ y :=
  (trace_eq_of_isConj ρ (isConj_iff.2 ⟨c, rfl⟩)).symm

variable {ρ} in
/-- Automorphisms that commute on the moduli space commute in traces. -/
theorem traceAt_apply_comm {α β : SurfaceGroupExtension.centreAut 2}
    (h : ∀ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • β • x = β • α • x)
    (y : SurfaceGroupExtension 2) :
    traceAt ρ ((α : MulAut (SurfaceGroupExtension 2)) ((β : MulAut (SurfaceGroupExtension 2)) y)) =
      traceAt ρ ((β : MulAut (SurfaceGroupExtension 2))
        ((α : MulAut (SurfaceGroupExtension 2)) y)) := by
  have h1 : (α * β * (β * α)⁻¹) • (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 (1 : ZMod 2)) =
      Quotient.mk'' ρ := by
    rw [mul_smul, mul_smul, h, ← mul_smul, ← mul_smul, mul_inv_cancel, one_smul]
  have h2 := trace_apply_of_smul_eq h1 ((β : MulAut (SurfaceGroupExtension 2))
    ((α : MulAut (SurfaceGroupExtension 2)) y))
  rw [← MulAut.mul_apply, ← Subgroup.coe_mul, ← MulAut.mul_apply, ← Subgroup.coe_mul,
    mul_assoc (α * β * _), inv_mul_cancel_right] at h2
  exact h2

end Trace

/-! ### The hyperelliptic class -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (Sg : ClosedOriented S 2) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2}

/-- Every class fixing the puncture over a hyperelliptic class inverts the handles, up to powers
of the central generator. -/
theorem exists_apply_of_hyperelliptic {H : Mod Sg.orientation (∅ : Set S)}
    (hH : IsHyperellipticInvolution Sg H) {φ : Mod Sg.orientation ({p} : Set S)}
    (hφ : ForgetsTo φ H) {α : SurfaceGroupExtension.centreAut 2}
    (hα : Mod.InducesExtensionAut Sg μ φ α) :
    ∃ C : SurfaceGroupExtension 2, ∀ i, ∃ e : ℤ,
      (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i)) =
        C * invertedWord i * C⁻¹ * SurfaceGroupExtension.centre 2 ^ e := by
  have : PathConnectedSpace S := Sg.isOfType.pathConnectedSpace
  obtain ⟨τ, hτ, hinv⟩ := exists_invertsSystemAt_of_isHyperellipticInvolution Sg hH
  have hfix : ∀ x : SpecialUnitaryModuli 2 2 (0 : ZMod 2), α • x = x := by
    obtain ⟨f, f₀, hf, rfl, hfH⟩ := id hφ
    have hiso := Mod.mk_eq_mk_iff.1 (hfH.trans hτ.symm)
    rw [hf] at hiso
    obtain ⟨K⟩ := hiso.homotopic
    exact smul_moduli_eq_self_of_induces hα
      (invertsSystemAt_of_homotopy K (PathConnectedSpace.somePath _ _) (hinv _))
  rcases conj_or_invertedWord_of_fixes le_rfl le_rfl hfix with h | ⟨-, -, c, hc⟩
  · have h2 := ((Sg.center_mod.2 (Or.inr rfl)).2 H hH).1
    rw [eq_one_of_forgetsTo_of_conj Sg le_rfl hφ hα h, orderOf_one] at h2
    norm_num at h2
  · obtain ⟨C, rfl⟩ := surjective_toSurfaceGroup 2 c
    refine ⟨C, fun i => ?_⟩
    have hk : (C * invertedWord i * C⁻¹)⁻¹ *
        (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i)) ∈
          (SurfaceGroupExtension.toSurfaceGroup 2).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_inv, hc, inv_mul_cancel]
    obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 (ker_toSurfaceGroup_le_zpowers 2 hk)
    exact ⟨e, by rw [he, mul_inv_cancel_left]⟩

/-! ### The two twists -/

section Twist

variable {α β : SurfaceGroupExtension.centreAut 2} {C D : SurfaceGroupExtension 2}
  {e : Fin 2 × Fin 2 → ℤ} {m : ℤ}

/-- The value of an automorphism at a word, from the values at the generators. -/
theorem apply_freeToExtension
    (hα : ∀ i, (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i)) =
      C * invertedWord i * C⁻¹ * SurfaceGroupExtension.centre 2 ^ e i)
    (w : FreeGroup (Fin 2 × Fin 2)) :
    (α : MulAut (SurfaceGroupExtension 2)) (freeToExtension 2 w) =
      C * FreeGroup.lift invertedWord w * C⁻¹ * SurfaceGroupExtension.centre 2 ^
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (e i)) w).toAdd := by
  have hJ : ∀ (k : ℤ) y, SurfaceGroupExtension.centre 2 ^ k * y =
      y * SurfaceGroupExtension.centre 2 ^ k := fun k y =>
    (Subgroup.mem_center_iff.1 (zpow_mem (centre_mem_center 2) k) y).symm
  let F : FreeGroup (Fin 2 × Fin 2) →* SurfaceGroupExtension 2 :=
    { toFun := fun w => C * FreeGroup.lift invertedWord w * C⁻¹ * SurfaceGroupExtension.centre 2 ^
        (FreeGroup.lift (fun i => Multiplicative.ofAdd (e i)) w).toAdd
      map_one' := by simp
      map_mul' := fun v w => by
        rw [map_mul, map_mul, toAdd_mul, zpow_add, mul_assoc (C * _ * C⁻¹) _ (_ * _ * _ * _),
          hJ _ (_ * _ * _ * _)]
        group }
  refine DFunLike.congr_fun (f := (α : MulAut (SurfaceGroupExtension 2)).toMonoidHom.comp
    (freeToExtension 2)) (g := F) (FreeGroup.ext_hom _ _ fun i => ?_) w
  simp [F, freeToExtension, hα]

/-- An automorphism at a conjugate times a power of the central generator. -/
theorem traceAt_apply_mul_zpow
    (ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 (1 : ZMod 2)))
    (α : SurfaceGroupExtension.centreAut 2) (c y : SurfaceGroupExtension 2) (m : ℤ) :
    traceAt ρ ((α : MulAut (SurfaceGroupExtension 2))
      (c * y * c⁻¹ * SurfaceGroupExtension.centre 2 ^ m)) =
        (-1) ^ m * traceAt ρ ((α : MulAut (SurfaceGroupExtension 2)) y) := by
  rw [map_mul, map_zpow, show (α : MulAut (SurfaceGroupExtension 2))
    (SurfaceGroupExtension.centre 2) = SurfaceGroupExtension.centre 2 from α.2, traceAt_mul_zpow,
    map_mul, map_mul, map_inv, traceAt_conj]

/-- An automorphism at a conjugate of an inverse. -/
theorem traceAt_apply_conj_inv
    (ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 (1 : ZMod 2)))
    (α : SurfaceGroupExtension.centreAut 2) (c y : SurfaceGroupExtension 2) :
    traceAt ρ ((α : MulAut (SurfaceGroupExtension 2)) (c * y⁻¹ * c⁻¹)) =
      traceAt ρ ((α : MulAut (SurfaceGroupExtension 2)) y) := by
  rw [map_mul, map_mul, map_inv, map_inv, traceAt_conj, traceAt_inv]

/-- If the twist on a circle commutes with the inversion, the sign at the circle is trivial. -/
theorem even_of_circle (h : ∀ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • β • x = β • α • x)
    (hα : ∀ i, (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i)) =
      C * invertedWord i * C⁻¹ * SurfaceGroupExtension.centre 2 ^ e i) (i : Fin 2)
    (hβ : (β : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some (i, 1))) =
      D * freeToExtension 2 (.of (i, 1) * .of (i, 0)) * D⁻¹ *
        SurfaceGroupExtension.centre 2 ^ m) : Even (e (i, 0)) := by
  obtain ⟨ρ, hρ⟩ := exists_trace_ne_zero (freeToExtension 2 (.of (i, 1) * .of (i, 0)))
  obtain ⟨u, hu⟩ : ∃ u : SurfaceGroupExtension 2, ∀ k, invertedWord (i, k) =
      u * (PresentedGroup.of (some (i, k)))⁻¹ * u⁻¹ := ⟨if (i : ℕ) = 0 then
        PresentedGroup.of (some (i, 1)) * PresentedGroup.of (some (i, 0)) else
        PresentedGroup.of (some (i, 0)) * PresentedGroup.of (some (i, 1)), fun k => rfl⟩
  have h1 := traceAt_apply_comm (ρ := ρ) h (PresentedGroup.of (some (i, 1)))
  have h2 : traceAt ρ (FreeGroup.lift invertedWord (.of (i, 1) * .of (i, 0))) =
      traceAt ρ (freeToExtension 2 (.of (i, 1) * .of (i, 0))) := by
    rw [← traceAt_inv, ← traceAt_conj ρ (PresentedGroup.of (some (i, 1)) * u⁻¹)]
    congr 1
    simp only [map_mul, FreeGroup.lift_apply_of, hu, freeToExtension]
    group
  rw [hβ, traceAt_apply_mul_zpow, apply_freeToExtension hα, traceAt_mul_zpow, traceAt_conj, h2, hα,
    traceAt_apply_mul_zpow, hu, traceAt_apply_conj_inv, hβ, traceAt_mul_zpow, traceAt_conj] at h1
  by_contra hodd
  have hneg : (-1 : ℂ) ≠ 0 := by norm_num
  rw [map_mul, toAdd_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, toAdd_ofAdd,
    toAdd_ofAdd, zpow_add₀ hneg, (Int.not_even_iff_odd.1 hodd).neg_one_zpow] at h1
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero m hneg) (zpow_ne_zero (e (i, 1)) hneg)) hρ ?_
  change _ * traceAt ρ _ = 0
  linear_combination (-1 / 2 : ℂ) * h1

/-- The identity behind the twist of the two sides. -/
theorem sides_identity {G : Type*} [Group G] {a b c d J : G} (hJ : ∀ y, J * y = y * J)
    (h : a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹ * d⁻¹) = J) :
    b * a * b⁻¹ * (b * a)⁻¹ * (b * a * a⁻¹ * (b * a)⁻¹)⁻¹ * (b * a * b⁻¹ * (b * a)⁻¹)⁻¹ *
        (c * d * c⁻¹ * (c * d)⁻¹) * (b * a * b⁻¹ * (b * a)⁻¹) =
      b * a * (b * a⁻¹ * b⁻¹ * c * b)⁻¹ * (b * a)⁻¹ * J := by
  have h1 : c * d * c⁻¹ * d⁻¹ = b * a * b⁻¹ * a⁻¹ * J := by rw [← h]; group
  calc _ = b * a * b⁻¹ * a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹ * d⁻¹) *
      (c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹) := by group
    _ = b * a * b⁻¹ * a * b * a⁻¹ * b⁻¹ * (b * a * b⁻¹ * a⁻¹) *
      (J * (c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹)) := by rw [h1]; group
    _ = _ := by rw [hJ]; group

/-- The word to which the twist of the two sides sends the second generator. -/
def sidesImage : FreeGroup (Fin 2 × Fin 2) :=
  .of (0, 1) * (.of (0, 0))⁻¹ * (.of (0, 1))⁻¹ * .of (1, 0) * .of (0, 1)

/-- The inverted handles at that word. -/
theorem lift_invertedWord_sidesImage : FreeGroup.lift invertedWord sidesImage =
    PresentedGroup.of (some (0, 1)) * PresentedGroup.of (some (0, 0)) *
      (freeToExtension 2 sidesImage)⁻¹ *
      (PresentedGroup.of (some (0, 1)) * PresentedGroup.of (some (0, 0)))⁻¹ *
        SurfaceGroupExtension.centre 2 ^ (1 : ℤ) := by
  have h := freeToExtension_word 2
  simp only [surfaceWord, List.finRange_succ, List.finRange_zero, FreeGroup.lift_mk,
    freeToExtension] at h
  rw [zpow_one]
  convert sides_identity (a := PresentedGroup.of (some (0, 0)))
    (b := PresentedGroup.of (some (0, 1))) (c := PresentedGroup.of (some (1, 0)))
    (d := PresentedGroup.of (some (1, 1))) (J := SurfaceGroupExtension.centre 2)
    (fun y => (Subgroup.mem_center_iff.1 (centre_mem_center 2) y).symm)
    (by rw [← h]; simp [mul_assoc]) using 1
  · simp [sidesImage, invertedWord]
  · simp only [sidesImage, map_mul, map_inv, freeToExtension, FreeGroup.lift_apply_of]

/-- If the twist of the two sides commutes with the inversion, the signs at the two circles
differ. -/
theorem odd_of_sides (h : ∀ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • β • x = β • α • x)
    (hα : ∀ i, (α : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some i)) =
      C * invertedWord i * C⁻¹ * SurfaceGroupExtension.centre 2 ^ e i)
    (hβ : (β : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some (0, 1))) =
      D * freeToExtension 2 sidesImage * D⁻¹ * SurfaceGroupExtension.centre 2 ^ m) :
    Odd (e (1, 0) - e (0, 0)) := by
  obtain ⟨ρ, hρ⟩ := exists_trace_ne_zero (freeToExtension 2 sidesImage)
  have h1 := traceAt_apply_comm (ρ := ρ) h (PresentedGroup.of (some (0, 1)))
  have hE : (FreeGroup.lift (fun i => Multiplicative.ofAdd (e i)) sidesImage).toAdd =
      e (1, 0) - e (0, 0) + e (0, 1) := by
    simp only [sidesImage, map_mul, map_inv, FreeGroup.lift_apply_of, toAdd_mul, toAdd_inv,
      toAdd_ofAdd]
    ring
  have hu : invertedWord (0, 1) = PresentedGroup.of (some (0, 1)) *
      PresentedGroup.of (some (0, 0)) * (PresentedGroup.of (some (0, 1)))⁻¹ *
        (PresentedGroup.of (some (0, 1)) * PresentedGroup.of (some ((0 : Fin 2), 0)))⁻¹ := rfl
  rw [hβ, traceAt_apply_mul_zpow, apply_freeToExtension hα, traceAt_mul_zpow, traceAt_conj,
    lift_invertedWord_sidesImage, traceAt_mul_zpow, traceAt_conj, traceAt_inv, hE, hα,
    traceAt_apply_mul_zpow, hu, traceAt_apply_conj_inv, hβ, traceAt_mul_zpow, traceAt_conj] at h1
  by_contra hodd
  have hneg : (-1 : ℂ) ≠ 0 := by norm_num
  rw [zpow_add₀ hneg, (Int.not_odd_iff_even.1 hodd).neg_one_zpow] at h1
  refine mul_ne_zero (mul_ne_zero (zpow_ne_zero m hneg) (zpow_ne_zero (e (0, 1)) hneg)) hρ ?_
  change _ * traceAt ρ _ = 0
  linear_combination (-1 / 2 : ℂ) * h1

end Twist

/-- **The mapping class group of a closed surface of genus two does not act on the moduli space of
flat `SU(2)` connections of odd degree** so that every class acts as some class fixing the puncture
over it. -/
theorem not_exists_action {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (Sg : ClosedOriented S 2) {p : S} {q : ({p}ᶜ : Set S)}
    (μ : PuncturedExtension p q ≃* SurfaceGroupExtension 2) :
    ¬ ∃ a : Mod Sg.orientation (∅ : Set S) →*
        Equiv.Perm (SpecialUnitaryModuli 2 2 (1 : ZMod 2)),
      ∀ φ₀, ∃ (φ : Mod Sg.orientation ({p} : Set S)) (α : SurfaceGroupExtension.centreAut 2),
        ForgetsTo φ φ₀ ∧ Mod.InducesExtensionAut Sg μ φ α ∧ ∀ x, a φ₀ x = α • x := by
  rintro ⟨a, ha⟩
  obtain ⟨⟨H, hH⟩, hgen⟩ := Sg.center_mod.2 (Or.inr rfl)
  have hcen : H ∈ Subgroup.center (Mod Sg.orientation (∅ : Set S)) := by
    rw [(hgen H hH).2]
    exact Subgroup.mem_zpowers H
  obtain ⟨φ, α, hφ, hα, hαM⟩ := ha H
  obtain ⟨C, hC⟩ := exists_apply_of_hyperelliptic Sg hH hφ hα
  choose e he using hC
  -- every word automorphism is induced by an automorphism that commutes with the inversion
  have key : ∀ (b : wordStabilizer 2) (i : Fin 2) (w : FreeGroup (Fin 2 × Fin 2)),
      FreeGroup.freeGroupCongr (pairIndex 2) (b.1 (.of (.inr i))) = w →
        ∃ (β : SurfaceGroupExtension.centreAut 2) (D : SurfaceGroupExtension 2) (m : ℤ),
          (∀ x : SpecialUnitaryModuli 2 2 (1 : ZMod 2), α • β • x = β • α • x) ∧
            (β : MulAut (SurfaceGroupExtension 2)) (PresentedGroup.of (some (i, 1))) =
              D * freeToExtension 2 w * D⁻¹ * SurfaceGroupExtension.centre 2 ^ m := by
    rintro b i _ rfl
    obtain ⟨φ₀, hφ₀⟩ := exists_mod_forall_induces le_rfl Sg μ b
    obtain ⟨ψ, β, hψ, hβ, hβM⟩ := ha φ₀
    obtain ⟨D, hD⟩ := hφ₀ ψ hψ β hβ
    obtain ⟨m, hm⟩ := hD (.of (.inr i))
    refine ⟨β, D, m, fun x => ?_, ?_⟩
    · rw [← hαM, ← hβM, ← hβM, ← hαM, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul,
        ← map_mul, Subgroup.mem_center_iff.1 hcen]
    · simpa [toExtension, freeToExtension, pairIndex] using hm
  have heven : ∀ i, Even (e (i, 0)) := fun i => by
    obtain ⟨β, D, m, hcomm, hβ⟩ := key (circleTwist i) i (.of (i, 1) * .of (i, 0)) (by
      simp [circleTwistImages, Surface.Johnson.genA, Surface.Johnson.genB, pairIndex])
    exact even_of_circle hcomm he i hβ
  obtain ⟨β, D, m, hcomm, hβ⟩ := key sidesTwistTwo 0 sidesImage (by decide +kernel)
  exact Int.not_even_iff_odd.2 (odd_of_sides hcomm he hβ) ((heven 1).sub (heven 0))

end Disproofs.ClosedAction

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
