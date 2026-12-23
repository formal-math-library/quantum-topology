import Canon.Bridge.Proofs.ReshetikhinTuraev.TorusBundle.NecklaceValue
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Lemmas.TensorCat.LowRank.GaloisSymmetry
import Canon.Lemmas.TorusBundle.Exponent
import Canon.Lemmas.TorusBundle.Rademacher
import Canon.Lemmas.TorusBundle.Reduction
import Canon.NumberTheory.ModularForms.RademacherPsi
import Canon.TensorCat.ModularLift.Proofs

/-!
# The number of a torus bundle as a function of its monodromy

A modular category with a square root of its dimension gives a function on the modular group
that is the Reshetikhin–Turaev number of every necklace at its monodromy and that depends on a
matrix only through Rademacher's invariant and the conjugacy classes of its reductions: the
linear lift of the modular representation has a congruence kernel.

## Main results

* `Canon.exists_congruenceLift`: the lift.
* `Canon.exists_monodromyValue`: the function.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped MatrixGroups

universe w v u

namespace Canon

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (C : Type u) [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsModularCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]

/-- A modular category with a square root `D` of its dimension has a linear lift of the modular
representation with the normalised S-matrix and twists at the generators, whose traces depend only
on the conjugacy classes of the reductions. -/
theorem exists_congruenceLift [DecidableEq (SimpleClass C)] {D : k}
    (hD : D ^ 2 = sphericalDim k C) :
    ∃ (γ : k) (ρ : SL(2, ℤ) →* GL (SimpleClass C) k),
      γ ^ 3 * D = gaussSum k C ∧
      (ρ ModularGroup.S : Matrix (SimpleClass C) (SimpleClass C) k) = D⁻¹ • sMatrixDual k C ∧
      (ρ ModularGroup.T : Matrix (SimpleClass C) (SimpleClass C) k) =
        Matrix.diagonal (fun s => twistScalar k s.rep / γ) ∧
      ∀ A B : SL(2, ℤ),
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) →
        (ρ A : Matrix (SimpleClass C) (SimpleClass C) k).trace =
          (ρ B : Matrix (SimpleClass C) (SimpleClass C) k).trace := by
  have := simple_unit k (C := C)
  let θ : 𝟭 C ≅ 𝟭 C := TensorCat.otherTwist C
  have hrib : TensorCat.IsRibbon θ := TensorCat.isRibbon_otherTwist C
  have hmod : TensorCat.IsModular k θ := TensorCat.isModular_of_otherModular k
  let : Fintype (TensorCat.SimpleClass C) := ‹Fintype (SimpleClass C)›
  let : DecidableEq (TensorCat.SimpleClass C) := ‹DecidableEq (SimpleClass C)›
  have htwist : ∀ s : SimpleClass C,
      TensorCat.twistScalar k θ (TensorCat.otherSimpleClassEquiv s).out = twistScalar k s.rep :=
    fun s => (TensorCat.otherTwistScalar_eq k hrib s.rep).symm
  have hdim : ∀ s : SimpleClass C,
      TensorCat.ribbonScalarDim k θ (TensorCat.otherSimpleClassEquiv s).out = qdim k s.rep :=
    fun s => (TensorCat.qdim_eq_ribbonScalarDim k hrib s.rep).symm
  have hS := IsModularCategory.isUnit_sMatrix (k := k) (C := C)
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix hS (by rw [← hD, h0]; simp)
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (gaussSum k C / D) (by norm_num : 0 < 3)
  have hγD : γ ^ 3 * D = gaussSum k C := by rw [hγ, div_mul_cancel₀ _ hD0]
  obtain ⟨ρ, hρ, hρS, hρT⟩ := hmod.exists_lift_div k (D := D) (γ := γ)
    (by
      rw [hD, sphericalDim, ← TensorCat.otherSimpleClassEquiv.sum_comp]
      exact Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => by rw [hdim])
    (by
      rw [hγD, gaussSum, ← TensorCat.otherSimpleClassEquiv.sum_comp]
      exact Finset.sum_congr (Finset.ext fun _ => by simp) fun s _ => by
        rw [hdim, htwist, mul_comm])
  refine ⟨γ, ρ, hγD, ?_, ?_, fun A B h => ?_⟩
  · refine hρS.trans (congrArg (D⁻¹ • ·) (funext fun a => funext fun b => ?_))
    exact (TensorCat.otherHopfLinkScalar_eq k hrib _ _).symm
  · exact hρT.trans (congrArg Matrix.diagonal (funext fun s => congrArg (· / γ) (htwist s)))
  · obtain ⟨-, -, ⟨hfin, -⟩, -, hker, -⟩ :=
      (TensorCat.lift_modularRep_congruence_proved θ hmod).2 ρ hρ
    refine ModularGroup.trace_eq_of_isConj_map ρ
      (mul_ne_zero two_ne_zero hfin.orderOf_pos.ne')
      ((ModularGroup.Gamma_le_Gamma_of_dvd (dvd_mul_left _ 2)).trans hker) (h _ ?_)
    have := hfin.orderOf_pos
    omega

open Classical in
/-- **The number of a torus bundle as a function of its monodromy:** it is the number of every
necklace at the monodromy, and it is equal on matrices with equal invariants of Rademacher whose
reductions are conjugate. -/
theorem exists_monodromyValue {D : k} (hD : D ^ 2 = sphericalDim k C) :
    ∃ F : SL(2, ℤ) → k,
      (∀ (L : SpatialFramedLink) (m : ℕ) (a : Fin (2 * (m + 1)) → ℤ) (ε δ : ℤ)
        (e : Fin (2 * (m + 1) + 1) ≃ Fin L.numComponents),
        L.IsNecklaceModel a ε δ e → ε * ε = 1 → δ * δ = 1 →
        Matrix.IsChainRegular (Fin.tail (a : Fin (2 * m + 1 + 1) → ℤ)) →
        2 < |Matrix.trace (necklaceWord a : Matrix (Fin 2) (Fin 2) ℤ)| →
        Modular.linkValue k C D L = F (necklaceWord a)) ∧
      ∀ A B : SL(2, ℤ),
        Matrix.SpecialLinearGroup.rademacherPsi A = Matrix.SpecialLinearGroup.rademacherPsi B →
        (∀ n : ℕ, 2 ≤ n →
          IsConj (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) A)
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) B)) →
        F A = F B := by
  obtain ⟨γ, ρ, hγ, hρS, hρT, htrace⟩ := exists_congruenceLift k C hD
  refine ⟨fun g => γ ^ (Matrix.SpecialLinearGroup.rademacherPsi g).num *
    (ρ g : Matrix (SimpleClass C) (SimpleClass C) k).trace, ?_, fun A B hΨ hAB => ?_⟩
  · intro L m a ε δ e hL hε hδ ha htr
    rw [hL.linkValue_eq hε hδ hD hγ hρS hρT]
    rw [Matrix.trace_fin_two] at htr
    have hΨ : ((((∑ i, a i) - 3 * ((necklaceLinking (a : Fin (2 * m + 1 + 1) → ℤ) ε).map
        (Int.cast : ℤ → ℝ)).signature : ℤ) : ℚ)) =
          Matrix.SpecialLinearGroup.rademacherPsi (necklaceWord a) := by
      obtain ⟨hc, he⟩ :=
        necklace_exponent (a : Fin (2 * m + 1 + 1) → ℤ) ha hε (g := necklaceWord a) rfl htr
      refine he.trans ?_
      rw [_root_.TorusBundle.rademacherPsi_eq_rademacherPhi,
        Matrix.SpecialLinearGroup.rademacherPhi, if_neg hc]
      push_cast
      rfl
    show _ = γ ^ (Matrix.SpecialLinearGroup.rademacherPsi (necklaceWord a)).num * _
    rw [← hΨ, Rat.num_intCast]
  · show γ ^ _ * _ = γ ^ _ * _
    rw [hΨ, htrace A B hAB]

end Canon

end
