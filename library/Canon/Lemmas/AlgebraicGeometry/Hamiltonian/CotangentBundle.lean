/-
The cotangent bundle of a smooth group is a Hamiltonian algebra.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentExistence
import Canon.RingTheory.HopfAlgebra.Radical

/-!
# Existence of the cotangent bundle

The two actions on `ℂ[G] ⊗ Sym 𝔤` commute and fix each other's comoment maps, so together with
the canonical bracket they make `T*G` a Hamiltonian algebra.

## Main results

* `HamiltonianAlgebra.exists_isCotangent_of_smooth`, `HamiltonianAlgebra.exists_isCotangent`:
  `T*G` exists and is of finite type.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra RightComodule

namespace HamiltonianAlgebra

open ComplexAlgebraicGroup

/-- **The cotangent bundle of a smooth group is an affine Hamiltonian scheme of finite type.** -/
theorem exists_isCotangent_of_smooth (G : ComplexAlgebraicGroup) [Algebra.Smooth ℂ G.functions] :
    ∃ T, HamiltonianAlgebra.IsCotangent (G := G) T ∧ Algebra.FiniteType ℂ T.carrier := by
  obtain ⟨P, hbb, hfb, hff⟩ := exists_cotangentPoisson G
  obtain ⟨r, hrb, hrf, hrμ⟩ := exists_rightAction hbb hfb hff
  obtain ⟨l, hlb, hlf, hlμ, hlinv⟩ := exists_leftAction hbb hfb hff r hrb hrf hrμ
  have hcomm : ∀ g g', (l.act g).comp (r.act g') = (r.act g').comp (l.act g) := fun g g' ↦ by
    refine AlgHom.ext_of_adjoin_eq_top adjoin_cotangentFunctions ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · simp only [AlgHom.comp_apply, hrb, hlb]
      rw [← AlgHom.comp_apply (leftShift _), ← rightShift_comp_leftShift, AlgHom.comp_apply]
    · simp only [AlgHom.comp_apply, hrf, hlf]
  have hrinv : ∀ g η, l.act g (r.comoment η) = r.comoment η := fun g η ↦ by
    rw [hrμ, map_neg, hlf]
  let T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)) :=
    { carrier := G.CotangentFunctions
      poisson := P
      action := fun i ↦ match i with
        | .inl _ => l
        | .inr _ => r
      act_comm := fun i j hij ↦ match i, j, hij with
        | .inl _, .inr _, _ => fun g g' x ↦ DFunLike.congr_fun (hcomm g g') x
        | .inr _, .inl _, _ => fun g g' x ↦ (DFunLike.congr_fun (hcomm g' g) x).symm
        | .inl _, .inl _, h => absurd rfl h
        | .inr _, .inr _, h => absurd rfl h
      act_comoment := fun i j hij ↦ match i, j, hij with
        | .inl _, .inr _, _ => hrinv
        | .inr _, .inl _, _ => hlinv
        | .inl _, .inl _, h => absurd rfl h
        | .inr _, .inr _, h => absurd rfl h }
  refine ⟨T, ⟨AlgEquiv.refl, ?_⟩, finiteType_cotangentFunctions G⟩
  exact
    { bracket_base := hbb
      bracket_fibre_base := hfb
      bracket_fibre := hff
      act_left_base := hlb
      act_left_fibre := hlf
      act_right_base := hrb
      act_right_fibre := hrf
      comoment_left := hlμ
      comoment_right := hrμ }

/-- The cotangent bundle of a reductive group is an affine Hamiltonian scheme of finite type. -/
theorem exists_isCotangent (G : ComplexAlgebraicGroup)
    (hG : HopfAlgebra.IsReductive ℂ G.functions) :
    ∃ T, HamiltonianAlgebra.IsCotangent (G := G) T ∧ Algebra.FiniteType ℂ T.carrier :=
  haveI := hG.1
  exists_isCotangent_of_smooth G

end HamiltonianAlgebra
