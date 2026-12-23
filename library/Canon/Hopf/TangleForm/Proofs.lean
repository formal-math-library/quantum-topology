/-
Lyubashenko's link invariant for the modules of a 3-modular Hopf algebra is the Hennings
invariant: proof.
-/
import Canon.Hopf.TangleForm.Statements
import Canon.Lemmas.Diagram.BottomTangleScan
import Canon.Lemmas.Diagram.SlicedChainScan
import Canon.Lemmas.Hennings.BasePoints
import Canon.Lemmas.Hennings.ClosureBracket
import Canon.Lemmas.Hopf.DualCoeff
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.ThreeModular
import Canon.Lemmas.Hopf.TwistElement
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.ScanSumWord

/-!
# Lyubashenko's link invariant and the Hennings invariant: proof

The state sum of a diagram of a bottom tangle in a module of the Hopf algebra is contracted along
the strands of the diagram (`Hopf.tangleForm_eq_sum_prod`); the words in the Hopf algebra that
appear are, up to the antipode, those of the Hennings algorithm on the closure of the diagram
(`Hennings.closureBracket.sum_closure_eq`); and a multilinear form on the dual of the algebra is
determined by its values on the matrix coefficients of the modules
(`Hopf.multilinearMap_ext_dualCoeff`).
-/

open TensorProduct Diagram Diagram.Sliced

namespace Hopf

/-- Lyubashenko's link invariant for the modules of a 3-modular Hopf algebra is the Hennings
invariant, up to the sign of the braiding.

Route: the source computes in the category of modules with the graphical rules of Hennings, Kauffman
and Radford, sliding the elements of the R-matrices to a base point of each component, and reads the
contribution of a component from the pairing of its Section 3.8.1. The departure: the rules are
replaced by a contraction of the state sum piece by piece from the top of the diagram
(`Hopf.tangleForm_eq_sum_prod`, over the scan of the diagram, `Diagram.Sliced.chainInv_scan` and
`Diagram.Sliced.IsBottomTangle.exists_paths_of_scan`), and the words of the Hennings algorithm on
the closure are the antipodes of its words (`Hennings.closureBracket.sum_closure_eq`, through the
bracket of Kauffman and Radford, `Hennings.closureBracket.sum_eq_bracket`); the Hennings scalar is
the sum of that algorithm because its conditions hold: a 3-modular Hopf algebra is a ribbon Hopf
algebra with balancing element `κ` (`Hopf.IsUniversalRMatrix.isRibbonElement_of_isPivotalElem`), it
is unimodular (`Hopf.isUnimodular_iff_isLeftIntegralOn_mul_comm`), and the ends `2 j + 1` are base
points of the closure (`Hennings.closureBracket.isBasePoints_closure`); the pairing of Section 3.8.1
is the evaluation of a multilinear form on the dual of the algebra, which is determined by its
values on the matrix coefficients of the modules (`Hopf.multilinearMap_ext_dualCoeff`,
`Hopf.sumProdEval_apply`); and the form `σ ∘ S` on the words of the contraction is the form
`σ ∘ S⁻¹` that this evaluation produces, since a left integral is a multiple
(`Hopf.IsLeftIntegralOn.exists_eq_smul`) of the one that Theorem 3.7.3 gives for a 3-modular Hopf
algebra (`Hopf.IsThreeModular.exists_leftIntegral`), which satisfies `σ (x y) = σ (y S² x)`: so `σ`
is an invariant element of the coend, as the value asks, fixed by its antipode
(`Hopf.IsThreeModular.leftIntegralOn_comp_dualBraidedAntipode`), and it is invariant under the
square of the antipode. The balancing element is group-like, hence a unit
(`Hopf.IsPivotalElem.isUnit`). -/
theorem isLyubashenkoValue_iff_closureBracket_proved
    (k : Type*) [Field k] (A : Type*) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
    (R : A ⊗[k] A) (κ : A) (hA : IsThreeModular k R κ)
    (σ : A →ₗ[k] k) (hσ : IsLeftIntegralOn k σ)
    {ι : Type*} [Fintype ι] (s t : ι → A) (hst : ∑ j, s j ⊗ₜ[k] t j = R)
    (T : List (List Diagram.Elementary)) (m : ℕ) (hT : Diagram.Sliced.IsBottomTangle T m) :
    ∃ G : Aˣ, (G : A) = κ ∧ ∀ z : k,
      IsLyubashenkoValue k R κ σ T m z ↔ z = Hennings.closureBracket σ G s t T m := by
  classical
  -- the balancing element is group-like, hence a unit
  obtain ⟨G, hG⟩ := hA.toIsPivotalElem.isUnit
  refine ⟨G, hG, fun z => ?_⟩
  -- a left integral is a multiple of the one of the 3-modular structure: it is an invariant
  -- element of the coend, and `σ ∘ S² = σ`
  have hinv : ∀ x y : A,
      σ (x * y) = σ (y * HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) := by
    obtain ⟨σ', h1, h2, h3⟩ := hA.exists_leftIntegral
    have h0 : σ' ≠ 0 := by
      rintro rfl
      exact h3 (by simp)
    obtain ⟨c, rfl⟩ := IsLeftIntegralOn.exists_eq_smul (k := k) h1 h0 hσ
    intro x y
    simp [h2 x y]
  have hlam : ∀ x : A, σ (HopfAlgebra.antipode k (HopfAlgebra.antipode k x)) = σ x := by
    intro x
    have h4 := hinv x 1
    rw [mul_one, one_mul] at h4
    exact h4.symm
  rw [Hennings.closureBracket]
  have hR := hA.toIsUniversalRMatrix
  have hκ := hA.toIsPivotalElem
  have hSbij : Function.Bijective (HopfAlgebra.antipode k (A := A)) := hκ.antipode_bijective
  subst hG
  -- the legs of `R` and of its inverse
  have hRi : Ring.inverse R = (HopfAlgebra.antipode k).rTensor A R := by
    let u : (A ⊗[k] A)ˣ := ⟨R, (HopfAlgebra.antipode k).rTensor A R, hR.mul_antipode_rTensor,
      hR.antipode_rTensor_mul⟩
    exact Ring.inverse_unit u
  have hRinv : Ring.inverse R = ∑ j, HopfAlgebra.antipode k (s j) ⊗ₜ[k] t j := by
    rw [hRi, ← hst, map_sum]
    simp
  -- the scan of the diagram
  have hscan := chainInv_scan T (2 * m) hT.1
  obtain ⟨path, back, arcs', hloops, hM, hF2, hperm, hpath⟩ :=
    hT.exists_paths_of_scan hscan.1 hscan.2
  -- the data of the Hennings algorithm: a 3-modular Hopf algebra is a unimodular ribbon Hopf
  -- algebra with balancing element `G`, and the ends `2 j + 1` are base points
  have hrib : ∃ v : A, IsRibbonElement k (∑ j, s j ⊗ₜ[k] t j) v ∧
      (G : A) = balancingElement k (∑ j, s j ⊗ₜ[k] t j) v := by
    rw [hst]
    exact ⟨_, hR.isRibbonElement_of_isPivotalElem hκ hA.sq_mul_antipode,
      (hR.balancingElement_drinfeldElement_mul_antipode hκ).symm⟩
  have hU : IsUnimodular k A := by
    obtain ⟨τ, hτ, hc, hne⟩ := hA.exists_leftIntegral
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      exact hne (by rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero])
    exact (isUnimodular_iff_isLeftIntegralOn_mul_comm hτ hτ0).mpr hc
  rw [Hennings.closureBracket.sliced,
    if_pos ⟨inferInstance, hrib, hU, hσ, Hennings.closureBracket.isBasePoints_closure hT⟩,
    Hennings.closureBracket.sum_closure_eq T m path (Diagram.Sliced.scan T).2.2 hM hpath
      σ G hκ s t]
  -- the multilinear form
  let Sinv : A → A := Function.surjInv hSbij.2
  have hSinv : ∀ x, HopfAlgebra.antipode k (Sinv x) = x := Function.surjInv_eq hSbij.2
  let y : (Fin (Diagram.Sliced.scan T).2.2 → ι) → Fin m → A := fun f j =>
    Sinv (evWord k (G : A) (legAt s f) (legAt t f)
      (legAt (fun j => HopfAlgebra.antipode k (s j)) f) (legAt t f) (path j))
  have key : ∀ (n : ℕ) (ρ : A →ₐ[k] Matrix (Fin n) (Fin n) k) (a b : Fin m → Fin n),
      tangleForm ρ R (G : A) T ((List.finRange m).flatMap fun j => [(false, a j), (true, b j)]) =
        sumProdEval y fun j => dualCoeff ρ (a j) (b j) := by
    intro n ρ a b
    rw [sumProdEval_apply]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        have hrows := eq_nil_of_isBottomTangle_zero hT
        have hscan : (Diagram.Sliced.scan T).2.2 = 0 := by
          unfold Diagram.Sliced.scan
          rw [scanFrom_of_forall_eq_nil T hrows]
        simp only [List.finRange_zero, List.flatMap_nil]
        rw [tangleForm_of_forall_eq_nil ρ R _ T hrows]
        simp [hscan]
      · subst hn
        exact (a ⟨0, hm⟩).elim0
    · rw [tangleForm_eq_sum_prod ρ R (G : A) s t (fun j => HopfAlgebra.antipode k (s j)) t
        hst.symm hRinv T m hT.1 path back arcs' hloops hF2 hperm hn a b]
      refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
      simp [dualCoeff, y, hSinv]
  have hval : (sumProdEval y fun _ => σ) =
      ∑ f : Fin (Diagram.Sliced.scan T).2.2 → ι, ∏ j : Fin m,
        (σ ∘ₗ HopfAlgebra.antipode k) (evWord k (G : A) (legAt s f) (legAt t f)
          (legAt (fun j => HopfAlgebra.antipode k (s j)) f) (legAt t f) (path j)) := by
    rw [sumProdEval_apply]
    refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun j _ => ?_
    rw [LinearMap.comp_apply, ← hlam (y f j)]
    simp [y, hSinv]
  constructor
  · rintro ⟨-, -, -, -, Ψ, hΨ, rfl⟩
    have h1 : Ψ = sumProdEval y :=
      multilinearMap_ext_dualCoeff hSbij Ψ _ fun n ρ a b => by rw [← hΨ, key]
    rw [h1, hval]
  · intro hz
    exact ⟨hA, hinv, hA.leftIntegralOn_comp_dualBraidedAntipode hσ, hT, sumProdEval y, key,
      by rw [hz, hval]⟩

end Hopf
