/-
Tests for `Hopf.RibbonWeakQuasiHopf` and `Hopf.quasiQuantumDim`.
-/
import Canon.Hopf.QuasiQuantumDim
import Canon.Hopf.QuasiRibbon.Sanity
import Canon.Hopf.WeakAntipode.Sanity
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.SemionDrinfeld
import Canon.Lemmas.Hopf.SweedlerRep
import Canon.Lemmas.Hopf.TruncatedUnits
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Reassociator.Sanity
import Canon.RingTheory.HopfAlgebra.QuasiHopf.Sanity
import Canon.RingTheory.HopfAlgebra.Ribbon.Star
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.HopfAlgebra.Convolution

namespace Hopf

open TensorProduct HopfAlgebra

universe u v w

section General

variable {k : Type u} {H : Type v} {V : Type w} [Field k] [Ring H] [Algebra k H]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The antipode of a ribbon weak quasi-Hopf algebra is an antipode of the underlying weak
quasi-Hopf algebra. -/
theorem RibbonWeakQuasiHopf.isWeakQuasiAntipode (G : RibbonWeakQuasiHopf k H) :
    IsWeakQuasiAntipode (G.comul : H →ₗ[k] H ⊗[k] H) G.counit.toLinearMap G.assoc G.assocInv
      G.antipode G.alpha G.beta :=
  ⟨G.antipode_bijective, G.antipode_mul, G.antipode_alpha, G.antipode_beta, G.antipode_assoc,
    G.antipode_assocInv⟩

/-- The ribbon element of a ribbon weak quasi-Hopf algebra is a ribbon element for its
coproduct, counit, antipode, quasi-inverse of the associator and universal R-element. -/
theorem RibbonWeakQuasiHopf.isQuasiRibbonElement (G : RibbonWeakQuasiHopf k H) :
    IsQuasiRibbonElement (G.comul : H →ₗ[k] H ⊗[k] H) G.counit.toLinearMap G.antipode G.alpha
      G.beta G.assocInv G.rMatrix G.rMatrixInv (G.ribbon : H) :=
  ⟨G.ribbon_central, G.ribbon_sq, G.antipode_ribbon, G.counit_ribbon, G.comul_ribbon⟩

/-- The antipode preserves the unit. -/
theorem RibbonWeakQuasiHopf.antipode_one (G : RibbonWeakQuasiHopf k H) : G.antipode 1 = 1 :=
  G.isWeakQuasiAntipode.map_one

/-- The inverse of the ribbon element is fixed by the antipode. -/
theorem RibbonWeakQuasiHopf.antipode_ribbon_inv (G : RibbonWeakQuasiHopf k H) :
    G.antipode (↑G.ribbon⁻¹ : H) = ↑G.ribbon⁻¹ := by
  have h : G.antipode (↑G.ribbon⁻¹ : H) * (G.ribbon : H) = 1 := by
    rw [← G.antipode_ribbon, ← G.antipode_mul, Units.mul_inv, G.antipode_one]
  exact Units.eq_inv_of_mul_eq_one_right h

/-- The inverse of the ribbon element is central. -/
theorem RibbonWeakQuasiHopf.ribbon_inv_central (G : RibbonWeakQuasiHopf k H) (x : H) :
    (↑G.ribbon⁻¹ : H) * x = x * ↑G.ribbon⁻¹ := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, G.ribbon_central, mul_assoc, Units.mul_inv,
    mul_one]

/-- When the coproduct preserves the unit, the associator and the universal R-element are
invertible, with inverses their quasi-inverses: the structure is that of a ribbon quasi-Hopf
algebra. -/
theorem RibbonWeakQuasiHopf.mul_eq_one_of_comul_one (G : RibbonWeakQuasiHopf k H)
    (h : G.comul 1 = 1) :
    G.assoc * G.assocInv = 1 ∧ G.assocInv * G.assoc = 1 ∧ G.rMatrix * G.rMatrixInv = 1 ∧
      G.rMatrixInv * G.rMatrix = 1 := by
  obtain ⟨h1, h2⟩ := NonUnitalAlgHom.Sanity.mul_eq_one_of_comul_one G.isReassociator h
  have e : ∀ x y : (H ⊗[k] H) ⊗[k] H, TensorProduct.assoc k H H H x *
      TensorProduct.assoc k H H H y = 1 → x * y = 1 := fun x y hxy =>
    (Algebra.TensorProduct.assoc k k k H H H).injective
      ((map_mul (Algebra.TensorProduct.assoc k k k H H H) x y).trans (hxy.trans (map_one _).symm))
  refine ⟨e _ _ h1, e _ _ h2, ?_, ?_⟩
  · rw [G.rMatrix_mul_rMatrixInv, h, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]
  · rw [G.rMatrixInv_mul_rMatrix, h]

/-- The coproduct of the unit is a projector which is a unit for the coproducts of all
elements: `Δ(e) Δ(e) = Δ(e)` and `Δ(e) Δ(ξ) = Δ(ξ) = Δ(ξ) Δ(e)`. -/
theorem RibbonWeakQuasiHopf.comul_one_mul (G : RibbonWeakQuasiHopf k H) (ξ : H) :
    G.comul 1 * G.comul 1 = G.comul 1 ∧ G.comul 1 * G.comul ξ = G.comul ξ ∧
      G.comul ξ * G.comul 1 = G.comul ξ := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← map_mul] <;> simp

/-- A quasi-inverse `R⁻¹` of the universal R-element which is normalised by `R⁻¹ R R⁻¹ = R⁻¹`
is determined by the coproduct of the unit and `R`. -/
theorem RibbonWeakQuasiHopf.rMatrixInv_eq_of_mul_mul (G G' : RibbonWeakQuasiHopf k H)
    (hΔ : G'.comul 1 = G.comul 1) (hR : G'.rMatrix = G.rMatrix)
    (h : G.rMatrixInv * G.rMatrix * G.rMatrixInv = G.rMatrixInv)
    (h' : G'.rMatrixInv * G'.rMatrix * G'.rMatrixInv = G'.rMatrixInv) :
    G.rMatrixInv = G'.rMatrixInv :=
  calc G.rMatrixInv = G.rMatrixInv * G.rMatrix * G.rMatrixInv := h.symm
    _ = G'.rMatrixInv * G.rMatrix * G.rMatrixInv := by
      rw [G.rMatrixInv_mul_rMatrix, ← hΔ, ← G'.rMatrixInv_mul_rMatrix, hR]
    _ = G'.rMatrixInv * (G.rMatrix * G.rMatrixInv) := mul_assoc _ _ _
    _ = G'.rMatrixInv * (G'.rMatrix * G'.rMatrixInv) := by
      rw [G.rMatrix_mul_rMatrixInv, ← hΔ, ← G'.rMatrix_mul_rMatrixInv]
    _ = G'.rMatrixInv := by rw [← mul_assoc, h']

/-- An element `v ⊗ v` with `v` central commutes with every element of `H ⊗ H`. -/
private theorem tmul_self_mul_comm {v : H} (hv : ∀ x : H, v * x = x * v) (x : H ⊗[k] H) :
    v ⊗ₜ[k] v * x = x * v ⊗ₜ[k] v := by
  induction x with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hv, hv]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

/-- The quasi-inverse of the universal R-element may be normalised: replacing `R⁻¹` by
`R⁻¹ R R⁻¹` and keeping all other data gives again a ribbon weak quasi-Hopf algebra, and the
new quasi-inverse `N` satisfies `N R N = N`. -/
theorem RibbonWeakQuasiHopf.exists_rMatrixInv_mul_mul (G : RibbonWeakQuasiHopf k H) :
    ∃ G' : RibbonWeakQuasiHopf k H, G'.comul = G.comul ∧ G'.counit = G.counit ∧
      G'.assoc = G.assoc ∧ G'.assocInv = G.assocInv ∧ G'.antipode = G.antipode ∧
      G'.alpha = G.alpha ∧ G'.beta = G.beta ∧ G'.rMatrix = G.rMatrix ∧ G'.ribbon = G.ribbon ∧
      G'.rMatrixInv = G.rMatrixInv * G.rMatrix * G.rMatrixInv ∧
      G'.rMatrixInv * G'.rMatrix * G'.rMatrixInv = G'.rMatrixInv := by
  have hc : ∀ x y : H ⊗[k] H, TensorProduct.comm k H H (x * y) =
      TensorProduct.comm k H H x * TensorProduct.comm k H H y :=
    fun x y => map_mul (Algebra.TensorProduct.comm k H H) x y
  have hP := (G.comul_one_mul 1).1
  refine ⟨{ G with
    rMatrixInv := G.rMatrixInv * G.rMatrix * G.rMatrixInv
    rMatrix_mul_rMatrixInv := ?_
    rMatrixInv_mul_rMatrix := ?_
    comul_ribbon := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [← mul_assoc, ← mul_assoc, G.rMatrix_mul_rMatrixInv, mul_assoc, G.rMatrix_mul_rMatrixInv,
      ← hc, hP]
  · rw [mul_assoc, G.rMatrixInv_mul_rMatrix, hP]
  · have hN : G.rMatrixInv * G.rMatrix * G.rMatrixInv = G.comul 1 * G.rMatrixInv := by
      rw [G.rMatrixInv_mul_rMatrix]
    have hcN : TensorProduct.comm k H H (G.rMatrixInv * G.rMatrix * G.rMatrixInv) =
        TensorProduct.comm k H H G.rMatrixInv * G.comul 1 := by
      rw [mul_assoc, G.rMatrix_mul_rMatrixInv, hc, TensorProduct.comm_comm]
    rw [hcN, hN]
    calc G.comul ↑G.ribbon = G.comul 1 * G.comul ↑G.ribbon * G.comul 1 := by
          rw [(G.comul_one_mul _).2.1, (G.comul_one_mul _).2.2]
      _ = G.comul 1 * G.rMatrixInv * (TensorProduct.comm k H H G.rMatrixInv * G.comul 1) *
          (G.ribbon : H) ⊗ₜ[k] (G.ribbon : H) := by
        rw [G.comul_ribbon]
        simp only [mul_assoc]
        rw [tmul_self_mul_comm G.ribbon_central]
  · show G.rMatrixInv * G.rMatrix * G.rMatrixInv * G.rMatrix *
      (G.rMatrixInv * G.rMatrix * G.rMatrixInv) = G.rMatrixInv * G.rMatrix * G.rMatrixInv
    rw [mul_assoc (G.rMatrixInv * G.rMatrix) G.rMatrixInv G.rMatrix, G.rMatrixInv_mul_rMatrix,
      hP, ← mul_assoc, hP]

/-- The quasi-inverse `ϕ` of the associator is determined by the coproduct, the counit and the
associator: its normalisation `ϕ φ ϕ = ϕ` leaves no choice. -/
theorem RibbonWeakQuasiHopf.assocInv_eq (G G' : RibbonWeakQuasiHopf k H)
    (hΔ : G'.comul = G.comul) (hε : G'.counit = G.counit) (hφ : G'.assoc = G.assoc) :
    G.assocInv = G'.assocInv := by
  have hm : ∀ x y : (H ⊗[k] H) ⊗[k] H, TensorProduct.assoc k H H H (x * y) =
      TensorProduct.assoc k H H H x * TensorProduct.assoc k H H H y :=
    fun x y => map_mul (Algebra.TensorProduct.assoc k k k H H H) x y
  have h' := G'.isReassociator
  rw [hΔ, hε, hφ] at h'
  refine (TensorProduct.assoc k H H H).injective
    (NonUnitalAlgHom.Sanity.quasiInv_eq_of_mul_mul G.isReassociator h' ?_ ?_)
  · rw [← hm, ← hm, G.assocInv_mul_assoc_mul]
  · rw [← hm, ← hm, ← hφ, G'.assocInv_mul_assoc_mul]

/-- The element `u S(u)`, for the Drinfel'd element `u`, is central. -/
theorem RibbonWeakQuasiHopf.drinfeld_mul_antipode_central (G : RibbonWeakQuasiHopf k H)
    (x : H) :
    quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix *
        G.antipode (quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix) * x =
      x * (quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix *
        G.antipode (quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix)) := by
  rw [← G.ribbon_sq, mul_assoc, G.ribbon_central x, ← mul_assoc, G.ribbon_central x, mul_assoc]

/-- `R₁₂ (Δ ⊗ id)(x) = (Δ' ⊗ id)(x) R₁₂` for every `x` in `H ⊗ H`, where `Δ'` is `Δ` followed
by the flip. -/
theorem RibbonWeakQuasiHopf.rMatrix_mul_rTensor_comul (G : RibbonWeakQuasiHopf k H)
    (x : H ⊗[k] H) :
    G.rMatrix ⊗ₜ[k] (1 : H) * (G.comul : H →ₗ[k] H ⊗[k] H).rTensor H x =
      swapFirst k H ((G.comul : H →ₗ[k] H ⊗[k] H).rTensor H x) * G.rMatrix ⊗ₜ[k] (1 : H) := by
  induction x with
  | zero => simp
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, swapFirst,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      AlgHom.id_apply, mul_one]
    exact congrArg (· ⊗ₜ[k] b) (G.comul_flip_mul_rMatrix a).symm
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]

/-- The quasi-Yang–Baxter equation
`R₁₂ φ₃₁₂ R₁₃ ϕ₁₃₂ R₂₃ φ = φ₃₂₁ R₂₃ ϕ₂₃₁ R₁₃ φ₂₁₃ R₁₂` holds in a ribbon weak quasi-Hopf
algebra. -/
theorem RibbonWeakQuasiHopf.quasi_yang_baxter (G : RibbonWeakQuasiHopf k H) :
    G.rMatrix ⊗ₜ[k] (1 : H) *
      (swapLast k H (swapFirst k H G.assoc) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) G.rMatrix *
        swapLast k H G.assocInv *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) G.rMatrix * G.assoc) =
    swapFirst k H (swapLast k H (swapFirst k H G.assoc)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) G.rMatrix *
        swapFirst k H (swapLast k H G.assocInv) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) G.rMatrix * swapFirst k H G.assoc * G.rMatrix ⊗ₜ[k] (1 : H) := by
  have h1 : ∀ x : H ⊗[k] H, swapFirst k H (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) x := fun x => by
    induction x with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ x : H ⊗[k] H, swapFirst k H (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H) (AlgHom.id k H) x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H) x := fun x => by
    induction x with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← G.hexagon_fst, G.rMatrix_mul_rTensor_comul, G.hexagon_fst, map_mul, map_mul, map_mul,
    map_mul, h1, h2]

/-- The pentagon of (7.4) holds for the associator of a ribbon weak quasi-Hopf algebra, in the
fourfold tensor power bracketed to the right:
`(id ⊗ id ⊗ Δ)(φ) (Δ ⊗ id ⊗ id)(φ) = (e ⊗ φ) (id ⊗ Δ ⊗ id)(φ) (φ ⊗ e)`. -/
theorem RibbonWeakQuasiHopf.pentagon (G : RibbonWeakQuasiHopf k H) :
    ((G.comul : H →ₗ[k] H ⊗[k] H).lTensor H).lTensor H (TensorProduct.assoc k H H H G.assoc) *
        TensorProduct.assoc k H H (H ⊗[k] H)
          ((G.comul : H →ₗ[k] H ⊗[k] H).rTensor (H ⊗[k] H) (TensorProduct.assoc k H H H G.assoc)) =
      (1 : H) ⊗ₜ[k] TensorProduct.assoc k H H H G.assoc *
          (TensorProduct.assoc k H H H).toLinearMap.lTensor H
            (((G.comul : H →ₗ[k] H ⊗[k] H).rTensor H).lTensor H
              (TensorProduct.assoc k H H H G.assoc)) *
        (TensorProduct.assoc k H H H).toLinearMap.lTensor H
          (TensorProduct.assoc k H (H ⊗[k] H) H
            (TensorProduct.assoc k H H H G.assoc ⊗ₜ[k] (1 : H))) :=
  G.isReassociator.pentagon

/-- In the quantum dimension the inverse of the ribbon element, being central, may be moved to
the front: `d = Tr τ(v⁻¹ S(β u) α)`. -/
theorem quasiQuantumDim_eq_trace_inv_mul (G : RibbonWeakQuasiHopf k H)
    (τ : H →ₐ[k] Module.End k V) :
    quasiQuantumDim G τ = LinearMap.trace k V (τ (↑G.ribbon⁻¹ * (G.antipode (G.beta *
      quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix) * G.alpha))) := by
  rw [quasiQuantumDim, ← mul_assoc, G.ribbon_inv_central]

/-- Isomorphic representations have the same quantum dimension. -/
theorem quasiQuantumDim_conj {W : Type w} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (G : RibbonWeakQuasiHopf k H) (τ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W)
    (e : V ≃ₗ[k] W) (h : ∀ x, σ x = e.conj (τ x)) :
    quasiQuantumDim G σ = quasiQuantumDim G τ := by
  rw [quasiQuantumDim, quasiQuantumDim, h, LinearMap.trace_conj']

/-- The quantum dimension of the direct sum of two representations is the sum of their
quantum dimensions. -/
theorem quasiQuantumDim_prod {W : Type w} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (G : RibbonWeakQuasiHopf k H) (τ : H →ₐ[k] Module.End k V) (σ : H →ₐ[k] Module.End k W) :
    quasiQuantumDim G ((LinearMap.prodMapAlgHom k V W).comp (τ.prod σ)) =
      quasiQuantumDim G τ + quasiQuantumDim G σ := by
  simp only [quasiQuantumDim, AlgHom.comp_apply, AlgHom.prod_apply]
  exact LinearMap.trace_prodMap' _ _

/-- On the representation on `kⁿ` in which `x` acts by the scalar `χ x`, for a character `χ`,
the quantum dimension is `n χ(S(β u)) χ(v)⁻¹ χ(α)`. -/
theorem quasiQuantumDim_scalarRep (G : RibbonWeakQuasiHopf k H) (n : ℕ) (χ : H →ₐ[k] k) :
    quasiQuantumDim G (scalarRep n χ) =
      χ (G.antipode (G.beta *
        quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix)) *
        χ ↑G.ribbon⁻¹ * χ G.alpha * n := by
  rw [quasiQuantumDim, trace_scalarRep, map_mul, map_mul]

/-- The algebra of `2 × 2` matrices carries no ribbon weak quasi-Hopf algebra structure: it
has no counit. -/
theorem isEmpty_ribbonWeakQuasiHopf_matrix :
    IsEmpty (RibbonWeakQuasiHopf k (Matrix (Fin 2) (Fin 2) k)) := by
  refine ⟨fun G => ?_⟩
  have h1 : G.counit (Matrix.single 0 1 1) * G.counit (Matrix.single 1 0 1) =
      G.counit (Matrix.single 0 0 1) := by
    rw [← map_mul, Matrix.single_mul_single_same, mul_one]
  have h2 : G.counit (Matrix.single 1 0 1) * G.counit (Matrix.single 0 1 1) =
      G.counit (Matrix.single 1 1 1) := by
    rw [← map_mul, Matrix.single_mul_single_same, mul_one]
  have h3 : G.counit (Matrix.single 0 0 1) * G.counit (Matrix.single 1 1 1) = 0 := by
    rw [← map_mul, Matrix.single_mul_single_of_ne _ _ _ _ (by decide), map_zero]
  have h4 : G.counit (Matrix.single 0 0 1) + G.counit (Matrix.single 1 1 1) = 1 := by
    rw [← map_add, ← map_one G.counit]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.single]
  rw [mul_comm] at h2
  rw [← h2, ← h1] at h3 h4
  have h5 : G.counit (Matrix.single 0 1 1) * G.counit (Matrix.single 1 0 1) = 0 :=
    mul_self_eq_zero.1 h3
  rw [h5, add_zero] at h4
  exact zero_ne_one h4

end General

section Quasi

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H]

/-- The associator of a quasi-bialgebra, moved to the right bracketing, is a re-associator
with its inverse as quasi-inverse. -/
theorem QuasiBialgebra.isReassociator (Q : QuasiBialgebra k H) :
    (Q.comul : H →ₙₐ[k] H ⊗[k] H).IsReassociator Q.counit
      (TensorProduct.assoc k H H H Q.associator.val)
      (TensorProduct.assoc k H H H Q.associator⁻¹.val) := by
  have h := QuasiHopfLink.isQuasiBialgebra_toStruct Q
  have e1 : TensorProduct.assoc k H H H Q.associator.val *
      TensorProduct.assoc k H H H Q.associator⁻¹.val = 1 :=
    (map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _).symm.trans
      (by rw [Units.mul_inv, map_one])
  have e2 : TensorProduct.assoc k H H H Q.associator⁻¹.val *
      TensorProduct.assoc k H H H Q.associator.val = 1 :=
    (map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _).symm.trans
      (by rw [Units.inv_mul, map_one])
  have e3 : (Q.comul : H →ₙₐ[k] H ⊗[k] H) 1 = 1 := map_one Q.comul
  refine ⟨h.counit_left, h.counit_right, fun ξ => ?_, ?_, ?_, ?_, ?_, h.pentagon⟩
  · have h1 := congrArg (· * TensorProduct.assoc k H H H Q.associator.val) (h.comul_comul ξ)
    have h2 : ∀ x : H ⊗[k] (H ⊗[k] H), x * TensorProduct.assoc k H H H Q.associator⁻¹.val *
        TensorProduct.assoc k H H H Q.associator.val = x := fun x => by
      rw [mul_assoc, e2, mul_one]
    exact ((h2 _).symm.trans h1.symm)
  · exact h.assoc_counit.trans e3.symm
  · rw [e1, one_mul]
  · rw [e1]
    simp [Algebra.TensorProduct.one_def, e3]
  · rw [e2]
    simp [Algebra.TensorProduct.one_def, e3]

/-- A quasi-bialgebra with an antipode `(S, α, β)`, an invertible universal R-element and a
ribbon element is a ribbon weak quasi-Hopf algebra, with `Δ(e) = e ⊗ e` and with the inverses of
the associator and of the R-element as their quasi-inverses. -/
noncomputable def RibbonWeakQuasiHopf.ofQuasiBialgebra (Q : QuasiBialgebra k H)
    (S : H →ₗ[k] H) (α β : H)
    (hS : IsWeakQuasiAntipode Q.comul.toLinearMap Q.counit.toLinearMap Q.associator.val
      Q.associator⁻¹.val S α β)
    (R RInv : H ⊗[k] H) (hR₁ : R * RInv = 1) (hR₂ : RInv * R = 1)
    (hR : ∀ ξ : H, TensorProduct.comm k H H (Q.comul ξ) * R = R * Q.comul ξ)
    (h₁ : Q.comul.toLinearMap.rTensor H R =
      swapLast k H (swapFirst k H Q.associator.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R *
        swapLast k H Q.associator⁻¹.val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R * Q.associator.val)
    (h₂ : (TensorProduct.assoc k H H H).symm (Q.comul.toLinearMap.lTensor H R) =
      swapFirst k H (swapLast k H Q.associator⁻¹.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H) R *
        swapFirst k H Q.associator.val * R ⊗ₜ[k] (1 : H) * Q.associator⁻¹.val)
    (v : Hˣ)
    (hv : IsQuasiRibbonElement Q.comul.toLinearMap Q.counit.toLinearMap S α β
      Q.associator⁻¹.val R RInv (v : H)) :
    RibbonWeakQuasiHopf k H where
  comul := Q.comul
  counit := Q.counit
  assoc := Q.associator.val
  assocInv := Q.associator⁻¹.val
  antipode := S
  alpha := α
  beta := β
  rMatrix := R
  rMatrixInv := RInv
  ribbon := v
  isReassociator := Q.isReassociator
  assocInv_mul_assoc_mul := by rw [Units.inv_mul, one_mul]
  antipode_bijective := hS.bijective
  antipode_mul := hS.map_mul
  antipode_alpha := hS.counit_alpha
  antipode_beta := hS.counit_beta
  antipode_assoc := hS.assoc_eq_one
  antipode_assocInv := hS.assocInv_eq_one
  rMatrix_mul_rMatrixInv := by
    rw [hR₁]
    exact ((congrArg (TensorProduct.comm k H H) (map_one Q.comul)).trans
      (by rw [Algebra.TensorProduct.one_def, TensorProduct.comm_tmul])).symm
  rMatrixInv_mul_rMatrix := hR₂.trans (map_one Q.comul).symm
  comul_flip_mul_rMatrix := hR
  hexagon_fst := h₁
  hexagon_snd := h₂
  ribbon_central := hv.central
  ribbon_sq := hv.sq
  antipode_ribbon := hv.antipode_eq
  counit_ribbon := hv.counit_eq
  comul_ribbon := hv.comul_eq

end Quasi

section Hopf

variable {k : Type u} {A : Type v} {V : Type w} [Field k] [Ring A] [HopfAlgebra k A]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- A ribbon Hopf algebra is a ribbon weak quasi-Hopf algebra, with the associator `1`, the
antipode `(S, 1, 1)` and the inverse of the universal R-matrix as its quasi-inverse. -/
noncomputable def RibbonWeakQuasiHopf.ofRibbonHopf {R : A ⊗[k] A} {v : Aˣ}
    (hv : IsRibbonElement k R (v : A)) : RibbonWeakQuasiHopf k A :=
  ofQuasiBialgebra (QuasiBialgebra.ofBialgebra k A) (HopfAlgebra.antipode k) 1 1
    (isWeakQuasiAntipode_hopfAlgebra k A hv.toIsUniversalRMatrix.antipode_bijective)
    R (Ring.inverse R) (Ring.mul_inverse_cancel _ hv.isUnit) (Ring.inverse_mul_cancel _ hv.isUnit)
    (fun ξ => (hv.mul_comul ξ).symm)
    (by
      refine hv.comul_fst.trans ?_
      simp [leg13, leg23, QuasiBialgebra.ofBialgebra])
    (by
      refine hv.comul_snd.trans ?_
      simp [leg13, leg12, QuasiBialgebra.ofBialgebra])
    v ((isQuasiRibbonElement_iff_isRibbonElement hv.toIsUniversalRMatrix _).2 hv)

/-- On a Hopf algebra, a ribbon weak quasi-Hopf algebra structure with the coproduct, the
counit and the antipode of the Hopf algebra, the associator `1` with quasi-inverse `1` and
`α = β = 1` is the structure of a ribbon Hopf algebra: its R-element is a universal R-matrix
and its ribbon element is a ribbon element for it. -/
theorem RibbonWeakQuasiHopf.isRibbonElement (G : RibbonWeakQuasiHopf k A)
    (hΔ : (G.comul : A →ₗ[k] A ⊗[k] A) = Coalgebra.comul)
    (hε : G.counit.toLinearMap = Coalgebra.counit) (hφ : G.assoc = 1) (hϕ : G.assocInv = 1)
    (hS : G.antipode = HopfAlgebra.antipode k) (hα : G.alpha = 1) (hβ : G.beta = 1) :
    IsRibbonElement k G.rMatrix (G.ribbon : A) := by
  have hΔ' : ∀ x, G.comul x = Coalgebra.comul (R := k) x := fun x => LinearMap.congr_fun hΔ x
  have h1 : G.comul 1 = 1 := by rw [hΔ']; exact Bialgebra.comul_one
  obtain ⟨-, -, h3, h4⟩ := G.mul_eq_one_of_comul_one h1
  have hR : IsUniversalRMatrix k G.rMatrix := by
    refine ⟨⟨⟨G.rMatrix, G.rMatrixInv, h3, h4⟩, rfl⟩, fun x => ?_, ?_, ?_⟩
    · rw [← hΔ']
      exact (G.comul_flip_mul_rMatrix x).symm
    · have h := G.hexagon_fst
      rw [hφ, hϕ, hΔ] at h
      simpa [leg13, leg23] using h
    · have h := G.hexagon_snd
      rw [hφ, hϕ, hΔ] at h
      simpa [leg13, leg12] using h
  have hinv : Ring.inverse G.rMatrix = G.rMatrixInv :=
    Ring.inverse_unit ⟨G.rMatrix, G.rMatrixInv, h3, h4⟩
  have hq := G.isQuasiRibbonElement
  rw [hΔ, hε, hS, hα, hβ, hϕ, ← hinv] at hq
  exact (isQuasiRibbonElement_iff_isRibbonElement hR _).1 hq

/-- The ribbon weak quasi-Hopf algebra structures on a Hopf algebra with the coproduct, the
counit and the antipode of the Hopf algebra, the associator `1` with quasi-inverse `1` and
`α = β = 1` are its ribbon Hopf algebra structures: there is one with R-element `R` and ribbon
element `v` exactly when `R` is a universal R-matrix and `v` a ribbon element for it. -/
theorem exists_ribbonWeakQuasiHopf_hopf_iff (R : A ⊗[k] A) (v : Aˣ) :
    (∃ G : RibbonWeakQuasiHopf k A, (G.comul : A →ₗ[k] A ⊗[k] A) = Coalgebra.comul ∧
      G.counit.toLinearMap = Coalgebra.counit ∧ G.assoc = 1 ∧ G.assocInv = 1 ∧
      G.antipode = antipode k ∧ G.alpha = 1 ∧ G.beta = 1 ∧ G.rMatrix = R ∧ G.ribbon = v) ↔
      IsRibbonElement k R (v : A) := by
  constructor
  · rintro ⟨G, hΔ, hε, hφ, hϕ, hS, hα, hβ, rfl, rfl⟩
    exact G.isRibbonElement hΔ hε hφ hϕ hS hα hβ
  · exact fun hv => ⟨RibbonWeakQuasiHopf.ofRibbonHopf hv, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩

/-- In a ribbon Hopf algebra, read as a ribbon weak quasi-Hopf algebra with the associator `1`
and `α = β = 1`, the quantum dimension of a representation `τ` is the trace of `τ(u⁻¹ v)`, for
the Drinfel'd element `u = ∑ S(r²) r¹` and the ribbon element `v`. -/
theorem quasiQuantumDim_hopf (G : RibbonWeakQuasiHopf k A)
    (hΔ : (G.comul : A →ₗ[k] A ⊗[k] A) = Coalgebra.comul)
    (hε : G.counit.toLinearMap = Coalgebra.counit) (hφ : G.assoc = 1) (hϕ : G.assocInv = 1)
    (hS : G.antipode = antipode k) (hα : G.alpha = 1) (hβ : G.beta = 1)
    (τ : A →ₐ[k] Module.End k V) :
    quasiQuantumDim G τ =
      LinearMap.trace k V (τ (Ring.inverse (drinfeldElement k G.rMatrix) * G.ribbon)) := by
  have hv := G.isRibbonElement hΔ hε hφ hϕ hS hα hβ
  obtain ⟨u, hu⟩ := hv.toIsUniversalRMatrix.isUnit_drinfeldElement
  have hsq : (G.ribbon : A) * G.ribbon = u * antipode k (u : A) := by rw [hu]; exact hv.sq
  have h1 : antipode k (u : A) = ↑u⁻¹ * (G.ribbon * G.ribbon) := by
    rw [hsq, Units.inv_mul_cancel_left]
  rw [quasiQuantumDim, hS, hα, hβ, hϕ, quasiDrinfeldElement_antipode, ← hu, Ring.inverse_unit,
    one_mul, mul_one, h1, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- In a ribbon Hopf algebra the quantum dimension of a representation `τ` is the trace of
`τ(S(g))`, where `g = u v⁻¹` is the balancing element: the antipode is applied to the whole
product. -/
theorem quasiQuantumDim_hopf_balancingElement (G : RibbonWeakQuasiHopf k A)
    (hϕ : G.assocInv = 1) (hS : G.antipode = antipode k) (hα : G.alpha = 1) (hβ : G.beta = 1)
    (τ : A →ₐ[k] Module.End k V) :
    quasiQuantumDim G τ =
      LinearMap.trace k V (τ (antipode k (balancingElement k G.rMatrix (G.ribbon : A)))) := by
  have h1 := G.antipode_ribbon_inv
  rw [hS] at h1
  rw [quasiQuantumDim, hS, hα, hβ, hϕ, quasiDrinfeldElement_antipode, balancingElement,
    Ring.inverse_unit, one_mul, mul_one, antipode_mul_antidistrib, h1, G.ribbon_inv_central]

end Hopf

section HopfExamples

variable {k : Type u} [Field k]

/-- Sweedler's four-dimensional Hopf algebra with its triangular structure `R_α` and the
ribbon element `1`: the two-dimensional indecomposable representation `g ↦ diag(1, -1)`,
`x ↦ E₁₂` has quantum dimension `0`, the sign character `g ↦ -1`, `x ↦ 0` has quantum
dimension `-1`, and the counit has quantum dimension `1`. -/
theorem quasiQuantumDim_sweedler {h : k} (hh : 2 * h = 1) (a : k)
    (G : RibbonWeakQuasiHopf k (Sweedler k)) (hϕ : G.assocInv = 1) (hS : G.antipode = antipode k)
    (hα : G.alpha = 1) (hβ : G.beta = 1) (hR : G.rMatrix = Sweedler.rMatrix h a)
    (hv : G.ribbon = 1) :
    quasiQuantumDim G (Sweedler.rep (R := k)) = 0 ∧
      quasiQuantumDim G (scalarRep 1 (Sweedler.signChar (R := k))) = -1 ∧
      quasiQuantumDim G (scalarRep 1 (Bialgebra.counitAlgHom k (Sweedler k))) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [quasiQuantumDim, hS, hα, hβ, hϕ, hR, hv, quasiDrinfeldElement_sweedler hh a, one_mul,
      Sweedler.antipode_g, inv_one, Units.val_one, mul_one, mul_one, Sweedler.trace_rep_g]
  · rw [quasiQuantumDim_scalarRep, hS, hα, hβ, hϕ, hR, hv, quasiDrinfeldElement_sweedler hh a,
      one_mul, Sweedler.antipode_g]
    simp [Sweedler.g]
  · rw [quasiQuantumDim_scalarRep, hS, hα, hβ, hϕ, hR, hv, quasiDrinfeldElement_sweedler hh a,
      one_mul, Sweedler.antipode_g]
    simp [Sweedler.isGroupLikeElem_g.counit_eq_one]

/-- Sweedler's Hopf algebra with `R_α` and the ribbon element `1` is a ribbon weak quasi-Hopf
algebra, with the associator `1` and the antipode `(S, 1, 1)`. -/
theorem exists_ribbonWeakQuasiHopf_sweedler {h : k} (hh : 2 * h = 1) (a : k) :
    ∃ G : RibbonWeakQuasiHopf k (Sweedler k),
      (G.comul : Sweedler k →ₗ[k] Sweedler k ⊗[k] Sweedler k) = Coalgebra.comul ∧
      G.counit.toLinearMap = Coalgebra.counit ∧ G.assoc = 1 ∧ G.assocInv = 1 ∧
      G.antipode = antipode k ∧ G.alpha = 1 ∧ G.beta = 1 ∧ G.rMatrix = Sweedler.rMatrix h a ∧
      G.ribbon = 1 :=
  (exists_ribbonWeakQuasiHopf_hopf_iff _ 1).2 (isRibbonElement_sweedler_one hh a)

/-- In Sweedler's Hopf algebra the group-like `g` is not the ribbon element of any ribbon weak
quasi-Hopf algebra structure when `2 ≠ 0`: it is not central. -/
theorem ribbon_ne_sweedler_g (h2 : (2 : k) ≠ 0) (G : RibbonWeakQuasiHopf k (Sweedler k)) :
    (G.ribbon : Sweedler k) ≠ Sweedler.g := fun hg => by
  have h1 := G.ribbon_central Sweedler.x
  rw [hg, Sweedler.g_mul_x, Sweedler.x_mul_g] at h1
  have h3 : (1 : k) = -1 := by
    have := congrArg Sweedler.coeffGX h1
    simpa using this
  exact h2 (by linear_combination h3)

variable [Invertible (2 : k)] {V : Type w} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The quantum double of the group of order two, on the group algebra of `ℤ/2 × ℤ/2` with
`R = ½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)` and the ribbon element `v = u = ½ (1 + b + a - b a)`,
is a ribbon weak quasi-Hopf algebra in which the quantum dimension of every representation is
its dimension. -/
theorem exists_quasiQuantumDim_toric (v : (MonoidAlgebra k (ℤˣ × ℤˣ))ˣ)
    (hv : (v : MonoidAlgebra k (ℤˣ × ℤˣ)) = (⅟2 : k) • (1 + KleinFour.genB k +
      KleinFour.genA k - KleinFour.genB k * KleinFour.genA k))
    (τ : MonoidAlgebra k (ℤˣ × ℤˣ) →ₐ[k] Module.End k V) :
    ∃ G : RibbonWeakQuasiHopf k (MonoidAlgebra k (ℤˣ × ℤˣ)),
      (G.comul : MonoidAlgebra k (ℤˣ × ℤˣ) →ₗ[k] _) = Coalgebra.comul ∧
      G.counit.toLinearMap = Coalgebra.counit ∧ G.assoc = 1 ∧ G.assocInv = 1 ∧
      G.antipode = antipode k ∧ G.alpha = 1 ∧ G.beta = 1 ∧
      G.rMatrix = Bicharacter.rMatrix k (KleinFour.genA k) (KleinFour.genB k) ∧ G.ribbon = v ∧
      quasiQuantumDim G τ = (Module.finrank k V : k) := by
  obtain ⟨G, hΔ, hε, hφ, hϕ, hS, hα, hβ, hR, hG⟩ :=
    (exists_ribbonWeakQuasiHopf_hopf_iff (Bicharacter.rMatrix k (KleinFour.genA k)
      (KleinFour.genB k)) v).2 (by rw [hv]; exact isRibbonElement_toric)
  refine ⟨G, hΔ, hε, hφ, hϕ, hS, hα, hβ, hR, hG, ?_⟩
  rw [quasiQuantumDim_hopf G hΔ hε hφ hϕ hS hα hβ, hR, hG,
    Bicharacter.drinfeldElement_rMatrix (KleinFour.genA k) (KleinFour.isGroupLikeElem_genB k)
      (KleinFour.genB_mul_self k), ← hv, Ring.inverse_unit, Units.inv_mul, map_one,
    LinearMap.trace_one]

end HopfExamples

section Semion

variable {k : Type u} [Field k] {i : k}

/-- On the functions on the group of order two with the associator of value `-1` at
`(-1, -1, -1)`, the triple `(id, α, β)` with `α(-1) = -x` and `β(-1) = x⁻¹`, for a unit `x`, is
an antipode. -/
theorem isWeakQuasiAntipode_sign_gauge (x : kˣ) :
    IsWeakQuasiAntipode (QuasiBialgebra.signQuasiBialgebra k).comul.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).counit.toLinearMap
      (QuasiBialgebra.signQuasiBialgebra k).associator.val
      (QuasiBialgebra.signQuasiBialgebra k).associator⁻¹.val LinearMap.id
      (fun g : ℤˣ => if g = -1 then -(x : k) else 1)
      (fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1) := by
  let X : (ℤˣ → k)ˣ := ⟨fun g => if g = -1 then (x : k) else 1,
    fun g => if g = -1 then ((x⁻¹ : kˣ) : k) else 1,
    funext fun g => by by_cases hg : g = -1 <;> simp [hg],
    funext fun g => by by_cases hg : g = -1 <;> simp [hg]⟩
  have h := (isWeakQuasiAntipode_sign (k := k)).conj_unit X
  have e1 : LinearMap.mulLeft k (X : ℤˣ → k) ∘ₗ LinearMap.mulRight k ((X⁻¹ : (ℤˣ → k)ˣ) : ℤˣ → k) ∘ₗ
      (LinearMap.id : (ℤˣ → k) →ₗ[k] ℤˣ → k) = LinearMap.id := by
    refine LinearMap.ext fun f => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply, mul_comm f, ← mul_assoc, Units.mul_inv,
      one_mul]
  have e2 : (X : ℤˣ → k) * (fun g : ℤˣ => if g = -1 then (-1 : k) else 1) =
      fun g : ℤˣ => if g = -1 then -(x : k) else 1 :=
    funext fun g => by by_cases hg : g = -1 <;> simp [X, hg]
  have e3 : (1 : ℤˣ → k) * ((X⁻¹ : (ℤˣ → k)ˣ) : ℤˣ → k) =
      fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1 := one_mul _
  rwa [e1, e2, e3] at h

/-- The semion ribbon quasi-Hopf algebra: the functions on the group `ℤˣ` of order two with
the associator of value `-1` at `(-1, -1, -1)`, the antipode `(id, α, β)` with `α(-1) = -x` and
`β(-1) = x⁻¹` for a unit `x`, the R-element with value `i` at `(-1, -1)`, where `i² = -1`, and a
ribbon element `v`, which is any function with `v(1) = 1` and `v(-1)² = -1`. -/
noncomputable def RibbonWeakQuasiHopf.semion (hi : i * i = -1) (x : kˣ) (v : (ℤˣ → k)ˣ)
    (h1 : (v : ℤˣ → k) 1 = 1) (h2 : (v : ℤˣ → k) (-1) * (v : ℤˣ → k) (-1) = -1) :
    RibbonWeakQuasiHopf k (ℤˣ → k) :=
  ofQuasiBialgebra (QuasiBialgebra.signQuasiBialgebra k) LinearMap.id
    (fun g : ℤˣ => if g = -1 then -(x : k) else 1)
    (fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1) (isWeakQuasiAntipode_sign_gauge x)
    (signTensorTwo i) (signTensorTwo (-i)) (signTensorTwo_mul_neg hi).1
    (signTensorTwo_mul_neg hi).2 (comm_comul_mul_signTensorTwo i)
    ((FunAlg.hexagon_fst_iff (fun a b : ℤˣ => a * b)
      (QuasiBialgebra.signQuasiBialgebra k).associator
      ⟨signTensorTwo i, signTensorTwo (-i), (signTensorTwo_mul_neg hi).1,
        (signTensorTwo_mul_neg hi).2⟩).2 fun a b c => (signTensorTwo_hexagon hi a b c).2)
    ((FunAlg.hexagon_snd_iff (fun a b : ℤˣ => a * b)
      (QuasiBialgebra.signQuasiBialgebra k).associator
      ⟨signTensorTwo i, signTensorTwo (-i), (signTensorTwo_mul_neg hi).1,
        (signTensorTwo_mul_neg hi).2⟩).2 fun a b c => (signTensorTwo_hexagon hi a b c).1)
    v (by
      have h0 := (isQuasiRibbonElement_sign_iff hi (v : ℤˣ → k)).2 ⟨h1, h2⟩
      refine ⟨h0.central, ?_, h0.antipode_eq, h0.counit_eq, h0.comul_eq⟩
      have h3 := h0.sq
      rw [quasiDrinfeldElement_sign] at h3
      rw [h3]
      exact congrArg (fun u : ℤˣ → k => u * (LinearMap.id : (ℤˣ → k) →ₗ[k] ℤˣ → k) u)
        (FunAlg.quasiDrinfeldElement_sign_gauge i x).symm)

/-- On the functions on the group of order two, for every ribbon weak quasi-Hopf algebra
structure with the antipode `(id, α, β)`, `α(-1) = -x`, `β(-1) = x⁻¹`, the quasi-inverse of the
associator and the R-element of the semion, the evaluation at `-1` has quantum dimension
`-i v(-1)⁻¹`, whatever the unit `x` is. -/
theorem quasiQuantumDim_semion (i : k) (x : kˣ) (G : RibbonWeakQuasiHopf k (ℤˣ → k))
    (hS : G.antipode = LinearMap.id)
    (hα : G.alpha = fun g : ℤˣ => if g = -1 then -(x : k) else 1)
    (hβ : G.beta = fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1)
    (hϕ : G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle k))⁻¹.val)
    (hR : G.rMatrix = FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) :
    quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom k (fun _ : ℤˣ => k) (-1))) =
      -(i * (↑G.ribbon⁻¹ : ℤˣ → k) (-1)) := by
  have hx : ((x⁻¹ : kˣ) : k) * x = 1 := x.inv_mul
  rw [quasiQuantumDim_scalarRep, hS, hα, hβ, hϕ, hR, FunAlg.quasiDrinfeldElement_sign_gauge]
  simp only [LinearMap.id_coe, id_eq, Pi.evalAlgHom_apply, Pi.mul_apply, if_true, Nat.cast_one,
    mul_one]
  linear_combination (-(i * (↑G.ribbon⁻¹ : ℤˣ → k) (-1))) * hx

/-- With the same data the evaluation at `1`, which is the counit, has quantum dimension
`1`. -/
theorem quasiQuantumDim_semion_one (i : k) (x : kˣ) (G : RibbonWeakQuasiHopf k (ℤˣ → k))
    (hε : G.counit = FunAlg.counit k (1 : ℤˣ)) (hS : G.antipode = LinearMap.id)
    (hα : G.alpha = fun g : ℤˣ => if g = -1 then -(x : k) else 1)
    (hβ : G.beta = fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1)
    (hϕ : G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle k))⁻¹.val)
    (hR : G.rMatrix = FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) :
    quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom k (fun _ : ℤˣ => k) 1)) = 1 := by
  have h4 := G.counit_ribbon
  rw [hε, FunAlg.counit_apply] at h4
  rw [quasiQuantumDim_scalarRep, hS, hα, hβ, hϕ, hR, FunAlg.quasiDrinfeldElement_sign_gauge]
  simp [h4]

/-- With the same data the evaluation at `-1` has a quantum dimension of square `1`. -/
theorem quasiQuantumDim_semion_sq (i : k) (x : kˣ)
    (G : RibbonWeakQuasiHopf k (ℤˣ → k)) (hS : G.antipode = LinearMap.id)
    (hα : G.alpha = fun g : ℤˣ => if g = -1 then -(x : k) else 1)
    (hβ : G.beta = fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1)
    (hϕ : G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle k))⁻¹.val)
    (hR : G.rMatrix = FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) :
    quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom k (fun _ : ℤˣ => k) (-1))) ^ 2 = 1 := by
  have h2 := congrFun G.ribbon_sq (-1)
  rw [hS, hα, hβ, hϕ, hR, FunAlg.quasiDrinfeldElement_sign_gauge] at h2
  simp only [Pi.mul_apply, LinearMap.id_coe, id_eq, if_true] at h2
  have h3 : (G.ribbon : ℤˣ → k) (-1) * (↑G.ribbon⁻¹ : ℤˣ → k) (-1) = 1 :=
    congrFun G.ribbon.mul_inv (-1)
  rw [quasiQuantumDim_semion i x G hS hα hβ hϕ hR]
  linear_combination (-(↑G.ribbon⁻¹ : ℤˣ → k) (-1) ^ 2) * h2 +
    ((G.ribbon : ℤˣ → k) (-1) * (↑G.ribbon⁻¹ : ℤˣ → k) (-1) + 1) * h3

/-- The semion ribbon quasi-Hopf algebra exists, for each unit `x` and each function `v` with
`v(1) = 1` and `v(-1)² = -1`: there is a ribbon weak quasi-Hopf algebra structure on the
functions on the group of order two with the coproduct and the counit of the group, the
associator of value `-1` at `(-1, -1, -1)`, which is its own inverse, the antipode `(id, α, β)`
with `α(-1) = -x`, `β(-1) = x⁻¹`, the R-element with value `i` at `(-1, -1)`, where `i² = -1`,
its inverse and the ribbon element `v`; in it the evaluation at `-1` has quantum dimension
`-i v(-1)⁻¹`. -/
theorem exists_ribbonWeakQuasiHopf_semion (hi : i * i = -1) (x : kˣ) (v : (ℤˣ → k)ˣ)
    (h1 : (v : ℤˣ → k) 1 = 1) (h2 : (v : ℤˣ → k) (-1) * (v : ℤˣ → k) (-1) = -1) :
    ∃ G : RibbonWeakQuasiHopf k (ℤˣ → k),
      (G.comul : (ℤˣ → k) →ₗ[k] (ℤˣ → k) ⊗[k] (ℤˣ → k)) =
        (FunAlg.comul k fun a b : ℤˣ => a * b).toLinearMap ∧
      G.counit = FunAlg.counit k (1 : ℤˣ) ∧
      G.assoc = (FunAlg.unitThree (FunAlg.signCocycle k)).val ∧
      G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle k))⁻¹.val ∧
      G.antipode = LinearMap.id ∧
      G.alpha = (fun g : ℤˣ => if g = -1 then -(x : k) else 1) ∧
      G.beta = (fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1) ∧
      G.rMatrix = (FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) ∧
      G.rMatrixInv = (FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then -i else 1) ∧
      G.ribbon = v ∧
      quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom k (fun _ : ℤˣ => k) (-1))) =
        -(i * (↑v⁻¹ : ℤˣ → k) (-1)) :=
  ⟨RibbonWeakQuasiHopf.semion hi x v h1 h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    quasiQuantumDim_semion i x _ rfl rfl rfl rfl rfl⟩

/-- Over the complex numbers the semion ribbon quasi-Hopf algebra has the two ribbon elements
`(1, -i)` and `(1, i)`, the second being its Drinfel'd element; the evaluation at `-1`, of
dimension `1`, has quantum dimension `1` for the first and `-1` for the second. -/
theorem quasiQuantumDim_semion_complex (x : ℂˣ) (G : RibbonWeakQuasiHopf ℂ (ℤˣ → ℂ))
    (hS : G.antipode = LinearMap.id)
    (hα : G.alpha = fun g : ℤˣ => if g = -1 then -(x : ℂ) else 1)
    (hβ : G.beta = fun g : ℤˣ => if g = -1 then ((x⁻¹ : ℂˣ) : ℂ) else 1)
    (hϕ : G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle ℂ))⁻¹.val)
    (hR : G.rMatrix =
      FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then Complex.I else 1) :
    ((G.ribbon : ℤˣ → ℂ) (-1) = -Complex.I →
      quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom ℂ (fun _ : ℤˣ => ℂ) (-1))) = 1) ∧
    ((G.ribbon : ℤˣ → ℂ) (-1) = Complex.I →
      quasiQuantumDim G (scalarRep 1 (Pi.evalAlgHom ℂ (fun _ : ℤˣ => ℂ) (-1))) = -1) := by
  have h3 : (G.ribbon : ℤˣ → ℂ) (-1) * (↑G.ribbon⁻¹ : ℤˣ → ℂ) (-1) = 1 :=
    congrFun G.ribbon.mul_inv (-1)
  rw [quasiQuantumDim_semion Complex.I x G hS hα hβ hϕ hR]
  constructor
  · intro hv
    rw [hv] at h3
    linear_combination h3
  · intro hv
    rw [hv] at h3
    linear_combination -h3

/-- On the functions on the group of order two, a ribbon weak quasi-Hopf algebra structure
with the antipode, the quasi-inverse of the associator and the R-element of the semion has a
ribbon element other than `1`, when `2 ≠ 0`: the square of `1` is not `u S(u)`. -/
theorem ribbon_ne_one_of_semion (hi : i * i = -1) (h2 : (2 : k) ≠ 0) (x : kˣ)
    (G : RibbonWeakQuasiHopf k (ℤˣ → k)) (hS : G.antipode = LinearMap.id)
    (hα : G.alpha = fun g : ℤˣ => if g = -1 then -(x : k) else 1)
    (hβ : G.beta = fun g : ℤˣ => if g = -1 then ((x⁻¹ : kˣ) : k) else 1)
    (hϕ : G.assocInv = (FunAlg.unitThree (FunAlg.signCocycle k))⁻¹.val)
    (hR : G.rMatrix = FunAlg.tensorTwo fun a b : ℤˣ => if a = -1 ∧ b = -1 then i else 1) :
    (G.ribbon : ℤˣ → k) ≠ 1 := fun h => by
  have h3 := congrFun G.ribbon_sq (-1)
  rw [hS, hα, hβ, hϕ, hR, FunAlg.quasiDrinfeldElement_sign_gauge, h] at h3
  simp only [Pi.mul_apply, Pi.one_apply, LinearMap.id_coe, id_eq, if_true, mul_one] at h3
  exact h2 (by linear_combination h3 + hi)

end Semion

section Weak

variable {k : Type u} {H : Type v} {V : Type w} [Field k] [Ring H] [Algebra k H]
  [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The quantum dimension of a ribbon weak quasi-Hopf algebra is the trace
`HopfAlgebra.quasiQuantumDimension` of its antipode `(S, α, β)` and its ribbon element at the
Drinfel'd element `Hopf.quasiDrinfeldElement` of its R-element and of the quasi-inverse of its
associator. -/
theorem quasiQuantumDim_eq_quasiQuantumDimension_drinfeldElement (G : RibbonWeakQuasiHopf k H)
    (τ : H →ₐ[k] Module.End k V) :
    quasiQuantumDim G τ = HopfAlgebra.quasiQuantumDimension G.antipode G.alpha G.beta
      (quasiDrinfeldElement G.antipode G.alpha G.beta G.assocInv G.rMatrix) G.ribbon τ :=
  rfl

end Weak

section Truncated

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Algebra k H] {ε : H →ₐ[k] k}
  {S : H →ₗ[k] H} {P : H} {E : Fin 2 → Fin 2 → H}

/-- A ribbon weak quasi-Hopf algebra whose coproduct does not preserve the unit. On
`H = k P ⊕ M₂(k)`, with the one-dimensional representation `ε` and the two-dimensional
representation `V`, the coproduct `Δ(ξ) = ε(ξ) (P ⊗ P + E₀₀ ⊗ E₁₁) + P ⊗ (1 - P) ξ +
(1 - P) ξ ⊗ P` truncates `V ⊗ V` to the line of `e₀ ⊗ e₁`, on which `H` acts through `ε`:
`Δ(1) = P ⊗ 1 + (1 - P) ⊗ P + E₀₀ ⊗ E₁₁`. The associator is `truncAssoc`, with the quasi-inverse
`truncAssocInv`, the antipode is the transposition `S` with `α = β = P + E₀₁`, the R-element is
`truncR`, with the quasi-inverse `truncRInv`, and the ribbon element is `1`. -/
noncomputable def RibbonWeakQuasiHopf.ofTruncatedUnits (h : IsTruncatedUnits ε S P E) :
    RibbonWeakQuasiHopf k H where
  comul := h.comul
  counit := ε
  assoc := truncAssoc k P E
  assocInv := truncAssocInv k P E
  antipode := S
  alpha := P + E 0 1
  beta := P + E 0 1
  rMatrix := truncR k P E
  rMatrixInv := truncRInv k P E
  ribbon := 1
  isReassociator := h.isReassociator
  assocInv_mul_assoc_mul := h.assocInv_mul_assoc_mul
  antipode_bijective := h.antipode_bijective
  antipode_mul := h.antipode_mul
  antipode_alpha := h.antipode_alpha
  antipode_beta := h.antipode_beta
  antipode_assoc := h.antipode_assoc
  antipode_assocInv := h.antipode_assocInv
  rMatrix_mul_rMatrixInv := h.rMatrix_mul_rMatrixInv
  rMatrixInv_mul_rMatrix := h.rMatrixInv_mul_rMatrix
  comul_flip_mul_rMatrix := h.comul_flip_mul_rMatrix
  hexagon_fst := h.hexagon_fst
  hexagon_snd := h.hexagon_snd
  ribbon_central x := by rw [Units.val_one, one_mul, mul_one]
  ribbon_sq := by rw [Units.val_one, h.quasiDrinfeldElement_eq, h.antipode_unit, mul_one]
  antipode_ribbon := by rw [Units.val_one, h.antipode_unit]
  counit_ribbon := by rw [Units.val_one, map_one]
  comul_ribbon := by rw [Units.val_one, h.comul_unit]

/-- In the truncated algebra `k P ⊕ M₂(k)` the quantum dimension of a representation `τ` is
the trace of `τ(P + E₁₁)`, where `P + E₁₁ = S(β) α`, and not the trace of `τ(1)`. -/
theorem quasiQuantumDim_ofTruncatedUnits {V : Type w} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (h : IsTruncatedUnits ε S P E) (τ : H →ₐ[k] Module.End k V) :
    quasiQuantumDim (RibbonWeakQuasiHopf.ofTruncatedUnits h) τ =
      LinearMap.trace k V (τ (P + E 1 1)) := by
  have h1 : S (P + E 0 1) * (P + E 0 1) = P + E 1 1 := by
    rw [map_add, h.antipode_one, h.antipode_mat, add_mul, mul_add, mul_add, h.one_mul_one,
      h.one_mul_mat, h.mat_mul_one, h.mat_mul_mat, if_pos rfl, add_zero, zero_add]
  have h2 : quasiQuantumDim (RibbonWeakQuasiHopf.ofTruncatedUnits h) τ =
      LinearMap.trace k V (τ (S ((P + E 0 1) *
        quasiDrinfeldElement S (P + E 0 1) (P + E 0 1) (truncAssocInv k P E) (truncR k P E)) *
        ((1 : Hˣ)⁻¹ : Hˣ) * (P + E 0 1))) := rfl
  rw [h2, h.quasiDrinfeldElement_eq, mul_one, inv_one, Units.val_one, mul_one, h1]

end Truncated

section TruncatedProd

variable (k : Type u) [Field k]

/-- The algebra `k × M₂(k)` carries a ribbon weak quasi-Hopf algebra structure whose coproduct
does not preserve the unit: `Δ(1, 0) = (1, 0) ⊗ (1, 0) + E₀₀ ⊗ E₁₁` and
`Δ(0, A) = (1, 0) ⊗ (0, A) + (0, A) ⊗ (1, 0)`, so that the tensor square of the representation
`k²` is truncated to the line of `e₀ ⊗ e₁`. The antipode is the transposition with
`α = β = (1, E₀₁)`, the element `Δ(1)` is not symmetric, and the two-dimensional representation
`k²` has quantum dimension `1`. -/
theorem exists_ribbonWeakQuasiHopf_truncated :
    ∃ G : RibbonWeakQuasiHopf k (k × Matrix (Fin 2) (Fin 2) k),
      G.comul (1, 0) = (1, 0) ⊗ₜ[k] (1, 0) +
        (0, Matrix.single 0 0 1) ⊗ₜ[k] (0, Matrix.single 1 1 1) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) k, G.comul (0, A) = (1, 0) ⊗ₜ[k] (0, A) + (0, A) ⊗ₜ[k] (1, 0)) ∧
      G.counit = AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k) ∧
      (∀ (c : k) (A : Matrix (Fin 2) (Fin 2) k), G.antipode (c, A) = (c, A.transpose)) ∧
      G.alpha = (1, Matrix.single 0 1 1) ∧
      G.beta = (1, Matrix.single 0 1 1) ∧
      G.rMatrix = (1, 0) ⊗ₜ[k] 1 + (0, 1) ⊗ₜ[k] (1, 0) +
        (0, Matrix.single 1 0 1) ⊗ₜ[k] (0, Matrix.single 0 1 1) ∧
      G.rMatrixInv = (1, 0) ⊗ₜ[k] 1 + (0, 1) ⊗ₜ[k] (1, 0) +
        (0, Matrix.single 0 1 1) ⊗ₜ[k] (0, Matrix.single 1 0 1) ∧
      G.ribbon = 1 ∧
      G.comul 1 ≠ 1 ⊗ₜ[k] 1 ∧
      TensorProduct.comm k _ _ (G.comul 1) ≠ G.comul 1 ∧
      quasiQuantumDim G ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
        (AlgHom.snd k k (Matrix (Fin 2) (Fin 2) k))) = 1 := by
  refine ⟨RibbonWeakQuasiHopf.ofTruncatedUnits (isTruncatedUnits_prod k), truncComulLin_inl k,
    truncComulLin_inr k, rfl, fun c A => rfl, ?_, ?_, truncR_prod k, truncRInv_prod k, rfl,
    truncComulLin_one_ne k, comm_truncComulLin_one_ne k, ?_⟩
  · change truncOne k + truncMat k 0 1 = (1, Matrix.single 0 1 1)
    simp [truncOne, truncMat]
  · change truncOne k + truncMat k 0 1 = (1, Matrix.single 0 1 1)
    simp [truncOne, truncMat]
  · rw [quasiQuantumDim_ofTruncatedUnits]
    have h0 : (truncOne k + truncMat k 1 1).2 =
        Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : k) := by
      simp [truncOne, truncMat]
    have h1 : ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) k ≃ₐ[k] _).toAlgHom.comp
        (AlgHom.snd k k (Matrix (Fin 2) (Fin 2) k))) (truncOne k + truncMat k 1 1) =
        Matrix.toLin' (truncOne k + truncMat k 1 1).2 := rfl
    rw [h1, h0, Matrix.trace_toLin'_eq, Matrix.trace_single_eq_same]

/-- The algebra `k × M₂(k)` carries a ribbon weak quasi-Hopf algebra structure which is weak:
`Δ(1) ≠ 1 ⊗ 1`, and the two products of `R` with its quasi-inverse are not interchanged,
`R R⁻¹ ≠ Δ(1)` and `R⁻¹ R ≠ Δ'(1)`. -/
theorem exists_ribbonWeakQuasiHopf_comul_one_ne :
    ∃ G : RibbonWeakQuasiHopf k (k × Matrix (Fin 2) (Fin 2) k),
      G.comul 1 ≠ 1 ⊗ₜ[k] 1 ∧ G.rMatrix * G.rMatrixInv ≠ G.comul 1 ∧
        G.rMatrixInv * G.rMatrix ≠ TensorProduct.comm k _ _ (G.comul 1) := by
  obtain ⟨G, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := exists_ribbonWeakQuasiHopf_truncated k
  exact ⟨G, h1, fun h => h2 (G.rMatrix_mul_rMatrixInv.symm.trans h),
    fun h => h2 (G.rMatrixInv_mul_rMatrix.symm.trans h).symm⟩

end TruncatedProd

/-- An associator that is no 3-cocycle is excluded: on the functions on the group of order two, with
the coproduct dual to the group law, no ribbon weak quasi-Hopf structure has as associator the
function with the value `2` at `(1, 1, 1)` and `1` elsewhere, which breaks the pentagon. -/
theorem not_exists_ribbonWeakQuasiHopf_of_not_cocycle :
    ¬ ∃ G : RibbonWeakQuasiHopf ℚ (ℚ × ℚ), G.comul = NonUnitalAlgHom.Sanity.signComul ∧
      G.counit = AlgHom.fst ℚ ℚ ℚ ∧
        TensorProduct.assoc ℚ _ _ _ G.assoc = NonUnitalAlgHom.Sanity.signAssoc 2 := by
  rintro ⟨G, hΔ, hε, hφ⟩
  have h := G.isReassociator
  rw [hΔ, hε, hφ] at h
  exact NonUnitalAlgHom.Sanity.not_isReassociator_signAssoc_two _ h

end Hopf
