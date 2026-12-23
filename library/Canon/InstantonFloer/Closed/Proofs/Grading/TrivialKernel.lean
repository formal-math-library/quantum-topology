/-
The kernel of the Hessian at a non-degenerate trivial connection consists of the constants.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.ShiftedModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# The kernel at the trivial connection

The constant imaginary functions, with no form, are in the kernel of every Hessian at the trivial
connection.  Where the trivial connection is non-degenerate they are all of it, so the kernel has
dimension three.

## Main definitions

* `FarTopology.InstantonClosed.constantFields`: the constants among the fields.

## Main results

* `FarTopology.InstantonClosed.hessianEnd_trivial_eq_zero_iff`: the kernel.
* `FarTopology.InstantonClosed.eigenCount_hessianEnd_trivial`: its dimension.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- An imaginary quaternion from its three coordinates. -/
def imaginaryOfTuple : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' _ _ := QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl
  map_smul' c _ := QuaternionAlgebra.ext (smul_zero c).symm rfl rfl rfl

/-- The real part vanishes. -/
@[simp]
theorem re_imaginaryOfTuple (v : Fin 3 → ℝ) : (imaginaryOfTuple v).re = 0 := rfl

/-- The first coordinate. -/
@[simp]
theorem imI_imaginaryOfTuple (v : Fin 3 → ℝ) : (imaginaryOfTuple v).imI = v 0 := rfl

/-- The second coordinate. -/
@[simp]
theorem imJ_imaginaryOfTuple (v : Fin 3 → ℝ) : (imaginaryOfTuple v).imJ = v 1 := rfl

/-- The third coordinate. -/
@[simp]
theorem imK_imaginaryOfTuple (v : Fin 3 → ℝ) : (imaginaryOfTuple v).imK = v 2 := rfl

omit [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- The pair of a constant is smooth and imaginary. -/
theorem isSmoothPair_const (v : Fin 3 → ℝ) :
    IsSmoothPair ((fun _ => imaginaryOfTuple v : M → ℍ[ℝ]), (0 : Form M)) :=
  ⟨contMDiff_const, fun _ => rfl, isConnection_trivial⟩

/-- The constant imaginary functions, with no form, as fields. -/
def constantFields (e : OrientedFrame o) : (Fin 3 → ℝ) →ₗ[ℝ] PairFields e where
  toFun v := ofPair e (fun _ => imaginaryOfTuple v, 0) (isSmoothPair_const v)
  map_add' v w := toPair_injective <| by
    simp only [map_add, toPair_ofPair, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' c v := toPair_injective <| by
    simp only [map_smul, RingHom.id_apply, toPair_ofPair, Prod.smul_mk, smul_zero]
    rfl

variable {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pair of a constant field. -/
@[simp]
theorem toPair_constantFields (v : Fin 3 → ℝ) :
    toPair (constantFields e v) = (fun _ => imaginaryOfTuple v, 0) :=
  toPair_ofPair _ (isSmoothPair_const v)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Constant fields determine the constant. -/
theorem constantFields_injective [Nonempty M] : Function.Injective (constantFields e) :=
  fun v w h => by
    obtain ⟨x⟩ := ‹Nonempty M›
    have h' := congrFun (congrArg (fun u => (toPair u).1) h) x
    simp only [toPair_constantFields] at h'
    funext k
    fin_cases k
    · exact congrArg (fun q : ℍ[ℝ] => q.imI) h'
    · exact congrArg (fun q : ℍ[ℝ] => q.imJ) h'
    · exact congrArg (fun q : ℍ[ℝ] => q.imK) h'

variable [CompactSpace M] [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **The kernel at a non-degenerate trivial connection** consists of the constants. -/
theorem hessianEnd_trivial_eq_zero_iff (hnd : IsNondegenerate P π 0) (u : PairFields e) :
    hessianEnd P π isConnection_trivial u = 0 ↔ u ∈ LinearMap.range (constantFields e) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : hessian P π 0 (toPair u) = 0 := by
      rw [← toPair_hessianEnd P π isConnection_trivial, h, map_zero]
    obtain ⟨hform, hpar⟩ := hnd _ (isSmoothPair_toPair u) h'
    obtain ⟨hsm, him, -⟩ := isSmoothPair_toPair u
    have hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (toPair u).1 x = 0 := fun x => by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [(Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) w).symm, map_sum]
      refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
      rw [map_smul, e.isFrame.toBasisAt_coe]
      have h1 := congrFun (congrFun hpar k) x
      simp only [covDeriv, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self, add_zero]
        at h1
      have h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (toPair u).1 x (e.toFun k x) = 0 := h1
      rw [h0]
      exact smul_zero _
    obtain ⟨x₀⟩ : Nonempty M := inferInstance
    set q := (toPair u).1 x₀ with hq
    refine ⟨![q.imI, q.imJ, q.imK], toPair_injective ?_⟩
    rw [toPair_constantFields]
    refine Prod.ext (funext fun x => ?_) hform.symm
    rw [Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (fun y _ => (hsm y).mdifferentiableAt (by simp)) (fun y _ => hd y) (mem_univ x)
      (mem_univ x₀), ← hq]
    ext <;> simp [q, him x₀]
  · rintro ⟨v, rfl⟩
    have hg : P.gradientDeriv π 0 (0 : Form M) = 0 := by
      simpa using gradientDeriv_smul P π isConnection_trivial
        (isConnection_trivial (M := M)) (0 : ℝ)
    refine toPair_injective ?_
    rw [toPair_hessianEnd, toPair_constantFields, map_zero]
    rw [hessian, hg]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simp [extendedHessian, covAdjoint, Pi.zero_def, deriv_const', Ring.lie_def]
    · simp [extendedHessian, covDeriv, starCovCurl, Pi.zero_def, deriv_const', Ring.lie_def]

/-- **The kernel at a non-degenerate trivial connection has dimension three.** -/
theorem eigenCount_hessianEnd_trivial (hnd : IsNondegenerate P π 0) :
    SpectralFlow.eigenCount ((hessianEnd P π (isConnection_trivial (M := M))).toPMap ⊤) {0} =
      3 := by
  have hker : SpectralFlow.spectralSubspace
      ((hessianEnd P π (isConnection_trivial (M := M))).toPMap ⊤) {0} =
      LinearMap.range (constantFields e) := by
    rw [SpectralFlow.spectralSubspace, iSup_singleton]
    ext u
    rw [SpectralFlow.mem_eigenspace_toPMap_iff, zero_smul, hessianEnd_trivial_eq_zero_iff hnd]
  rw [SpectralFlow.eigenCount, hker, LinearMap.finrank_range_of_inj constantFields_injective]
  simp

end FarTopology.InstantonClosed
