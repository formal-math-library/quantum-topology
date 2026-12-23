/-
The functions of a Laurent series are the local algebra of the functions of a power series.
-/
import Canon.Lemmas.ComplementaryLemmas.JetModes
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.Heisenberg
import Mathlib.Topology.Algebra.UniformRing

/-!
# The local algebra of the functions of a power series

The polynomials in `u₀, u₁, …` with `T uₖ = (k + 1) uₖ₊₁` are a commutative vertex algebra, and the
complete ring `lim_n ℚ[uₖ : k ≥ -n]` of the functions of a Laurent series is its local algebra.
-/

noncomputable section

open ComplementaryLemmas.CommutativeModes ComplementaryLemmas.JetModes Filter MvPolynomial Topology VertexOperator

namespace ComplementaryLemmas.JetLocalAlgebra

/-- The functions of a Laurent series, with the modes of the functions of a power series. -/
def jetLocalAlgebra : jetDerivation.vertexAlgebra.LocalAlgebra PuncturedJets where
  mode := mode
  tendsto_mode := tendsto_mode
  mode_vacuum := mode_vacuum
  mode_translation := mode_translation
  lie_mode := JetModes.lie_mode
  mode_normalOrder := JetModes.mode_normalOrder
  dense := dense_mode

variable {U : Type*} [UniformSpace U]

/-- Elements `vₖ` of a complete commutative algebra that tend to zero for `k → -∞` are the values of
the `uₖ` under a continuous map from the functions of a Laurent series. -/
theorem exists_map [CommRing U] [Algebra ℚ U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsLinearTopology U U] [CompleteSpace U] [T2Space U] (v : ℤ → U) (hv : Tendsto v atBot (𝓝 0)) :
    ∃ f : PuncturedJets →A[ℚ] U, ∀ k, f (polynomial (X k)) = v k := by
  let : UniformSpace (MvPolynomial ℤ ℚ) := .comap polynomial inferInstance
  have : IsUniformAddGroup (MvPolynomial ℤ ℚ) := .comap polynomial
  have hi : IsUniformInducing polynomial := ⟨rfl⟩
  have hc : UniformContinuous (aeval (R := ℚ) v) := by
    refine uniformContinuous_of_continuousAt_zero _ ?_
    rw [ContinuousAt, map_zero, hi.isInducing.nhds_eq_comap, map_zero]
    refine ((hasBasis_nhds_zero.comap _).tendsto_iff
      (IsLinearTopology.hasBasis_ideal (R := U))).2 fun J hJ => ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k : ℤ, k < -n → v k ∈ J := by
      obtain ⟨m, hm⟩ := eventually_atBot.1 (hv hJ)
      exact ⟨m.natAbs, fun k hk => hm k (by omega)⟩
    have h : (Ideal.Quotient.mkₐ ℚ J).comp (aeval v) =
        ((Ideal.Quotient.mkₐ ℚ J).comp (aeval v)).comp (cut n) := by
      ext k : 1
      rw [AlgHom.comp_apply (_ : _ →ₐ[ℚ] U ⧸ J) (cut n), cut_X]
      split_ifs with hk
      · rfl
      · rw [map_zero, AlgHom.comp_apply, aeval_X]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (hn k (not_le.1 hk))
    refine ⟨n, trivial, fun p hp => Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    have hp' : cut n p = 0 := (component_polynomial n p).symm.trans hp
    refine (DFunLike.congr_fun h p).trans ?_
    rw [AlgHom.comp_apply, hp', map_zero]
  let f := IsDenseInducing.extendRingHom (i := polynomial.toRingHom) (f := (aeval v).toRingHom) hi
    denseRange_polynomial hc
  have hf (p) : f (polynomial p) = aeval v p :=
    (hi.isDenseInducing denseRange_polynomial).extend_eq hc.continuous p
  refine ⟨{ f with commutes' := fun r => ?_, cont := ?_ }, fun k => (hf (X k)).trans (aeval_X ..)⟩
  · exact (congrArg f (polynomial.commutes r).symm).trans ((hf _).trans ((aeval v).commutes r))
  · exact (uniformContinuous_uniformly_extend hi denseRange_polynomial hc).continuous

/-- The functions of a Laurent series map to every commutative local algebra, with their modes. -/
theorem exists_map_mode [CommRing U] [Algebra ℚ U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsLinearTopology U U] [CompleteSpace U] [T2Space U]
    (L : jetDerivation.vertexAlgebra.LocalAlgebra U) :
    ∃ f : PuncturedJets →A[ℚ] U, ∀ a n, f (mode a n) = L.mode a n := by
  obtain ⟨f, hf⟩ := exists_map (fun k => L.mode (X 0) (-k - 1))
    ((L.tendsto_mode (X 0)).comp (tendsto_atTop_add_const_right _ (-1) tendsto_neg_atBot_atTop))
  have hX (k : ℕ) : ∀ n, f (mode (X k) n) = L.mode (X k) n := by
    induction k with
    | zero =>
      intro n
      have h := hf (-n - 1)
      rwa [polynomial_X, show -(-n - 1) - 1 = n by ring] at h
    | succ k ih =>
      intro n
      have h : f (mode (jetDerivation (X k)) n) = L.mode (jetDerivation (X k)) n := by
        refine (congrArg f (mode_translation (X k) n)).trans ?_
        rw [map_zsmul, ih]
        exact (L.mode_translation (X k) n).symm
      rw [jetDerivation_X, map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 k.succ_ne_zero)).smul_left_cancel.1 h
  refine ⟨f, fun a => ?_⟩
  induction a using MvPolynomial.induction_on with
  | C r =>
    intro n
    have h : f (mode 1 n) = L.mode 1 n := by
      refine (congrArg f (mode_vacuum n)).trans (Eq.trans ?_ (L.mode_vacuum n).symm)
      rw [apply_ite f, map_one, map_zero]
    rw [C_eq_smul_one, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, map_smul, h]
  | add a b ha hb =>
    intro n
    rw [map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, ha, hb]
  | mul_X a k ha =>
    intro n
    have h := (JetModes.mode_normalOrder a (X k) n).map f f.continuous
    rw [ncoeff_neg_one] at h
    refine h.unique (((ncoeff_neg_one jetDerivation a (X k)) ▸
      L.mode_normalOrder a (X k) n).congr_fun fun j => ?_)
    simp only [Function.comp_apply, map_add, map_mul, ha, hX]

/-- The local algebras of a commutative vertex algebra are commutative. -/
theorem mul_comm_of_localAlgebra {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A]
    {T : Derivation k A A} [Ring U] [Algebra k U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsLinearTopology U U] [CompleteSpace U] [T2Space U] (L : T.vertexAlgebra.LocalAlgebra U)
    (x y : U) : x * y = y * x := by
  have h : ∀ x ∈ ⋃ a, Set.range (L.mode a), ∀ y ∈ ⋃ a, Set.range (L.mode a), x * y = y * x := by
    simp only [Set.mem_iUnion]
    rintro _ ⟨a, m, rfl⟩ _ ⟨b, n, rfl⟩
    rw [← sub_eq_zero, L.lie_mode]
    refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
    rw [ncoeff_of_nonneg T a (Int.natCast_nonneg j), LinearMap.zero_apply, map_zero,
      Pi.zero_apply, smul_zero]
  let := (Algebra.adjoin k (⋃ a, Set.range (L.mode a))).commRingTopologicalClosure
    (Algebra.isMulCommutative_adjoin k h).is_comm.comm
  exact congrArg Subtype.val (mul_comm
    (⟨x, L.dense x⟩ : (Algebra.adjoin k (⋃ a, Set.range (L.mode a))).topologicalClosure)
    ⟨y, L.dense y⟩)

/-- The ring of the functions of a Laurent series is the initial local algebra. -/
theorem isInitial_jetLocalAlgebra : jetLocalAlgebra.IsInitial := by
  intro U' _ _ _ _ _ _ _ _ L'
  let : CommRing U' := { ‹Ring U'› with mul_comm := mul_comm_of_localAlgebra L' }
  obtain ⟨f, hf⟩ := exists_map_mode L'
  refine ⟨f, hf, fun g hg => ContinuousAlgHom.ext_on dense_mode fun x hx => ?_⟩
  obtain ⟨a, n, rfl⟩ := Set.mem_iUnion.1 hx
  exact (hg a n).trans (hf a n).symm

end ComplementaryLemmas.JetLocalAlgebra
