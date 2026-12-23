import Canon.AlgebraicGeometry.Hamiltonian.Variety
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.Hamiltonian.Plane
import Canon.Lemmas.Hamiltonian.PlanePoints
import Canon.Lemmas.Hamiltonian.PlaneSubalgebras
import Canon.Lemmas.Supplements.Hamiltonian.CrossingCones
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Tests for symplectic varieties

The plane with `{x, y} = 1`, the point, the singular cone `ℂ²/±1`, the cotangent bundle of a
group and products of the plane with itself and with the cone are symplectic varieties; the plane
with zero bracket, the dual numbers and the generic point of a line are not.  The cone is normal,
and its bracket degenerates at the vertex, so only smooth points are required to be nondegenerate.
The plane with `{x, y} = x` is generically symplectic and no symplectic variety, and the cuspidal
cylinder is symplectic on a dense open set and not normal.  Four symplectic planes reduced by `SL₂`
are a symplectic variety that is not normal.
-/

noncomputable section

namespace HamiltonianVarietySanity

open MvPolynomial HamiltonianWitness TensorProduct GarsideBaxter.MooreTachikawa

/-- The symplectic plane is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_plane :
    (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).IsHolomorphicSymplecticVariety :=
  ⟨inferInstance, inferInstance, fun m hm _ ↦ plane_nondegenerate m hm⟩

/-- The symplectic plane is normal and generically symplectic. -/
theorem isGenericallySymplecticNormalVariety_plane :
    (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).IsGenericallySymplecticNormalVariety :=
  ⟨inferInstance, inferInstance, fun m _ ↦ (plane_localRing m).1,
    fun m _ ↦ (plane_localRing m).2.1,
    ⟨Set.univ, isOpen_univ, dense_univ, fun m hm _ ↦
      ⟨(plane_localRing m).2.2, plane_nondegenerate m hm⟩⟩⟩

/-- The point is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_point :
    (PoissonPlane.zeroBracket ℂ ℂ).IsHolomorphicSymplecticVariety :=
  ⟨inferInstance, inferInstance, fun m hm _ a ha _ ↦ by
    have h : a = 0 := by
      simpa [(Ideal.eq_bot_or_top m).resolve_right hm.ne_top] using ha
    simp [h]⟩

/-- Two points form a holomorphic symplectic variety: varieties may be reducible. -/
theorem isHolomorphicSymplecticVariety_twoPoints :
    (PoissonPlane.zeroBracket ℂ (ℂ × ℂ)).IsHolomorphicSymplecticVariety :=
  ⟨inferInstance, inferInstance, fun m _ _ a ha _ ↦ by
    have h : a * a * (a.1⁻¹, a.2⁻¹) = a :=
      Prod.ext (mul_self_mul_inv a.1) (mul_self_mul_inv a.2)
    rw [← h, pow_two]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ha ha)⟩

/-- The plane with zero bracket is no symplectic variety. -/
theorem not_isHolomorphicSymplecticVariety_zero :
    ¬ (PoissonPlane.zeroBracket ℂ (PoissonPlane.Plane ℂ)).IsHolomorphicSymplecticVariety := by
  intro h
  have := origin_isMaximal
  exact X_zero_notMem_sq <| h.nondegenerate _ (plane_localRing _).2.2 (X 0)
    ((mem_vanishingIdeal_singleton_iff _ _).2 (by simp)) fun _ ↦ Ideal.zero_mem _

/-- The plane with zero bracket is not generically symplectic. -/
theorem not_isGenericallySymplecticNormalVariety_zero :
    ¬ (PoissonPlane.zeroBracket ℂ (PoissonPlane.Plane ℂ)).IsGenericallySymplecticNormalVariety := by
  rintro ⟨-, -, -, -, U, hU, hd, hm⟩
  obtain ⟨q, hq, hqc⟩ := nonempty_inter_closedPoints hd.nonempty hU.isLocallyClosed
  have hmax : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hqc
  obtain ⟨p, hp⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hmax
  have hx : (X 0 - C (p 0) : PoissonPlane.Plane ℂ) ∈ q.asIdeal := by
    rw [hp]
    exact (mem_vanishingIdeal_singleton_iff _ _).2 (by simp)
  have h2 := (hm q.asIdeal hq).2 _ hx fun _ ↦ Ideal.zero_mem _
  rw [hp, pow_two] at h2
  have key : ∀ r ∈ vanishingIdeal ℂ {p} * vanishingIdeal ℂ {p}, eval p (pderiv 0 r) = 0 := by
    intro r hr
    induction hr using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      have hu0 : eval p u = 0 := by simpa using (mem_vanishingIdeal_singleton_iff _ u).1 hu
      have hv0 : eval p v = 0 := by simpa using (mem_vanishingIdeal_singleton_iff _ v).1 hv
      rw [pderiv_mul, map_add, map_mul, map_mul, hu0, hv0, mul_zero, zero_mul, add_zero]
    | add x _ y _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  simpa using key _ h2

/-- A point next to a line, both with zero bracket, is not generically symplectic: every dense open
set meets the line. -/
theorem not_isGenericallySymplecticNormalVariety_point_line :
    ¬ (PoissonPlane.zeroBracket ℂ (ℂ × Polynomial ℂ)).IsGenericallySymplecticNormalVariety := by
  rintro ⟨hft, -, -, -, U, hU, hd, hm⟩
  have := isJacobsonRing_of_finiteType (A := ℂ) (B := ℂ × Polynomial ℂ)
  let O := PrimeSpectrum.basicOpen ((0, 1) : ℂ × Polynomial ℂ)
  have hO : (O : Set (PrimeSpectrum (ℂ × Polynomial ℂ))).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h ↦ ?_
    obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff _).1 (TopologicalSpace.Opens.ext h)
    simpa using congrArg Prod.snd hn
  obtain ⟨q, ⟨hqO, hqU⟩, hqc⟩ := nonempty_inter_closedPoints
    (hd.inter_open_nonempty _ O.2 hO) (O.2.inter hU).isLocallyClosed
  have hmax : q.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).1 hqc
  obtain ⟨χ, hχ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) q.asIdeal
  have hq : ∀ r, r ∈ q.asIdeal ↔ χ r = 0 := fun r ↦ by rw [← hχ, RingHom.mem_ker]
  -- the closed point `q` is a point `c` of the line
  have h1 : χ (0, 1) = 1 := by
    refine mul_right_cancel₀ (fun h ↦ hqO ((hq _).2 h)) ((map_mul χ _ _).symm.trans ?_)
    rw [one_mul, Prod.mk_mul_mk, zero_mul, one_mul]
  let φ : Polynomial ℂ →ₐ[ℂ] ℂ × Polynomial ℂ := AlgHom.prod (Polynomial.aeval 0) (AlgHom.id _ _)
  let c := χ (φ Polynomial.X)
  have hc : χ.comp φ = Polynomial.aeval c := Polynomial.algHom_ext (by simp [c])
  have hev : ∀ r, χ ((0, 1) * r) = r.2.eval c := fun r ↦ by
    rw [show (0, 1) * r = (0, 1) * φ r.2 from Prod.ext (by simp) (by simp [φ]), map_mul, h1, one_mul]
    exact DFunLike.congr_fun hc r.2
  have h2 := (hm q.asIdeal hqU).2 (0, Polynomial.X - Polynomial.C c)
    ((hq _).2 ((congrArg χ (by simp)).trans ((hev (0, Polynomial.X - Polynomial.C c)).trans
      (by simp [Polynomial.eval_sub])))) fun _ ↦ Ideal.zero_mem _
  rw [pow_two] at h2
  have key : ∀ r ∈ q.asIdeal * q.asIdeal, r.2.derivative.eval c = 0 := by
    intro r hr
    induction hr using Submodule.mul_induction_on' with
    | mem_mul_mem u hu v hv =>
      have hz : ∀ w ∈ q.asIdeal, w.2.eval c = 0 := fun w hw ↦ by
        rw [← hev, map_mul, (hq w).1 hw, mul_zero]
      simp [hz u hu, hz v hv]
    | add x _ y _ hx hy => simp [hx, hy]
  simpa using key _ h2

/-- A symplectic variety has no nilpotent function, here for the dual numbers. -/
theorem not_isHolomorphicSymplecticVariety_dualNumber :
    ¬ (PoissonPlane.zeroBracket ℂ (DualNumber ℂ)).IsHolomorphicSymplecticVariety := fun h ↦ by
  have h2 : (DualNumber.eps : DualNumber ℂ) = 0 :=
    h.isReduced.eq_zero _ ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
  simpa using congrArg TrivSqZeroExt.snd h2

/-- A normal variety whose ring is a domain has an integrally closed ring. -/
theorem generic_isIntegrallyClosed :
    ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A),
      P.IsGenericallySymplecticNormalVariety → IsIntegrallyClosed A :=
  fun _ _ _ _ _ h ↦
    IsIntegrallyClosed.of_localization_maximal fun p _ _ ↦ h.isIntegrallyClosed p

/-! ### The cone -/

/-- The cone `ℂ²/±1` is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_cone : coneBracket.IsHolomorphicSymplecticVariety := by
  have hft : Algebra.FiniteType ℂ coneAlgebra := coneAlgebra_finiteType
  refine ⟨hft, inferInstance, fun m hm hreg ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  refine cone_nondegenerate χ fun h ↦ ?_
  subst h
  exact cone_vertex_singular hreg

/-- The cone is a normal generically symplectic variety. -/
theorem isGenericallySymplecticNormalVariety_cone :
    coneBracket.IsGenericallySymplecticNormalVariety := by
  have hft : Algebra.FiniteType ℂ coneAlgebra := coneAlgebra_finiteType
  have hnor : IsIntegrallyClosed coneAlgebra := cone_isIntegrallyClosed
  refine ⟨hft, inferInstance,
    fun m _ ↦ IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors m),
    fun m _ ↦ isIntegrallyClosed_of_isLocalization _ m.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors m),
    (PrimeSpectrum.basicOpen coneA : Set (PrimeSpectrum coneAlgebra)),
    PrimeSpectrum.isOpen_basicOpen, PrimeSpectrum.isOpen_basicOpen.dense ?_, fun m hm hU ↦ ?_⟩
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ ?_⟩
    simpa [coneA] using congrArg Subtype.val (Ideal.mem_bot.1 h)
  · obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
    exact ⟨cone_isRegularLocalRing χ hU, cone_nondegenerate χ fun h ↦ hU (by
      subst h; exact coneVertex_values.1)⟩

/-- At the vertex the cone is singular and its bracket degenerates. -/
theorem cone_vertex :
    ∃ m : Ideal coneAlgebra, ∃ _ : m.IsMaximal,
      ¬ IsRegularLocalRing (Localization.AtPrime m) ∧ ¬ coneBracket.IsNondegenerateAt m := by
  have hmax : (RingHom.ker coneVertex).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ _ c, coneVertex.commutes c⟩
  exact ⟨_, hmax, cone_vertex_singular, fun h ↦
    cone_degenerate.2.2 (h _ cone_degenerate.1 cone_degenerate.2.1)⟩

/-! ### A bracket that degenerates at smooth points -/

/-- The plane with `{x, y} = x` is generically symplectic. -/
theorem isGenericallySymplecticNormalVariety_X :
    (PoissonPlane.planeBracket
      (X 0 : PoissonPlane.Plane ℂ)).IsGenericallySymplecticNormalVariety := by
  refine ⟨inferInstance, inferInstance, fun m _ ↦ (plane_localRing m).1,
    fun m _ ↦ (plane_localRing m).2.1,
    (PrimeSpectrum.basicOpen (X 0 : PoissonPlane.Plane ℂ) : Set _),
    PrimeSpectrum.isOpen_basicOpen, PrimeSpectrum.isOpen_basicOpen.dense ?_,
    fun m hm hU ↦ ⟨(plane_localRing m).2.2, fun a ha hb ↦ plane_nondegenerate m hm a ha fun b ↦ ?_⟩⟩
  · exact ⟨⟨⊥, Ideal.isPrime_bot⟩, fun h ↦ X_ne_zero _ (Ideal.mem_bot.1 h)⟩
  · have h := hb b
    rw [PoissonPlane.planeBracket_apply] at h
    rw [PoissonPlane.planeBracket_apply, one_mul]
    exact (hm.isPrime.mem_or_mem h).resolve_left hU

/-- The plane with `{x, y} = x` is no symplectic variety: it degenerates on a line of smooth
points. -/
theorem not_isHolomorphicSymplecticVariety_X :
    ¬ (PoissonPlane.planeBracket (X 0 : PoissonPlane.Plane ℂ)).IsHolomorphicSymplecticVariety := by
  intro h
  have := origin_isMaximal
  have h0 : (X 0 : PoissonPlane.Plane ℂ) ∈ vanishingIdeal ℂ {(0 : Fin 2 → ℂ)} :=
    (mem_vanishingIdeal_singleton_iff _ _).2 (by simp)
  exact X_zero_notMem_sq <| h.nondegenerate _ (plane_localRing _).2.2 (X 0) h0
    fun b ↦ Ideal.mul_mem_right _ _ h0

/-! ### The generic point of a line -/

/-- The field of rational functions is no algebra of finite type over `ℂ`. -/
theorem not_finiteType_ratFunc : ¬ Algebra.FiniteType ℂ (RatFunc ℂ) := fun _ ↦ by
  have := finite_of_finite_type_of_isJacobsonRing ℂ (RatFunc ℂ)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)
    (K := RatFunc ℂ)).surjective (algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X)
  rw [IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ)] at hc
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective ℂ hc).symm

/-- The rational functions, with zero bracket on their one point, are no symplectic variety. -/
theorem not_isHolomorphicSymplecticVariety_ratFunc :
    ¬ (PoissonPlane.zeroBracket ℂ (RatFunc ℂ)).IsHolomorphicSymplecticVariety :=
  fun h ↦ not_finiteType_ratFunc h.finiteType

/-- They are no normal generically symplectic variety either. -/
theorem not_isGenericallySymplecticNormalVariety_ratFunc :
    ¬ (PoissonPlane.zeroBracket ℂ (RatFunc ℂ)).IsGenericallySymplecticNormalVariety :=
  fun h ↦ not_finiteType_ratFunc h.finiteType

/-! ### A surface that is not normal -/

/-- The cuspidal cylinder is not a normal generically symplectic variety. -/
theorem not_isGenericallySymplecticNormalVariety_cusp :
    ¬ cuspBracket.IsGenericallySymplecticNormalVariety := fun h ↦
  cusp_not_isIntegrallyClosed (generic_isIntegrallyClosed _ _ h)

/-! ### Products and cotangent bundles -/

/-- The bracket of the symplectic plane spans all tangent vectors. -/
theorem isHolonomic_plane : IsHolonomic (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)) :=
  isHolonomic_of_bracket_eq (x := fun i : Fin 2 ↦ X i) (h := ![-X 1, X 0]) adjoin_range_X
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [PoissonPlane.planeBracket_apply]

/-- Polynomials over a reduced algebra of finite type, as a tensor product, form one. -/
theorem tensor_mvPolynomial (R σ : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [IsReduced R] [Finite σ] :
    Algebra.FiniteType ℂ (R ⊗[ℂ] MvPolynomial σ ℂ) ∧ IsReduced (R ⊗[ℂ] MvPolynomial σ ℂ) := by
  let f : R ⊗[ℂ] MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ R :=
    (algebraTensorAlgEquiv ℂ R).restrictScalars ℂ
  exact ⟨Algebra.FiniteType.equiv (Algebra.FiniteType.trans (S := R) inferInstance inferInstance)
    f.symm, isReduced_of_injective f.toRingEquiv.toRingHom f.injective⟩

/-- The product of two symplectic planes is a symplectic variety. -/
theorem isHolomorphicSymplecticVariety_plane_prod_plane :
    ((PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ)).tensorProduct
      (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ))).IsHolomorphicSymplecticVariety :=
  have ⟨_, _⟩ := tensor_mvPolynomial (PoissonPlane.Plane ℂ) (Fin 2)
  (isHolonomic_plane.tensorProduct isHolonomic_plane).isHolomorphicSymplecticVariety

/-- The bracket of the cone spans the tangent vectors to the cone minus its vertex and to the
vertex. -/
theorem isHolonomic_cone : IsHolonomic coneBracket := by
  intro K _ _ _ φ δ hδ hker
  let H : coneAlgebra → coneAlgebra →ₗ[ℂ] K := fun h ↦ φ.toLinearMap ∘ₗ coneBracket.bracket h
  let V := Submodule.span K (Set.range H)
  have hHV : ∀ t h, t • H h ∈ V := fun t h ↦ V.smul_mem t (Submodule.subset_span ⟨h, rfl⟩)
  have hV : ∀ u ∈ V, IsTangentAt φ u := fun u ↦ isTangentAt_of_mem_span
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨hAB, hCB, hAC⟩ := coneBracket_values
  have hrel : φ coneA * φ coneC = φ coneB ^ 2 := by rw [← map_mul, coneA_mul_coneC, map_pow]
  have hδrel : φ coneA * δ coneC + δ coneA * φ coneC = 2 * φ coneB * δ coneB := by
    have h := congrArg δ coneA_mul_coneC
    rw [hδ, pow_two, hδ] at h
    linear_combination h
  -- it suffices to match the three generators
  suffices ∃ w ∈ V, w coneA = δ coneA ∧ w coneB = δ coneB ∧ w coneC = δ coneC by
    obtain ⟨w, hw, hA, hB, hC⟩ := this
    rw [hδ.eq_of_adjoin (hV w hw) adjoin_cone]
    · exact hw
    · rintro g (rfl | rfl | rfl)
      exacts [hA.symm, hB.symm, hC.symm]
  by_cases hA : φ coneA = 0
  · have hB : φ coneB = 0 := by
      rw [hA, zero_mul] at hrel
      exact pow_eq_zero_iff two_ne_zero |>.1 hrel.symm
    by_cases hC : φ coneC = 0
    · exact ⟨0, zero_mem _, (hker _ hA).symm, (hker _ hB).symm, (hker _ hC).symm⟩
    · refine ⟨(-δ coneC / (-2 * φ coneC)) • H coneB, hHV _ _, ?_, ?_, ?_⟩
      · simp [H, PoissonPlane.bracket_swap coneBracket coneA coneB, hAB, hA, hker _ hA]
      · simp [H, coneBracket.bracket_self, hker _ hB]
      · simp [H, PoissonPlane.bracket_swap coneBracket coneC coneB, hCB, map_ofNat]
        field_simp
  · refine ⟨(-δ coneA / (2 * φ coneA)) • H coneB + (δ coneB / (2 * φ coneA)) • H coneA,
      add_mem (hHV _ _) (hHV _ _), ?_, ?_, ?_⟩
    · simp [H, coneBracket.bracket_self, PoissonPlane.bracket_swap coneBracket coneA coneB, hAB,
        map_ofNat]
      field_simp
    · simp [H, coneBracket.bracket_self, hAB, map_ofNat]
      field_simp
    · simp [H, PoissonPlane.bracket_swap coneBracket coneC coneB, hCB, hAC, map_ofNat]
      field_simp
      linear_combination (-2) * hδrel

/-- The product of the plane and the cone is a symplectic variety, singular along the plane. -/
theorem isHolomorphicSymplecticVariety_cone_prod_plane :
    (coneBracket.tensorProduct
      (PoissonPlane.planeBracket (1 : PoissonPlane.Plane ℂ))).IsHolomorphicSymplecticVariety :=
  have : Algebra.FiniteType ℂ coneAlgebra := coneAlgebra_finiteType
  have ⟨_, _⟩ := tensor_mvPolynomial coneAlgebra (Fin 2)
  (isHolonomic_cone.tensorProduct isHolonomic_plane).isHolomorphicSymplecticVariety

/-- The cotangent bundle of a reduced group is a symplectic variety. -/
theorem isHolomorphicSymplecticVariety_cotangent (G : ComplexAlgebraicGroup)
    [IsReduced G.functions]
    (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)))
    (hT : T.IsCotangent) : T.poisson.IsHolomorphicSymplecticVariety := by
  obtain ⟨e, he⟩ := hT
  let b := Module.finBasis ℂ G.LieAlg
  obtain ⟨_, _⟩ := tensor_mvPolynomial G.functions (Fin (Module.finrank ℂ G.LieAlg))
  let f : T.carrier ≃ₐ[ℂ] G.functions ⊗[ℂ] MvPolynomial (Fin (Module.finrank ℂ G.LieAlg)) ℂ :=
    e.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl (SymmetricAlgebra.equivMvPolynomial b))
  have : IsReduced T.carrier := isReduced_of_injective f.toRingEquiv.toRingHom f.injective
  have : Algebra.FiniteType ℂ T.carrier := Algebra.FiniteType.equiv inferInstance f.symm
  exact (isHolonomic_cotangent he).isHolomorphicSymplecticVariety

/-- The cotangent bundle of `𝔾_m` is a symplectic variety. -/
theorem isHolomorphicSymplecticVariety_cotangent_multiplicativeGroup
    (T : HamiltonianAlgebra
      (Sum.elim (fun _ : Unit ↦ multiplicativeGroup) (fun _ : Unit ↦ multiplicativeGroup)))
    (hT : T.IsCotangent) : T.poisson.IsHolomorphicSymplecticVariety :=
  have : IsReduced multiplicativeGroup.functions :=
    inferInstanceAs (IsReduced (LaurentPolynomial ℂ))
  isHolomorphicSymplecticVariety_cotangent multiplicativeGroup T hT

/-! ### A composite that is not normal -/

open FurtherTheorems.MooreTachikawa Supplements.Hamiltonian in
/-- The composite of two symplectic affine spaces that share the group `SL₂` need not be normal, so
that normality is not asked of a symplectic variety. -/
theorem exists_isComposite_not_normal :
    ∃ (X : Correspondence trivialGroup (ComplexAlgebraicGroup.specialLinear 2))
      (Y : Correspondence (ComplexAlgebraicGroup.specialLinear 2) trivialGroup)
      (Z : Correspondence trivialGroup trivialGroup),
      Nonempty (X.carrier ≃ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ∧
        Nonempty (Y.carrier ≃ₐ[ℂ] MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ∧ X.IsComposite Y Z ∧
          Z.poisson.IsHolomorphicSymplecticVariety ∧
            ¬ Z.poisson.IsGenericallySymplecticNormalVariety := by
  obtain ⟨Z, hZ⟩ := planesTo.exists_isComposite planesFrom (isReductive_specialLinear 2)
  obtain ⟨m, hm, h⟩ := exists_not_isDomain_localization hZ
  exact ⟨planesTo, planesFrom, Z, ⟨tensorEquivSum ℂ (Fin 2) (Fin 2) ℂ⟩,
    ⟨tensorEquivSum ℂ (Fin 2) (Fin 2) ℂ⟩, hZ, Z.isSymplectic, fun hn ↦ h (hn.isDomain m)⟩

end HamiltonianVarietySanity

end
