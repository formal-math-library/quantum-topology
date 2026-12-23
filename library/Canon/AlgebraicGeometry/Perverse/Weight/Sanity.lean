import Canon.AlgebraicGeometry.Perverse.Weight
import Mathlib.FieldTheory.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Spectrum.Prime.Topology

open CategoryTheory Polynomial

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Degenerate case: `S_∅` is empty, since an `∅`-scheme is empty and a connected scheme is not. -/
theorem isEmpty_affineConnectedEtale_empty : IsEmpty (∅ : Scheme.{u}).AffineConnectedEtale := by
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨-, hU⟩ := U.property
  obtain ⟨x⟩ := hU.toNonempty
  exact isEmptyElim (show ↥(∅ : Scheme.{u}) from U.obj.hom.base x)

/-- For a field `K`, the identity `Spec K → Spec K` is an object of `S_{Spec K}`. -/
theorem affineConnectedEtale_id_spec_field (K : Type u) [Field K] :
    (Spec (CommRingCat.of K)).affineConnectedEtale (Etale.mk (𝟙 (Spec (CommRingCat.of K)))) := by
  have : IsDomain (CommRingCat.of K) := inferInstanceAs (IsDomain K)
  exact ⟨inferInstanceAs (IsAffine (Spec (CommRingCat.of K))),
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of K)))⟩

/-- Non-instance: the identity of `Spec (K × K)` is an affine étale `Spec (K × K)`-scheme that is
not an object of `S_{Spec (K × K)}`, because `Spec (K × K)` is not connected. -/
theorem not_affineConnectedEtale_id_spec_prod (K : Type u) [Field K] :
    ¬ (Spec (CommRingCat.of (K × K))).affineConnectedEtale
      (Etale.mk (𝟙 (Spec (CommRingCat.of (K × K))))) := by
  rintro ⟨-, h⟩
  have h' : ConnectedSpace (PrimeSpectrum (K × K)) := h
  have hs : ConnectedSpace (PrimeSpectrum K ⊕ PrimeSpectrum K) :=
    (PrimeSpectrum.primeSpectrumProdHomeo).connectedSpace_iff.mp h'
  rcases isClopen_iff.mp (isClopen_range_inl (X := PrimeSpectrum K) (Y := PrimeSpectrum K))
    with he | he
  · exact (Set.range_nonempty Sum.inl).ne_empty he
  · have : (Sum.inr default : PrimeSpectrum K ⊕ PrimeSpectrum K) ∈ Set.range Sum.inl :=
      he ▸ Set.mem_univ _
    simp only [Set.mem_range, reduceCtorEq, exists_const] at this

end AlgebraicGeometry.Scheme

namespace FrobeniusModule

/-- The one-dimensional module `ℂ` over `k = F_2`, with a model of degree `n` on which
the geometric Frobenius acts by a nonzero scalar `a`. -/
def scalar (n : ℕ+) (a : ℂ) (ha : a ≠ 0) : FrobeniusModule (ZMod 2) ℂ where
  V := ℂ
  degree := n
  frobenius := LinearEquiv.smulOfNeZero ℂ ℂ a ha

/-- The zero space over `k = F_2`, with the identity as Frobenius. -/
def zero : FrobeniusModule (ZMod 2) ℂ where
  V := Unit
  degree := 1
  frobenius := LinearEquiv.refl ℂ Unit

/-- The Tate twist `Q̄_ℓ(-1)` over `F_2`, on which the geometric Frobenius acts by
`q = 2`. -/
def tateTwist : FrobeniusModule (ZMod 2) ℂ :=
  scalar 1 2 two_ne_zero

/-- An endomorphism acting on a nonzero space as the scalar `c` has the single eigenvalue
`c`. -/
theorem hasEigenvalue_iff_of_forall_apply_eq_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (f : Module.End ℂ V) (c : ℂ) (hf : ∀ v, f v = c • v) (μ : ℂ) :
    f.HasEigenvalue μ ↔ μ = c := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have h1 : (μ - c) • v = 0 := by rw [sub_smul, ← hv.apply_eq_smul, hf, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right hv.2)
  · rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (hf v), hv⟩

/-- The weights of a module over `F_2` on which the Frobenius acts as the scalar `c`. -/
theorem weights_eq_of_forall_apply_eq_smul (M : FrobeniusModule (ZMod 2) ℂ) [Nontrivial M.V]
    (c : ℂ) (hf : ∀ v, (M.frobenius : Module.End ℂ M.V) v = c • v) :
    M.weights = {w : ℤ | IsAlgebraic ℚ c ∧ ∀ β : ℂ, aeval β (minpoly ℚ c) = 0 →
      ‖β‖ = ((Fintype.card (ZMod 2) : ℝ) ^ (M.degree : ℕ)) ^ ((w : ℝ) / 2)} := by
  ext w
  simp only [weights, IsWeilNumber, Set.mem_ofPred_eq, Nat.cast_pow]
  constructor
  · rintro ⟨α, hα, h⟩
    have hα' := (hasEigenvalue_iff_of_forall_apply_eq_smul
      (M.frobenius : Module.End ℂ M.V) c hf α).1 hα
    subst hα'
    exact h
  · intro h
    exact ⟨c, (hasEigenvalue_iff_of_forall_apply_eq_smul
      (M.frobenius : Module.End ℂ M.V) c hf c).2 rfl, h⟩

/-- A rational `r` satisfies the weight condition for `w` relative to `Q` iff
`|r| = Q ^ (w / 2)`. -/
theorem weightCondition_ratCast_iff {K : Type*} [Field K] [CharZero K] (Q : ℝ) (w : ℤ) (r : ℚ) :
    (IsAlgebraic ℚ (r : K) ∧ ∀ β : ℂ, aeval β (minpoly ℚ (r : K)) = 0 →
      ‖β‖ = Q ^ ((w : ℝ) / 2)) ↔ |(r : ℝ)| = Q ^ ((w : ℝ) / 2) := by
  rw [← eq_ratCast (algebraMap ℚ K) r, minpoly.eq_X_sub_C]
  constructor
  · rintro ⟨-, h⟩
    rw [← Complex.norm_ratCast]
    exact h r (by simp only [aeval_sub, aeval_X, aeval_C, eq_ratCast, sub_self])
  · intro h
    refine ⟨isAlgebraic_algebraMap r, fun β hβ => ?_⟩
    simp only [map_sub, aeval_X, aeval_C, sub_eq_zero] at hβ
    rw [hβ, eq_ratCast, Complex.norm_ratCast, h]

/-- For `Q > 1`, `Q = Q ^ (w / 2)` exactly when `w = 2`. -/
theorem self_eq_rpow_iff {Q : ℝ} (hQ : 1 < Q) (w : ℤ) : Q = Q ^ ((w : ℝ) / 2) ↔ w = 2 := by
  have h : Q ^ (1 : ℝ) = Q ^ ((w : ℝ) / 2) ↔ (1 : ℝ) = (w : ℝ) / 2 :=
    Real.rpow_right_inj (by linarith) hQ.ne'
  rw [Real.rpow_one] at h
  rw [h, eq_comm, div_eq_one_iff_eq two_ne_zero]
  constructor <;> intro h' <;> exact_mod_cast h'

/-- The Tate twist `Q̄_ℓ(-1)` over `F_2` (geometric Frobenius acting by `2`) has weights
`{2}`. The arithmetic Frobenius would give `{-2}`, the normalisation `q ^ w` would give `{1}`. -/
theorem weights_tateTwist : tateTwist.weights = {2} := by
  have : Nontrivial tateTwist.V := inferInstanceAs (Nontrivial ℂ)
  rw [weights_eq_of_forall_apply_eq_smul tateTwist 2
    (fun _ ↦ rfl)]
  ext w
  have hc : ((Fintype.card (ZMod 2) : ℝ) ^ (tateTwist.degree : ℕ)) = 2 := by
    show ((Fintype.card (ZMod 2) : ℝ) ^ ((1 : ℕ+) : ℕ)) = 2
    rw [ZMod.card, PNat.one_coe, pow_one, Nat.cast_ofNat]
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hc, show (2 : ℂ) = ((2 : ℚ) : ℂ) by norm_num,
    weightCondition_ratCast_iff, show |((2 : ℚ) : ℝ)| = 2 by norm_num]
  exact self_eq_rpow_iff (by norm_num) w

/-- Characterisation in its easiest instance (weights do not depend on the model): the
restriction of `Q̄_ℓ(-1)` to `F_4`, where Frobenius acts by `4` relative to `q^n = 4`, still has
weights `{2}`. Forgetting the degree (weights relative to `q = 2`) would give `{4}`. -/
theorem weights_restrict_tateTwist : (tateTwist.restrict 2).weights = {2} := by
  have : Nontrivial (tateTwist.restrict 2).V := inferInstanceAs (Nontrivial ℂ)
  have hf : ∀ v, ((tateTwist.restrict 2).frobenius : Module.End ℂ (tateTwist.restrict 2).V) v =
      (4 : ℂ) • v := by
    intro v
    change (tateTwist.frobenius ^ ((2 : ℕ+) : ℕ)) v = (4 : ℂ) • v
    rw [PNat.val_ofNat, pow_two]
    change tateTwist.frobenius (tateTwist.frobenius v) = (4 : ℂ) • v
    change (2 : ℂ) • (2 : ℂ) • (v : ℂ) = (4 : ℂ) • (v : ℂ)
    rw [smul_smul]
    norm_num
  rw [weights_eq_of_forall_apply_eq_smul _ 4 hf]
  ext w
  have hc : ((Fintype.card (ZMod 2) : ℝ) ^ ((tateTwist.restrict 2).degree : ℕ)) = 4 := by
    show ((Fintype.card (ZMod 2) : ℝ) ^ ((1 * 2 : ℕ+) : ℕ)) = 4
    rw [ZMod.card, PNat.mul_coe, PNat.one_coe, PNat.val_ofNat]
    norm_num
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, hc, show (4 : ℂ) = ((4 : ℚ) : ℂ) by norm_num,
    weightCondition_ratCast_iff, show |((4 : ℚ) : ℝ)| = 4 by norm_num]
  exact self_eq_rpow_iff (by norm_num) w

/-- Degenerate case: the zero space has no weights (it has no Frobenius eigenvalue). -/
theorem weights_zero : zero.weights = ∅ := by
  have : Subsingleton zero.V := inferInstanceAs (Subsingleton Unit)
  refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨α, hα, -⟩ := hw
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  exact hv.2 (Subsingleton.elim v 0)

/-- Liouville's number is not zero (it is transcendental), so it is an admissible Frobenius
eigenvalue. -/
theorem liouvilleNumber_two_ne_zero : ((liouvilleNumber 2 : ℝ) : ℂ) ≠ 0 := by
  intro h
  have hT : Transcendental ℤ (liouvilleNumber 2) := transcendental_liouvilleNumber le_rfl
  rw [show liouvilleNumber 2 = 0 by exact_mod_cast h] at hT
  exact hT isAlgebraic_zero

/-- Non-instance: a transcendental Frobenius eigenvalue (Liouville's number) has no weight,
though the condition on the complex roots of its minimal polynomial (which is `0`) holds
vacuously. -/
theorem weights_scalar_liouvilleNumber :
    (scalar 1 (liouvilleNumber 2 : ℂ) liouvilleNumber_two_ne_zero).weights = ∅ := by
  have hZ : Transcendental ℤ (algebraMap ℝ ℂ (liouvilleNumber 2)) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).2
      (transcendental_liouvilleNumber le_rfl)
  have := IsLocalization.isAlgebraic (R := ℤ) ℚ (nonZeroDivisors ℤ)
  have hQ : Transcendental ℚ (algebraMap ℝ ℂ (liouvilleNumber 2)) := hZ.extendScalars ℚ
  have : Nontrivial (scalar 1 (liouvilleNumber 2 : ℂ) liouvilleNumber_two_ne_zero).V :=
    inferInstanceAs (Nontrivial ℂ)
  rw [weights_eq_of_forall_apply_eq_smul _ ((liouvilleNumber 2 : ℝ) : ℂ)
    (fun _ ↦ rfl)]
  refine Set.eq_empty_of_forall_notMem fun w hw ↦ ?_
  obtain ⟨halg, -⟩ := hw
  exact hQ halg

/-- `α ^ m` is a Weil number of weight `w` relative to `q ^ m` iff `α` is one relative to
`q` (`m ≥ 1`). Every complex conjugate of `α ^ m` is the `m`-th power of a complex conjugate of
`α`, and conversely. -/
theorem isWeilNumber_pow_iff {K : Type*} [Field K] [CharZero K] {q m : ℕ} (hm : 0 < m) (w : ℤ)
    (α : K) : IsWeilNumber (q ^ m) w (α ^ m) ↔ IsWeilNumber q w α := by
  have hpow : ∀ x : ℝ, 0 ≤ x →
      (((q ^ m : ℕ) : ℝ) ^ ((w : ℝ) / 2) = x ^ m ↔ (q : ℝ) ^ ((w : ℝ) / 2) = x) := by
    intro x hx
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg q), mul_comm,
      Real.rpow_mul_natCast (Nat.cast_nonneg q)]
    exact pow_left_inj₀ (Real.rpow_nonneg (Nat.cast_nonneg q) _) hx hm.ne'
  constructor
  · rintro ⟨halg, h⟩
    refine ⟨halg.of_pow hm, fun δ hδ ↦ ?_⟩
    have hdvd : minpoly ℚ α ∣ (minpoly ℚ (α ^ m)).comp (X ^ m) :=
      minpoly.dvd ℚ α (by rw [aeval_comp, map_pow, aeval_X, minpoly.aeval])
    have h1 : aeval (δ ^ m) (minpoly ℚ (α ^ m)) = 0 := by
      have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hδ
      rwa [aeval_comp, map_pow, aeval_X] at this
    have h2 := h _ h1
    rw [norm_pow] at h2
    exact (hpow _ (norm_nonneg δ)).1 h2.symm |>.symm
  · rintro ⟨halg, h⟩
    refine ⟨halg.pow m, fun β hβ ↦ ?_⟩
    have hF := IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have hmin : ∀ x : IntermediateField.adjoin ℚ {α},
        minpoly ℚ (algebraMap (IntermediateField.adjoin ℚ {α}) K x) = minpoly ℚ x :=
      minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin ℚ {α}) K).injective
    have hβ' : aeval β (minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ α ^ m)) = 0 := by
      rwa [← hmin, map_pow, IntermediateField.AdjoinSimple.algebraMap_gen]
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun s ↦ ⟨(Algebra.IsAlgebraic.isAlgebraic (self := hF) s).isIntegral,
        IsAlgClosed.splits _⟩) hβ'
    have hγ : aeval (φ (IntermediateField.AdjoinSimple.gen ℚ α)) (minpoly ℚ α) = 0 := by
      have := minpoly.aeval_algHom (f := φ) (x := IntermediateField.AdjoinSimple.gen ℚ α)
      rwa [IntermediateField.minpoly_gen] at this
    rw [← hφ, map_pow, norm_pow, h _ hγ]
    exact ((hpow _ (Real.rpow_nonneg (Nat.cast_nonneg q) _)).2 rfl).symm

/-- The `m`-th power of a linear automorphism, as an endomorphism, is the `m`-th power
of the endomorphism. -/
theorem toLinearMap_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] V)
    (m : ℕ) : ((e ^ m : V ≃ₗ[K] V) : Module.End K V) = (e : Module.End K V) ^ m := by
  apply LinearMap.ext
  intro v
  rw [LinearEquiv.coe_coe, LinearEquiv.coe_pow, Module.End.coe_pow]
  rfl

variable {k : Type*} [Field k] [Fintype k] {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]

/-- Characterisation (independence of the model): restriction to `F_{q^{nm}}` does not change
the weights. The eigenvalues of `F^m` are the `α^m`, and `α^m` is a Weil number of weight `w`
relative to `q^{nm}` iff `α` is one relative to `q^n`. -/
theorem weights_restrict (M : FrobeniusModule k E) (m : ℕ+) :
    (M.restrict m).weights = M.weights := by
  have hq : Fintype.card k ^ ((M.restrict m).degree : ℕ) =
      (Fintype.card k ^ (M.degree : ℕ)) ^ (m : ℕ) := by
    rw [← pow_mul]
    rfl
  have hF : ∀ β, Module.End.HasEigenvalue
      ((M.restrict m).frobenius : Module.End E (M.restrict m).V) β ↔
      Module.End.HasEigenvalue ((M.frobenius : Module.End E M.V) ^ (m : ℕ)) β := by
    intro β
    rw [← toLinearMap_pow]
    exact Iff.rfl
  ext w
  simp only [weights, Set.mem_ofPred_eq]
  rw [hq]
  constructor
  · rintro ⟨β, hβ, hw⟩
    rw [hF] at hβ
    have hne : (spectrum E (M.frobenius : Module.End E M.V)).Nonempty := by
      obtain ⟨v, hv⟩ := hβ.exists_hasEigenvector
      have : Nontrivial M.V := ⟨⟨v, 0, hv.2⟩⟩
      exact spectrum.nonempty_of_isAlgClosed_of_finiteDimensional E _
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_nonempty hne] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    exact ⟨α, Module.End.hasEigenvalue_iff_mem_spectrum.2 hα,
      (isWeilNumber_pow_iff m.pos w α).1 hw⟩
  · rintro ⟨α, hα, hw⟩
    refine ⟨α ^ (m : ℕ), ?_, (isWeilNumber_pow_iff m.pos w α).2 hw⟩
    rw [hF, Module.End.hasEigenvalue_iff_mem_spectrum]
    rw [Module.End.hasEigenvalue_iff_mem_spectrum] at hα
    exact spectrum.pow_image_subset _ _ ⟨α, hα, rfl⟩

omit [CharZero E] [IsAlgClosed E] in
/-- A linear isomorphism intertwining `f` and `g` carries eigenvalues of `f` to
eigenvalues of `g`. -/
theorem hasEigenvalue_of_intertwine {V W : Type*} [AddCommGroup V] [Module E V]
    [AddCommGroup W] [Module E W] (e : V ≃ₗ[E] W) (f : Module.End E V) (g : Module.End E W)
    (h : ∀ v, e (f v) = g (e v)) {α : E} (hα : f.HasEigenvalue α) : g.HasEigenvalue α := by
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e v) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, ← h, Module.End.mem_eigenspace_iff.1 hv.1, map_smul]
  · rw [ne_eq, LinearEquiv.map_eq_zero_iff]
    exact hv.2

/-- Isomorphic modules have the same weights. -/
theorem weights_eq_of_iso {M N : FrobeniusModule k E} (e : M.Iso N) : M.weights = N.weights := by
  have h' : ∀ v, e.toLinearEquiv.symm (N.frobenius v) = M.frobenius (e.toLinearEquiv.symm v) := by
    intro v
    rw [LinearEquiv.symm_apply_eq, e.map_frobenius, LinearEquiv.apply_symm_apply]
  ext w
  simp only [weights, Set.mem_ofPred_eq, e.degree_eq]
  constructor
  · rintro ⟨α, hα, hw⟩
    exact ⟨α, hasEigenvalue_of_intertwine e.toLinearEquiv _ _ e.map_frobenius hα, hw⟩
  · rintro ⟨α, hα, hw⟩
    exact ⟨α, hasEigenvalue_of_intertwine e.toLinearEquiv.symm _ _ h' hα, hw⟩

end FrobeniusModule

namespace FrobeniusCohomology

open AlgebraicGeometry Limits

variable {k : Type u} [Field k] [Fintype k] {E : Type*} [Field E] [CharZero E] [IsAlgClosed E]

/-- Characterisation: base change of a model over `L = F_{q^n}` to a finite extension `L'` does
not change the weights of its cohomology. -/
theorem weights_cohomology_baseChange (H : FrobeniusCohomology k E) (L L' : Type u) [Field L]
    [Fintype L] [Algebra k L] [Field L'] [Fintype L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] {Y : Scheme.{u}} (s : Y ⟶ Spec (CommRingCat.of L))
    (K : H.formalism.Fiber Y) (i : ℤ) :
    (H.cohomology L' (pullback.snd s (Spec.map (CommRingCat.ofHom (algebraMap L L'))))
      ((H.formalism.inverseImage
        (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap L L'))))).obj K) i).weights =
      (H.cohomology L s K i).weights := by
  obtain ⟨m, ⟨e⟩⟩ := H.cohomology_baseChange L L' s K i
  rw [FrobeniusModule.weights_eq_of_iso e, FrobeniusModule.weights_restrict]

/-- `(f ≫ g)^* K ≅ f^* (g^* K)`, from the pseudofunctor's `mapComp`. -/
def inverseImageCompIso (H : FrobeniusCohomology k E) {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ Z) (K : H.formalism.Fiber Z) :
    (H.formalism.inverseImage (f ≫ g)).obj K ≅
      (H.formalism.inverseImage f).obj ((H.formalism.inverseImage g).obj K) :=
  (Cat.Hom.toNatIso (H.formalism.sheaves.mapComp g.op.toLoc f.op.toLoc)).app K

/-- `(𝟙 X)^* K ≅ K`, from the pseudofunctor's `mapId`. -/
def inverseImageIdIso (H : FrobeniusCohomology k E) {X : Scheme.{u}} (K : H.formalism.Fiber X) :
    (H.formalism.inverseImage (𝟙 X)).obj K ≅ K :=
  (Cat.Hom.toNatIso (H.formalism.sheaves.mapId ⟨Opposite.op X⟩)).app K

/-- Isomorphism invariance: isomorphic objects `K ≅ K'` of `D(X_o)` give the same weights of
`H^i(Y, K)`, for every model `u_L` of `u`. -/
theorem weights_eq_of_iso (H : FrobeniusCohomology k E) {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) {K K' : H.formalism.Fiber X} (φ : K ≅ K') (L : Type u)
    [Field L] [Fintype L] [Algebra k L] {Y : Scheme.{u}}
    (u : Y ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L)))) (i : ℤ) :
    H.weights sX K L u i = H.weights sX K' L u i := by
  obtain ⟨e⟩ := H.cohomology_iso L (u ≫ pullback.snd _ _) (u ≫ pullback.snd _ _) (Iso.refl Y)
    (Category.id_comp _) _ _
    (H.inverseImageIdIso _ ≪≫ (H.formalism.inverseImage (u ≫ pullback.fst _ _)).mapIso φ.symm) i
  exact FrobeniusModule.weights_eq_of_iso e

/-- Characterisation (independence of the model): two models `u₁ : Y₁ → X_o ⊗_k L₁` and
`u₂ : Y₂ → X_o ⊗_k L₂` of `u : Y → X` whose base changes to a common finite extension `L'` are
isomorphic over `X_o ⊗_k L'` (an isomorphism `e` of the base-changed schemes over `Spec L'`
compatible with the maps to `X_o`) give the same weights of `H^i(Y, K)`. -/
theorem weights_eq_of_baseChange_iso (H : FrobeniusCohomology k E) {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) (K : H.formalism.Fiber X) (L₁ L₂ L' : Type u) [Field L₁]
    [Fintype L₁] [Algebra k L₁] [Field L₂] [Fintype L₂] [Algebra k L₂] [Field L'] [Fintype L']
    [Algebra k L'] [Algebra L₁ L'] [IsScalarTower k L₁ L'] [Algebra L₂ L']
    [IsScalarTower k L₂ L'] {Y₁ Y₂ : Scheme.{u}}
    (u₁ : Y₁ ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L₁))))
    (u₂ : Y₂ ⟶ pullback sX (Spec.map (CommRingCat.ofHom (algebraMap k L₂))))
    (e : pullback (u₁ ≫ pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap L₁ L'))) ≅
      pullback (u₂ ≫ pullback.snd _ _) (Spec.map (CommRingCat.ofHom (algebraMap L₂ L'))))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _)
    (he' : e.hom ≫ pullback.fst _ _ ≫ u₂ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ u₁ ≫ pullback.fst _ _) (i : ℤ) :
    H.weights sX K L₁ u₁ i = H.weights sX K L₂ u₂ i := by
  rw [weights, weights, modelCohomology, modelCohomology,
    ← weights_cohomology_baseChange H L₁ L', ← weights_cohomology_baseChange H L₂ L']
  obtain ⟨f⟩ := H.cohomology_iso L' _ _ e he
    ((H.formalism.inverseImage (pullback.fst (u₁ ≫ pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (algebraMap L₁ L'))))).obj
        ((H.formalism.inverseImage (u₁ ≫ pullback.fst _ _)).obj K))
    ((H.formalism.inverseImage (pullback.fst (u₂ ≫ pullback.snd _ _)
      (Spec.map (CommRingCat.ofHom (algebraMap L₂ L'))))).obj
        ((H.formalism.inverseImage (u₂ ≫ pullback.fst _ _)).obj K))
    ((H.formalism.inverseImage e.hom).mapIso (H.inverseImageCompIso (pullback.fst _ _)
        (u₂ ≫ pullback.fst _ _) K).symm ≪≫
      (H.inverseImageCompIso e.hom (pullback.fst _ _ ≫ u₂ ≫ pullback.fst _ _) K).symm ≪≫
      eqToIso (by rw [he']) ≪≫
      H.inverseImageCompIso (pullback.fst _ _) (u₁ ≫ pullback.fst _ _) K) i
  exact FrobeniusModule.weights_eq_of_iso f

/-- The constant formalism `D(X) = *` on schemes, every `f^*` the identity. -/
def constFormalism : PullbackTensorFormalism.{0, 0} Scheme.{u} where
  sheaves := LocallyDiscrete.mkPseudofunctor
    (fun _ ↦ Cat.of (Discrete PUnit.{1}))
    (fun _ ↦ (Discrete.monoidalFunctor (MonoidHom.id PUnit.{1})).toCatHom)
    (fun _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (fun _ _ ↦ Cat.Hom.isoMk (Discrete.natIso fun _ ↦ Iso.refl _))
    (by intros; ext; rfl)
    (by intros; ext; rfl)
    (by intros; ext; rfl)
  monoidal := fun _ ↦ Discrete.monoidal PUnit.{1}
  inverseImageMonoidal := fun _ ↦ Discrete.monoidalFunctorMonoidal (MonoidHom.id PUnit.{1})

/-- Zero cohomology over the constant formalism; `H^i(Y, K)` over `L` is the zero space
of degree `[L : k]`. -/
def zeroCohomology : FrobeniusCohomology.{0, 0} k E where
  formalism := constFormalism
  cohomology L _ _ _ _ _ _ _ :=
    { V := PUnit
      degree := ⟨Module.finrank k L, Module.finrank_pos⟩
      frobenius := LinearEquiv.refl E PUnit }
  degree_cohomology _ _ _ _ _ _ _ _ := rfl
  cohomology_baseChange L L' _ _ _ _ _ _ _ _ _ _ _ _ :=
    ⟨⟨Module.finrank L L', Module.finrank_pos⟩,
      ⟨{ degree_eq := PNat.eq (Module.finrank_mul_finrank k L L').symm
         toLinearEquiv := LinearEquiv.refl E PUnit
         map_frobenius := fun _ ↦ rfl }⟩⟩
  cohomology_iso := by
    intros
    exact ⟨⟨rfl, LinearEquiv.refl E PUnit, fun _ ↦ rfl⟩⟩

/-- Instance: `FrobeniusCohomology k E`, with its base-change and transport fields, is
inhabited (zero cohomology over the constant formalism). -/
theorem nonempty_frobeniusCohomology : Nonempty (FrobeniusCohomology.{0, 0} k E) :=
  ⟨zeroCohomology⟩

end FrobeniusCohomology
