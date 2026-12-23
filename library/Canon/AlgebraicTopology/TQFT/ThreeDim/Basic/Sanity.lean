import Canon.AlgebraicTopology.TQFT.ThreeDim.Basic

section ThreeDimBasicSanity

open CategoryTheory MonoidalCategory Polynomial ClosedOrientedManifold
open scoped TensorProduct

noncomputable section

universe u v w

variable {K : Type v} [Field K] {C : OrientedBordismCategory.{u} 2} {S : DisjointUnionBraiding C}

namespace RepresentationCat

/-- Degenerate case: a 3-dimensional TQFT assigns a line to the empty surface, `V(∅) ≅ K`.
Catalogue: qt-def-3-dimensional-tqft. -/
theorem finrank_obj_tensorUnit (Z : RepresentationCat K S) :
    Module.finrank K (Z.toFunctor.obj (𝟙_ S.Cob)) = 1 := by
  rw [← (Functor.Monoidal.εIso Z.toFunctor).toLinearEquiv.finrank_eq]
  exact Module.finrank_self K

/-- Characterisation (easiest instance): `V(Σ ⊔ Σ') ≅ V(Σ) ⊗ V(Σ')`, so dimensions multiply.
Catalogue: qt-def-3-dimensional-tqft. -/
theorem finrank_obj_tensorObj (Z : RepresentationCat K S) (Y Y' : S.Cob) :
    Module.finrank K (Z.toFunctor.obj (Y ⊗ Y')) =
      Module.finrank K (Z.toFunctor.obj Y) * Module.finrank K (Z.toFunctor.obj Y') := by
  rw [← (Functor.Monoidal.μIso Z.toFunctor Y Y').toLinearEquiv.finrank_eq]
  exact Module.finrank_tensorProduct

/-- Characterisation: the `tᵍ`-coefficient of the genus series is `dim V(Σ_g)`, for any surface
of `Cob(3)` homeomorphic to the genus-`g` polygon model (given that `dim V` agrees on them).
Catalogue: qt-not-genus-power-series-p-v-z-t-of-a-tqft. -/
theorem coeff_genusSeries (Z : RepresentationCat K S) (g d : ℕ) (Y : ClosedOrientedManifold.{u} 2)
    (hY : Nonempty (Y ≃ₜ Canon.Skein.ClosedSurface g))
    (hd : ∀ Y' : ClosedOrientedManifold.{u} 2, Nonempty (Y' ≃ₜ Canon.Skein.ClosedSurface g) →
      Module.finrank K (Z.toFunctor.obj (show S.Cob from Y')) = d) :
    PowerSeries.coeff g Z.genusSeries = d := by
  have h : ∃ Y : ClosedOrientedManifold.{u} 2, Nonempty (Y ≃ₜ Canon.Skein.ClosedSurface g) :=
    ⟨Y, hY⟩
  rw [genusSeries, PowerSeries.coeff_mk, dif_pos h, hd _ h.choose_spec]

/-- Default branch (never taken, a genus-`g` surface exists in every universe): with no surface of
genus `g` in the universe, the coefficient is `0`.
Catalogue: qt-not-genus-power-series-p-v-z-t-of-a-tqft. -/
theorem coeff_genusSeries_of_not_exists (Z : RepresentationCat K S) (g : ℕ)
    (h : ¬∃ Y : ClosedOrientedManifold.{u} 2, Nonempty (Y ≃ₜ Canon.Skein.ClosedSurface g)) :
    PowerSeries.coeff g Z.genusSeries = 0 := by
  rw [genusSeries, PowerSeries.coeff_mk, dif_neg h]

/-- Degenerate case: if every state space is a line, every coefficient of the genus series is at
most `1` (in both branches of the definition).
Catalogue: qt-not-genus-power-series-p-v-z-t-of-a-tqft. -/
theorem coeff_genusSeries_le_one (Z : RepresentationCat K S)
    (hZ : ∀ Y, Module.finrank K (Z.toFunctor.obj Y) = 1) (g : ℕ) :
    PowerSeries.coeff g Z.genusSeries ≤ 1 := by
  simp only [genusSeries, PowerSeries.coeff_mk]
  split_ifs
  · exact (congrArg (Nat.cast : ℕ → ℤ) (hZ _)).le
  · exact zero_le_one

/-- Characterisation: the genus series depends only on the state spaces up to isomorphism; TQFTs
with objectwise isomorphic state spaces have the same series.
Catalogue: qt-not-genus-power-series-p-v-z-t-of-a-tqft. -/
theorem genusSeries_congr (Z Z' : RepresentationCat K S)
    (e : ∀ Y : S.Cob, Z.toFunctor.obj Y ≅ Z'.toFunctor.obj Y) :
    Z.genusSeries = Z'.genusSeries := by
  ext g
  simp only [genusSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · exact congrArg _ (e (show S.Cob from h.choose)).toLinearEquiv.finrank_eq
  · rfl

end RepresentationCat

/-- Characterisation (easiest instance): connected `W₁`, `W₂`, `W` glued along a surface with `c`
components have `μ = c - 1` (`0` along a connected surface, `1` along two spheres).
Catalogue: qt-def-half-projective-tqft. -/
theorem ClosedOrientedManifold.Cobordism.gluingDefect_eq_of_connected {n : ℕ}
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Cobordism Y₀ Y₂) (c : ℕ) (hY : Nat.card (ConnectedComponents Y₁) = c)
    (h₁ : Nat.card (ConnectedComponents W₁.W) = 1) (h₂ : Nat.card (ConnectedComponents W₂.W) = 1)
    (h : Nat.card (ConnectedComponents W.W) = 1) : W₁.gluingDefect W₂ W = c - 1 := by
  rw [gluingDefect, hY, h₁, h₂, h]
  omega

/-- Degenerate case: gluing along the empty surface (a disjoint union, `b₀(W) = b₀(W₁) + b₀(W₂)`)
has `μ = 0`. Catalogue: qt-def-half-projective-tqft. -/
theorem ClosedOrientedManifold.Cobordism.gluingDefect_eq_zero_of_isEmpty {n : ℕ}
    {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n} (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
    (W : Cobordism Y₀ Y₂) (hY : IsEmpty Y₁)
    (h : Nat.card (ConnectedComponents W.W) =
      Nat.card (ConnectedComponents W₁.W) + Nat.card (ConnectedComponents W₂.W)) :
    W₁.gluingDefect W₂ W = 0 := by
  have : IsEmpty (ConnectedComponents Y₁) := ⟨fun c => by
    obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
    exact hY.elim y⟩
  rw [gluingDefect, h, Nat.card_of_isEmpty (α := ConnectedComponents Y₁)]
  omega

namespace TQFT

variable (V : Type v) [AddCommGroup V] [Module K V]

/-- Agreement with the source: `Z_V(•₊) = V` (with the trailing unit of `finTensor`).
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem vectorSpaceObj_positive :
    vectorSpaceObj K V (fun _ : Fin 1 => true) = ModuleCat.of K V ⊗ 𝟙_ (ModuleCat.{v} K) :=
  rfl

/-- Agreement with the source: `Z_V(•₋) = V^*`.
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem vectorSpaceObj_negative :
    vectorSpaceObj K V (fun _ : Fin 1 => false) =
      ModuleCat.of K (Module.Dual K V) ⊗ 𝟙_ (ModuleCat.{v} K) :=
  rfl

/-- Degenerate case: `Z_V(∅) = K`, the empty sign sequence goes to the unit.
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem vectorSpaceObj_empty :
    vectorSpaceObj K V (Fin.elim0 : Fin 0 → Bool) = 𝟙_ (ModuleCat.{v} K) :=
  rfl

/-- Degenerate case: for `V = 0` the copairing `K → V^* ⊗ V` is zero.
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem coevaluationDual_eq_zero_of_subsingleton [FiniteDimensional K V] [Subsingleton V] :
    coevaluationDual K V = 0 := by
  refine LinearMap.ext fun a => ?_
  rw [LinearMap.zero_apply]
  induction coevaluationDual K V a using TensorProduct.induction_on with
  | zero => rfl
  | tmul φ v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The circle `ev ∘ coev' : ∅ → ∅` evaluates to `dim V`.
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem contractLeft_coevaluationDual_one [FiniteDimensional K V] :
    contractLeft K V (coevaluationDual K V 1) = Module.finrank K V := by
  rw [coevaluationDual, LinearMap.comp_apply, coevaluation_apply_one]
  simp only [LinearEquiv.coe_coe, map_sum, TensorProduct.comm_tmul, contractLeft_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  exact congrArg (Nat.cast : ℕ → K)
    (Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace K V)).symm

/-- Characterisation (snake identity): `∑ᵢ eᵢ^* ⊗ eᵢ`, read as the endomorphism
`v ↦ ∑ᵢ eᵢ^*(v) eᵢ`, is the identity of `V`.
Catalogue: qt-con-free-vector-space-tqft-via-evaluation-and-coevaluation. -/
theorem dualTensorHom_coevaluationDual_one [FiniteDimensional K V] :
    dualTensorHom K V V (coevaluationDual K V 1) = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  rw [coevaluationDual, LinearMap.comp_apply, coevaluation_apply_one]
  simp only [map_sum, LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.sum_apply,
    dualTensorHom_apply, Module.Basis.coord_apply, LinearMap.id_apply]
  exact (Module.Basis.ofVectorSpace K V).sum_repr v

end TQFT

/-- The reduction sends `ζ_p` to `1 + y`.
Catalogue: qt-not-reduction-map-z-p-f-p-y-y-p-1. -/
theorem cyclotomicReduction_root (p : ℕ) [Fact p.Prime] :
    cyclotomicReduction p (AdjoinRoot.root _) = 1 + AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

/-- Degenerate case `p = 2`: the target `F₂[y]/y` is `F₂`, so `ζ₂ = -1` is sent to `1 + 0 = 1`.
Catalogue: qt-not-reduction-map-z-p-f-p-y-y-p-1. -/
theorem cyclotomicReduction_two_root : cyclotomicReduction 2 (AdjoinRoot.root _) = 1 := by
  rw [cyclotomicReduction, AdjoinRoot.lift_root]
  have : AdjoinRoot.root (X ^ (2 - 1) : (ZMod 2)[X]) = 0 := by
    rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_self (f := (X ^ (2 - 1) : (ZMod 2)[X]))]
    exact congrArg _ (pow_one X).symm
  rw [this, add_zero]

/-- Characterisation: `ℤ[ζ_p] → F_p[y]/y^(p-1)` is an epimorphism (surjective).
Catalogue: qt-not-reduction-map-z-p-f-p-y-y-p-1. -/
theorem cyclotomicReduction_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (cyclotomicReduction p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro z
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  refine RingHom.mem_range.1 ?_
  induction g using Polynomial.induction_on with
  | C a =>
    refine RingHom.mem_range.2 ⟨(a.val : AdjoinRoot (cyclotomic p ℤ)), ?_⟩
    rw [map_natCast, AdjoinRoot.mk_C,
      ← map_natCast (AdjoinRoot.of (X ^ (p - 1) : (ZMod p)[X])) a.val, ZMod.natCast_zmod_val]
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul]
    refine mul_mem h (RingHom.mem_range.2 ⟨AdjoinRoot.root _ - 1, ?_⟩)
    rw [map_sub, map_one, cyclotomicReduction_root, AdjoinRoot.mk_X, add_sub_cancel_left]

/-- Characterisation (`Mat(R[y]/y^k) = Mat(R)[y]/y^k`): a matrix over `R[y]/y^k` is the sum of
its graded pieces, `A = ∑_{j<k} y^j A^[j]`.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem Matrix.sum_truncatedCoeff {R : Type*} [CommRing R] {m n : Type*} (k : ℕ)
    (A : Matrix m n (AdjoinRoot (X ^ k : R[X]))) :
    A = ∑ j ∈ Finset.range k,
      AdjoinRoot.root (X ^ k : R[X]) ^ j • (Matrix.truncatedCoeff k j A).map (AdjoinRoot.of _) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · ext i l
    obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (A i l)
    obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective ((∑ j ∈ Finset.range k,
      AdjoinRoot.root (X ^ k : R[X]) ^ j •
        (Matrix.truncatedCoeff k j A).map (AdjoinRoot.of (X ^ k : R[X]))) i l)
    rw [← hf, ← hg, Subsingleton.elim f g]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h : (1 : AdjoinRoot (X ^ 0 : R[X])) = 0 := by
      rw [← map_one (AdjoinRoot.mk (X ^ 0 : R[X])), ← AdjoinRoot.mk_self (f := (X ^ 0 : R[X]))]
      exact congrArg _ (pow_zero X).symm
    have := subsingleton_of_zero_eq_one h.symm
    ext i l
    exact Subsingleton.elim _ _
  ext i l
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.truncatedCoeff,
    smul_eq_mul]
  have hX : (X ^ k : R[X]) ≠ 1 := fun h => by
    simpa only [natDegree_one, natDegree_X_pow, hk.ne'] using congrArg natDegree h
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (A i l)
  have hg := natDegree_modByMonic_lt f (monic_X_pow k) hX
  rw [natDegree_X_pow] at hg
  rw [← hf, AdjoinRoot.modByMonicHom_mk]
  conv_lhs => rw [← modByMonic_add_div f (X ^ k), map_add, map_mul, AdjoinRoot.mk_self,
    zero_mul, add_zero, as_sum_range' _ k hg]
  simp only [map_sum, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
    AdjoinRoot.mk_X]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Degenerate case: the graded pieces of degree `≥ k` of a matrix over `R[y]/y^k` vanish.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem Matrix.truncatedCoeff_eq_zero_of_le {R : Type*} [CommRing R] {m n : Type*} {k j : ℕ}
    (hj : k ≤ j) (A : Matrix m n (AdjoinRoot (X ^ k : R[X]))) :
    Matrix.truncatedCoeff k j A = 0 := by
  nontriviality R
  ext i l
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective (A i l)
  rw [Matrix.truncatedCoeff, Matrix.map_apply, Matrix.zero_apply, ← hf, AdjoinRoot.modByMonicHom_mk]
  refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (monic_X_pow k)).trans_le ?_)
  rw [degree_X_pow]
  exact_mod_cast hj

/-- Degenerate case: the graded pieces of the identity matrix are `1` in degree `0` and `0` above.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem Matrix.truncatedCoeff_one {R : Type*} [CommRing R] [Nontrivial R] {m : Type*}
    [DecidableEq m] {k : ℕ} (hk : 0 < k) (j : ℕ) :
    Matrix.truncatedCoeff k j (1 : Matrix m m (AdjoinRoot (X ^ k : R[X]))) =
      if j = 0 then 1 else 0 := by
  have h1 : AdjoinRoot.modByMonicHom (monic_X_pow k) (1 : AdjoinRoot (X ^ k : R[X])) = 1 := by
    rw [← map_one (AdjoinRoot.mk (X ^ k : R[X])), AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff (monic_X_pow k)).2]
    rw [degree_one, degree_X_pow]
    exact_mod_cast hk
  ext i l
  by_cases hil : i = l <;> by_cases hj : j = 0 <;>
    simp only [Matrix.truncatedCoeff, Matrix.map_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      Matrix.one_apply, Matrix.zero_apply, ne_eq, not_false_eq_true, hil, hj, h1, coeff_one,
      map_zero, coeff_zero, ↓reduceIte]

/-- Degenerate case: the graded pieces of the identity map, in equal bases, are the identity
matrix in degree `0` and `0` in degrees `1, …, p - 2`.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem LinearMap.cyclotomicGradedPiece_id {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M]
    [Module (AdjoinRoot (cyclotomic p ℤ)) M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι (AdjoinRoot (cyclotomic p ℤ)) M) (j : ℕ) :
    (LinearMap.id : M →ₗ[AdjoinRoot (cyclotomic p ℤ)] M).cyclotomicGradedPiece b b j =
      if j = 0 then 1 else 0 := by
  rw [cyclotomicGradedPiece, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.truncatedCoeff_one (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) j

/-- Characterisation (item 3): the reduced matrix of `f` is the sum of its graded pieces,
`V^p(f) = ∑_{j ≤ p-2} y^j V_p^[j](f)`.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem LinearMap.sum_cyclotomicGradedPiece {p : ℕ} [Fact p.Prime] {M N : Type*}
    [AddCommGroup M] [Module (AdjoinRoot (cyclotomic p ℤ)) M] [AddCommGroup N]
    [Module (AdjoinRoot (cyclotomic p ℤ)) N] (f : M →ₗ[AdjoinRoot (cyclotomic p ℤ)] N)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (b : Module.Basis ι (AdjoinRoot (cyclotomic p ℤ)) M)
    (c : Module.Basis κ (AdjoinRoot (cyclotomic p ℤ)) N) :
    (LinearMap.toMatrix b c f).map (cyclotomicReduction p) =
      ∑ j ∈ Finset.range (p - 1), AdjoinRoot.root (X ^ (p - 1) : (ZMod p)[X]) ^ j •
        (f.cyclotomicGradedPiece b c j).map (AdjoinRoot.of _) :=
  Matrix.sum_truncatedCoeff (p - 1) _

/-- Test (`ζ_p ↦ 1 + y`, at `p = 3`): multiplication by `ζ₃` on the free rank-one module, in the
singleton basis, has degree-one graded piece `1`.
Catalogue: qt-con-graded-pieces-v-p-j-m-of-the-reduced-tqft. -/
theorem LinearMap.cyclotomicGradedPiece_lsmul_root_three [Fact (Nat.Prime 3)] :
    (LinearMap.lsmul (AdjoinRoot (cyclotomic 3 ℤ)) (AdjoinRoot (cyclotomic 3 ℤ))
      (AdjoinRoot.root _)).cyclotomicGradedPiece (Module.Basis.singleton Unit _)
      (Module.Basis.singleton Unit _) 1 = 1 := by
  ext i l
  simp only [LinearMap.cyclotomicGradedPiece, Matrix.truncatedCoeff, Matrix.map_apply,
    LinearMap.toMatrix_apply, Module.Basis.singleton_apply, Module.Basis.singleton_repr,
    LinearMap.lsmul_apply, smul_eq_mul, mul_one, cyclotomicReduction, AdjoinRoot.lift_root,
    Matrix.one_apply, Subsingleton.elim i l, ↓reduceIte]
  have h : (1 + AdjoinRoot.root _ : AdjoinRoot (X ^ (3 - 1) : (ZMod 3)[X])) =
      AdjoinRoot.mk _ (1 + X) := by
    rw [map_add, map_one, AdjoinRoot.mk_X]
  rw [h, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_X_pow _)).2]
  · rw [coeff_add, coeff_one, coeff_X_one]
    rfl
  · rw [degree_X_pow]
    compute_degree!

end
end ThreeDimBasicSanity
