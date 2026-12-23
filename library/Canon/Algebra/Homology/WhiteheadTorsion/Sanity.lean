import Canon.Algebra.Homology.WhiteheadTorsion
import Canon.Lemmas.KTheory.BaseChangeMap
import Canon.Lemmas.KTheory.ScaledSimple
import Canon.Lemmas.KTheory.ScalingTorsion
import Canon.Lemmas.KTheory.TorsionUnique
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Tests for elementary and simple chain complexes and for the torsion of a chain isomorphism

The first part is about `ChainComplex.elementary`, the complex `E(M, n)` with `M` in degrees `n`
and `n - 1` joined by the identity.  The second part is about `BasedChainComplex.simple`, the
direct sum of the complexes `E(R^{k n}, n)`: its ranks, bases and differential are computed, it is
shown to be exact, and for a single summand the shape of `E(R^r, n)` is recovered.  The third
part is about `BasedChainComplex.isoTorsion`, the torsion of a chain isomorphism of based
complexes: it is trivial on identities, multiplicative, independent of the order in which the
degrees are taken, and it is computed on scalings of complexes with zero and with nonzero
differentials; over the rational numbers its determinant tells the degrees apart.  The fourth
part is about `BasedChainComplex.SimpleStabilization` and the torsion of its chain isomorphism: simple complexes and the complexes `R^r → R^r`, `x ↦ u x`, for a unit `u` have
simple stabilizations, complexes that are not acyclic have none, the torsion does not depend on
the stabilization, and the torsion of `R → R`, `x ↦ u x`, is the class of `u`.  The last part is
about `BasedChainComplex.baseChangeUnit`, the map `x ↦ x ⊗ 1` from a based complex to its base
change: it is semilinear, sends basis to basis, commutes with the differentials, and it is
injective or not with the ring homomorphism.
-/

noncomputable section

namespace ChainComplex.ElementarySanity

universe u

open CategoryTheory Limits

variable {V : Type*} [Category V] [HasZeroMorphisms V] [HasZeroObject V] (M : V) (n : ℤ)

/-- Value: the module of `E(M, n)` in degree `n` is `M`. -/
theorem elementary_X_self : Nonempty ((ChainComplex.elementary M n).X n ≅ M) :=
  ⟨HomologicalComplex.doubleXIso₀ _ _⟩

/-- Value: the module of `E(M, n)` in degree `n - 1` is `M`. -/
theorem elementary_X_pred : Nonempty ((ChainComplex.elementary M n).X (n - 1) ≅ M) :=
  ⟨HomologicalComplex.doubleXIso₁ _ _ (by omega)⟩

/-- Value: the module of `E(M, n)` in every degree other than `n` and `n - 1` is zero. -/
theorem elementary_isZero_X (i : ℤ) (h : i ≠ n) (h' : i ≠ n - 1) :
    IsZero ((ChainComplex.elementary M n).X i) :=
  HomologicalComplex.isZero_double_X _ _ i h h'

/-- Value: the differential `∂_n` of `E(M, n)` is an isomorphism: it is the identity of `M`
between the two copies of `M`. -/
theorem elementary_d_isIso : IsIso ((ChainComplex.elementary M n).d n (n - 1)) := by
  unfold ChainComplex.elementary
  rw [HomologicalComplex.double_d _ _ (by omega), Category.id_comp]
  infer_instance

/-- Value: every differential `∂_i` of `E(M, n)` with `i ≠ n` is zero. -/
theorem elementary_d_eq_zero (i j : ℤ) (h : i ≠ n) : (ChainComplex.elementary M n).d i j = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ _ i j h

/-- Non-degeneracy: for `M ≠ 0` the complex `E(M, n)` is not zero in degree `n`. -/
theorem elementary_not_isZero_X_self (hM : ¬ IsZero M) :
    ¬ IsZero ((ChainComplex.elementary M n).X n) := fun h =>
  hM (h.of_iso (HomologicalComplex.doubleXIso₀ (𝟙 M) _).symm)

/-- Property (an elementary complex is acyclic): `E(M, n)` is exact in every degree. -/
theorem elementary_exactAt {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] (M : V)
    (n i : ℤ) : (ChainComplex.elementary M n).ExactAt i := by
  have hiso : ∀ a b : ℤ, a = n → b = n - 1 →
      IsIso ((ChainComplex.elementary M n).d a b) := by
    rintro a b rfl rfl
    unfold ChainComplex.elementary
    rw [HomologicalComplex.double_d _ _ (by omega), Category.id_comp]
    infer_instance
  rw [HomologicalComplex.exactAt_iff' _ (i + 1) i (i - 1) (by simp) (by simp)]
  by_cases h : i = n
  · refine (ShortComplex.exact_iff_mono _ ?_).2 ?_
    · show (ChainComplex.elementary M n).d (i + 1) i = 0
      exact HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by omega)
    · have := hiso i (i - 1) h (by omega)
      exact inferInstanceAs (Mono ((ChainComplex.elementary M n).d i (i - 1)))
  · by_cases h' : i = n - 1
    · refine (ShortComplex.exact_iff_epi _ ?_).2 ?_
      · show (ChainComplex.elementary M n).d i (i - 1) = 0
        exact HomologicalComplex.double_d_eq_zero₀ _ _ _ _ h
      · have := hiso (i + 1) i (by omega) h'
        exact inferInstanceAs (Epi ((ChainComplex.elementary M n).d (i + 1) i))
    · refine ShortComplex.exact_of_isZero_X₂ _ ?_
      show IsZero ((ChainComplex.elementary M n).X i)
      exact HomologicalComplex.isZero_double_X _ _ i h h'

/-- Value: the objects of `E(M, n)` in degrees `n` and `n - 1` are `M` itself, and along these
equalities `∂_n` is the identity of `M`. -/
theorem elementary_d_eq_id :
    ∃ (h₀ : (ChainComplex.elementary M n).X n = M)
      (h₁ : (ChainComplex.elementary M n).X (n - 1) = M),
      (ChainComplex.elementary M n).d n (n - 1) = eqToHom h₀ ≫ eqToHom h₁.symm := by
  have hne : n ≠ n - 1 := by omega
  refine ⟨if_pos rfl, (if_neg hne.symm).trans (if_pos rfl), ?_⟩
  unfold ChainComplex.elementary
  rw [HomologicalComplex.double_d _ _ hne, Category.id_comp]
  rfl

/-- Value: in degree `n` the complex `E(M, n)` composes with the identifications of its two
nonzero objects with `M` to the identity of `M`: `∂_n` is not another automorphism of `M`. -/
theorem elementary_d_conj :
    (HomologicalComplex.doubleXIso₀ (𝟙 M) (show (ComplexShape.down ℤ).Rel n (n - 1) from
        sub_add_cancel n 1)).inv ≫ (ChainComplex.elementary M n).d n (n - 1) ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 M) (show (ComplexShape.down ℤ).Rel n (n - 1) from
        sub_add_cancel n 1) (by omega)).hom = 𝟙 M := by
  unfold ChainComplex.elementary
  rw [HomologicalComplex.double_d _ _ (by omega)]
  simp

/-- Non-degeneracy: the differential `∂_n` of `E(ℤ, n)` is not zero. -/
theorem exists_elementary_d_ne_zero :
    ∃ (M : ModuleCat.{0} ℤ) (n : ℤ), (ChainComplex.elementary M n).d n (n - 1) ≠ 0 := by
  refine ⟨ModuleCat.of ℤ ℤ, 0, fun h => ?_⟩
  have h1 := elementary_d_isIso (ModuleCat.of ℤ ℤ) 0
  rw [h] at h1
  have h2 : IsZero ((ChainComplex.elementary (ModuleCat.of ℤ ℤ) 0).X 0) :=
    (IsZero.iff_id_eq_zero _).2 ((isIsoZeroEquiv _ _) h1).1
  have h3 : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero
    (h2.of_iso (HomologicalComplex.doubleXIso₀ (𝟙 (ModuleCat.of ℤ ℤ)) _).symm)
  exact absurd (Subsingleton.elim (0 : ℤ) 1) (by decide)

end ChainComplex.ElementarySanity

namespace BasedChainComplex.SimpleSanity

universe u

open CategoryTheory

variable {R : Type u} [Ring R]

/-- Value: the rank of a simple complex in degree `m` is `k m + k (m + 1)`: the top of
`E(R^{k m}, m)` and the bottom of `E(R^{k (m + 1)}, m + 1)`. -/
theorem simple_rank (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ) :
    (simple (R := R) k hk).rank m = k m + k (m + 1) := rfl

/-- Value: the differential of a simple complex is `(x, y) ↦ (0, x)`: the identity from the top
of `E(R^{k (m + 1)}, m + 1)` to its bottom. -/
theorem simple_d_apply (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ)
    (x : (Fin (k (m + 1)) → Rᵐᵒᵖ) × (Fin (k (m + 1 + 1)) → Rᵐᵒᵖ)) :
    ((simple (R := R) k hk).complex.d (m + 1) m).hom x =
      ((0, x.1) : (Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  have h := ChainComplex.of_d
    (fun m => ModuleCat.of Rᵐᵒᵖ ((Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)))
    (fun m => ModuleCat.ofHom ((LinearMap.inr Rᵐᵒᵖ (Fin (k m) → Rᵐᵒᵖ)
      (Fin (k (m + 1)) → Rᵐᵒᵖ)).comp (LinearMap.fst Rᵐᵒᵖ (Fin (k (m + 1)) → Rᵐᵒᵖ)
        (Fin (k (m + 1 + 1)) → Rᵐᵒᵖ)))) m
  exact congrArg (fun φ => φ.hom x) h

/-- Value: the first `k m` basis vectors in degree `m` are the standard basis of the top of
`E(R^{k m}, m)`. -/
theorem simple_basis_castAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ)
    (i : Fin (k m)) :
    (simple (R := R) k hk).basis m (Fin.castAdd (k (m + 1)) i) =
      ((Pi.single i 1, 0) : (Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv) (Fin.castAdd (k (m + 1)) i) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply]
  simp

/-- Value: the last `k (m + 1)` basis vectors in degree `m` are the standard basis of the bottom
of `E(R^{k (m + 1)}, m + 1)`. -/
theorem simple_basis_natAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ)
    (j : Fin (k (m + 1))) :
    (simple (R := R) k hk).basis m (Fin.natAdd (k m) j) =
      ((0, Pi.single j 1) : (Fin (k m) → Rᵐᵒᵖ) × (Fin (k (m + 1)) → Rᵐᵒᵖ)) := by
  show (((Pi.basisFun Rᵐᵒᵖ (Fin (k m))).prod (Pi.basisFun Rᵐᵒᵖ (Fin (k (m + 1))))).reindex
    finSumFinEquiv) (Fin.natAdd (k m) j) = _
  rw [Module.Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_apply]
  simp

/-- Value (`∂ = Id` on each summand): the differential carries the `i`-th top basis vector of
degree `m + 1` to the `i`-th bottom basis vector of degree `m`. -/
theorem simple_d_basis_castAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ)
    (i : Fin (k (m + 1))) :
    ((simple (R := R) k hk).complex.d (m + 1) m).hom
        ((simple (R := R) k hk).basis (m + 1) (Fin.castAdd (k (m + 1 + 1)) i)) =
      (simple (R := R) k hk).basis m (Fin.natAdd (k m) i) := by
  rw [simple_basis_castAdd, simple_basis_natAdd]
  exact simple_d_apply k hk m _

/-- Value: the differential kills the bottom basis vectors. -/
theorem simple_d_basis_natAdd (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ)
    (j : Fin (k (m + 1 + 1))) :
    ((simple (R := R) k hk).complex.d (m + 1) m).hom
        ((simple (R := R) k hk).basis (m + 1) (Fin.natAdd (k (m + 1)) j)) = 0 := by
  rw [simple_basis_natAdd]
  exact simple_d_apply k hk m _

/-- Property (a simple complex is acyclic): it is exact in every degree. -/
theorem simple_exactAt (k : ℤ → ℕ) (hk : (Function.support k).Finite) (m : ℤ) :
    (simple (R := R) k hk).complex.ExactAt m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [HomologicalComplex.exactAt_iff' _ (j + 1 + 1) (j + 1) j (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : ((0, x.1) : (Fin (k j) → Rᵐᵒᵖ) × (Fin (k (j + 1)) → Rᵐᵒᵖ)) = 0 :=
    (simple_d_apply k hk j x).symm.trans hx
  have hx1 : x.1 = 0 := congrArg Prod.snd hx'
  refine ⟨((x.2, 0) : (Fin (k (j + 1 + 1)) → Rᵐᵒᵖ) × (Fin (k (j + 1 + 1 + 1)) → Rᵐᵒᵖ)), ?_⟩
  refine (simple_d_apply k hk (j + 1) _).trans ?_
  exact Prod.ext hx1.symm rfl

/-- The rank function of one elementary summand `E(R^r, n)`. -/
theorem single_support (n : ℤ) (r : ℕ) : (Function.support (Pi.single n r : ℤ → ℕ)).Finite :=
  (Set.finite_singleton n).subset Pi.support_single_subset

/-- Value (one summand, `E(R^r, n)`): rank `r` in degree `n`. -/
theorem simple_single_rank_self (n : ℤ) (r : ℕ) :
    (simple (R := R) (Pi.single n r) (single_support n r)).rank n = r := by
  rw [simple_rank, Pi.single_eq_same, Pi.single_eq_of_ne (by omega), add_zero]

/-- Value (one summand, `E(R^r, n)`): rank `r` in degree `n - 1`. -/
theorem simple_single_rank_pred (n : ℤ) (r : ℕ) :
    (simple (R := R) (Pi.single n r) (single_support n r)).rank (n - 1) = r := by
  rw [simple_rank, Pi.single_eq_of_ne (by omega), sub_add_cancel, Pi.single_eq_same, zero_add]

/-- Value (one summand, `E(R^r, n)`): rank `0` in every degree other than `n` and `n - 1`. -/
theorem simple_single_rank_of_ne (n : ℤ) (r : ℕ) (m : ℤ) (h : m ≠ n) (h' : m ≠ n - 1) :
    (simple (R := R) (Pi.single n r) (single_support n r)).rank m = 0 := by
  rw [simple_rank, Pi.single_eq_of_ne h, Pi.single_eq_of_ne (by omega), add_zero]

/-- Value (one summand, `E(R^r, n)`): every differential other than `∂_n` vanishes. -/
theorem simple_single_d_eq_zero (n : ℤ) (r : ℕ) (m : ℤ) (h : m + 1 ≠ n) :
    (simple (R := R) (Pi.single n r) (single_support n r)).complex.d (m + 1) m = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine (simple_d_apply _ _ m x).trans (Prod.ext rfl (funext fun i => ?_))
  exact absurd (lt_of_lt_of_eq i.2 (Pi.single_eq_of_ne (M := fun _ : ℤ => ℕ) h r))
    (Nat.not_lt_zero _)

/-- Value (one summand, `E(R^r, m + 1)`): the differential `∂_{m+1}` is bijective, as the
identity of `R^r` is. -/
theorem simple_single_d_bijective (m : ℤ) (r : ℕ) :
    Function.Bijective ((simple (R := R) (Pi.single (m + 1) r)
      (single_support (m + 1) r)).complex.d (m + 1) m).hom := by
  have h0 : (Pi.single (m + 1) r : ℤ → ℕ) m = 0 :=
    Pi.single_eq_of_ne (M := fun _ : ℤ => ℕ) (show m ≠ m + 1 by omega) r
  have h2 : (Pi.single (m + 1) r : ℤ → ℕ) (m + 1 + 1) = 0 :=
    Pi.single_eq_of_ne (M := fun _ : ℤ => ℕ) (show m + 1 + 1 ≠ m + 1 by omega) r
  constructor
  · intro x y hxy
    have h := (simple_d_apply _ _ m x).symm.trans (hxy.trans (simple_d_apply _ _ m y))
    exact Prod.ext (congrArg Prod.snd h)
      (funext fun i => absurd (lt_of_lt_of_eq i.2 h2) (Nat.not_lt_zero _))
  · intro y
    refine ⟨((y.2, 0) : (Fin ((Pi.single (m + 1) r : ℤ → ℕ) (m + 1)) → Rᵐᵒᵖ) ×
      (Fin ((Pi.single (m + 1) r : ℤ → ℕ) (m + 1 + 1)) → Rᵐᵒᵖ)), ?_⟩
    refine (simple_d_apply _ _ m _).trans (Prod.ext (funext fun i => ?_) rfl)
    exact absurd (lt_of_lt_of_eq i.2 h0) (Nat.not_lt_zero _)

/-- Degenerate case: the simple complex with no summands is zero in every degree. -/
theorem simple_zero_rank (m : ℤ) :
    (simple (R := R) (fun _ => 0) (by simp)).rank m = 0 := rfl

end BasedChainComplex.SimpleSanity

namespace BasedChainComplex.IsoTorsionSanity

universe u

open CategoryTheory AlgebraicKTheory Matrix.StableGeneralLinearGroup

variable {R : Type u} [Ring R]

/-- Property: the torsion of the identity is trivial. -/
theorem isoTorsion_refl (C : BasedChainComplex R) :
    isoTorsion (Iso.refl C.complex) (fun _ => rfl) = 1 := by
  show ((C.finite_support.toFinset.sort (· ≤ ·)).map fun n =>
    (QuotientGroup.mk (degreeClass (Iso.refl C.complex) (fun _ => rfl) n) : ReducedK₁ R) ^
      (n.negOnePow : ℤ)).prod = 1
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  rw [degreeClass_refl, QuotientGroup.mk_one, one_zpow]

/-- Property: the torsion of a composite of chain isomorphisms is the product of the
torsions. -/
theorem isoTorsion_trans {C'' C' C : BasedChainComplex R} (f : C''.complex ≅ C'.complex)
    (g : C'.complex ≅ C.complex) (hf : ∀ n, C''.rank n = C'.rank n)
    (hg : ∀ n, C'.rank n = C.rank n) :
    isoTorsion (f ≪≫ g) (fun n => (hf n).trans (hg n)) = isoTorsion f hf * isoTorsion g hg := by
  have hs : C'.finite_support.toFinset = C.finite_support.toFinset := by
    ext n
    simp only [Set.Finite.mem_toFinset, Function.mem_support, hg n]
  show ((C.finite_support.toFinset.sort (· ≤ ·)).map fun n =>
      (QuotientGroup.mk (degreeClass (f ≪≫ g) (fun n => (hf n).trans (hg n)) n) :
        ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod =
    ((C'.finite_support.toFinset.sort (· ≤ ·)).map fun n =>
      (QuotientGroup.mk (degreeClass f hf n) : ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod *
    ((C.finite_support.toFinset.sort (· ≤ ·)).map fun n =>
      (QuotientGroup.mk (degreeClass g hg n) : ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod
  rw [hs, ← ReducedK₁.prod_map_mul]
  refine congrArg List.prod (List.map_congr_left fun n _ => ?_)
  rw [degreeClass_trans, QuotientGroup.mk_mul,
    (show Commute _ _ from ReducedK₁.mul_comm _ _).mul_zpow, ReducedK₁.mul_comm]


/-- Property: the torsion of the inverse of a chain isomorphism is the inverse of its torsion. -/
theorem isoTorsion_symm {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n) :
    isoTorsion f.symm (fun n => (h n).symm) = (isoTorsion f h)⁻¹ := by
  have h1 := isoTorsion_trans f f.symm h (fun n => (h n).symm)
  have h2 : isoTorsion (f ≪≫ f.symm) (fun n => (h n).trans (h n).symm) = 1 := by
    have e : f ≪≫ f.symm = Iso.refl C'.complex := Iso.self_symm_id f
    rw [← isoTorsion_refl C']
    congr 1
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- Property (the order of the degrees does not matter): the product of the classes taken in
decreasing order of the degrees is the torsion as well. -/
theorem isoTorsion_eq_prod_decreasing {C' C : BasedChainComplex R} (f : C'.complex ≅ C.complex)
    (h : ∀ n, C'.rank n = C.rank n) :
    isoTorsion f h = ((C.finite_support.toFinset.sort (· ≥ ·)).map fun n =>
      (QuotientGroup.mk (degreeClass f h n) : ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod :=
  ReducedK₁.prod_eq_of_perm
    (((Finset.sort_perm_toList _ _).trans (Finset.sort_perm_toList _ _).symm).map _)

/-- Value: on the complex with `R` in the degree `d` only, the scaling by a unit `u` has the
torsion `[u]` for even `d` and `[u]⁻¹` for odd `d`. -/
theorem isoTorsion_oneRank (d : ℤ) (u : Rˣ) :
    isoTorsion (zeroDiffIso (R := R) (oneRank d) (oneRank_finite d)
      fun m => scaleEquiv (oneRank d m) u) (fun _ => rfl) =
      ReducedK₁.unitClass u ^ (d.negOnePow : ℤ) := by
  show (((oneRank_finite d).toFinset.sort (· ≤ ·)).map fun n =>
    (QuotientGroup.mk (degreeClass (zeroDiffIso (R := R) (oneRank d) (oneRank_finite d)
      fun m => scaleEquiv (oneRank d m) u) (fun _ => rfl) n) : ReducedK₁ R) ^
        (n.negOnePow : ℤ)).prod = _
  rw [sort_oneRank, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    degreeClass_zeroDiffIso_scale (R := R) (oneRank d) (oneRank_finite d) (fun _ => u),
    show oneRank d d = 1 from if_pos rfl, scalarClass_one]
  rfl


/-- Value: on the complex with `R` in the degrees `0` and `1` and zero differentials, the
isomorphism which scales the degree `0` by `u₀` and the degree `1` by `u₁` has the torsion
`[u₀] [u₁]⁻¹`. -/
theorem isoTorsion_twoRank (u₀ u₁ : Rˣ) :
    isoTorsion (zeroDiffIso (R := R) twoRank twoRank_finite
      fun m => scaleEquiv (twoRank m) (if m = 0 then u₀ else u₁)) (fun _ => rfl) =
      ReducedK₁.unitClass u₀ * (ReducedK₁.unitClass u₁)⁻¹ := by
  show ((twoRank_finite.toFinset.sort (· ≤ ·)).map fun n =>
    (QuotientGroup.mk (degreeClass (zeroDiffIso (R := R) twoRank twoRank_finite
      fun m => scaleEquiv (twoRank m) (if m = 0 then u₀ else u₁)) (fun _ => rfl) n) :
        ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod = _
  rw [sort_twoRank, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one,
    degreeClass_zeroDiffIso_scale (R := R) twoRank twoRank_finite
      (fun m => if m = 0 then u₀ else u₁),
    degreeClass_zeroDiffIso_scale (R := R) twoRank twoRank_finite
      (fun m => if m = 0 then u₀ else u₁),
    show twoRank 0 = 1 from if_pos (Or.inl rfl), show twoRank 1 = 1 from if_pos (Or.inr rfl),
    scalarClass_one, scalarClass_one, if_pos rfl, if_neg one_ne_zero, Int.negOnePow_zero,
    Int.negOnePow_one, Units.val_one, Units.val_neg, Units.val_one, zpow_one, zpow_neg_one]
  rfl

/-- Value (a complex with a nonzero differential): on the complex `R → R` in the degrees `1`
and `0`, whose differential is not zero, the scaling by a unit has trivial torsion: the classes
of the two degrees cancel. -/
theorem isoTorsion_sumDiffIso [Nontrivial R] (u : Rˣ) :
    (sumDiff (R := R) twoRank twoRank_finite).complex.d 1 0 ≠ 0 ∧
      isoTorsion (sumDiffIso (R := R) twoRank twoRank_finite u) (fun _ => rfl) = 1 := by
  refine ⟨sumDiff_twoRank_d_ne_zero, ?_⟩
  show ((twoRank_finite.toFinset.sort (· ≤ ·)).map fun n =>
    (QuotientGroup.mk (degreeClass (sumDiffIso (R := R) twoRank twoRank_finite u)
      (fun _ => rfl) n) : ReducedK₁ R) ^ (n.negOnePow : ℤ)).prod = 1
  rw [sort_twoRank, List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one, degreeClass_sumDiffIso, degreeClass_sumDiffIso,
    show twoRank 0 = 1 from if_pos (Or.inl rfl), show twoRank 1 = 1 from if_pos (Or.inr rfl),
    Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, Units.val_one, zpow_one,
    zpow_neg_one, mul_inv_cancel]

section Det

variable {S : Type u} [CommRing S]

/-- Value: the determinant of the class of a unit of a commutative ring is the class of the
unit. -/
theorem det_unitClass (u : Sˣ) :
    ReducedK₁.det S (ReducedK₁.unitClass u) = QuotientGroup.mk u := by
  show (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
    (Units.map (Matrix.scalar (Fin 1) : S →+* Matrix (Fin 1) (Fin 1) S).toMonoidHom u)) :
      Sˣ ⧸ Subgroup.zpowers (-1 : Sˣ)) = QuotientGroup.mk u
  refine congrArg _ (Units.ext ?_)
  simp [Matrix.det_unique]

/-- Value: over a commutative ring, the determinant of the torsion of the scaling by `u` of the
complex with `R` in the degree `d` only is the class of `u` for even `d` and of `u⁻¹` for odd
`d`. -/
theorem det_isoTorsion_oneRank (d : ℤ) (u : Sˣ) :
    ReducedK₁.det S (isoTorsion (zeroDiffIso (R := S) (oneRank d) (oneRank_finite d)
      fun m => scaleEquiv (oneRank d m) u) (fun _ => rfl)) =
      QuotientGroup.mk (u ^ (d.negOnePow : ℤ)) := by
  rw [isoTorsion_oneRank, map_zpow, det_unitClass, QuotientGroup.mk_zpow]

end Det


/-- The classes of two rational units in `ℚˣ/±1` agree only if the units agree up to sign. -/
theorem eq_or_eq_neg_of_mk_eq {a b : ℚˣ}
    (h : (QuotientGroup.mk a : ℚˣ ⧸ Subgroup.zpowers (-1 : ℚˣ)) = QuotientGroup.mk b) :
    (b : ℚ) = a ∨ (b : ℚ) = -a := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
  have hb : (b : ℚ) = a * (-1 : ℚ) ^ k := by
    have h1 := congrArg (fun x : ℚˣ => (a : ℚ) * (x : ℚ)) hk
    simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ a.ne_zero] at h1
    exact h1.symm
  rcases Int.even_or_odd k with hk' | hk'
  · left; rw [hb, hk'.neg_one_zpow, mul_one]
  · right; rw [hb, hk'.neg_one_zpow, mul_neg_one]

/-- Non-triviality: over `ℚ`, the scaling by `2` of the complex with `ℚ` in the degree `0` only
has a nontrivial torsion. -/
theorem isoTorsion_oneRank_two_ne_one :
    isoTorsion (zeroDiffIso (R := ℚ) (oneRank 0) (oneRank_finite 0)
      fun m => scaleEquiv (oneRank 0 m) (Units.mk0 2 two_ne_zero)) (fun _ => rfl) ≠ 1 := by
  intro h
  have h1 := congrArg (ReducedK₁.det ℚ) h
  rw [det_isoTorsion_oneRank, map_one, ← QuotientGroup.mk_one] at h1
  rcases eq_or_eq_neg_of_mk_eq h1 with h2 | h2 <;> norm_num at h2

/-- The sign of the degree matters: over `ℚ`, the scalings by `2` of the complexes with `ℚ` in
the degree `1` only and in the degree `0` only have different torsions. -/
theorem isoTorsion_oneRank_one_ne_zero :
    isoTorsion (zeroDiffIso (R := ℚ) (oneRank 1) (oneRank_finite 1)
      fun m => scaleEquiv (oneRank 1 m) (Units.mk0 2 two_ne_zero)) (fun _ => rfl) ≠
    isoTorsion (zeroDiffIso (R := ℚ) (oneRank 0) (oneRank_finite 0)
      fun m => scaleEquiv (oneRank 0 m) (Units.mk0 2 two_ne_zero)) (fun _ => rfl) := by
  intro h
  have h1 := congrArg (ReducedK₁.det ℚ) h
  rw [det_isoTorsion_oneRank, det_isoTorsion_oneRank] at h1
  rcases eq_or_eq_neg_of_mk_eq h1 with h2 | h2 <;> norm_num at h2

/-- The degree `0` carries the class itself, not its inverse: over `ℚ`, the torsion of the
scaling by `2` of the complex with `ℚ` in the degree `0` only is not the inverse of the class of
`2`. -/
theorem isoTorsion_oneRank_zero_ne_inv :
    isoTorsion (zeroDiffIso (R := ℚ) (oneRank 0) (oneRank_finite 0)
      fun m => scaleEquiv (oneRank 0 m) (Units.mk0 2 two_ne_zero)) (fun _ => rfl) ≠
    (ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero))⁻¹ := by
  intro h
  have h1 := congrArg (ReducedK₁.det ℚ) h
  rw [det_isoTorsion_oneRank, map_inv, det_unitClass, ← QuotientGroup.mk_inv] at h1
  rcases eq_or_eq_neg_of_mk_eq h1 with h2 | h2 <;> norm_num at h2

end BasedChainComplex.IsoTorsionSanity

namespace BasedChainComplex.SimpleStabilizationSanity

universe u

open CategoryTheory AlgebraicKTheory

variable {R : Type u} [Ring R]

/-- Example: a simple complex has a simple stabilization, with `E` the complex itself, `F = 0`
and the identity as chain isomorphism. -/
theorem nonempty_simpleStabilization_simple (k : ℤ → ℕ) (hk : (Function.support k).Finite) :
    Nonempty (simple (R := R) k hk).SimpleStabilization :=
  ⟨SimpleStabilization.ofIso k hk (Iso.refl _) fun _ => rfl⟩

/-- Example: the complex `ℤ → ℤ`, `x ↦ x`, in the degrees `0` and `-1` has a simple
stabilization. -/
theorem nonempty_simpleStabilization_simple_oneRank :
    Nonempty (simple (R := ℤ) (oneRank 0) (oneRank_finite 0)).SimpleStabilization :=
  nonempty_simpleStabilization_simple _ _

/-- Example: for a unit `u`, the complex with the differentials `R^{k n} → R^{k n}`, `x ↦ u x`,
has a simple stabilization; its bases are not those of a simple complex. -/
theorem nonempty_simpleStabilization_scaledSimple (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (u : Rˣ) :
    Nonempty (scaledSimple k hk (u : R)).SimpleStabilization :=
  ⟨scaledSimpleStab k hk u⟩

/-- Non-example: the complex with `ℤ` in the degree `0` only, which is not acyclic, has no
simple stabilization. -/
theorem not_nonempty_simpleStabilization_zeroDiff_oneRank :
    ¬ Nonempty (zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).SimpleStabilization :=
  not_nonempty_simpleStabilization_zeroDiff

/-- Non-example: over a nontrivial ring the complex `R → R`, `x ↦ 0`, in the degrees `1` and
`0` has no simple stabilization. -/
theorem not_nonempty_simpleStabilization_zero_differential [Nontrivial R] :
    ¬ Nonempty (scaledSimple (R := R) (oneRank 1) (oneRank_finite 1) 0).SimpleStabilization :=
  not_nonempty_simpleStabilization_scaledSimple_zero

/-- Property: a based complex with a simple stabilization is acyclic, every cycle being a
boundary. -/
theorem exists_d_eq_of_simpleStabilization {C : BasedChainComplex R} (s : C.SimpleStabilization)
    (n : ℤ) (x : C.complex.X (n + 1)) (hx : (C.complex.d (n + 1) n).hom x = 0) :
    ∃ y : C.complex.X (n + 1 + 1), (C.complex.d (n + 1 + 1) (n + 1)).hom y = x :=
  s.exists_d_eq n x hx

/-- Property (Davis–Kirk, Theorem 11.14 (3)): the torsion does not depend on the simple
stabilization. -/
theorem torsion_eq_of_simpleStabilization (C : BasedChainComplex R)
    (s s' : C.SimpleStabilization) : isoTorsion s.iso s.rank_eq = isoTorsion s'.iso s'.rank_eq :=
  isoTorsion_eq_of_simpleStabilization C s s'

/-- Value: the torsion of a simple complex is trivial, for every simple stabilization. -/
theorem torsion_simple (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (s : (simple (R := R) k hk).SimpleStabilization) : isoTorsion s.iso s.rank_eq = 1 :=
  (torsion_eq_of_simpleStabilization _ s
    (SimpleStabilization.ofIso k hk (Iso.refl _) fun _ => rfl)).trans
    ((SimpleStabilization.isoTorsion_ofIso k hk (Iso.refl _) fun _ => rfl).trans
      (IsoTorsionSanity.isoTorsion_refl _))

/-- Value: the torsion of the complex `R → R`, `x ↦ u x`, in the degrees `1` and `0` is the
class of the unit `u`, for every simple stabilization. -/
theorem torsion_scaledSimple_oneRank (u : Rˣ)
    (s : (scaledSimple (oneRank 1) (oneRank_finite 1) (u : R)).SimpleStabilization) :
    isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u :=
  (torsion_eq_of_simpleStabilization _ s (scaledSimpleStab _ _ u)).trans
    (isoTorsion_scaledSimpleStab_oneRank u)

/-- Non-triviality: the torsion of the complex `ℚ → ℚ`, `x ↦ 2 x`, is not trivial. -/
theorem torsion_scaledSimple_two_ne_one
    (s : (scaledSimple (R := ℚ) (oneRank 1) (oneRank_finite 1)
      ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ)).SimpleStabilization) :
    isoTorsion s.iso s.rank_eq ≠ 1 := by
  intro h
  have h1 := congrArg (ReducedK₁.det ℚ) ((torsion_scaledSimple_oneRank _ s).symm.trans h)
  rw [IsoTorsionSanity.det_unitClass, map_one, ← QuotientGroup.mk_one] at h1
  rcases IsoTorsionSanity.eq_or_eq_neg_of_mk_eq h1 with h2 | h2 <;> norm_num at h2

/-- The torsion is the class of the differential, not its inverse: the torsion of the complex
`ℚ → ℚ`, `x ↦ 2 x`, is not the inverse of the class of `2`. -/
theorem torsion_scaledSimple_two_ne_inv
    (s : (scaledSimple (R := ℚ) (oneRank 1) (oneRank_finite 1)
      ((Units.mk0 2 two_ne_zero : ℚˣ) : ℚ)).SimpleStabilization) :
    isoTorsion s.iso s.rank_eq ≠
      (ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero))⁻¹ := by
  intro h
  have h1 := congrArg (ReducedK₁.det ℚ) ((torsion_scaledSimple_oneRank _ s).symm.trans h)
  rw [IsoTorsionSanity.det_unitClass, map_inv, IsoTorsionSanity.det_unitClass,
    ← QuotientGroup.mk_inv] at h1
  rcases IsoTorsionSanity.eq_or_eq_neg_of_mk_eq h1 with h2 | h2 <;> norm_num at h2

/-- Property: a chain isomorphism `φ : C ≅ D` of equal ranks carries a simple stabilization of
`C` to one of `D`, and multiplies the torsion by the torsion of `φ`. -/
theorem torsion_transport {C D : BasedChainComplex R} (s : C.SimpleStabilization)
    (φ : C.complex ≅ D.complex) (h : ∀ n, C.rank n = D.rank n) :
    isoTorsion (s.transport φ h).iso (s.transport φ h).rank_eq =
      isoTorsion s.iso s.rank_eq * isoTorsion φ h :=
  s.isoTorsion_transport φ h

end BasedChainComplex.SimpleStabilizationSanity

namespace BasedChainComplex.BaseChangeMapSanity

universe u v

variable {S : Type v} [Ring S] {R : Type u} [Ring R] (f : S →+* R) (C : BasedChainComplex S)

/-- Value: the comparison map sends the `i`-th basis vector of `C_n` to the `i`-th standard basis
vector of `(C ⊗_S R)_n`, which is the `i`-th vector of the basis of the base change. -/
theorem baseChangeUnit_basis_eq (n : ℤ) (i : Fin (C.rank n)) :
    baseChangeUnit f C n (C.basis n i) = (C.baseChange f).basis n i :=
  (BasedChainComplex.baseChangeUnit_basis f C n i).trans
    (Pi.basisFun_apply (R := Rᵐᵒᵖ) (η := Fin (C.rank n)) i).symm

/-- Value: the basis vector of the complex with `ℤ` in the degree `0` only goes to the standard
basis vector. -/
theorem baseChangeUnit_zeroDiff_basis
    (i : Fin ((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).rank 0)) :
    baseChangeUnit (RingHom.id ℤ) (zeroDiff (oneRank 0) (oneRank_finite 0)) 0
      ((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).basis 0 i) = Pi.single i 1 :=
  BasedChainComplex.baseChangeUnit_basis _ _ 0 i

/-- Value: in the sum of two copies of the complex with `ℤ` in the degree `0` only, of rank two
in the degree `0`, every basis vector goes to the standard basis vector with the same index. -/
theorem baseChangeUnit_sum_zeroDiff_basis
    (i : Fin (((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).sum
      (zeroDiff (oneRank 0) (oneRank_finite 0))).rank 0)) :
    baseChangeUnit (RingHom.id ℤ) ((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).sum
        (zeroDiff (oneRank 0) (oneRank_finite 0))) 0
      (((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).sum
        (zeroDiff (oneRank 0) (oneRank_finite 0))).basis 0 i) = Pi.single i 1 :=
  BasedChainComplex.baseChangeUnit_basis _ _ 0 i

/-- Property: the comparison maps commute with the differentials, `∂ (x ⊗ 1) = (∂ x) ⊗ 1`. -/
theorem baseChangeUnit_comm_d (n : ℤ) (x : C.complex.X (n + 1)) :
    ((C.baseChange f).complex.d (n + 1) n).hom (baseChangeUnit f C (n + 1) x) =
      baseChangeUnit f C n ((C.complex.d (n + 1) n).hom x) :=
  BasedChainComplex.baseChangeUnit_d f C n x

/-- Property: the comparison map is semilinear over `f`, `(x c) ⊗ 1 = (x ⊗ 1) f(c)`. -/
theorem baseChangeUnit_smul (n : ℤ) (c : Sᵐᵒᵖ) (x : C.complex.X n) :
    baseChangeUnit f C n (c • x) = RingHom.op f c • baseChangeUnit f C n x :=
  (baseChangeUnit f C n).map_smulₛₗ c x

/-- Value: along the identity of `R` the comparison map takes the coordinates in the basis. -/
theorem baseChangeUnit_id_apply (C : BasedChainComplex R) (n : ℤ) (x : C.complex.X n)
    (i : Fin (C.rank n)) : baseChangeUnit (RingHom.id R) C n x i = (C.basis n).repr x i :=
  rfl

/-- Property: along an injective ring homomorphism the comparison map is injective. -/
theorem baseChangeUnit_injective (hf : Function.Injective f) (n : ℤ) :
    Function.Injective (baseChangeUnit f C n) := by
  intro x y h
  refine (C.basis n).repr.injective (Finsupp.ext fun i => ?_)
  have h1 := congrFun h i
  rw [BasedChainComplex.baseChangeUnit_apply, BasedChainComplex.baseChangeUnit_apply] at h1
  exact MulOpposite.unop_injective (hf (congrArg MulOpposite.unop h1))

/-- Non-degeneracy: along `ℤ → ℤ/2` the comparison map kills twice the basis vector of the
complex with `ℤ` in the degree `0` only, which is not zero: `x ⊗ 1` remembers `x` only through
`f`. -/
theorem baseChangeUnit_castRingHom_two_smul
    (i : Fin ((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).rank 0)) :
    baseChangeUnit (Int.castRingHom (ZMod 2)) (zeroDiff (oneRank 0) (oneRank_finite 0)) 0
        ((2 : ℤᵐᵒᵖ) • (zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).basis 0 i) = 0 ∧
      (2 : ℤᵐᵒᵖ) • (zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).basis 0 i ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [baseChangeUnit_smul, BasedChainComplex.baseChangeUnit_basis]
    have h2 : RingHom.op (Int.castRingHom (ZMod 2)) (2 : ℤᵐᵒᵖ) = 0 :=
      MulOpposite.unop_injective (by decide : ((2 : ℤ) : ZMod 2) = 0)
    rw [h2]
    exact zero_smul _ _
  · have h1 := congrArg (fun x =>
      MulOpposite.unop (((zeroDiff (R := ℤ) (oneRank 0) (oneRank_finite 0)).basis 0).repr x i)) h
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact absurd h1 (by decide)

end BasedChainComplex.BaseChangeMapSanity

end
