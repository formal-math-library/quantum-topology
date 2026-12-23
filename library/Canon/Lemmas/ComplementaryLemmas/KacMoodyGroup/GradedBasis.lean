import Canon.AlgebraicGeometry.Group.KacMoody.Lattice
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.DividedAction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Integrable lattices from graded bases

A free abelian group with divided powers of the Chevalley generators and with a basis of homogeneous
vectors is an integrable lattice over every root datum that has a fitting weight.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open TensorProduct

namespace ComplementaryLemmas.KacMoodyGroup

variable {k : Type*} [CommRing k] {I : Type*} {A : Matrix I I ℤ} {V W : Type*} [AddCommGroup V]
  [Module k V] [AddCommGroup W] [Module k W]

/-- A basis of homogeneous vectors, for a module with divided powers of Chevalley generators. The
simple coroots act on it through the weight `l` and the degrees. -/
structure GradedBasis (a : DividedAction k A V) (l : I → ℤ) (B : Type*) where
  /-- The basis. -/
  basis : Module.Basis B k V
  /-- The degrees. -/
  degree : B → I →₀ ℤ
  degree_of_ne_zero (s : ℤˣ) (i : I) (n : ℕ) (b b' : B) :
    basis.repr (a.op s i n (basis b)) b' ≠ 0 → degree b' = degree b + Finsupp.single i (s * n : ℤ)
  lie (i : I) (b : B) : ⁅a.op 1 i 1, a.op (-1) i 1⁆ (basis b) =
    (l i + Finsupp.linearCombination ℤ (A i) (degree b)) • basis b

namespace GradedBasis

variable {a : DividedAction k A V} {b : DividedAction k A W} {l m : I → ℤ} {B C : Type*}

/-- The same basis, after the exchange of the generators. -/
def swap (β : GradedBasis a l B) : GradedBasis a.swap (-l) B where
  basis := β.basis
  degree x := -β.degree x
  degree_of_ne_zero s i n x y h := by
    rw [β.degree_of_ne_zero (-s) i n x y h, neg_add, ← Finsupp.single_neg]
    simp
  lie i x := by
    have h := β.lie i x
    rw [← lie_skew, LinearMap.neg_apply, neg_eq_iff_eq_neg, ← neg_smul] at h
    refine Eq.trans ?_ (h.trans ?_)
    · change ⁅a.op (-1) i 1, a.op (- -1) i 1⁆ _ = _
      rw [neg_neg]
    · rw [map_neg, neg_add]
      rfl

/-- The same basis, with other indices. -/
def reindex (β : GradedBasis a l B) (e : B ≃ C) : GradedBasis a l C where
  basis := β.basis.reindex e
  degree x := β.degree (e.symm x)
  degree_of_ne_zero s i n x y h := by
    refine β.degree_of_ne_zero s i n _ _ ?_
    simpa using h
  lie i x := by
    rw [Module.Basis.reindex_apply]
    exact β.lie i _

/-- The products of the basis vectors, in the tensor product. -/
def tensor (β : GradedBasis a l B) (γ : GradedBasis b m C) :
    GradedBasis (a.tensor b) (l + m) (B × C) where
  basis := β.basis.tensorProduct γ.basis
  degree x := β.degree x.1 + γ.degree x.2
  degree_of_ne_zero s i n x y h := by
    have h1 : (a.tensor b).op s i n (β.basis.tensorProduct γ.basis x) =
        ∑ p ∈ Finset.antidiagonal n,
          a.op s i p.1 (β.basis x.1) ⊗ₜ[k] b.op s i p.2 (γ.basis x.2) := by
      rw [Module.Basis.tensorProduct_apply']
      exact LinearMap.sum_apply _ _ _
    rw [h1, map_sum, Finsupp.finsetSum_apply] at h
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at hne
    rw [β.degree_of_ne_zero s i p.1 _ _ (right_ne_zero_of_mul hne),
      γ.degree_of_ne_zero s i p.2 _ _ (left_ne_zero_of_mul hne), add_add_add_comm,
      ← Finsupp.single_add, ← mul_add, ← Nat.cast_add, Finset.mem_antidiagonal.1 hp]
  lie i x := by
    have h := ad_add_pow_apply k DividedAction.commute_tensor (a.op 1 i 1) (a.op (-1) i 1)
      (b.op 1 i 1) (b.op (-1) i 1) 1
    rw [pow_one, pow_one, pow_one, ← DividedAction.tensorOp_one, ← DividedAction.tensorOp_one] at h
    change LieAlgebra.ad k _ (a.tensorOp b 1 i 1) (a.tensorOp b (-1) i 1) _ = _
    rw [h, Module.Basis.tensorProduct_apply']
    change ⁅a.op 1 i 1, a.op (-1) i 1⁆ (β.basis x.1) ⊗ₜ[k] γ.basis x.2 +
      β.basis x.1 ⊗ₜ[k] ⁅b.op 1 i 1, b.op (-1) i 1⁆ (γ.basis x.2) = _
    have h1 (c : ℤ) (v : V) (w : W) : (c • v) ⊗ₜ[k] w = c • v ⊗ₜ[k] w :=
      map_zsmul ((TensorProduct.mk k V W).flip w) c v
    have h2 (c : ℤ) (v : V) (w : W) : v ⊗ₜ[k] (c • w) = c • v ⊗ₜ[k] w :=
      map_zsmul (TensorProduct.mk k V W v) c w
    rw [β.lie, γ.lie, h1, h2, ← add_smul, map_add, Pi.add_apply, add_add_add_comm]

section Internal

variable [IsDomain k] [IsPrincipalIdealRing k] [Module.IsTorsionFree k V] [DecidableEq I]
  (a : DividedAction k A V) (l : I → ℤ) {P : (I →₀ ℤ) → Submodule k V}
  (hP : DirectSum.IsInternal P) (hfin : ∀ d, Module.Finite k (P d))
  (hop : ∀ (s : ℤˣ) i (n : ℕ) d, ∀ v ∈ P d, a.op s i n v ∈ P (d + Finsupp.single i (s * n : ℤ)))
  (hlie : ∀ i d, ∀ v ∈ P d, ⁅a.op 1 i 1, a.op (-1) i 1⁆ v =
    (l i + Finsupp.linearCombination ℤ (A i) d) • v)

/-- A module over a principal ideal domain that is the direct sum of free modules of finite rank,
compatibly with the Chevalley generators, has a basis of homogeneous vectors. -/
def ofInternal : GradedBasis a l (Σ d, Fin (Module.finrank k (P d))) where
  basis := hP.collectedBasis fun d ↦ Module.finBasis k (P d)
  degree := Sigma.fst
  degree_of_ne_zero s i n x y h := by
    by_contra hne
    exact h (hP.collectedBasis_repr_of_mem_ne _ (Ne.symm hne)
      (hop s i n _ _ (hP.collectedBasis_mem _ x)))
  lie i x := hlie i _ _ (hP.collectedBasis_mem _ x)

/-- A vector that spans a summand is a vector of this basis, up to a unit. -/
lemma exists_basis_eq_smul {d : I →₀ ℤ} {v : V} (hv : v ∈ P d) (hv0 : v ≠ 0)
    (h : ∀ w ∈ P d, ∃ c : k, w = c • v) : ∃ x, (ofInternal a l hP hfin hop hlie).degree x = d ∧
      ∃ c : kˣ, (ofInternal a l hP hfin hop hlie).basis x = c • v := by
  set β := ofInternal a l hP hfin hop hlie
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.1 (β.basis.repr.map_ne_zero_iff.2 hv0)
  have hd : x.1 = d := by
    by_contra hne
    exact hx (hP.collectedBasis_repr_of_mem_ne _ (Ne.symm hne) hv)
  obtain ⟨c, hc⟩ := h (β.basis x) (hd ▸ hP.collectedBasis_mem _ x)
  have h1 : c * β.basis.repr v x = 1 := by
    have h2 := congrArg (β.basis.repr · x) hc
    simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at h2
    exact h2.symm
  exact ⟨x, hd, (IsUnit.of_mul_eq_one _ h1).unit, hc⟩

end Internal

section Lattice

variable {I X : Type*} [Finite I] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {D : KacMoodyRootDatum I X} {V : Type*} [AddCommGroup V] {_ : Module ℤ V}
  {a : DividedAction ℤ D.cartan V} {l : I → ℤ} {B : Type} (β : GradedBasis a l B)

/-- The endomorphisms of a free abelian group are without torsion. -/
lemma isAddTorsionFree_end (b : Module.Basis B ℤ V) : IsAddTorsionFree (Module.End ℤ V) where
  nsmul_right_injective n hn f g h := b.ext fun x ↦ b.repr.injective <| by
    refine nsmul_right_injective hn ?_
    exact (map_nsmul b.repr n _).symm.trans
      ((congrArg b.repr (LinearMap.congr_fun h (b x))).trans (map_nsmul b.repr n _))

/-- The matrix entries of an endomorphism of a free abelian group. -/
lemma conj_single (b : Module.Basis B ℤ V) (f : Module.End ℤ V) (x : B) :
    b.repr.conjRingEquiv f (Finsupp.single x 1) = b.repr (f (b x)) := by
  rw [← b.repr_symm_single_one]
  rfl

/-- A group with divided powers of the Chevalley generators and with a basis of homogeneous vectors
is an integrable lattice, if the weight of degree zero lies in the weight lattice. -/
def toIntegrableLattice {x : X} (hx : ∀ i, D.coroot i x = l i) : IntegrableLattice D where
  basis := B
  weight b := x + Finsupp.linearCombination ℤ D.root (β.degree b)
  degree := β.degree
  divPow s i n := β.basis.repr.conjRingEquiv (a.op s i n)
  divPow_zero s i := by
    rw [a.op_zero, map_one]
    rfl
  divPow_comp s i m n := by
    have := isAddTorsionFree_end β.basis
    exact (map_mul _ _ _).symm.trans ((congrArg _ (a.op_mul s i m n)).trans (map_nsmul _ _ _))
  weight_of_ne_zero s i n b b' h := by
    rw [conj_single] at h
    rw [β.degree_of_ne_zero s i n b b' h, map_add, Finsupp.linearCombination_single, add_assoc]
  degree_of_ne_zero s i n b b' h := by
    rw [conj_single] at h
    exact β.degree_of_ne_zero s i n b b' h
  bracket_self i b := by
    have h1 := conj_single β.basis ⁅a.op 1 i 1, a.op (-1) i 1⁆ b
    rw [β.lie, map_zsmul, Module.Basis.repr_self, Ring.lie_def, map_sub, map_mul, map_mul] at h1
    refine h1.trans (congrArg (· • Finsupp.single b (1 : ℤ)) ?_)
    rw [map_add, hx, Finsupp.apply_linearCombination]
    exact congrArg (fun f : I → ℤ ↦ l i + Finsupp.linearCombination ℤ f (β.degree b))
      (funext fun j ↦ (D.coroot_root i j).symm)
  bracket_of_ne h := by
    exact (map_mul _ _ _).symm.trans ((congrArg _ (a.commute h).eq).trans (map_mul _ _ _))
  serre s i j h := by
    have := isAddTorsionFree_end β.basis
    have h1 := congrArg β.basis.repr.conjRingEquiv (a.serre_sum s h)
    rw [map_sum, map_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_zsmul, map_mul, map_mul]
    rfl
  exists_divPow_eq_zero s i b := by
    obtain ⟨N, hN⟩ := a.finite s i (β.basis b)
    exact ⟨N, fun n hn ↦ by rw [conj_single, hN n hn, map_zero]⟩

end Lattice

end GradedBasis

end ComplementaryLemmas.KacMoodyGroup
