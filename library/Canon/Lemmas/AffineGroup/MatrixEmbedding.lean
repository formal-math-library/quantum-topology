/-
An affine group of finite type over a field is a closed subgroup of a general linear group.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.InvariantTheory.Comodule.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Faithful matrix representations of affine groups of finite type

Let `H` be a finitely generated commutative Hopf algebra over a field `k`, that is, the
coordinate ring of an affine group scheme `G` of finite type over `k`.

* `HopfAlgebra.exists_comatrix_adjoin_eq_top`: there is a square matrix of coefficients over `H`
  whose entries generate `H` as an algebra. So `G → Mat_n`, `g ↦ (g (c i j))`, is a closed
  immersion, and a fortiori `G → GL_n` is one.
* `HopfAlgebra.exists_injective_pointsToGeneralLinear`: the same on points: homomorphisms
  `G(R) → GL_n(R)`, natural in `R`, injective for every commutative `k`-algebra `R`.
-/

noncomputable section

open TensorProduct Coalgebra

namespace HopfAlgebra

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A stable subspace of dimension `n` of the regular comodule lies in the span of the entries of
an `n × n` matrix of coefficients. -/
theorem exists_comatrix_finrank_of_isStable {V : Submodule k H} [Module.Finite k V]
    (hV : (RightComodule.self k H).IsStable V) :
    ∃ c : Fin (Module.finrank k V) → Fin (Module.finrank k V) → H,
      FDComod.IsComatrix (k := k) c ∧
      V ≤ Submodule.span k
        (Set.range fun p : Fin (Module.finrank k V) × Fin (Module.finrank k V) ↦ c p.1 p.2) := by
  let b := Module.finBasis k V
  choose f hf using fun i ↦ LinearMap.exists_extend (p := V) (b.coord i)
  have hfb : ∀ i j, f i (b j : H) = if j = i then 1 else 0 := fun i j ↦ by
    rw [← Submodule.subtype_apply, ← LinearMap.comp_apply, hf i, Module.Basis.coord_apply,
      b.repr_self, Finsupp.single_apply]
  let L : ∀ {N : Type _} [AddCommGroup N] [Module k N],
      Fin (Module.finrank k V) → H ⊗[k] N →ₗ[k] N :=
    fun {N} _ _ i ↦ (TensorProduct.lid k N).toLinearMap ∘ₗ (f i).rTensor N
  refine ⟨fun i j ↦ L i (comul (R := k) (b j : H)), ?_⟩
  set c := fun i j ↦ L i (comul (R := k) (b j : H)) with hc
  have hcoact : ∀ j, comul (R := k) (b j : H) = ∑ i, (b i : H) ⊗ₜ[k] c i j := fun j ↦ by
    obtain ⟨y, hy⟩ := hV _ (b j).2
    have hy' : comul (R := k) (b j : H) = V.subtype.rTensor H y := hy.symm
    have key : ∀ y : V ⊗[k] H,
        V.subtype.rTensor H y = ∑ i, (b i : H) ⊗ₜ[k] L i (V.subtype.rTensor H y) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul v h =>
        have hv : (v : H) = ∑ i, f i (v : H) • (b i : H) := by
          have := congrArg V.subtype (b.sum_repr v)
          simp only [map_sum, map_smul, Submodule.subtype_apply] at this
          conv_lhs => rw [← this]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show f i (v : H) = b.coord i v from LinearMap.congr_fun (hf i) v,
            Module.Basis.coord_apply]
        simp only [L, LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.comp_apply,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        rw [← TensorProduct.sum_tmul, ← hv]
      | add a a' ha ha' =>
        conv_lhs => rw [map_add, ha, ha']
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    simp only [hc, hy']
    exact key y
  refine ⟨⟨fun i j ↦ ?_, fun i j ↦ ?_⟩, fun x hx ↦ ?_⟩
  · have h := congrArg (L i) (Coalgebra.coassoc_apply (R := k) (b j : H))
    simp only [hcoact, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul] at h
    simp [L, hfb] at h
    exact h.symm
  · have h := congrArg (TensorProduct.rid k H)
      (Coalgebra.lTensor_counit_comul (R := k) (b j : H))
    simp only [hcoact, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, one_smul] at h
    have h' := congrArg (f i) h
    simp [hfb] at h'
    rw [h']
    simp [eq_comm]
  · have hb : ∀ j, (b j : H) ∈
        Submodule.span k (Set.range fun p : Fin _ × Fin _ ↦ c p.1 p.2) := fun j ↦ by
      have h := congrArg (TensorProduct.lid k H)
        (Coalgebra.rTensor_counit_comul (R := k) (b j : H))
      rw [hcoact, map_sum, map_sum, TensorProduct.lid_tmul, one_smul] at h
      rw [← h]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
    have := congrArg V.subtype (b.sum_repr ⟨x, hx⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    rw [← this]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hb i)

/-- A finite-dimensional stable subspace of the regular comodule lies in the span of the entries
of a matrix of coefficients. -/
theorem exists_comatrix_of_isStable {V : Submodule k H} [Module.Finite k V]
    (hV : (RightComodule.self k H).IsStable V) :
    ∃ (n : ℕ) (c : Fin n → Fin n → H), FDComod.IsComatrix (k := k) c ∧
      V ≤ Submodule.span k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) :=
  ⟨_, exists_comatrix_finrank_of_isStable hV⟩

variable (k H)

/-- An affine group of finite type over a field is a closed subgroup of a general linear group:
a finitely generated commutative Hopf algebra over a field is generated as an algebra by the
entries of one matrix of coefficients. -/
theorem exists_comatrix_adjoin_eq_top [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (c : Fin n → Fin n → H), FDComod.IsComatrix (k := k) c ∧
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType k H).out
  obtain ⟨V, hsV, hfin, hst⟩ : ∃ V : Submodule k H, (↑s : Set H) ⊆ V ∧ Module.Finite k V ∧
      (RightComodule.self k H).IsStable V := by
    clear hs
    induction s using Finset.induction with
    | empty => exact ⟨⊥, by simp, inferInstance, fun x hx ↦ by simp [(Submodule.mem_bot k).mp hx]⟩
    | insert a s _ ih =>
      obtain ⟨V, hV, hVf, hVs⟩ := ih
      obtain ⟨W, haW, hWf, hWs⟩ := (RightComodule.self k H).exists_finite_stable a
      refine ⟨W ⊔ V, ?_, inferInstance, hWs.sup hVs⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨Submodule.mem_sup_left haW, fun x hx ↦ Submodule.mem_sup_right (hV hx)⟩
  obtain ⟨n, c, hc, hle⟩ := exists_comatrix_of_isStable hst
  refine ⟨n, c, hc, eq_top_iff.2 ?_⟩
  rw [← hs]
  exact Algebra.adjoin_le fun x hx ↦
    Algebra.span_le_adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) (hle (hsV hx))

variable {k H}

open WithConv in
/-- The matrix of a point in a representation given by a matrix of coefficients is
multiplicative. -/
theorem map_comatrix_convMul {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {R : Type*} [CommRing R] [Algebra k R]
    (g g' : WithConv (H →ₐ[k] R)) :
    (Matrix.of c).map (g * g').ofConv =
      (Matrix.of c).map g.ofConv * (Matrix.of c).map g'.ofConv := by
  ext i j
  simp [AlgHom.convMul_def, Matrix.mul_apply, hc.1]

open WithConv in
/-- The matrix of the unit point in a representation given by a matrix of coefficients is the
identity. -/
theorem map_comatrix_convOne {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) {R : Type*} [CommRing R] [Algebra k R] :
    (Matrix.of c).map (1 : WithConv (H →ₐ[k] R)).ofConv = 1 := by
  ext i j
  simp [AlgHom.convOne_def, Matrix.one_apply, hc.2]

variable (k H)

open WithConv in
/-- The points of an affine group of finite type over a field embed into a general linear
group: there are injective homomorphisms `G(R) → GL_n(R)`, natural in the algebra `R`, given by
the values of a point on fixed functions. -/
theorem exists_injective_pointsToGeneralLinear [Algebra.FiniteType k H] :
    ∃ (n : ℕ) (c : Fin n → Fin n → H), ∀ (R : Type*) [CommRing R] [Algebra k R],
      ∃ φ : WithConv (H →ₐ[k] R) →* GL (Fin n) R, Function.Injective φ ∧
        ∀ g i j, (φ g : Matrix (Fin n) (Fin n) R) i j = g.ofConv (c i j) := by
  obtain ⟨n, c, hc, htop⟩ := exists_comatrix_adjoin_eq_top k H
  refine ⟨n, c, fun R _ _ ↦ ?_⟩
  let F : WithConv (H →ₐ[k] R) →* Matrix (Fin n) (Fin n) R :=
    { toFun := fun g ↦ (Matrix.of c).map g.ofConv
      map_one' := map_comatrix_convOne hc
      map_mul' := map_comatrix_convMul hc }
  have hinv : ∀ g, F g * F (toConv (g.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))) = 1 ∧
      F (toConv (g.ofConv.comp (HopfAlgebra.antipodeAlgHom k H))) * F g = 1 := fun g ↦ by
    constructor <;> ext i j <;>
      simp [F, Matrix.mul_apply, Matrix.one_apply, ← map_mul, ← map_sum, hc.sum_mul_antipode,
        hc.sum_antipode_mul, apply_ite g.ofConv]
  refine ⟨{ toFun := fun g ↦ ⟨F g, _, (hinv g).1, (hinv g).2⟩
            map_one' := Units.ext (map_one F)
            map_mul' := fun g g' ↦ Units.ext (map_mul F g g') }, fun g g' h ↦ ?_,
    fun g i j ↦ rfl⟩
  have h' := congrArg Units.val h
  apply WithConv.ofConv_injective
  refine AlgHom.ext_of_adjoin_eq_top htop ?_
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact congrFun (congrFun h' i) j

end HopfAlgebra
