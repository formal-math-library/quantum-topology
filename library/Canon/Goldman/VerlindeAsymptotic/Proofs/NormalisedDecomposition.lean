/-
The decomposition of a semisimple Lie algebra by a Cartan subalgebra, with a normalised form.
-/
import Canon.Goldman.VerlindeAsymptotic.Proofs.SerreDecomposition
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.Lie.SimpleCartanDatum
import Canon.Lie.RootLength
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The values of a normalised form on the Chevalley generators

For an invariant form with long roots of square length `2` the number `d i * κ (f i, e i)` is
constant on a component and equals half the norm of its highest root, because the roots of the
component are those of its datum and the highest one is long.

## Main results

* `LowDimensionalTopology.SerreDecomposition.two_mul_d_mul_apply_f_e`: the constant.
* `LowDimensionalTopology.SerreDecomposition.exists_serreDecomposition`: the decomposition adapted to a
  Cartan subalgebra, with the values of every normalised form.
-/

open Canon.SerreAlgebra QuantumGroup
open LowDimensionalTopology.CartanComponents
open scoped DirectSum

noncomputable section

namespace LowDimensionalTopology.SerreDecomposition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H} {C : CartanDatum ι}
  (hA : ∀ i j, C.cartan i j = b.A j i) (hC : C.IsFiniteType)

/-- The generators of the Serre construction, in the two notations. -/
theorem serre_eq_gen {J : Type} [DecidableEq J] (A : Matrix J J ℤ) (i : J) :
    CartanMatrix.serreH A i = genH ℂ A i ∧ CartanMatrix.serreE A i = genE ℂ A i ∧
      CartanMatrix.serreF A i = genF ℂ A i :=
  ⟨rfl, rfl, rfl⟩

/-- The weight `∑ δ l • α l` of an element of the root lattice of a component. -/
def componentWeight (b : LieAlgebra.Basis ι H) (C : CartanDatum ι) (c : Component C)
    (δ : Index C c → ℤ) : Module.Dual ℂ H :=
  ∑ l, (δ l : ℂ) • b.baseSupp l.1

omit [DecidableEq ι] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] in
include hA in
/-- Its values on the coroots of the component. -/
theorem componentWeight_h' (c : Component C) (δ : Index C c → ℤ) (i : Index C c) :
    componentWeight b C c δ (b.h' i.1) = ((∑ l, δ l * (component C c).cartan i l : ℤ) : ℂ) := by
  simp only [componentWeight, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    b.baseSupp_apply_h', smul_eq_mul, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [← hA]; rfl

omit [DecidableEq ι] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] in
include hA in
/-- It vanishes on the coroots of the other components. -/
theorem componentWeight_h'_eq_zero (c : Component C) (δ : Index C c → ℤ) {j : ι}
    (hj : componentOf C j ≠ c) : componentWeight b C c δ (b.h' j) = 0 := by
  simp only [componentWeight, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    b.baseSupp_apply_h', smul_eq_mul]
  exact Finset.sum_eq_zero fun l _ => by
    rw [← hA, cartan_eq_zero C fun e => hj (e.trans l.2), Int.cast_zero, mul_zero]

omit [LieAlgebra.IsKilling ℂ L] in
include hA in
/-- A coroot of another component kills the image of a component. -/
theorem lie_h_componentHom {c : Component C} {j : ι} (hj : componentOf C j ≠ c)
    (y : Matrix.ToLieAlgebra ℂ (component C c).cartan) :
    ⁅b.h j, componentHom hA c y⁆ = 0 := by
  rw [← (componentHom_gen hA (componentOf C j) ⟨j, rfl⟩).1]
  exact lie_componentHom_componentHom hA hj _ y

omit [LieAlgebra.IsKilling ℂ L] in
/-- The image of a weight vector of a component is a weight vector. -/
theorem lie_componentHom_of_weight {c : Component C} {δ : Index C c → ℤ}
    {y : Matrix.ToLieAlgebra ℂ (component C c).cartan}
    (hy : ∀ i, ⁅genH ℂ (component C c).cartan i, y⁆ =
      ((∑ l, δ l * (component C c).cartan i l : ℤ) : ℂ) • y) (h : H) :
    ⁅(h : L), componentHom hA c y⁆ = componentWeight b C c δ h • componentHom hA c y := by
  let T : H →ₗ[ℂ] L :=
    { toFun := fun h => ⁅(h : L), componentHom hA c y⁆
      map_add' := fun h h' => add_lie _ _ _
      map_smul' := fun r h => smul_lie r (h : L) _ }
  have key : T = (componentWeight b C c δ).smulRight (componentHom hA c y) := by
    refine b.corootBasis.ext fun j => ?_
    rw [b.corootBasis_apply]
    change ⁅b.h j, componentHom hA c y⁆ =
      componentWeight b C c δ (b.h' j) • componentHom hA c y
    by_cases hj : componentOf C j = c
    · rw [componentWeight_h' hA c δ ⟨j, hj⟩, ← map_smul, ← hy ⟨j, hj⟩, LieHom.map_lie,
        (componentHom_gen hA c ⟨j, hj⟩).1]
    · rw [componentWeight_h'_eq_zero hA c δ hj, zero_smul, lie_h_componentHom hA hj y]
  exact LinearMap.congr_fun key h

include hC in
/-- The roots of the ideal of a component are weights of roots of its datum. -/
theorem exists_root_of_isRootOf {c : Component C} {γ : Module.Dual ℂ H}
    (hγ : H.IsRootOf (componentIdeal hA hC c) γ) :
    ∃ δ ∈ (component C c).roots, γ = componentWeight b C c δ := by
  obtain ⟨hγ0, x, hx, hx0, hxγ⟩ := hγ
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨δ, hδ, hval⟩ := SerreSimple.exists_root_of_weight (isFiniteType_component C hC c)
    (f := fun i => γ (b.h' i.1)) (y := y) (fun h => hx0 (by rw [h]; exact map_zero _)) fun i => by
      refine injective_componentHom hA hC c ?_
      rw [LieHom.map_lie, (componentHom_gen hA c i).1, map_smul]
      exact hxγ (b.h' i.1)
  have hγδ : γ = componentWeight b C c δ := by
    refine b.corootBasis.ext fun j => ?_
    rw [b.corootBasis_apply]
    by_cases hj : componentOf C j = c
    · rw [componentWeight_h' hA c δ ⟨j, hj⟩]
      exact hval ⟨j, hj⟩
    · rw [componentWeight_h'_eq_zero hA c δ hj]
      have h1 : γ (b.h' j) • componentHom hA c y = 0 :=
        (hxγ (b.h' j)).symm.trans (lie_h_componentHom hA hj y)
      exact (smul_eq_zero.1 h1).resolve_right hx0
  exact ⟨δ, hδ.resolve_left fun h => hγ0 (by simp [hγδ, componentWeight, h]), hγδ⟩

variable {κ : LinearMap.BilinForm ℂ L} (hκ : H.IsLongRootNormalized κ)

include hA hC hκ in
/-- A normalised form identifies the Cartan subalgebra with its dual. -/
theorem bijective_of_isLongRootNormalized (i : ι) :
    Function.Bijective (κ.compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L)) := by
  refine H.bijective_of_dualForm_ne_zero fun h0 => ?_
  have hroot : H.IsRootOf (componentIdeal hA hC (componentOf C i)) (b.baseSupp i) :=
    ⟨b.linearIndependent_baseSupp.ne_zero i, b.e i,
      ⟨_, (componentHom_gen hA (componentOf C i) ⟨i, rfl⟩).2.1⟩, (b.sl2 i).e_ne_zero,
      fun x => (b.baseSupp_apply_smul_e i x).symm⟩
  have h2 := hκ.2.2.2.2 _ (isSimple_componentIdeal hA hC _) _ hroot
    fun γ _ => ⟨0, zero_le_one, by simp [h0]⟩
  rw [h0] at h2
  simp at h2

include hA hC hκ in
/-- **The constant of a component**: `2 d i κ (f i, e i)` is the norm of its highest root. -/
theorem two_mul_d_mul_apply_f_e (c : Component C) (i : Index C c) :
    2 * ((component C c).d i : ℂ) * κ (b.f i.1) (b.e i.1) =
      ((component C c).rootNorm (component C c).highestRoot : ℂ) := by
  have hinv : κ.lieInvariant L := hκ.2.2.2.1
  have hc := b.apply_f_e_ne_zero_of_bijective hinv (bijective_of_isLongRootNormalized hA hC hκ i.1)
  have hd : ∀ j, (C.d j : ℂ) ≠ 0 := fun j => Nat.cast_ne_zero.2 (C.d_pos j).ne'
  -- the products `d j * κ (f j, e j)` agree along the Cartan integers that are not zero
  have hlink : ∀ j l, C.cartan j l ≠ 0 →
      (C.d j : ℂ) * κ (b.f j) (b.e j) = C.d l * κ (b.f l) (b.e l) := by
    intro j l hjl
    have hs : (b.A j l : ℂ) * κ (b.f j) (b.e j) = (b.A l j : ℂ) * κ (b.f l) (b.e l) := by
      rw [← b.baseSupp_apply_h' j l, ← b.baseSupp_apply_h' l j,
        ← b.apply_h_of_lieInvariant hinv, ← b.apply_h_of_lieInvariant hinv]
      exact hκ.2.2.1.eq _ _
    rw [← hA l j, ← hA j l] at hs
    have h2 : (C.d j : ℂ) * C.cartan j l = C.d l * C.cartan l j := by exact_mod_cast C.symm j l
    refine mul_right_cancel₀ (Int.cast_ne_zero.2 hjl : (C.cartan j l : ℂ) ≠ 0) ?_
    linear_combination κ (b.f j) (b.e j) * h2 + (C.d l : ℂ) * hs
  set T := (C.d i.1 : ℂ) * κ (b.f i.1) (b.e i.1) with hT
  have hTl : ∀ l : Index C c, (C.d l.1 : ℂ) * κ (b.f l.1) (b.e l.1) = T := fun l =>
    ((iff_of_componentOf_eq C (p := fun j => (C.d j : ℂ) * κ (b.f j) (b.e j) = T)
      (fun j m hjm => ⟨fun h => (hlink j m hjm).symm.trans h, fun h => (hlink j m hjm).trans h⟩)
      (i.2.trans l.2.symm)).1 rfl)
  have hT0 : T ≠ 0 := mul_ne_zero (hd _) (hc i.1)
  -- the square length of a weight of the component
  have hlen : ∀ δ : Index C c → ℤ, H.dualForm κ (componentWeight b C c δ)
      (componentWeight b C c δ) = ((component C c).rootNorm δ : ℂ) / T := by
    intro δ
    simp only [componentWeight, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [CartanDatum.rootNorm_eq_sum, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [b.dualForm_baseSupp_of_lieInvariant hinv
      (fun j => b.apply_f_e_ne_zero_of_bijective hinv
        (bijective_of_isLongRootNormalized hA hC hκ i.1) j), ← hA]
    simp only [component, Matrix.submatrix_apply, Int.cast_mul, Int.cast_natCast]
    rw [← hTl l]
    have hl := hc l.1
    field_simp [hd, hl]
  have hfin := isFiniteType_component C hC c
  have hind := isIndecomposable_component C c
  set θ := (component C c).highestRoot with hθdef
  have hθ := hfin.isGreatest_highestRoot hind
  have hθ0 : θ ≠ 0 := fun h => by
    have h1 := hθ.2 ((component C c).single_mem_roots i)
    rw [← hθdef, h] at h1
    exact absurd (h1 i) (by simp)
  have hnorm : (0 : ℤ) < (component C c).rootNorm θ := hfin θ hθ0
  obtain ⟨y, hy0, hy⟩ := SerreSimple.exists_rootVector
    (δ := θ) ⟨hθ.1, (component C c).highestRoot_nonneg⟩
  have hroot : H.IsRootOf (componentIdeal hA hC c) (componentWeight b C c θ) := by
    refine ⟨fun h => ?_, componentHom hA c y, ⟨y, rfl⟩,
      fun h => hy0 (injective_componentHom hA hC c (h.trans (map_zero _).symm)),
      fun h => lie_componentHom_of_weight hA hy h⟩
    have h1 := hlen θ
    rw [h, map_zero, eq_comm, div_eq_zero_iff] at h1
    exact hnorm.ne' (Int.cast_eq_zero.1 (h1.resolve_right hT0))
  have h2 := hκ.2.2.2.2 _ (isSimple_componentIdeal hA hC c) _ hroot fun γ hγ => by
    obtain ⟨δ, hδ, rfl⟩ := exists_root_of_isRootOf hA hC hγ
    refine ⟨((component C c).rootNorm δ : ℚ) / (component C c).rootNorm θ, ?_, ?_⟩
    · rw [div_le_one (by exact_mod_cast hnorm)]
      exact_mod_cast hfin.rootNorm_le_rootNorm_highestRoot _ hind hδ
    · rw [hlen, hlen, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      have : ((component C c).rootNorm θ : ℂ) ≠ 0 := Int.cast_ne_zero.2 hnorm.ne'
      field_simp
  rw [hlen, div_eq_iff hT0] at h2
  simp only [component] at h2 ⊢
  rw [h2, hT]
  ring

include hA hC in
/-- The decomposition given by Chevalley generators, with the values of normalised forms. -/
theorem exists_serreDecomposition_of_basis :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j))
      (ψ : (⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ≃ₗ⁅ℂ⁆ L),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Submodule.span ℂ (Set.range fun p : Σ j, I j =>
        ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) p.1
          (CartanMatrix.serreH (C p.1).cartan p.2))) = H.toSubmodule ∧
      ∀ κ : LinearMap.BilinForm ℂ L, H.IsLongRootNormalized κ →
        (∀ j j', j ≠ j' → ∀ x y,
          κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
            (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j' y)) = 0) ∧
        ∀ j i, 2 * ((C j).d i : ℂ) *
            κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreE (C j).cartan i)))
              (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreF (C j).cartan i))) =
            ((C j).rootNorm (C j).highestRoot : ℂ) ∧
          ∀ l, 2 * ((C j).d i : ℂ) *
            κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreH (C j).cartan l)))
              (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreH (C j).cartan i))) =
            ((C j).rootNorm (C j).highestRoot : ℂ) * ((C j).cartan l i : ℂ) := by
  refine ⟨Component C, inferInstance, instDecidableEqComponent C, Index C, fun _ => inferInstance,
    fun _ => _, component C, decompositionEquiv hA hC,
    fun c => ⟨isFiniteType_component C hC c, isIndecomposable_component C c⟩, ?_, fun κ hκ => ?_⟩
  · rw [b.coe_cartan_eq_span]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨c, i⟩, rfl⟩
      refine ⟨i.1, Eq.symm ?_⟩
      dsimp only
      rw [decompositionEquiv_of, (serre_eq_gen _ i).1, (componentHom_gen hA c i).1]
    · rintro ⟨i, rfl⟩
      refine ⟨⟨componentOf C i, ⟨i, rfl⟩⟩, ?_⟩
      dsimp only
      rw [decompositionEquiv_of, (serre_eq_gen _ _).1, (componentHom_gen hA _ _).1]
  refine ⟨fun c c' h x y => ?_, fun c i => ⟨?_, fun l => ?_⟩⟩
  · rw [decompositionEquiv_of, decompositionEquiv_of]
    exact apply_componentHom_eq_zero hA hκ.2.2.2.1 h x y
  · rw [decompositionEquiv_of, decompositionEquiv_of]
    rw [(serre_eq_gen _ i).2.1, (serre_eq_gen _ i).2.2]
    rw [(componentHom_gen hA c i).2.1, (componentHom_gen hA c i).2.2, hκ.2.2.1.eq]
    exact two_mul_d_mul_apply_f_e hA hC hκ c i
  · rw [decompositionEquiv_of, decompositionEquiv_of]
    rw [(serre_eq_gen _ l).1, (serre_eq_gen _ i).1]
    rw [(componentHom_gen hA c l).1, (componentHom_gen hA c i).1, hκ.2.2.1.eq]
    change 2 * _ * κ (b.h i.1) (b.h' l.1) = _
    rw [b.apply_h_of_lieInvariant hκ.2.2.2.1, b.baseSupp_apply_h',
      ← two_mul_d_mul_apply_f_e hA hC hκ c i]
    have : (component C c).cartan l i = b.A i.1 l.1 := (rfl : _ = C.cartan l.1 i.1).trans (hA _ _)
    rw [this]
    ring

omit [Fintype ι] [DecidableEq ι] in
/-- **The decomposition adapted to a Cartan subalgebra**, with the values of normalised forms. -/
theorem exists_serreDecomposition {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsKilling ℂ L] (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (I : J → Type) (_ : ∀ j, Fintype (I j))
      (_ : ∀ j, DecidableEq (I j)) (C : ∀ j, CartanDatum (I j))
      (ψ : (⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ≃ₗ⁅ℂ⁆ L),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Submodule.span ℂ (Set.range fun p : Σ j, I j =>
        ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) p.1
          (CartanMatrix.serreH (C p.1).cartan p.2))) = H.toSubmodule ∧
      ∀ κ : LinearMap.BilinForm ℂ L, H.IsLongRootNormalized κ →
        (∀ j j', j ≠ j' → ∀ x y,
          κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j x))
            (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j' y)) = 0) ∧
        ∀ j i, 2 * ((C j).d i : ℂ) *
            κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreE (C j).cartan i)))
              (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreF (C j).cartan i))) =
            ((C j).rootNorm (C j).highestRoot : ℂ) ∧
          ∀ l, 2 * ((C j).d i : ℂ) *
            κ (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreH (C j).cartan l)))
              (ψ (DirectSum.of (fun j => Matrix.ToLieAlgebra ℂ (C j).cartan) j
                (CartanMatrix.serreH (C j).cartan i))) =
            ((C j).rootNorm (C j).highestRoot : ℂ) * ((C j).cartan l i : ℂ) := by
  classical
  obtain ⟨b₀⟩ := (LieAlgebra.IsKilling.rootSystem H).nonempty_base
  obtain ⟨b, hb⟩ := LieAlgebra.IsKilling.exists_basis_cartanMatrix b₀
  obtain ⟨d, hd, hsymm⟩ := b.exists_symmetrizer
  let C : CartanDatum b₀.support :=
    { cartan := Matrix.of fun i j => b.A j i
      d := d
      cartan_diag := fun i => b.A_diag_eq_two_of_field i
      cartan_nonpos := fun i j hij => by
        change b.A j i ≤ 0
        rw [hb]
        exact b₀.cartanMatrix_le_zero_of_ne _ _ hij.symm
      d_pos := hd
      symm := hsymm }
  have hA : ∀ i j, C.cartan i j = b.A j i := fun _ _ => rfl
  have hC : C.IsFiniteType := b.isFiniteType_of_field C fun _ _ => rfl
  exact exists_serreDecomposition_of_basis (b := b) hA hC

end LowDimensionalTopology.SerreDecomposition

end
