import Canon.Lemmas.Supplements.Mellit.Koszul
import Canon.Lemmas.Soergel.MellitEvaluation
import Canon.Lemmas.Soergel.MellitResolution
import Mathlib.RingTheory.TensorProduct.Free

/-!
# The complex in Mellit's Hochschild cohomology is a resolution

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`. In the basis `e_1, …, e_{n-1}` of `V`
the complex with terms `Λ^p V ⊗ A` is the Koszul complex of the differences `x_i - x'_i` for all the
variables but the last one. These are independent variables of the polynomial ring `A`, so the
complex is exact in positive degrees.

## Main results

* `AdditionalLemmas.Mellit.exact_koszulD`: the complex is exact in positive degrees.
-/

open TensorProduct Soergel Soergel.BimoduleComplex Supplements.Mellit Checks.Hochschild

noncomputable section

namespace AdditionalLemmas.Mellit

variable (k : Type) [CommRing k] (n : ℕ)

/-- The basis of `Λ^p V` formed by the exterior products of `p` of the vectors `e_1, …, e_{n-1}`. -/
def exteriorBasis (p : ℕ) : Module.Basis (Sets (n - 1) p) k (⋀[k]^p (mellitSpace k n)) :=
  ((mellitBasis k n).exteriorPower p).reindex (Equiv.subtypeEquivRight fun _ => Iff.rfl)

/-- The coordinates of the free module `Λ^p V ⊗ A` in this basis. -/
def coordinates (p : ℕ) : Koszul k n p ≃ₗ[MellitRing k n] (Sets (n - 1) p → MellitRing k n) :=
  (Algebra.TensorProduct.basis (MellitRing k n) (exteriorBasis k n p)).equivFun

variable {k n}

/-- The vectors of the basis. -/
theorem exteriorBasis_apply {p : ℕ} (I : Sets (n - 1) p) : exteriorBasis k n p I =
    exteriorPower.ιMulti k p fun q => mellitBasis k n (I.1.orderEmbOfFin I.2 q) := by
  rw [exteriorBasis, Module.Basis.reindex_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  rfl

/-- The coordinates of a multiple of a basis vector. -/
theorem coordinates_tmul {p : ℕ} (a : MellitRing k n) (I : Sets (n - 1) p) :
    coordinates k n p (a ⊗ₜ exteriorBasis k n p I) = Pi.single I a := by
  funext J
  rw [coordinates, Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The vectors of the basis of `V` are the classes of the first `n - 1` of the `e_i`. -/
theorem mellitBasis_eq_vectorClass (i : Fin (n - 1)) :
    mellitBasis k n i = vectorClass k (SumTensor.firstVar i) := by
  rw [mellitBasis_apply]
  refine congrArg Submodule.Quotient.mk (funext fun l => ?_)
  simp only [mellitExtend, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff,
    Fin.val_castLE]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exact absurd (h2 ▸ i.isLt) h1
  · rfl

/-- In these coordinates the differential is the Koszul differential. -/
theorem coordinates_koszulD (p : ℕ) (z : Koszul k n (p + 1)) :
    coordinates k n p (koszulD k n p z) =
      diff (fun i => LinearMap.mulLeft (MellitRing k n) (mellitDifference k i)) p
        (coordinates k n (p + 1) z) := by
  suffices h : (coordinates k n p).toLinearMap ∘ₗ koszulD k n p =
      diff (fun i => LinearMap.mulLeft (MellitRing k n) (mellitDifference k i)) p ∘ₗ
        (coordinates k n (p + 1)).toLinearMap from LinearMap.congr_fun h z
  refine (Algebra.TensorProduct.basis (MellitRing k n) (exteriorBasis k n (p + 1))).ext fun I => ?_
  rw [Algebra.TensorProduct.basis_apply]
  change coordinates k n p (koszulD k n p (1 ⊗ₜ exteriorBasis k n (p + 1) I)) =
    diff _ p (coordinates k n (p + 1) (1 ⊗ₜ exteriorBasis k n (p + 1) I))
  rw [coordinates_tmul, exteriorBasis_apply, koszulD_tmul_ιMulti, map_sum]
  funext J
  let g (i : Fin (n - 1)) : MellitRing k n :=
    if I.1.erase i = J.1 then koszulSign I.1 i • mellitDifference k i else 0
  have hq (q : Fin (p + 1)) : coordinates k n p ((-1) ^ (q : ℕ) •
      (1 * difference k n (mellitBasis k n (I.1.orderEmbOfFin I.2 q))) ⊗ₜ exteriorPower.ιMulti k p
        (q.removeNth fun q => mellitBasis k n (I.1.orderEmbOfFin I.2 q))) J =
      g (I.1.orderEmbOfFin I.2 q) := by
    have hc : (I.1.erase (I.1.orderEmbOfFin I.2 q)).card = p := by
      rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem I.1 I.2 q), I.2, Nat.add_sub_cancel]
    have hr : (q.removeNth fun q => mellitBasis k n (I.1.orderEmbOfFin I.2 q)) =
        fun x => mellitBasis k n ((I.1.erase (I.1.orderEmbOfFin I.2 q)).orderEmbOfFin hc x) :=
      funext fun x => congrArg (mellitBasis k n) (orderEmbOfFin_succAbove I.1 I.2 q hc x)
    rw [hr, ← exteriorBasis_apply ⟨_, hc⟩, map_zsmul, coordinates_tmul, one_mul,
      mellitBasis_eq_vectorClass, difference_vectorClass]
    change (-1) ^ (q : ℕ) •
      (Pi.single (M := fun _ => MellitRing k n) _ (mellitDifference k _) J) = _
    rw [← koszulSign_orderEmbOfFin I.1 I.2 q, Pi.single_apply, smul_ite, smul_zero]
    exact if_congr (Subtype.ext_iff.trans eq_comm) rfl rfl
  have hI : ∑ q, g (I.1.orderEmbOfFin I.2 q) = ∑ i ∈ I.1, g i := by
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ I.1 I.2, Finset.sum_map]
    rfl
  have hJ : diff (fun i => LinearMap.mulLeft (MellitRing k n) (mellitDifference k i)) p
      (Pi.single I 1) J = ∑ i ∈ J.1ᶜ,
        if insert i J.1 = I.1 then koszulSign (insert i J.1) i • mellitDifference k i else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hc : (insert i J.1).card = p + 1 := by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), J.2]
    have h := extend_apply (A := MellitRing k n) (Pi.single I (1 : MellitRing k n)) ⟨_, hc⟩
    rw [h, LinearMap.mulLeft_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, smul_ite,
      smul_zero]
    exact if_congr Subtype.ext_iff rfl rfl
  rw [Finset.sum_apply, Finset.sum_congr rfl fun q _ => hq q, hI, hJ, ← Finset.sum_filter,
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
  · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_compl]
    constructor
    · rintro ⟨hi, h⟩
      exact ⟨h ▸ Finset.notMem_erase i I.1, h ▸ Finset.insert_erase hi⟩
    · rintro ⟨hi, h⟩
      exact ⟨h ▸ Finset.mem_insert_self i J.1, h ▸ Finset.erase_insert hi⟩
  · rw [(Finset.mem_filter.1 hi).2]

variable (k n) in
/-- The complex with terms `Λ^p V ⊗ A` is exact in positive degrees. -/
theorem exact_koszulD (p : ℕ) : Function.Exact (koszulD k n (p + 1)) (koszulD k n p) := by
  intro z
  constructor
  · intro h
    let f := extend (MellitRing k n) (MellitRing k n) (n - 1) (p + 1) (coordinates k n (p + 1) z)
    obtain ⟨g, hg⟩ := (isKoszulResolved_mellitUnit k n).exact f
      (by rw [koszulDiff_extend, ← coordinates_koszulD, h, map_zero, map_zero])
      (by
        have h0 : f ∅ = 0 := extend_of_ne _ (by simp)
        rw [h0, zero_smul])
    refine ⟨(coordinates k n (p + 2)).symm (restrict (MellitRing k n) _ _ _ g),
      (coordinates k n (p + 1)).injective ?_⟩
    rw [coordinates_koszulD, LinearEquiv.apply_symm_apply, ← restrict_koszulDiff, hg]
    exact funext fun I => extend_apply (A := MellitRing k n) _ I
  · rintro ⟨w, rfl⟩
    exact LinearMap.congr_fun (koszulD_comp_koszulD k n p) w

end AdditionalLemmas.Mellit
