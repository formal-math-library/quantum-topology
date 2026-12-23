/-
Serre duality for lattice families on a curve field.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Scalar
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Serre duality for lattice families

The dual family of a lattice family `L` of `V` has as sections the linear maps from `V` to the
differentials sending each lattice into the regular forms.  The sum of the residues pairs them
perfectly with the first cohomology of `L`.

## Main definitions

* `CurveField.dualForms`, `CurveField.formPairing`, `CurveField.dualityPairing`.

## Main results

* `CurveField.bijective_dualityPairing`, `CurveField.isPerfPair_dualityPairing`.
-/

open AlgebraicSet KaehlerDifferential Module

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- A lattice of a family is stable under regular elements. -/
theorem IsLatticeFamily.smul_mem {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    {x : Place k K} {f : K} (hf : f ∈ x.ring) {v : V} (hv : v ∈ L x) : f • v ∈ L x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  rw [hb] at hv ⊢
  exact smul_mem_basisLattice b hf hv

/-- The multiples of large order of a vector lie in the lattice. -/
theorem IsLatticeFamily.exists_forall_smul_mem {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) (x : Place k K) (v : V) :
    ∃ n : ℤ, ∀ f ∈ ordGE x n, f • v ∈ L x := by
  obtain ⟨b, hb⟩ := hL.exists_basis x
  refine ⟨∑ i, |ord x (b.repr v i)|, fun f hf => ?_⟩
  rw [hb, mem_basisLattice]
  intro i
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have h1 := Finset.single_le_sum (f := fun j => |ord x (b.repr v j)|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i)
  have h2 : b.repr v i ∈ ordGE x (-∑ j, |ord x (b.repr v j)|) := Or.inr (by
    have := neg_abs_le (ord x (b.repr v i))
    omega)
  have := mul_mem_ordGE hf h2
  rwa [add_neg_cancel, ordGE_zero] at this

variable [IsAlgClosed k] [IsCurveField k K]

/-- The sections of the dual family: maps sending each lattice into the regular forms. -/
def dualForms (L : Place k K → Submodule k V) : Submodule k (V →ₗ[K] Ω[K⁄k]) where
  carrier := {φ | ∀ x, ∀ v ∈ L x, φ v ∈ regularForms x}
  add_mem' ha hb x v hv := (regularForms x).add_mem (ha x v hv) (hb x v hv)
  zero_mem' x _ _ := (regularForms x).zero_mem
  smul_mem' c _ ha x v hv := (regularForms x).smul_mem c (ha x v hv)

omit [IsScalarTower k K V] in
/-- Membership in the sections of the dual family. -/
theorem mem_dualForms {L : Place k K → Submodule k V} {φ : V →ₗ[K] Ω[K⁄k]} :
    φ ∈ dualForms L ↔ ∀ x, ∀ v ∈ L x, φ v ∈ regularForms x :=
  Iff.rfl

/-- A vector times the adeles of the field is an adele of the family. -/
theorem IsLatticeFamily.smul_mem_adeles {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (v : V) {a : Place k K → K} (ha : a ∈ adeles (regular : Place k K → Submodule k K)) :
    (fun x => a x • v) ∈ adeles L := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  refine ((ha.union hb).union (finite_setOf_notMem_basisLattice b v)).subset fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
  exact hx (hL.smul_mem (mem_regular.1 h.1.1) (h.1.2 ▸ h.2))

/-- The map from the adeles of the field given by a vector. -/
def smulAdele {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) (v : V) :
    adeles (regular : Place k K → Submodule k K) →ₗ[k] adeles L where
  toFun a := ⟨fun x => a.1 x • v, hL.smul_mem_adeles v a.2⟩
  map_add' a b := Subtype.ext (funext fun x => add_smul (a.1 x) (b.1 x) v)
  map_smul' c a := Subtype.ext (funext fun x => smul_assoc c (a.1 x) v)

/-- The values of a vector times an adele. -/
@[simp]
theorem coe_smulAdele {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) (v : V)
    (a : adeles (regular : Place k K → Submodule k K)) (x : Place k K) :
    (smulAdele hL v a : Place k K → V) x = a.1 x • v :=
  rfl

variable [CharZero k]

/-- A map to the differentials sends almost every lattice into the regular forms. -/
theorem IsLatticeFamily.finite_setOf_not_mem_regularForms {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) (φ : V →ₗ[K] Ω[K⁄k]) :
    {x | ∃ v ∈ L x, φ v ∉ regularForms x}.Finite := by
  obtain ⟨b, hb⟩ := hL.exists_generic
  refine (hb.union (Set.finite_iUnion fun i => finite_setOf_notMem_regularForms (φ (b i)))).subset
    fun x hx => ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not] at h
  obtain ⟨v, hv, hφ⟩ := hx
  refine hφ ?_
  rw [← b.sum_repr v, map_sum]
  refine (regularForms x).sum_mem fun i _ => ?_
  rw [map_smul]
  exact smul_mem_regularForms (mem_basisLattice.1 (h.1 ▸ hv) i) (h.2 i)

/-- The residues of a map at an adele are almost all zero. -/
theorem IsLatticeFamily.finite_support_placeResidue {L : Place k K → Submodule k V}
    (hL : IsLatticeFamily L) (φ : V →ₗ[K] Ω[K⁄k]) {a : Place k K → V} (ha : a ∈ adeles L) :
    (Function.support fun x => placeResidue x (φ (a x))).Finite :=
  ((hL.finite_setOf_not_mem_regularForms φ).union ha).subset fun x hx => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and] at h
    exact hx (placeResidue_eq_zero (h.1 _ h.2))

/-- The functional of a map on the adeles of a family: the sum of the residues. -/
noncomputable def formPairing {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    (V →ₗ[K] Ω[K⁄k]) →ₗ[k] adeles L →ₗ[k] k :=
  LinearMap.mk₂ k (fun φ a => ∑ᶠ x, placeResidue x (φ (a.1 x)))
    (fun φ ψ a => by
      simp only [LinearMap.add_apply, map_add]
      exact finsum_add_distrib (hL.finite_support_placeResidue φ a.2)
        (hL.finite_support_placeResidue ψ a.2))
    (fun c φ a => by
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
      exact (mul_finsum _ c).symm)
    (fun φ a b => by
      simp only [Submodule.coe_add, Pi.add_apply, map_add]
      exact finsum_add_distrib (hL.finite_support_placeResidue φ a.2)
        (hL.finite_support_placeResidue φ b.2))
    (fun c φ a => by
      simp only [Submodule.coe_smul, Pi.smul_apply, LinearMap.map_smul_of_tower, map_smul,
        smul_eq_mul]
      exact (mul_finsum _ c).symm)

/-- The value of the functional. -/
theorem formPairing_apply {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (φ : V →ₗ[K] Ω[K⁄k]) (a : adeles L) :
    formPairing hL φ a = ∑ᶠ x, placeResidue x (φ (a.1 x)) :=
  rfl

/-- On a vector times an adele it is the functional of a differential. -/
theorem formPairing_smulAdele {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (φ : V →ₗ[K] Ω[K⁄k]) (v : V) (a : adeles (regular : Place k K → Submodule k K)) :
    formPairing hL φ (smulAdele hL v a) = residuePairing (φ v) a := by
  simp only [formPairing_apply, residuePairing_apply, coe_smulAdele, map_smul]

/-- A section of the dual family kills the bounded and diagonal adeles. -/
theorem formPairing_eq_zero {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    {φ : V →ₗ[K] Ω[K⁄k]} (hφ : φ ∈ dualForms L) {a : adeles L}
    (ha : (a : Place k K → V) ∈ principalPart L) : formPairing hL φ a = 0 := by
  obtain ⟨b, hb, _, ⟨v, rfl⟩, hab⟩ := Submodule.mem_sup.1 ha
  rw [formPairing_apply, ← finsum_placeResidue_eq_zero (k := k) (φ v)]
  refine finsum_congr fun x => ?_
  rw [← hab, Pi.add_apply, diag_apply, map_add, map_add, add_eq_right]
  exact placeResidue_eq_zero (hφ x _ (mem_boundedAdeles.1 hb x))

/-- **The duality pairing** of the sections of the dual family with the first cohomology. -/
noncomputable def dualityPairing {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    dualForms L →ₗ[k] H1 L →ₗ[k] k :=
  (Submodule.liftQ _ ((formPairing hL ∘ₗ (dualForms L).subtype).flip) fun _ ha =>
    LinearMap.ext fun φ => formPairing_eq_zero hL φ.2 ha).flip

/-- The pairing at the class of an adele. -/
@[simp]
theorem dualityPairing_mk {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (φ : dualForms L) (a : adeles L) :
    dualityPairing hL φ (Submodule.Quotient.mk a) = formPairing hL φ.1 a :=
  rfl

/-- The functional of a vector and a functional on the first cohomology is a differential. -/
theorem exists_residuePairing_eq_comp {L : Place k K → Submodule k V} (hL : IsLatticeFamily L)
    (μ : H1 L →ₗ[k] k) (v : V) :
    ∃ ω, residuePairing ω = μ ∘ₗ Submodule.mkQ _ ∘ₗ smulAdele hL v := by
  classical
  choose n hn using fun x => hL.exists_forall_smul_mem x v
  obtain ⟨b, hb⟩ := hL.exists_generic
  set B := (hb.union (finite_setOf_notMem_basisLattice b v)).toFinset
  refine exists_residuePairing_eq (D := Finsupp.onFinset B (fun x => if x ∈ B then -n x else 0)
    fun x hx => by by_contra h; simp [h] at hx) ((Submodule.mem_dualAnnihilator _).2 fun a ha => ?_)
  obtain ⟨c, hc, _, ⟨f, rfl⟩, hac⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 ha)
  rw [Submodule.subtype_apply] at hac
  suffices h : (smulAdele hL v a : Place k K → V) ∈ principalPart L by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 h), map_zero]
  refine Submodule.mem_sup.2
    ⟨fun x => c x • v, mem_boundedAdeles.2 fun x => ?_, _, ⟨f • v, rfl⟩, funext fun x => ?_⟩
  · have hcx := mem_boundedAdeles.1 hc x
    rw [divisorLattice, Finsupp.onFinset_apply] at hcx
    by_cases hx : x ∈ B
    · rw [if_pos hx, neg_neg] at hcx
      exact hn x _ hcx
    · rw [if_neg hx, neg_zero, ordGE_zero] at hcx
      simp only [B, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or,
        not_not] at hx
      exact hL.smul_mem (mem_regular.1 hcx) (hx.1 ▸ hx.2)
  · rw [Pi.add_apply, coe_smulAdele, ← hac, Pi.add_apply, add_smul]
    rfl

/-- **Serre duality for a lattice family.** -/
theorem bijective_dualityPairing {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    Function.Bijective (dualityPairing hL) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext (LinearMap.ext fun v => ?_)
    refine residuePairing_injective ?_
    rw [ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero]
    exact LinearMap.ext fun a => by
      rw [← formPairing_smulAdele hL, ← dualityPairing_mk, hφ]; rfl
  intro μ
  choose ω hω using exists_residuePairing_eq_comp hL μ
  have hω' : ∀ v a, residuePairing (ω v) a = μ (Submodule.Quotient.mk (smulAdele hL v a)) :=
    fun v a => LinearMap.congr_fun (hω v) a
  let φ : V →ₗ[K] Ω[K⁄k] :=
    { toFun := ω
      map_add' := fun v w => residuePairing_injective <| LinearMap.ext fun a => by
        rw [map_add, LinearMap.add_apply, hω', hω', hω', ← map_add, ← Submodule.Quotient.mk_add]
        congr 2
        exact Subtype.ext (funext fun x => smul_add (a.1 x) v w)
      map_smul' := fun f v => residuePairing_injective <| LinearMap.ext fun a => by
        rw [RingHom.id_apply, ← residuePairing_mulAdele, hω', hω']
        congr 2
        exact Subtype.ext (funext fun x => by simp [smul_smul, mul_comm f]) }
  have hpair : formPairing hL φ = μ ∘ₗ Submodule.mkQ _ := by
    obtain ⟨b, hb⟩ := hL.exists_generic
    refine LinearMap.ext fun a => ?_
    let c : Fin (finrank K V) → adeles (regular : Place k K → Submodule k K) := fun i =>
      ⟨fun x => b.repr (a.1 x) i, (hb.union a.2).subset fun x hx => by
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
        exact hx (mem_basisLattice.1 (h.1 ▸ h.2) i)⟩
    have ha : a = ∑ i, smulAdele hL (b i) (c i) := Subtype.ext (funext fun x => by
      simp only [Submodule.coe_sum, Finset.sum_apply, coe_smulAdele, c, b.sum_repr])
    rw [ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [formPairing_smulAdele]
    exact hω' _ _
  refine ⟨⟨φ, fun x v hv f hf => ?_⟩, Submodule.linearMap_qext _ hpair⟩
  have h : (smulAdele hL v ⟨Pi.single x f, single_mem_adeles_regular x f⟩ : Place k K → V) ∈
      principalPart L := Submodule.mem_sup_left <| mem_boundedAdeles.2 fun y => by
    rw [coe_smulAdele]
    rcases eq_or_ne y x with rfl | hy
    · simpa using hL.smul_mem hf hv
    · simp [hy]
  change placeResidue x (f • ω v) = 0
  rw [← residuePairing_single, hω',
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_comap.2 h), map_zero]

/-- **The duality pairing is perfect.** -/
theorem isPerfPair_dualityPairing {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    (dualityPairing hL).IsPerfPair := by
  have := hL.isFiniteFamily.2
  have := Module.Free.of_divisionRing k (H1 L)
  exact LinearMap.IsPerfPair.of_bijective _ (bijective_dualityPairing hL)

/-- The sections of the dual family have the dimension of the first cohomology. -/
theorem finrank_dualForms {L : Place k K → Submodule k V} (hL : IsLatticeFamily L) :
    finrank k (dualForms L) = finrank k (H1 L) := by
  rw [(LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).finrank_eq,
    Subspace.dual_finrank_eq]

end CurveField
