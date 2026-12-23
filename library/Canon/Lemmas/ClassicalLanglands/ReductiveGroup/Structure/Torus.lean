/-
The torus of a toral subspace of the Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.ToralWeights
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.FiniteType

/-!
# The torus of a toral subspace

Let `t` be a toral subspace of the Lie algebra of `G = Spec H`.  The weight spaces of `t` on the
functions are a grading of the algebra by linear forms on `t` and each is a left coideal, so
`f ↦ ε(f) [χ]`, for `f` of weight `χ`, is a map of Hopf algebras onto the group algebra of the
group `X` of the weights with a vector not vanishing at the unit: a torus inside `G`.

## Main results

* `HopfAlgebra.toralCharacters`: the group `X`.
* `HopfAlgebra.toralTorusMap`, `HopfAlgebra.toralTorusMap_surjective`.
* `HopfAlgebra.fg_toralCharacters`, `HopfAlgebra.eq_zero_of_forall_toralCharacters`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace HopfAlgebra

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {H : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {t : Submodule k (PointDerivation k H)}
  (ht : PointDerivation.IsToral t)

/-- The weight space of a linear form on `t` in the functions. -/
abbrev functionWeightSpace (t : Submodule k (PointDerivation k H)) (χ : Module.Dual k t) :
    Submodule k H :=
  (RightComodule.self k H).torusWeightSpace t χ

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- Membership in a weight space of functions. -/
theorem mem_functionWeightSpace {χ : Module.Dual k t} {f : H} :
    f ∈ functionWeightSpace t χ ↔
      ∀ ξ : t, invariantDerivation k H (ξ : PointDerivation k H) f = χ ξ • f :=
  (RightComodule.self k H).mem_torusWeightSpace t

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- The constant one has weight zero. -/
theorem one_mem_functionWeightSpace : (1 : H) ∈ functionWeightSpace t 0 :=
  mem_functionWeightSpace.2 fun ξ ↦ by simp

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- Weights add under multiplication. -/
theorem mul_mem_functionWeightSpace {χ ψ : Module.Dual k t} {a b : H}
    (ha : a ∈ functionWeightSpace t χ) (hb : b ∈ functionWeightSpace t ψ) :
    a * b ∈ functionWeightSpace t (χ + ψ) := by
  rw [mem_functionWeightSpace] at ha hb ⊢
  intro ξ
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb, LinearMap.add_apply]
  simp only [Algebra.smul_def, map_add]
  ring

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] in
/-- A weight space is a left coideal. -/
theorem comul_mem_functionWeightSpace {χ : Module.Dual k t} {f : H}
    (hf : f ∈ functionWeightSpace t χ) :
    comul (R := k) f ∈ LinearMap.range ((functionWeightSpace t χ).subtype.lTensor H) := by
  classical
  let b := Module.Basis.ofVectorSpace k H
  let e := TensorProduct.equivFinsuppOfBasisLeft (R := k) (M := H) (N := H) b
  have hmem : ∀ i, e (comul f) i ∈ functionWeightSpace t χ := fun i ↦ by
    rw [mem_functionWeightSpace]
    intro ξ
    have key : ∀ (g : Module.End k H) (z : H ⊗[k] H), e (g.lTensor H z) i = g (e z i) := by
      intro g z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
      | tmul x y =>
        simp [e, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Finsupp.mapRange_apply]
    have h := (RightComodule.self k H).coact_convAction
      (toConv (PointDerivation.toForm k H (ξ : PointDerivation k H))) f
    have hf' := (mem_functionWeightSpace.1 hf) ξ
    rw [RightComodule.convAction_self, ← invariantDerivation_apply, hf', map_smul] at h
    have h' := congrArg (fun z ↦ e z i) h
    simp only [map_smul, Finsupp.smul_apply] at h'
    rw [invariantDerivation_apply, ← key]
    exact h'.symm
  rw [← e.symm_apply_apply (comul f)]
  change e.symm (e (comul f)) ∈ _
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ⟨b i ⊗ₜ ⟨_, hmem i⟩, ?_⟩
  simp

/-- The weights with a function that does not vanish at the unit. -/
def toralWeightMonoid (t : Submodule k (PointDerivation k H)) :
    AddSubmonoid (Module.Dual k t) where
  carrier := {χ | ∃ f ∈ functionWeightSpace t χ, counit (R := k) f ≠ 0}
  zero_mem' := ⟨1, one_mem_functionWeightSpace, by simp⟩
  add_mem' := fun ⟨a, ha, ha0⟩ ⟨b, hb, hb0⟩ ↦
    ⟨a * b, mul_mem_functionWeightSpace ha hb, by simp [ha0, hb0]⟩

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- A weight outside the monoid has all its functions vanishing at the unit. -/
theorem counit_eq_zero_of_notMem {χ : Module.Dual k t} (hχ : χ ∉ toralWeightMonoid t) {f : H}
    (hf : f ∈ functionWeightSpace t χ) : counit (R := k) f = 0 :=
  of_not_not fun h ↦ hχ ⟨f, hf, h⟩

include ht in
/-- The weight spaces of functions form an internal direct sum. -/
theorem isInternal_functionWeightSpace [DecidableEq (Module.Dual k t)] :
    DirectSum.IsInternal (functionWeightSpace t) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((RightComodule.self k H).iSupIndep_torusWeightSpace t ht.lie_eq_zero)
    ((RightComodule.self k H).iSup_torusWeightSpace ht)

include ht in
/-- Linear maps out of the functions that agree on every weight space agree. -/
theorem ext_functionWeightSpace {V : Type*} [AddCommGroup V] [Module k V] {a b : H →ₗ[k] V}
    (h : ∀ χ, ∀ f ∈ functionWeightSpace t χ, a f = b f) : a = b := by
  refine LinearMap.ext fun f ↦ ?_
  have hf : f ∈ ⨆ χ, functionWeightSpace t χ := by
    rw [(RightComodule.self k H).iSup_torusWeightSpace ht]
    trivial
  induction hf using Submodule.iSup_induction' with
  | mem χ x hx => exact h χ x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

open Classical in
/-- A function of weight `χ` goes to its value at the unit times `[χ]`, as a linear map. -/
def toralWeightMapLinear : H →ₗ[k] AddMonoidAlgebra k (toralWeightMonoid t) :=
  DirectSum.toModule k (Module.Dual k t) _ (fun χ ↦
      (if h : χ ∈ toralWeightMonoid t then
          (counit (R := k) (A := H)).smulRight
            (AddMonoidAlgebra.single (⟨χ, h⟩ : toralWeightMonoid t) (1 : k))
        else 0) ∘ₗ (functionWeightSpace t χ).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (functionWeightSpace t))
      (isInternal_functionWeightSpace ht)).symm.toLinearMap

open Classical in
/-- The map on a weight space. -/
theorem toralWeightMapLinear_apply {χ : Module.Dual k t} {f : H}
    (hf : f ∈ functionWeightSpace t χ) :
    toralWeightMapLinear ht f = if h : χ ∈ toralWeightMonoid t then
      counit (R := k) f • AddMonoidAlgebra.single (⟨χ, h⟩ : toralWeightMonoid t) (1 : k)
      else 0 := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap (functionWeightSpace t))
    (isInternal_functionWeightSpace ht)
  have h : e.symm f = DirectSum.lof k _ (fun χ ↦ functionWeightSpace t χ) χ ⟨f, hf⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of (functionWeightSpace t) χ ⟨f, hf⟩).symm
  simp only [toralWeightMapLinear, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h, DirectSum.toModule_lof]
  split_ifs <;> simp

/-- The map on a weight in the monoid. -/
theorem toralWeightMapLinear_of_mem {χ : Module.Dual k t} (hχ : χ ∈ toralWeightMonoid t) {f : H}
    (hf : f ∈ functionWeightSpace t χ) :
    toralWeightMapLinear ht f =
      counit (R := k) f • AddMonoidAlgebra.single (⟨χ, hχ⟩ : toralWeightMonoid t) (1 : k) := by
  rw [toralWeightMapLinear_apply ht hf, dif_pos hχ]

/-- A homogeneous function vanishing at the unit goes to zero. -/
theorem toralWeightMapLinear_of_counit_eq_zero {χ : Module.Dual k t} {f : H}
    (hf : f ∈ functionWeightSpace t χ) (h0 : counit (R := k) f = 0) :
    toralWeightMapLinear ht f = 0 := by
  classical
  rw [toralWeightMapLinear_apply ht hf]
  split_ifs <;> simp [h0]

/-- The map to the monoid algebra of weights, as a map of algebras. -/
def toralWeightMapAlg : H →ₐ[k] AddMonoidAlgebra k (toralWeightMonoid t) :=
  AlgHom.ofLinearMap (toralWeightMapLinear ht)
    (by
      rw [toralWeightMapLinear_of_mem ht (zero_mem _) one_mem_functionWeightSpace,
        Bialgebra.counit_one, one_smul]
      rfl)
    (by
      intro x y
      refine LinearMap.congr_fun (ext_functionWeightSpace ht
        (a := toralWeightMapLinear ht ∘ₗ LinearMap.mulRight k y)
        (b := LinearMap.mulRight k (toralWeightMapLinear ht y) ∘ₗ toralWeightMapLinear ht)
        fun χ u hu ↦ ?_) x
      refine LinearMap.congr_fun (ext_functionWeightSpace ht
        (a := toralWeightMapLinear ht ∘ₗ LinearMap.mulLeft k u)
        (b := LinearMap.mulLeft k (toralWeightMapLinear ht u) ∘ₗ toralWeightMapLinear ht)
        fun ψ v hv ↦ ?_) y
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      by_cases h0 : counit (R := k) u * counit (R := k) v = 0
      · rw [toralWeightMapLinear_of_counit_eq_zero ht (mul_mem_functionWeightSpace hu hv)
          (by rw [Bialgebra.counit_mul, h0])]
        rcases mul_eq_zero.1 h0 with h | h
        · rw [toralWeightMapLinear_of_counit_eq_zero ht hu h, zero_mul]
        · rw [toralWeightMapLinear_of_counit_eq_zero ht hv h, mul_zero]
      · have hχ : χ ∈ toralWeightMonoid t := ⟨u, hu, left_ne_zero_of_mul h0⟩
        have hψ : ψ ∈ toralWeightMonoid t := ⟨v, hv, right_ne_zero_of_mul h0⟩
        rw [toralWeightMapLinear_of_mem ht (add_mem hχ hψ) (mul_mem_functionWeightSpace hu hv),
          toralWeightMapLinear_of_mem ht hχ hu, toralWeightMapLinear_of_mem ht hψ hv,
          smul_mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, Bialgebra.counit_mul]
        rfl)

/-- A tensor in `H ⊗ H_χ` is sent by the map on the second factor to `[χ]`. -/
theorem lTensor_toralWeightMapLinear {χ : Module.Dual k t} (hχ : χ ∈ toralWeightMonoid t)
    {z : H ⊗[k] H} (hz : z ∈ LinearMap.range ((functionWeightSpace t χ).subtype.lTensor H)) :
    (toralWeightMapLinear ht).lTensor H z =
      TensorProduct.rid k H ((counit (R := k)).lTensor H z) ⊗ₜ
        AddMonoidAlgebra.single (⟨χ, hχ⟩ : toralWeightMonoid t) (1 : k) := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, TensorProduct.add_tmul]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply, TensorProduct.rid_tmul,
      toralWeightMapLinear_of_mem ht hχ b.2, TensorProduct.smul_tmul]

/-- The map to the monoid algebra of weights is a map of bialgebras. -/
def toralWeightMap : H →ₐc[k] AddMonoidAlgebra k (toralWeightMonoid t) :=
  .ofAlgHom (toralWeightMapAlg ht)
    (AlgHom.toLinearMap_injective (ext_functionWeightSpace ht fun χ f hf ↦ by
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      change counit (toralWeightMapLinear ht f) = counit (R := k) f
      by_cases h0 : counit (R := k) f = 0
      · rw [toralWeightMapLinear_of_counit_eq_zero ht hf h0, map_zero, h0]
      · rw [toralWeightMapLinear_of_mem ht ⟨f, hf, h0⟩ hf, map_smul,
          AddMonoidAlgebra.counit_single]
        simp))
    (AlgHom.toLinearMap_injective (ext_functionWeightSpace ht fun χ f hf ↦ by
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      change TensorProduct.map (toralWeightMapLinear ht) (toralWeightMapLinear ht) (comul f) =
        comul (toralWeightMapLinear ht f)
      rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
      by_cases hχ : χ ∈ toralWeightMonoid t
      · rw [lTensor_toralWeightMapLinear ht hχ (comul_mem_functionWeightSpace hf),
          Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul, LinearMap.rTensor_tmul,
          toralWeightMapLinear_of_mem ht hχ hf, map_smul, AddMonoidAlgebra.comul_single]
        simp [TensorProduct.smul_tmul']
      · rw [toralWeightMapLinear_of_counit_eq_zero ht hf (counit_eq_zero_of_notMem hχ hf),
          map_zero]
        obtain ⟨y, hy⟩ := comul_mem_functionWeightSpace hf
        rw [← hy]
        clear hy
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb, add_zero]
        | tmul a b =>
          simp [toralWeightMapLinear_of_counit_eq_zero ht b.2
            (counit_eq_zero_of_notMem hχ b.2)]))

include ht in
/-- The weights with a function not vanishing at the unit are closed under negation. -/
theorem neg_mem_toralWeightMonoid {χ : Module.Dual k t} (hχ : χ ∈ toralWeightMonoid t) :
    -χ ∈ toralWeightMonoid t := by
  obtain ⟨f, hf, h0⟩ := hχ
  have hχ : χ ∈ toralWeightMonoid t := ⟨f, hf, h0⟩
  let φ := toralWeightMapAlg ht
  have h1 : φ (antipode k f) * AddMonoidAlgebra.single (⟨χ, hχ⟩ : toralWeightMonoid t) (1 : k) =
      algebraMap k _ (counit (R := k) f) := by
    rw [← φ.commutes, ← mul_antipode_rTensor_comul_apply (R := k) f]
    have key : ∀ z : H ⊗[k] H, φ (LinearMap.mul' k H ((antipode k (A := H)).rTensor H z)) =
        LinearMap.mul' k _ (TensorProduct.map (φ.toLinearMap ∘ₗ antipode k)
          LinearMap.id ((toralWeightMapLinear ht).lTensor H z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul,
          LinearMap.lTensor_tmul, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply,
          AlgHom.toLinearMap_apply]; rfl
    rw [key, lTensor_toralWeightMapLinear ht hχ (comul_mem_functionWeightSpace hf),
      Coalgebra.lTensor_counit_comul]
    simp
  by_contra hneg
  have h2 := congrArg (fun x ↦ x.coeff 0) h1
  simp only [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply] at h2
  rw [AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne] at h2
  · exact h0 (by simpa using h2.symm)
  · intro d hd
    refine hneg ?_
    have hd' : (d : Module.Dual k t) + χ = 0 := congrArg Subtype.val hd
    rw [← eq_neg_of_add_eq_zero_left hd']
    exact d.2

/-- The characters of the torus of a toral subspace. -/
def toralCharacters : AddSubgroup (Module.Dual k t) :=
  { toralWeightMonoid t with neg_mem' := fun hχ ↦ neg_mem_toralWeightMonoid ht hχ }

/-- Membership in the characters. -/
theorem mem_toralCharacters {χ : Module.Dual k t} :
    χ ∈ toralCharacters ht ↔ ∃ f ∈ functionWeightSpace t χ, counit (R := k) f ≠ 0 :=
  Iff.rfl

/-- The inclusion of the weights into the characters. -/
def toralWeightInclusion : toralWeightMonoid t →+ toralCharacters ht where
  toFun χ := ⟨χ.1, χ.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The torus of a toral subspace, as a map of Hopf algebras onto the group algebra of its
characters. -/
def toralTorusMap : H →ₐc[k] AddMonoidAlgebra k (toralCharacters ht) :=
  (AddMonoidAlgebra.mapDomainBialgHom k (toralWeightInclusion ht)).comp (toralWeightMap ht)

/-- The torus map on a homogeneous function. -/
theorem toralTorusMap_of_mem (χ : toralCharacters ht) {f : H}
    (hf : f ∈ functionWeightSpace t (χ : Module.Dual k t)) :
    toralTorusMap ht f = AddMonoidAlgebra.single χ (counit (R := k) f) := by
  change AddMonoidAlgebra.mapDomainBialgHom k (toralWeightInclusion ht)
    (toralWeightMapLinear ht f) = _
  rw [toralWeightMapLinear_of_mem ht χ.2 hf, map_smul]
  simp [toralWeightInclusion]

/-- A homogeneous function vanishing at the unit goes to zero. -/
theorem toralTorusMap_of_counit_eq_zero {χ : Module.Dual k t} {f : H}
    (hf : f ∈ functionWeightSpace t χ) (h0 : counit (R := k) f = 0) : toralTorusMap ht f = 0 := by
  change AddMonoidAlgebra.mapDomainBialgHom k (toralWeightInclusion ht)
    (toralWeightMapLinear ht f) = _
  rw [toralWeightMapLinear_of_counit_eq_zero ht hf h0, map_zero]

/-- The torus is a closed subgroup. -/
theorem toralTorusMap_surjective : Function.Surjective (toralTorusMap ht) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩
  | single χ r =>
    obtain ⟨f, hf, h0⟩ := (mem_toralCharacters ht).1 χ.2
    refine ⟨(r / counit (R := k) f) • f, ?_⟩
    rw [map_smul, toralTorusMap_of_mem ht χ hf]
    simp [h0]

/-- The characters form a finitely generated group. -/
theorem fg_toralCharacters : AddGroup.FG (toralCharacters ht) := by
  have : Algebra.FiniteType k (AddMonoidAlgebra k (toralCharacters ht)) :=
    Algebra.FiniteType.of_surjective (toralTorusMap ht : H →ₐ[k] _) (toralTorusMap_surjective ht)
  exact AddMonoidAlgebra.finiteType_iff_group_fg.1 this

include ht in
/-- An element of `t` killed by all characters is zero. -/
theorem eq_zero_of_forall_toralCharacters {ξ : t}
    (h : ∀ χ : toralCharacters ht, (χ : Module.Dual k t) ξ = 0) : ξ = 0 := by
  refine Subtype.ext (PointDerivation.ext fun f ↦ ?_)
  rw [Submodule.coe_zero, map_zero, LinearMap.zero_apply]
  refine LinearMap.congr_fun (ext_functionWeightSpace ht
    (a := PointDerivation.toForm k H (ξ : PointDerivation k H)) (b := 0) fun χ u hu ↦ ?_) f
  have h1 : PointDerivation.toForm k H (ξ : PointDerivation k H) u =
      χ ξ * counit (R := k) u := by
    rw [← smul_eq_mul, ← map_smul, ← mem_functionWeightSpace.1 hu ξ, invariantDerivation_apply,
      counit_formTranslate]
  rw [LinearMap.zero_apply, h1]
  by_cases h0 : counit (R := k) u = 0
  · rw [h0, mul_zero]
  · rw [h ⟨χ, u, hu, h0⟩, zero_mul]

end HopfAlgebra
