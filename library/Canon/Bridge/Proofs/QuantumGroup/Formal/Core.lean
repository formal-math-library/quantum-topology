/-
The submodule `X_h` of `U_√h` as the core subalgebra of the other part of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Monomials
import Canon.Bridge.Proofs.QuantumLie.SimpleDatum
import Canon.Hadic.Core
import Canon.QuantumGroup.UhCore
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Expansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Membership
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.ComultiplicationStability
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.TruncatedTrace

/-!
# The core subalgebra `X_h` in the two parts of the library

The submodule `X_h` of this library is the core subalgebra of the other one, read in `U_√h`.  Its
rescaled monomials are a topological basis, its completed tensor powers are the core tensor
powers of the other part of the library, and the stability statements transfer.

## Main definitions

* `Bridge.UhFormal.coreSubalgebra`: `X_h` as a subalgebra.
* `Bridge.UhFormal.coreElt`: its rescaled monomials.

## Main statements

* `Bridge.UhFormal.isTopologicalBasis_coreElt`: they are a topological basis.
* `Bridge.UhFormal.hasSum_corePowerIncl`: expansions in the completed powers.
* `Bridge.UhFormal.exists_corePowerIncl_eq`: the completed powers of `X_h`.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I}

omit [Algebra ℚ k] [DecidableEq I] in
/-- A simple datum and a longest word give standard data. -/
theorem isStandardData_toOther [DecidableEq I] (hC : C.IsSimple) (hw : C.IsLongestWord w) :
    IsStandardData C.toOther (scaling k C) w :=
  ⟨C.isSimple_toOther hC, hC.2.2, C.isLongestWord_toOther hw, fun i => scaling_val k C i⟩

/-- An index of a single factor as an index. -/
def oneIndex (P : Type*) : (Fin 1 → P) ≃ P where
  toFun J := J 0
  invFun p := fun _ => p
  left_inv J := funext fun i => congrArg J (Subsingleton.elim 0 i)
  right_inv _ := rfl

omit [Fintype I] [DecidableEq I] in
/-- An index of a single factor is constant. -/
theorem oneIndex_eq {P : Type*} (J : Fin 1 → P) : (fun _ => J 0) = J :=
  (oneIndex P).left_inv J

variable (h : IsStandardData C.toOther (scaling k C) w)
include h

/-- The monomials are a topological basis of `U_ℏ`. -/
theorem isTopologicalBasis_pbw : Canon.IsTopologicalBasis (k := k)
    fun p : PBWIndex w => pbwMonomial C.toOther (scaling k C) w p.1 p.2.1 p.2.2 :=
  isTopologicalBasis_pbwMonomial h.isFiniteType h.isLongestWord one_ne_zero
    (fun i => by rw [one_mul, h.coe_scaling] : ∀ i, (scaling k C i : k) = 1 * C.toOther.d i)

/-- The core subalgebra `X_h`. -/
def coreSubalgebra : Subalgebra k⟦X⟧ (U k C) :=
  ((coreTensorPower C.toOther (scaling k C) w h 1).comap
      (single k C).toLinearMap).toSubalgebra
    (Submodule.mem_comap.2 (by
      rw [AlgEquiv.toLinearMap_apply, map_one]
      exact h.one_mem_coreSubalgebra))
    fun x y hx hy => Submodule.mem_comap.2 (by
      rw [AlgEquiv.toLinearMap_apply, map_mul]
      exact h.coreTensorPower_mul_mem hx hy)

/-- Membership in the core subalgebra. -/
theorem mem_coreSubalgebra {x : U k C} :
    x ∈ coreSubalgebra h ↔ single k C x ∈ coreTensorPower C.toOther (scaling k C) w h 1 :=
  Iff.rfl

variable (C) in
omit h in
/-- A rescaled monomial `X ^ ‖J‖ e(J)`. -/
def coreGen (J : PBWIndex w) : U k C :=
  (X : k⟦X⟧) ^ J.degree • ofFormal C (pbwMonomial C.toOther (scaling k C) w J.1 J.2.1 J.2.2)

/-- A rescaled monomial in the first power. -/
theorem single_coreGen (J : PBWIndex w) :
    single k C (coreGen C J) =
      coreTensorBasis C.toOther (scaling k C) w h (fun _ : Fin 1 => J) := by
  simp [coreGen, coreTensorBasis, single_ofFormal]

/-- A rescaled monomial as an element of the core subalgebra. -/
def coreElt (J : PBWIndex w) : coreSubalgebra h :=
  ⟨coreGen C J, by
    rw [mem_coreSubalgebra, single_coreGen h]
    exact h.coreTensorBasis_mem_coreTensorPower _⟩

/-- An element of the core subalgebra is a sum of rescaled monomials. -/
theorem exists_hasSum_coreGen {x : U k C} (hx : x ∈ coreSubalgebra h) :
    ∃ c : PBWIndex w → k⟦X⟧, Hadic.IsZeroConvergent k c ∧
      Hadic.HasSum k (fun J => c J • coreGen C J) x := by
  obtain ⟨c, hc, hs⟩ := hx
  refine ⟨fun J => c fun _ => J,
    Hadic.IsZeroConvergent.comp_injective k hc fun J J' e => congrFun e 0, ?_⟩
  have e := (Hadic.HasSum.map k hs (single k C).symm.toLinearMap).comp_equiv k
    (oneIndex (PBWIndex w)).symm
  rw [show (single k C).symm.toLinearMap ((single k C).toLinearMap x) = x from
    (single k C).symm_apply_apply x] at e
  convert e using 1
  funext J
  refine (single k C).injective ?_
  simp [oneIndex, map_smul, single_coreGen h]

/-- A sum of rescaled monomials with null coefficients is in the core subalgebra. -/
theorem mem_coreSubalgebra_of_hasSum {c : PBWIndex w → k⟦X⟧} {x : U k C}
    (hc : Hadic.IsZeroConvergent k c) (hs : Hadic.HasSum k (fun J => c J • coreGen C J) x) :
    x ∈ coreSubalgebra h := by
  refine ⟨fun J => c (J 0), Hadic.IsZeroConvergent.comp_injective k hc
    (f := Equiv.funUnique (Fin 1) (PBWIndex w)) (Equiv.injective _), ?_⟩
  have e := (Hadic.HasSum.map k hs (single k C).toLinearMap).comp_equiv k
    (oneIndex (PBWIndex w))
  change Hadic.HasSum k _ _
  convert e using 1
  funext J
  simp [oneIndex, map_smul, single_coreGen h, oneIndex_eq]

/-- The coefficients of a sum of rescaled monomials are unique. -/
theorem coreGen_coeff_unique {c c' : PBWIndex w → k⟦X⟧} {x : U k C}
    (hc : Hadic.HasSum k (fun J => c J • coreGen C J) x)
    (hc' : Hadic.HasSum k (fun J => c' J • coreGen C J) x) : c = c' := by
  have ext1 : ∀ c : PBWIndex w → k⟦X⟧, Hadic.HasSum k (fun J => c J • coreGen C J) x →
      Canon.HasAdicSum (X : k⟦X⟧)
        (fun J : Fin 1 → PBWIndex w => c (J 0) • coreTensorBasis C.toOther (scaling k C) w h J)
        (single k C x) := fun c hc => by
    have e := (Hadic.HasSum.map k hc (single k C).toLinearMap).comp_equiv k
      (oneIndex (PBWIndex w))
    change Hadic.HasSum k _ _
    convert e using 1
    · funext J
      simp [oneIndex, map_smul, single_coreGen h, oneIndex_eq]
    · rfl
  funext J
  exact congrFun (coreTensorBasis_coeff_unique (isTopologicalBasis_pbw h) (ext1 c hc)
    (ext1 c' hc')) fun _ => J

/-- The sum of a null family of coefficients at the rescaled monomials. -/
theorem exists_coreSum :
    ∃ f : Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧ ≃ₗ[k⟦X⟧] coreSubalgebra h,
      ∀ a, Hadic.HasSum k (fun J => a.1 J • coreGen C J) (f a : U k C) := by
  have hsum : ∀ a : Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧,
      ∃ x : coreSubalgebra h, Hadic.HasSum k (fun J => a.1 J • coreGen C J) (x : U k C) :=
    fun a => by
      obtain ⟨s, hs⟩ :=
        (Hadic.IsZeroConvergent.smul_right k a.2 (coreGen (k := k) C)).exists_hasSum k
      exact ⟨⟨s, mem_coreSubalgebra_of_hasSum h a.2 hs⟩, hs⟩
  choose σ hσ using hsum
  have hlin : ∀ (r : k⟦X⟧) (a b : Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧),
      σ (r • a + b) = r • σ a + σ b := fun r a b => by
    refine Subtype.ext ((hσ _).unique k ?_)
    convert ((hσ a).smul k r).add k (hσ b) using 1
    · funext J
      simp [add_smul, mul_smul]
    · rfl
  let f : Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧ →ₗ[k⟦X⟧] coreSubalgebra h :=
    { toFun := σ
      map_add' := fun a b => by simpa using hlin 1 a b
      map_smul' := fun r a => by
        have h0 : σ 0 = 0 := by simpa using hlin 1 0 0
        simpa [h0] using hlin r a 0 }
  refine ⟨LinearEquiv.ofBijective f ⟨fun a b e => ?_, fun x => ?_⟩, hσ⟩
  · exact Subtype.ext (coreGen_coeff_unique h (hσ a) ((show σ a = σ b from e) ▸ hσ b))
  · obtain ⟨c, hc, hs⟩ := exists_hasSum_coreGen h x.2
    exact ⟨⟨c, hc⟩, Subtype.ext ((hσ ⟨c, hc⟩).unique k hs)⟩

/-- The rescaled monomials are a topological basis of the core subalgebra. -/
theorem isTopologicalBasis_coreElt : Hadic.IsTopologicalBasis k (coreElt h) := by
  classical
  obtain ⟨f, hf⟩ := exists_coreSum h
  have hW : IsAdicComplete (Ideal.span {(X : k⟦X⟧)})
      (Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧) := by
    have := Hadic.isAdicComplete_pi (M := k⟦X⟧) (X : k⟦X⟧) (PBWIndex w)
    refine Hadic.isAdicComplete_submodule (X : k⟦X⟧) _ (fun m hm => ?_) fun m hm => ?_
    · exact Hadic.isZeroConvergent_of_X_pow_smul k 1 (by rw [pow_one]; exact hm)
    · refine (Hadic.isZeroConvergent_iff k).2 fun n => ?_
      obtain ⟨u, hu, y, hy⟩ := hm n
      obtain ⟨F, hF⟩ := (Hadic.isZeroConvergent_iff k).1 hu n
      refine ⟨F, fun i hi => ?_⟩
      obtain ⟨v, hv⟩ := hF i hi
      refine ⟨y i + v, ?_⟩
      rw [smul_add, ← hv, ← Pi.smul_apply, ← congrFun hy i, Pi.sub_apply, sub_add_cancel]
  refine ⟨Hadic.isAdicComplete_of_linearEquiv _ f, fun x =>
    ⟨(f.symm x).1, ⟨(f.symm x).2, fun n => ?_⟩, ?_⟩⟩
  · obtain ⟨F, hF⟩ := (Hadic.isZeroConvergent_iff k).1 (f.symm x).2 n
    refine ⟨F, fun G hG => ?_⟩
    choose v hv using fun J => show ∃ v : k⟦X⟧,
        (if J ∈ G then 0 else (f.symm x).1 J) = (X : k⟦X⟧) ^ n • v from by
      split_ifs with hJ
      exacts [⟨0, (smul_zero _).symm⟩, hF J fun hJF => hJ (hG hJF)]
    have hrest : Hadic.IsZeroConvergent k ((X : k⟦X⟧) ^ n • v) := by
      refine (Hadic.isZeroConvergent_iff k).2 fun N => ?_
      obtain ⟨F', hF'⟩ := (Hadic.isZeroConvergent_iff k).1 (f.symm x).2 N
      refine ⟨F', fun J hJ => ?_⟩
      rw [Pi.smul_apply, ← hv]
      split_ifs
      exacts [⟨0, (smul_zero _).symm⟩, hF' J hJ]
    let b : Hadic.zeroConvergentSubmodule k (PBWIndex w) k⟦X⟧ :=
      ⟨v, Hadic.isZeroConvergent_of_X_pow_smul k n hrest⟩
    refine ⟨f b, Subtype.ext ?_⟩
    rw [← map_smul, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
    refine Hadic.HasSum.unique k ?_ (hf ((X : k⟦X⟧) ^ n • b))
    have h1 := Hadic.hasSum_of_eq_zero k G
      (x := fun J => (if J ∈ G then (f.symm x).1 J else 0) • coreGen (k := k) C J)
      fun J hJ => by rw [if_neg hJ, zero_smul]
    rw [Finset.sum_congr rfl fun J hJ => by rw [if_pos hJ]] at h1
    have h2 := (hf (f.symm x)).sub k h1
    rw [f.apply_symm_apply] at h2
    convert h2 using 1
    · funext J
      change ((X : k⟦X⟧) ^ n • v J) • coreGen C J = _
      rw [← hv J, Pi.sub_apply]
      split_ifs <;> simp
    · simp [coreElt]
  · rintro c ⟨-, hc⟩
    exact coreGen_coeff_unique h (x := (x : U k C))
      (by simpa [coreElt] using hc.map k (coreSubalgebra h).val.toLinearMap)
      (by simpa using hf (f.symm x))

/-- The core subalgebra is topologically free. -/
theorem isTopologicallyFree_coreSubalgebra :
    Hadic.IsTopologicallyFree k (coreSubalgebra h) := by
  classical
  have hinj : Function.Injective (coreElt h) := fun J J' e => by
    by_contra hne
    have e' : coreGen (k := k) C J = coreGen C J' := congrArg Subtype.val e
    have h1 : ∀ i, Hadic.HasSum k
        (fun p => (Pi.single i (1 : k⟦X⟧) : PBWIndex w → k⟦X⟧) p • coreGen C p)
        (coreGen (k := k) C i) := fun i => by
      have := Hadic.hasSum_of_eq_zero k {i}
        (x := fun p => (Pi.single i (1 : k⟦X⟧) : PBWIndex w → k⟦X⟧) p • coreGen (k := k) C p)
        fun p hp => by rw [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hp), zero_smul]
      rwa [Finset.sum_singleton, Pi.single_eq_same, one_smul] at this
    have := congrFun (coreGen_coeff_unique h (h1 J) (e' ▸ h1 J')) J
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
    exact one_ne_zero this
  refine ⟨Set.range (coreElt h), (isTopologicalBasis_coreElt h).isAdicComplete, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := (isTopologicalBasis_coreElt h).existsUnique_coord x
  let σ := Equiv.ofInjective (coreElt h) hinj
  refine ⟨a ∘ σ.symm, ⟨Hadic.IsZeroConvergent.comp_injective k ha σ.symm.injective, ?_⟩,
    fun c ⟨hc, hcs⟩ => ?_⟩
  · convert hs.comp_equiv k σ.symm using 1
    funext y
    simp [σ, Equiv.apply_ofInjective_symm]
  · have hca := hu (c ∘ σ) ⟨Hadic.IsZeroConvergent.comp_injective k hc σ.injective, by
      convert hcs.comp_equiv k σ using 1
      funext J
      simp [σ]⟩
    funext y
    simp [← hca]

/-- The submodule `X_h` is the core subalgebra. -/
theorem coreSubmodule_eq :
    UhSqrt.coreSubmodule k C w = Subalgebra.toSubmodule (coreSubalgebra h) := by
  have hC : C.IsFiniteType := fun x hx => by
    have := h.isFiniteType.2 (Finsupp.equivFunOnFinite.symm x)
      fun e => hx (by simpa using congrArg DFunLike.coe e)
    rwa [QuantumGroup.CartanDatum.form_toOther_self, Finsupp.coe_equivFunOnFinite_symm] at this
  let E : PBWIndex w ≃ (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) :=
    (Equiv.refl _).prodCongr (Finsupp.equivFunOnFinite.symm.prodCongr (Equiv.refl _))
  have e : ∀ J, (X ^ (∑ r, (E J).1 r + ((E J).2.1.sum fun _ m => m) + ∑ r, (E J).2.2 r) : k⟦X⟧) •
      UhB.pbwElement k C (UhSqrt.parameter k) w (E J) = coreGen C J := fun J => by
    rw [pbwElement_eq hC, coreGen, PBWIndex.degree,
      Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [E]
  refine SetLike.ext fun (x : U k C) => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨a, ha, hs⟩ := hx
    refine mem_coreSubalgebra_of_hasSum h (c := a ∘ E)
      (Hadic.IsZeroConvergent.comp_injective k ha E.injective) ?_
    convert (show Hadic.HasSum k (V := U k C) _ x from hs.comp_equiv k E) using 1
    funext J
    simp [← e]
  · obtain ⟨c, hc, hs⟩ := exists_hasSum_coreGen h hx
    refine ⟨c ∘ E.symm, Hadic.IsZeroConvergent.comp_injective k hc E.symm.injective, ?_⟩
    change Hadic.HasSum k (V := U k C) _ x
    convert hs.comp_equiv k E.symm using 1
    funext n
    simp only [Function.comp_apply]
    rw [← e, E.apply_symm_apply]

/-- The core subalgebra does not depend on the word. -/
theorem coreSubalgebra_eq {w' : List I} (h' : IsStandardData C.toOther (scaling k C) w') :
    coreSubalgebra h' = coreSubalgebra h :=
  SetLike.ext fun x => by
    rw [mem_coreSubalgebra, mem_coreSubalgebra, IsStandardData.coreTensorPower_eq h' h]

section Powers

variable {n : ℕ}

variable (n) in
/-- The completed powers of the core subalgebra, read in `U_√h`. -/
def corePowerIncl : Hadic.completedPower k (coreSubalgebra h) n →ₗ[k⟦X⟧] Power k C n :=
  (power k C n).toLinearMap ∘ₗ Hadic.completedPowerMap k n (coreSubalgebra h).val.toLinearMap

/-- The value of the inclusion of the completed powers. -/
theorem corePowerIncl_apply (z : Hadic.completedPower k (coreSubalgebra h) n) :
    corePowerIncl h n z =
      power k C n (Hadic.completedPowerMap k n (coreSubalgebra h).val.toLinearMap z) :=
  rfl

/-- A product of rescaled monomials in the factors of a completed power. -/
theorem corePowerIncl_tprod (J : Fin n → PBWIndex w) :
    corePowerIncl h n
        (Hadic.toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => coreElt h (J i))) =
      coreTensorBasis C.toOther (scaling k C) w h J := by
  rw [corePowerIncl_apply, Hadic.completedPowerMap, Hadic.completionLinearMap_toCompletion,
    PiTensorProduct.map_tprod, power_tprod, h.coreTensorBasis_eq_prod]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  rw [← single_coreGen h]
  exact (placeLeg_single i (coreGen C (J i))).symm

/-- Expansions in the completed powers of the core subalgebra. -/
theorem hasSum_corePowerIncl (z : Hadic.completedPower k (coreSubalgebra h) n) :
    ∃ c : (Fin n → PBWIndex w) → k⟦X⟧, Hadic.IsZeroConvergent k c ∧
      Canon.HasAdicSum (X : k⟦X⟧) (fun J => c J • coreTensorBasis C.toOther (scaling k C) w h J)
        (corePowerIncl h n z) ∧
      ∀ T : Fin n → coreSubalgebra h →ₗ[k⟦X⟧] k⟦X⟧,
        Hadic.HasSum k (fun J => c J * ∏ i, T i (coreElt h (J i)))
          (Hadic.completedPowerForm k T z) := by
  obtain ⟨c, ⟨hc, hs⟩, -⟩ :=
    ((isTopologicalBasis_coreElt h).tprod n).existsUnique_coord z
  refine ⟨c, hc, ?_, fun T => ?_⟩
  · change Hadic.HasSum k _ _
    convert hs.map k (corePowerIncl h n) using 1
    funext J
    rw [map_smul, corePowerIncl_tprod]
  · convert hs.map k (Hadic.completedPowerForm k T) using 1
    funext J
    rw [map_smul, Hadic.completedPowerForm, Hadic.completionLinearLift_toCompletion,
      PiTensorProduct.lift.tprod]
    simp [smul_eq_mul]

/-- The core tensor powers come from the completed powers of the core subalgebra. -/
theorem exists_corePowerIncl_eq {x : Power k C n}
    (hx : x ∈ coreTensorPower C.toOther (scaling k C) w h n) :
    ∃ z, corePowerIncl h n z = x := by
  obtain ⟨c, hc, hs⟩ := hx
  obtain ⟨z, hz⟩ := (Hadic.IsZeroConvergent.smul_right k hc fun J => Hadic.toCompletion k
    (⨂[k⟦X⟧] _ : Fin n, coreSubalgebra h)
    (PiTensorProduct.tprod k⟦X⟧ fun i => coreElt h (J i))).exists_hasSum k
  have e := hz.map k (corePowerIncl h n)
  simp only [map_smul, corePowerIncl_tprod] at e
  exact ⟨z, e.unique k hs⟩

end Powers

section Axioms

/-- A pure tensor of rescaled monomials. -/
theorem square_tmul_coreGen (J : Fin 2 → PBWIndex w) :
    square k C (Hadic.tmul k (coreGen C (J 0)) (coreGen C (J 1))) =
      coreTensorBasis C.toOther (scaling k C) w h J := by
  rw [square_tmul, h.coreTensorBasis_two, ← placeLeg_single, ← placeLeg_single, single_coreGen h,
    single_coreGen h]

/-- The core tensor square comes from the completed square of the core subalgebra. -/
theorem mem_range_completedTensorMap {x : Hadic.completedTensor k (U k C) (U k C)}
    (hx : square k C x ∈ coreTensorPower C.toOther (scaling k C) w h 2) :
    x ∈ (Hadic.completedTensorMap k (coreSubalgebra h).val (coreSubalgebra h).val).range := by
  obtain ⟨c, hc, hs⟩ := hx
  obtain ⟨z, hz⟩ := (Hadic.IsZeroConvergent.smul_right k hc fun J : Fin 2 → PBWIndex w =>
    Hadic.tmul k (coreElt h (J 0)) (coreElt h (J 1))).exists_hasSum k
  refine ⟨z, (square k C).injective ?_⟩
  have e := (hz.map k (Hadic.completedTensorMap k (coreSubalgebra h).val
    (coreSubalgebra h).val).toLinearMap).map k (square k C).toLinearMap
  refine Hadic.HasSum.unique k ?_ hs
  convert e using 1
  · funext J
    simp only [map_smul, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
      Hadic.completedTensorMap_tmul]
    rw [← square_tmul_coreGen]
    rfl
  · rfl

/-- The coproduct keeps the core subalgebra. -/
theorem comul_mem_range {x : U k C} (hx : x ∈ coreSubalgebra h) :
    QuantumGroup.UhB.comul k C (UhSqrt.parameter k) x ∈
      (Hadic.completedTensorMap k (coreSubalgebra h).val (coreSubalgebra h).val).range :=
  mem_range_completedTensorMap h (by rw [square_comul h]; exact h.rootComul_mem_coreTensorPower hx)

/-- The antipode keeps the core subalgebra. -/
theorem antipode_mem {x : U k C} (hx : x ∈ coreSubalgebra h) :
    QuantumGroup.UhB.antipode k C (UhSqrt.parameter k) x ∈ coreSubalgebra h := by
  rw [mem_coreSubalgebra, single_antipode h]
  exact h.rootAntipode_mem_coreTensorPower hx

/-- The antipode maps the core subalgebra onto itself. -/
theorem exists_antipode_eq {x : U k C} (hx : x ∈ coreSubalgebra h) :
    ∃ y ∈ coreSubalgebra h, QuantumGroup.UhB.antipode k C (UhSqrt.parameter k) y = x := by
  obtain ⟨y, hy, e⟩ := h.exists_rootAntipode_eq (fun _ hx _ hy => h.coreTensorPower_mul_mem hx hy)
    (fun _ hx => h.rootAntipode_mem_coreTensorPower hx) hx
  refine ⟨(single k C).symm y, by rw [mem_coreSubalgebra, AlgEquiv.apply_symm_apply]; exact hy,
    (single k C).injective ?_⟩
  rw [single_antipode h, AlgEquiv.apply_symm_apply, e, AlgEquiv.toLinearMap_apply]

/-- The adjoint action keeps the core subalgebra. -/
theorem adjoint_mem (u : U k C) {x : U k C} (hx : x ∈ coreSubalgebra h) :
    Hadic.adjoint k (QuantumGroup.UhB.comul k C (UhSqrt.parameter k))
      (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)) u x ∈ coreSubalgebra h := by
  rw [mem_coreSubalgebra, single_adjoint h]
  exact h.sandwichLeg_rootComul_mem_coreTensorPower _ hx

/-- The elements `K γ` lie in the core subalgebra. -/
theorem rootK_mem (γ : I →₀ ℤ) :
    (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) γ : U k C) ∈ coreSubalgebra h := by
  rw [mem_coreSubalgebra, single_rootK]
  exact h.rootLeg_K_mem (fun _ hx _ hy => h.coreTensorPower_mul_mem hx hy) γ

/-- An element of balanced expansion lies in the closure of the square of the core
subalgebra. -/
theorem mem_closure_of_balancedSpan {R : Hadic.completedTensor k (U k C) (U k C)}
    (hR : square k C R ∈ balancedSpan (coreTensorPower C.toOther (scaling k C) w h 1)) :
    R ∈ Hadic.closure k (Submodule.span k⟦X⟧
      {z | ∃ x ∈ coreSubalgebra h, ∃ y ∈ coreSubalgebra h, Hadic.tmul k x y = z}) := by
  set W := Submodule.span k⟦X⟧
    {z | ∃ x ∈ coreSubalgebra h, ∃ y ∈ coreSubalgebra h, Hadic.tmul k x y = z}
  obtain ⟨g, hg, hs⟩ := hR
  have hterm : ∀ m, (square k C).symm (((X : k⟦X⟧) ^ 2) ^ m • g m) ∈ W := fun m => by
    have hgm := hg m
    revert hgm
    generalize g m = z
    intro hgm
    induction hgm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      refine Submodule.subset_span ⟨(single k C).symm ((X : k⟦X⟧) ^ m • u), ?_,
        (single k C).symm ((X : k⟦X⟧) ^ m • v), ?_, (square k C).injective ?_⟩
      · rw [mem_coreSubalgebra, AlgEquiv.apply_symm_apply]; exact hu
      · rw [mem_coreSubalgebra, AlgEquiv.apply_symm_apply]; exact hv
      · rw [square_tmul, legHom_single_symm, legHom_single_symm, map_smul, map_smul,
          smul_mul_smul_comm, ← pow_add, ← two_mul, pow_mul, AlgEquiv.apply_symm_apply]
    | zero => simp
    | add x y _ _ hx hy => simpa [smul_add] using add_mem hx hy
    | smul r x _ hx => simpa [smul_comm _ r] using Submodule.smul_mem _ r hx
  intro N
  obtain ⟨F, hF⟩ := hs N
  obtain ⟨y, hy⟩ := hF F subset_rfl
  refine ⟨_, Submodule.sum_mem W (fun m (_ : m ∈ F) => hterm m),
    (square k C).symm ((X : k⟦X⟧) ^ N • y), ?_⟩
  rw [← map_sum, ← (square k C).symm_apply_apply R, ← map_sub, hy, ← map_smul, smul_smul,
    ← pow_add, ← two_mul, pow_mul]

end Axioms

end Bridge.UhFormal
