import Canon.AlgebraicGeometry.Perverse.Weil
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Basic

universe u v

open CategoryTheory Polynomial AlgebraicGeometry

local notation "W" => Multiplicative ℤ

namespace Rep.WeilSanity

section General

variable (F : Type v) [Field F] [Fintype F] {Λ : Type u} [CommRing Λ]
  (hq : IsUnit (Fintype.card F : Λ))

omit [Field F] in
/-- `Fr_q^m` acts on `L^k` by `q^{km}`. -/
lemma tateSheaf_ρ (k : ℤ) (g : W) :
    (Rep.tateSheaf F hq k).ρ g =
      (((hq.unit ^ k) ^ (Multiplicative.toAdd g) : Λˣ) : Λ) • LinearMap.id := by
  ext
  simp only [Rep.tateSheaf, Rep.tateTwist, zpowersHom_apply, neg_neg,
    Representation.isTrivial_def]
  rfl

/-- Traces of `Fr_q` agree on isomorphic Weil sheaves. -/
lemma trace_eq_of_iso {A B : Rep.{u} Λ W} (e : A ≅ B) (g : W) :
    LinearMap.trace Λ _ (A.ρ g) = LinearMap.trace Λ _ (B.ρ g) := by
  rw [← LinearMap.trace_conj' (A.ρ g) (Representation.equivOfIso e).toLinearEquiv]
  congr 1
  ext x
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  change e.hom.hom (A.ρ g (e.inv.hom x)) = B.ρ g x
  rw [Rep.hom_comm_apply, Rep.hom_inv_apply]

/-- The trace of `Fr_q` on a zero Weil sheaf is `0`. -/
lemma trace_eq_zero_of_isZero {A : Rep.{u} Λ W} (hA : Limits.IsZero A) (g : W) :
    LinearMap.trace Λ _ (A.ρ g) = 0 := by
  have h : ∀ v : A.V, v = 0 := fun v => by
    simpa only [hom_id, Representation.IntertwiningMap.id_apply, zero_hom,
      Representation.IntertwiningMap.coe_zero, Pi.zero_apply] using
      congrArg (fun f : A ⟶ A => f.hom v) (hA.eq_of_src (𝟙 A) 0)
  rw [show A.ρ g = 0 from LinearMap.ext fun v => h _, map_zero]

end General

section Field

variable (F : Type v) [Field F] [Fintype F] {E : Type u} [Field E]
  (hq : IsUnit (Fintype.card F : E))

omit [Field F] in
lemma trace_smul_id (V : Rep.{u} E W) [Module.Finite E V.V] (hV : Module.finrank E V.V = 1)
    (c : E) :
    LinearMap.trace E V.V (c • LinearMap.id) = c := by
  rw [map_smul, LinearMap.trace_id, hV, Nat.cast_one, smul_eq_mul, mul_one]

omit [Field F] in
instance (k : ℤ) : Module.Finite E (Rep.tateSheaf F hq k).V := Module.Finite.self E

omit [Field F] in
lemma finrank_tateSheaf (k : ℤ) : Module.finrank E (Rep.tateSheaf F hq k).V = 1 :=
  Module.finrank_self E

/-- The Frobenius trace of a Weil sheaf placed in degree `j`. -/
lemma frobeniusTrace_single (A : Rep.{u} E W) (j : ℤ) :
    Rep.frobeniusTrace ((HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj A) =
      (j.negOnePow : ℤ) • LinearMap.trace E _ (A.ρ (Multiplicative.ofAdd 1)) := by
  rw [Rep.frobeniusTrace, finsum_eq_single _ j]
  · rw [trace_eq_of_iso (HomologicalComplex.singleObjHomologySelfIso _ j A)]
  · intro i hi
    rw [trace_eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_homology _ j A i hi),
      smul_zero]

omit [Field F] in
lemma unit_zpow (k : ℤ) : (((hq.unit ^ k : Eˣ)) : E) = (Fintype.card F : E) ^ k := by
  rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]

end Field

/-- `q = |ZMod 3| = 3` is a unit of `ℚ`. -/
lemma hq3 : IsUnit (Fintype.card (ZMod 3) : ℚ) := by
  rw [ZMod.card]; norm_num

/-- The rank of a Weil sheaf, multiplicative on iso classes. -/
noncomputable def rankHom : Skeleton (Rep.{0} ℚ W) →* ℤ where
  toFun X := Quotient.lift (s := isIsomorphicSetoid (Rep.{0} ℚ W))
    (fun A => (Module.finrank ℚ A.V : ℤ))
    (fun A B ⟨e⟩ => by rw [(Representation.equivOfIso e).toLinearEquiv.finrank_eq]) X
  map_one' := by
    change ((Module.finrank ℚ ℚ : ℕ) : ℤ) = 1
    simp only [Module.finrank_self, Nat.cast_one]
  map_mul' X Y := by
    obtain ⟨A, rfl⟩ : ∃ A, toSkeleton A = X := ⟨_, Quotient.out_eq X⟩
    obtain ⟨B, rfl⟩ : ∃ B, toSkeleton B = Y := ⟨_, Quotient.out_eq Y⟩
    rw [← Skeleton.toSkeleton_tensorObj]
    change ((Module.finrank ℚ (TensorProduct ℚ A.V B.V) : ℕ) : ℤ) =
      (Module.finrank ℚ A.V : ℤ) * (Module.finrank ℚ B.V : ℤ)
    rw [Module.finrank_tensorProduct, Nat.cast_mul]

/-- The line `ℚ` on which `Fr_q` acts by `-3`. -/
noncomputable def negThreeLine : Rep.{0} ℚ W :=
  Rep.of (X := ℚ)
    { toFun := fun g => ((zpowersHom ℚˣ (-1 : ℚˣ) g : ℚˣ) : ℚ) • (3 : ℚ) ^ Multiplicative.toAdd g •
        LinearMap.id
      map_one' := by
        simp only [zpowersHom_apply, toAdd_one, zpow_ofNat, pow_zero, Units.val_one, one_smul]
        rfl
      map_mul' := fun g h => by
        rw [map_mul, Units.val_mul, toAdd_mul, zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0)]
        ext
        simp only [LinearMap.smul_apply, LinearMap.id_coe, id_eq, Module.End.mul_apply,
          smul_eq_mul]
        ring }

end Rep.WeilSanity

open Rep.WeilSanity

section TateTwist

variable (F : Type v) [Field F] [Fintype F] {E : Type u} [Field E]
  (hq : IsUnit (Fintype.card F : E))

omit [Field F] in
/-- Frobenius acts on the Tate sheaf `L^k` with trace `q^k` (so on `L` by `q`, Bernstein's
normalisation `L = Q̄_ℓ(-1)`). -/
theorem Rep.tateSheaf_trace_frobenius (k : ℤ) :
    LinearMap.trace E _ ((Rep.tateSheaf F hq k).ρ (Multiplicative.ofAdd 1)) =
      (Fintype.card F : E) ^ k := by
  rw [tateSheaf_ρ, trace_smul_id _ (finrank_tateSheaf F hq k), toAdd_ofAdd, zpow_one, unit_zpow]

omit [Field F] in
/-- Example `D(L^k) = L^{-k}` over a point: Frobenius on the dual of `L^k` has trace `q^{-k}`. -/
theorem Rep.tateSheaf_dual_trace_frobenius (k : ℤ) :
    LinearMap.trace E _ ((Rep.tateSheaf F hq k).ρ.dual (Multiplicative.ofAdd 1)) =
      (Fintype.card F : E) ^ (-k) := by
  rw [Representation.dual_apply, LinearMap.trace_transpose', tateSheaf_ρ,
    trace_smul_id _ (finrank_tateSheaf F hq k), ← ofAdd_neg, toAdd_ofAdd, ← zpow_mul, mul_neg_one,
    unit_zpow]

omit [Field F] in
/-- The twist of the non-trivial Weil sheaf `L^k`: Frobenius on `(L^k)(n)` has trace `q^{k-n}`
(the twist multiplies the action of `V`, it does not replace it). -/
theorem Rep.tateSheaf_tateTwist_trace_frobenius (k n : ℤ) :
    LinearMap.trace E _ (((Rep.tateSheaf F hq k).tateTwist F hq n).ρ (Multiplicative.ofAdd 1)) =
      (Fintype.card F : E) ^ (k - n) := by
  rw [Rep.tateTwist_ρ]
  change LinearMap.trace E (Rep.tateSheaf F hq k).V (_ • _) = _
  rw [map_smul, Rep.tateSheaf_trace_frobenius, zpowersHom_apply, toAdd_ofAdd, zpow_one,
    unit_zpow, smul_eq_mul, ← zpow_add₀ hq.ne_zero, neg_add_eq_sub]

end TateTwist

section Grothendieck

variable (F : Type v) [Field F] [Fintype F] {Λ : Type u} [CommRing Λ]
  (hq : IsUnit (Fintype.card F : Λ))

omit [Field F] in
/-- The class of the constant sheaf `Λ` on the point is `1`. -/
theorem Rep.grothendieckClass_trivial :
    Rep.grothendieckClass F hq (Rep.trivial Λ W Λ) = 1 := by
  rw [Rep.grothendieckClass, ← map_one (Ideal.Quotient.mk _), ← map_one (MonoidAlgebra.of ℤ _)]
  rfl

omit [Field F] in
/-- Every Tate sheaf `L^k`, `k ∈ ℤ` (negative `k` included), is mixed Tate, so its class
lies in `A` (`A` contains `L` and `L⁻¹`). -/
theorem Rep.grothendieckClass_tateSheaf_mem (k : ℤ) :
    Rep.grothendieckClass F hq (Rep.tateSheaf F hq k) ∈ Rep.mixedTateGrothendieckRing F hq := by
  refine Subring.subset_closure ⟨_, ⟨Module.Finite.self Λ, {k}, ?_⟩, rfl⟩
  rw [Multiset.map_singleton, Multiset.prod_singleton, map_sub, aeval_X, aeval_C, tateSheaf_ρ,
    toAdd_ofAdd, zpow_one, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, sub_self]

set_option backward.isDefEq.respectTransparency false in
/-- Non-degeneracy: `A` is not the zero ring; `[Λ] = 1 ≠ 0` (the rank is a ring homomorphism
`A → ℤ`). -/
theorem Rep.grothendieckClass_trivial_ne_zero :
    Rep.grothendieckClass (ZMod 3) hq3 (Rep.trivial ℚ W ℚ) ≠ 0 := by
  let f : MonoidAlgebra ℤ (Skeleton (Rep.{0} ℚ W)) →+* ℤ := MonoidAlgebra.lift ℤ ℤ _ rankHom
  have hI : Rep.mixedTateRelations (ZMod 3) hq3 ≤ RingHom.ker f := by
    rw [Rep.mixedTateRelations, Ideal.span_le]
    rintro x ⟨S, hS, h1, h2, h3, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have ex : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
      (hS.exact.map (forget₂ (Rep.{0} ℚ W) (ModuleCat ℚ))).moduleCat_range_eq_ker
    have inj : Function.Injective S.f.hom.toLinearMap :=
      (hS.map_of_exact (forget₂ (Rep.{0} ℚ W) (ModuleCat ℚ))).moduleCat_injective_f
    have surj : Function.Surjective S.g.hom.toLinearMap :=
      (hS.map_of_exact (forget₂ (Rep.{0} ℚ W) (ModuleCat ℚ))).moduleCat_surjective_g
    have := h1.1; have := h2.1; have := h3.1
    have e1 := LinearMap.finrank_range_add_finrank_ker S.g.hom.toLinearMap
    rw [LinearMap.range_eq_top.mpr surj, finrank_top, ← ex,
      LinearMap.finrank_range_of_inj inj] at e1
    simp only [f, map_sub, RingHom.coe_coe, MonoidAlgebra.lift_of]
    change (Module.finrank ℚ S.X₂.V : ℤ) - Module.finrank ℚ S.X₁.V - Module.finrank ℚ S.X₃.V = 0
    rw [← e1]; push_cast; ring
  intro h
  rw [Rep.grothendieckClass, Ideal.Quotient.eq_zero_iff_mem] at h
  have h0 := hI h
  rw [RingHom.mem_ker] at h0
  simp only [f, RingHom.coe_coe, MonoidAlgebra.lift_of] at h0
  change ((Module.finrank ℚ ℚ : ℕ) : ℤ) = 0 at h0
  simp only [Module.finrank_self, Nat.cast_one, one_ne_zero] at h0

/-- Non-instance: over `ℚ` with `q = 3`, the line with `Fr_q = -3` is not mixed Tate (`-3` is not
a power of `3`). -/
theorem Rep.not_isMixedTate_negThreeLine : ¬ Rep.IsMixedTate (ZMod 3) hq3 negThreeLine := by
  rintro ⟨-, s, hs⟩
  have hρ : negThreeLine.ρ (Multiplicative.ofAdd 1) =
      algebraMap ℚ (Module.End ℚ negThreeLine.V) (-3) := by
    refine LinearMap.ext fun v => ?_
    rw [Module.algebraMap_end_apply]
    change ((zpowersHom ℚˣ (-1 : ℚˣ) (Multiplicative.ofAdd 1) : ℚˣ) : ℚ) •
      (3 : ℚ) ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))) • (v : ℚ) = (-3 : ℚ) • (v : ℚ)
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one, Units.val_neg, Units.val_one, smul_smul]
    norm_num
  rw [hρ, aeval_algebraMap_apply, coe_aeval_eq_eval] at hs
  have h1 := LinearMap.congr_fun hs (show negThreeLine.V from (1 : ℚ))
  rw [Module.algebraMap_end_apply, LinearMap.zero_apply] at h1
  have h0 : eval (-3 : ℚ) (s.map fun n => X - C ((hq3.unit ^ n : ℚˣ) : ℚ)).prod = 0 := by
    simpa only [ZMod.card, Nat.cast_ofNat, Units.val_zpow_eq_zpow_val, IsUnit.unit_spec,
      mul_one] using (show _ * (1 : ℚ) = 0 from h1)
  rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h0
  obtain ⟨n, -, hn⟩ := Multiset.mem_map.mp h0
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C] at hn
  rw [unit_zpow (ZMod 3) hq3, ZMod.card] at hn
  have : (0 : ℚ) < (3 : ℚ) ^ n := zpow_pos (by norm_num) n
  push_cast at hn
  linarith

end Grothendieck

section FrobeniusTrace

variable (F : Type v) [Field F] [Fintype F] {E : Type u} [Field E]
  (hq : IsUnit (Fintype.card F : E))

omit [Field F] in
/-- The Frobenius trace of `L^k[-j]` (`L^k` in degree `j`) is `(-1)^j q^k`. -/
theorem Rep.frobeniusTrace_single_tateSheaf (k j : ℤ) :
    Rep.frobeniusTrace ((HomologicalComplex.single _ (ComplexShape.up ℤ) j).obj
      (Rep.tateSheaf F hq k)) = (j.negOnePow : ℤ) • (Fintype.card F : E) ^ k := by
  rw [frobeniusTrace_single, Rep.tateSheaf_trace_frobenius]

omit [Fintype F] in
/-- The `F_q`-points of `Spec F_q` over itself: only the identity. -/
theorem AlgebraicGeometry.Scheme.rationalPoints_spec_self
    (x : Scheme.rationalPoints (𝟙 (Spec (.of F)))) : x.1 = 𝟙 _ := by
  simpa only [Category.comp_id] using x.2

omit [Fintype F] in
/-- `Spec F` has an `F`-point over itself: the identity. -/
theorem AlgebraicGeometry.Scheme.rationalPoints_spec_self_nonempty :
    Nonempty (Scheme.rationalPoints (𝟙 (Spec (.of F)))) :=
  ⟨⟨𝟙 _, Category.id_comp _⟩⟩

omit [Fintype F] in
/-- The empty scheme has no `F`-points. -/
theorem AlgebraicGeometry.Scheme.isEmpty_rationalPoints_empty
    (s : (∅ : Scheme.{v}) ⟶ Spec (.of F)) : IsEmpty (Scheme.rationalPoints s) :=
  ⟨fun x => PEmpty.elim (x.1.base (Classical.arbitrary (Spec (.of F))))⟩

omit [Field F] [Fintype F] in
/-- Test (point case): the constant sheaf `E` on the point, in degree `0`, has Frobenius trace
`1`. -/
theorem Rep.frobeniusTrace_constant :
    Rep.frobeniusTrace ((HomologicalComplex.single (Rep.{u} E W) (ComplexShape.up ℤ) 0).obj
      (Rep.trivial E W E)) = 1 := by
  rw [frobeniusTrace_single, Rep.trivial_ρ, LinearMap.trace_id, Module.finrank_self]
  simp only [Int.negOnePow_zero, Units.val_one, Nat.cast_one, one_smul]

omit [Field F] in
/-- The Tate sheaf `L` on the point, placed in degree `1`, has Frobenius trace `-q`. -/
theorem Rep.frobeniusTrace_tate_shift :
    Rep.frobeniusTrace ((HomologicalComplex.single (Rep.{u} E W) (ComplexShape.up ℤ) 1).obj
      (Rep.tateSheaf F hq 1)) = -(Fintype.card F : E) := by
  rw [Rep.frobeniusTrace_single_tateSheaf]
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.reduceNeg, zpow_ofNat, pow_one,
    neg_smul, one_smul]

end FrobeniusTrace
