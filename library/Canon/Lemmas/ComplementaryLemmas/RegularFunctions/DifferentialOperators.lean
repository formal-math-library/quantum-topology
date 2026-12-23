/-
The action of an affine group on differential operators.
-/
import Canon.Lemmas.ComplementaryLemmas.DifferentialOperator.LinearOperators
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.AlgebraAction
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Conjugation
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subgroup

/-!
# The action of an affine group on differential operators

A group `K` that acts on an algebra `A` by automorphisms acts on its differential operators by
conjugation.  If `K` is an affine group that acts algebraically and `A` is of finite type, then this
is an algebraic representation, and its derivative is the commutator with the vector fields of the
Lie algebra of `K`.

## Main definitions and results

* `ComplementaryLemmas.DifferentialOperators.representation`: the action on the differential operators.
* `ComplementaryLemmas.DifferentialOperators.isAlgebraic_representation`: it is algebraic.
-/

noncomputable section

universe u

open CategoryTheory DiffOpCat HopfAlgebra Module

namespace ComplementaryLemmas

/-- In an algebraic representation every finite-dimensional subspace lies in a stable one. -/
theorem RegularFunctions.IsAlgebraic.exists_finiteDimensional_le {k K V : Type*} [Field k]
    [Group K] {S : RegularFunctions k K} [AddCommGroup V] [Module k V] {ρ : Representation k K V}
    {a : PointDerivation k S.Ring → End k V} (h : S.IsAlgebraic ρ a) (U : Submodule k V)
    [FiniteDimensional k U] : ∃ W, U ≤ W ∧ FiniteDimensional k W ∧ ∀ x, W ≤ W.comap (ρ x) := by
  let b := finBasis k U
  choose W hb _ hW using fun i ↦ h.locallyFinite (b i)
  refine ⟨⨆ i, W i, fun u hu ↦ ?_, inferInstance, fun x ↦ iSup_le fun i ↦
    (hW i x).trans (Submodule.comap_mono (le_iSup W i))⟩
  have e : ∑ i, b.repr ⟨u, hu⟩ i • (b i : V) = u :=
    (Submodule.coe_sum ..).symm.trans (congrArg Subtype.val (b.sum_repr ⟨u, hu⟩))
  rw [← e]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (le_iSup W i (hb i))

namespace DifferentialOperators

section Ring

variable {k : Type*} {A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- An additive map, conjugated by an automorphism of the algebra. -/
def conjugate (e : A ≃ₐ[k] A) : (A →+ A) →+ (A →+ A) where
  toFun P := (e : A →+ A).comp (P.comp (e.symm : A →+ A))
  map_zero' := by ext; simp
  map_add' P Q := by ext; simp

/-- The commutator of a conjugate with a function. -/
theorem adSMul_conjugate (e : A ≃ₐ[k] A) (P : A →+ A) (a : A) :
    adSMul a (conjugate e P) = conjugate e (adSMul (e.symm a) P) := by
  ext f
  simp [adSMul, conjugate]

/-- A conjugate has the same order. -/
theorem conjugate_mem_diffOpsOfOrder (e : A ≃ₐ[k] A) {n : ℕ} :
    ∀ {P : A →+ A}, P ∈ diffOpsOfOrder A A A n → conjugate e P ∈ diffOpsOfOrder A A A n := by
  induction n with
  | zero =>
    intro P hP
    rw [mem_diffOpsOfOrder_zero] at hP ⊢
    intro a
    rw [adSMul_conjugate, hP, map_zero]
  | succ n ih =>
    intro P hP
    rw [mem_diffOpsOfOrder_succ] at hP ⊢
    intro a
    rw [adSMul_conjugate]
    exact ih (hP _)

/-- A conjugate of a differential operator is one. -/
theorem conjugate_mem_diffOps (e : A ≃ₐ[k] A) {P : A →+ A} (hP : P ∈ diffOps k A A A) :
    conjugate e P ∈ diffOps k A A A := by
  obtain ⟨h, n, hn⟩ := mem_diffOps.1 hP
  refine mem_diffOps.2 ⟨fun c ↦ ?_, n, conjugate_mem_diffOpsOfOrder e hn⟩
  rw [adSMul_conjugate, AlgEquiv.commutes, h, map_zero]

/-- The values of a multiple of a differential operator. -/
theorem smul_apply (c : k) (P : DiffOps k A) (f : A) : (c • P).1 f = c • P.1 f :=
  algebraMap_smul A c (P.1 f)

/-- The conjugate of a differential operator. -/
def conjugateOp (e : A ≃ₐ[k] A) (P : DiffOps k A) : DiffOps k A :=
  ⟨conjugate e P.1, conjugate_mem_diffOps e P.2⟩

/-- The values of a conjugate. -/
theorem conjugateOp_apply (e : A ≃ₐ[k] A) (P : DiffOps k A) (f : A) :
    (conjugateOp e P).1 f = e (P.1 (e.symm f)) :=
  rfl

/-- Two differential operators with the same values are equal. -/
theorem operator_ext {P Q : DiffOps k A} (h : ∀ f : A, P.1 f = Q.1 f) : P = Q :=
  Subtype.ext (AddMonoidHom.ext h)

/-- A group of automorphisms acts on the differential operators by conjugation. -/
def representation {K : Type*} [Group K] (σ : K →* (A ≃ₐ[k] A)) :
    Representation k K (DiffOps k A) where
  toFun x :=
    { toFun := conjugateOp (σ x)
      map_add' P Q := Subtype.ext (map_add (conjugate (σ x)) P.1 Q.1)
      map_smul' c P := operator_ext fun f ↦ by
        rw [conjugateOp_apply, smul_apply, map_smul, RingHom.id_apply, smul_apply,
          conjugateOp_apply] }
  map_one' := LinearMap.ext fun P ↦ operator_ext fun f ↦ by
    change σ 1 (P.1 ((σ 1).symm f)) = P.1 f
    rw [map_one]
    rfl
  map_mul' x y := LinearMap.ext fun P ↦ operator_ext fun f ↦ by
    change σ (x * y) (P.1 ((σ (x * y)).symm f)) = σ x (σ y (P.1 ((σ y).symm ((σ x).symm f))))
    rw [map_mul]
    rfl

/-- An operator that commutes with generators of the algebra commutes with all functions. -/
theorem adSMul_eq_zero {V : Submodule k A} (hV : Algebra.adjoin k (V : Set A) = ⊤) (h1 : 1 ∈ V)
    {P : A →+ A} (hP : ∀ a ∈ V, adSMul a P = 0) (a : A) : adSMul a P = 0 := by
  have key : ∀ a : A, adSMul a P = 0 ↔ ∀ f, P (a * f) = a * P f := fun a ↦ by
    simp only [adSMul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero, AddMonoidHom.ext_iff]
    rfl
  have ha : a ∈ Algebra.adjoin k (V : Set A) := hV ▸ Algebra.mem_top
  rw [key]
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact (key a).1 (hP a ha)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact (key _).1 (hP _ (V.smul_mem c h1))
  | add a b _ _ ha hb => intro f; rw [add_mul, map_add, ha, hb, add_mul]
  | mul a b _ _ ha hb => intro f; rw [mul_assoc, ha, hb, mul_assoc]

/-- A differential operator of order `n` is determined by its values at the products of `n`
generators of the algebra. -/
theorem eq_zero_of_forall_mem_pow {V : Submodule k A} (hV : Algebra.adjoin k (V : Set A) = ⊤)
    (h1 : 1 ∈ V) {n : ℕ} : ∀ {P : A →+ A}, P ∈ diffOpsOfOrder A A A n →
      (∀ f ∈ V ^ n, P f = 0) → P = 0 := by
  have hone : ∀ n, (1 : A) ∈ V ^ n := fun n ↦ by
    simpa using Submodule.pow_mem_pow V h1 n
  have hlin : ∀ {P : A →+ A}, (∀ a : A, adSMul a P = 0) → P 1 = 0 → P = 0 := fun {P} h h' ↦ by
    ext f
    have := DFunLike.congr_fun (h f) 1
    simpa [adSMul, h'] using this
  induction n with
  | zero => exact fun {P} hP h0 ↦ hlin (mem_diffOpsOfOrder_zero.1 hP) (h0 1 (hone 0))
  | succ n ih =>
    intro P hP h0
    refine hlin (adSMul_eq_zero hV h1 fun g hg ↦ ih ((mem_diffOpsOfOrder_succ n).1 hP g)
      fun f hf ↦ ?_) (h0 1 (hone _))
    have hmul : ∀ g ∈ V, g * f ∈ V ^ (n + 1) := fun g hg ↦ by
      rw [pow_succ']
      exact Submodule.mul_mem_mul hg hf
    have hf' := hmul 1 h1
    rw [one_mul] at hf'
    change P (g * f) - g * P f = 0
    rw [h0 _ (hmul g hg), h0 f hf', mul_zero, sub_zero]

variable (k A) in
/-- The differential operators as linear maps. -/
def toEnd : DiffOps k A →ₗ[k] End k A :=
  (Algebra.diffOp k A).val.toLinearMap ∘ₗ (LinearOperators.equivDiffOp k A).toLinearMap

/-- The multiples of an operator have the same order. -/
theorem smul_mem_diffOpsOfOrder (c : k) {n : ℕ} : ∀ {P : A →+ A}, P ∈ diffOpsOfOrder A A A n →
    (DistribSMul.toAddMonoidHom A c).comp P ∈ diffOpsOfOrder A A A n := by
  have key : ∀ (a : A) (P : A →+ A), adSMul a ((DistribSMul.toAddMonoidHom A c).comp P) =
      (DistribSMul.toAddMonoidHom A c).comp (adSMul a P) := fun a P ↦ by
    ext f
    simp [adSMul]
  induction n with
  | zero =>
    intro P hP
    rw [mem_diffOpsOfOrder_zero] at hP ⊢
    intro a
    rw [key, hP, AddMonoidHom.comp_zero]
  | succ n ih =>
    intro P hP
    rw [mem_diffOpsOfOrder_succ] at hP ⊢
    intro a
    rw [key]
    exact ih (hP a)

/-- The differential operators of order at most `n` that map one subspace into another. -/
def mapping (n : ℕ) (U W : Submodule k A) : Submodule k (DiffOps k A) where
  carrier := {P | P.1 ∈ diffOpsOfOrder A A A n ∧ ∀ f ∈ U, P.1 f ∈ W}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ W.zero_mem⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun f hf ↦ W.add_mem (h.2 f hf) (h'.2 f hf)⟩
  smul_mem' c P h := by
    refine ⟨?_, fun f hf ↦ ?_⟩
    · have e : (c • P).1 = (DistribSMul.toAddMonoidHom A c).comp P.1 :=
        AddMonoidHom.ext (smul_apply c P)
      rw [e]
      exact smul_mem_diffOpsOfOrder c h.1
    · rw [smul_apply]
      exact W.smul_mem c (h.2 f hf)

end Ring

section Field

variable {k : Type*} {A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- The products of `n` elements of a finite-dimensional subspace span a finite-dimensional one. -/
theorem finiteDimensional_pow (V : Submodule k A) [FiniteDimensional k V] (n : ℕ) :
    FiniteDimensional k (V ^ n : Submodule k A) :=
  Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 ‹_›).pow n)

/-- The differential operators of order at most `n` that map products of `n` generators into a
finite-dimensional subspace form a finite-dimensional subspace. -/
theorem finiteDimensional_mapping {V : Submodule k A} [FiniteDimensional k V]
    (hV : Algebra.adjoin k (V : Set A) = ⊤) (h1 : 1 ∈ V) (n : ℕ) (W : Submodule k A)
    [FiniteDimensional k W] : FiniteDimensional k (mapping n (V ^ n) W) := by
  have := finiteDimensional_pow V n
  let r : mapping n (V ^ n) W →ₗ[k] ((V ^ n : Submodule k A) →ₗ[k] W) :=
    { toFun P := (toEnd k A P).restrict P.2.2
      map_add' P Q := by ext; rfl
      map_smul' c P := by ext f; exact smul_apply c P.1 f }
  have hr : Function.Injective r := (injective_iff_map_eq_zero r).2 fun P hP ↦
    Subtype.ext (Subtype.ext (eq_zero_of_forall_mem_pow hV h1 P.2.1 fun f hf ↦
      congrArg Subtype.val (LinearMap.congr_fun hP ⟨f, hf⟩)))
  exact Module.Finite.of_injective r hr

variable {K : Type*} [Group K] {S : RegularFunctions k K} {σ : K →* (A ≃ₐ[k] A)}
  {a : PointDerivation k S.Ring → End k A}
  (h : S.IsAlgebraic ((AlgEquiv.toLinearMapHom k A).comp σ) a)

include h in
/-- Every differential operator on an algebra of finite type lies in a finite-dimensional stable
subspace. -/
theorem exists_finiteDimensional_stable [Algebra.FiniteType k A] (P : DiffOps k A) :
    ∃ W : Submodule k (DiffOps k A), P ∈ W ∧ FiniteDimensional k W ∧
      ∀ x, W ≤ W.comap (representation σ x) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  have := FiniteDimensional.span_of_finite k (s.finite_toSet.insert 1)
  obtain ⟨V, hV, _, hVK⟩ := h.exists_finiteDimensional_le (Submodule.span k (insert 1 (s : Set A)))
  have hsV : insert 1 (s : Set A) ⊆ V := Submodule.span_le.1 hV
  have hadj : Algebra.adjoin k (V : Set A) = ⊤ :=
    top_le_iff.1 (hs ▸ Algebra.adjoin_mono ((Set.subset_insert 1 _).trans hsV))
  have h1 : 1 ∈ V := hsV (Set.mem_insert 1 _)
  obtain ⟨n, hn⟩ := (mem_diffOps.1 P.2).2
  have := finiteDimensional_pow V n
  obtain ⟨W, hW, _, hWK⟩ := h.exists_finiteDimensional_le ((V ^ n).map (toEnd k A P))
  refine ⟨mapping n (V ^ n) W, ⟨hn, fun f hf ↦ hW (Submodule.mem_map_of_mem hf)⟩,
    finiteDimensional_mapping hadj h1 n W, fun x Q hQ ↦
      ⟨conjugate_mem_diffOpsOfOrder (σ x) hQ.1, fun f hf ↦ hWK x (hQ.2 _ ?_)⟩⟩
  have hn' : (V ^ n).map (σ x⁻¹).toAlgHom.toLinearMap ≤ V ^ n := by
    rw [Submodule.map_pow]
    exact pow_le_pow_left' (Submodule.map_le_iff_le_comap.2 (hVK x⁻¹)) n
  have e : (σ x).symm f = σ x⁻¹ f := congrArg (fun e : A ≃ₐ[k] A ↦ e f) (map_inv σ x).symm
  exact e ▸ hn' (Submodule.mem_map_of_mem hf)

/-- **The action on the differential operators is algebraic**, and its derivative is the commutator
with the vector fields of the Lie algebra. -/
theorem isAlgebraic_representation [Algebra.FiniteType k A] :
    S.IsAlgebraic (representation σ) fun ξ ↦
      LinearMap.mulLeft k (derivationOp (h.vectorField ξ)) -
        LinearMap.mulRight k (derivationOp (h.vectorField ξ)) := by
  refine RegularFunctions.isAlgebraic_of_separating (exists_finiteDimensional_stable h)
    fun P hP ↦ ?_
  obtain ⟨f, hf⟩ := not_forall.1 (mt operator_ext hP)
  obtain ⟨ℓ, hℓ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff k _).1 hf)
  refine ⟨ℓ ∘ₗ LinearMap.applyₗ f ∘ₗ toEnd k A, hℓ, fun Q ↦ ?_⟩
  obtain ⟨g, hg, hg'⟩ := h.hasDerivative_linHom h f ℓ (toEnd k A Q)
  refine ⟨g, fun x ↦ (hg x).trans (congrArg ℓ ?_), fun ξ ↦ (hg' ξ).trans (congrArg ℓ ?_)⟩
  · change σ x (Q.1 (σ x⁻¹ f)) = σ x (Q.1 ((σ x).symm f))
    rw [map_inv]
    rfl
  · exact congrArg (fun b : End k A ↦ b (Q.1 f) - Q.1 (b f)) (h.vectorField_apply ξ).symm

end Field

end DifferentialOperators

end ComplementaryLemmas
