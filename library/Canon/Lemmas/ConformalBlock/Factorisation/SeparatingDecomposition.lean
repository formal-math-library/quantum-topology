/-
The factorisation of blocks at a separating node for affine sl_N.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.Decomposition
import Canon.Lemmas.ConformalBlock.Factorisation.SeparatingReciprocity
import Canon.Lemmas.ConformalBlock.Factorisation.TensorHighestVectors

/-!
# Factorisation at a separating node

Glue two surfaces at a further point `none` on each and give the other points integrable modules
of affine `sl_N` of level `K`.  On each surface the forms killed by the functions vanishing at
`none` are a finite-dimensional representation of `sl_N`.  Its highest vectors of weight `a`
vanish unless `∑ a ≤ K`, and are then the blocks with the module of `a` at `none`.  So the blocks
of the glued curve are the product, over these weights, of the tensor products of the blocks of
the two surfaces with the modules of a weight and of its dual at the points glued.

## Main definitions

* `CFT.Propagation.pointAction`: the representation on the forms killed by the functions
  vanishing at a point.

## Main results

* `CFT.Propagation.exists_conformalBlocks_equiv_highestSpace`.
* `CFT.Propagation.highestSpace_pointAction_eq_bot`.
* `CFT.exists_separatingBlocks_equiv_pi`: the factorisation.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff
open LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.SpecialLinear

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {A : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- A highest vector is an eigenvector of the upper triangular matrices, and conversely. -/
theorem mem_highestSpace_iff_upperTriangular {a : Fin (n + 1) → ℕ} {w : M} :
    w ∈ highestSpace A a ↔ ∀ x ∈ upperTriangular (n + 2), A x w = weightForm a x • w := by
  rw [mem_highestSpace]
  refine ⟨fun hw x hx => ?_, fun h => ⟨fun i j hij hlt => ?_, fun i => ?_⟩⟩
  · refine (?_ : x ∈ LinearMap.eqLocus (LinearMap.applyₗ w ∘ₗ A.toLinearMap)
      ((weightForm a).smulRight w))
    refine mem_of_single_mem ?_ fun i j hij hne => ?_
    · refine (diagonalPart_le_span_coroot.trans (Submodule.span_le.2 ?_))
        (diagonalOf_mem_diagonalPart x)
      rintro _ ⟨i, rfl⟩
      simp [weightForm_coroot, hw.2 i]
    · have hlt : i < j := (lt_or_gt_of_ne hij).resolve_right fun h =>
        hne (mem_upperTriangular.1 hx i j h)
      simp [weightForm_single, hw.1 i j hij hlt]
  · rw [h _ (single_mem_upperTriangular hij hlt), weightForm_single, zero_smul]
  · rw [h _ (mem_upperTriangular.2 fun b c hbc =>
      singleSubSingle_mem_diagonalPart _ _ b c hbc.ne'), weightForm_coroot]

end LieAlgebra.SpecialLinear

namespace CFT.Propagation

variable {n : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)] {ℓ : ℂ}

/-- The tuples of the functions vanishing at `none`. -/
abbrev pointTuples (P : InsertionData X (Option ι)) : Submodule ℂ (ι → LaurentSeries ℂ) :=
  P.forgetNone.nodeExpansions (P.point none) (P.point none)

/-- The representation of `sl_N` by constants on the forms killed by the functions vanishing at
`none`. -/
abbrev pointAction (P : InsertionData X (Option ι)) (σ : ∀ i, LevelModule hκ hκs ℓ (G i)) :
    sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆
      Module.End ℂ (Module.Dual ℂ ((⨂[ℂ] i, G i) ⧸ tupleRelations σ (pointTuples P))) :=
  (constAction σ (P.forgetNone.isSplitPair_pointExpansions (P.point none))).contragredient

omit [CompactSpace X] in
/-- The powers of the action by constants on a class. -/
theorem constAction_pow_mk {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    (σ : ∀ i, LevelModule hκ hκs ℓ (G i)) (h : IsSplitPair E 1 0) (x : sl (Fin (n + 2)) ℂ)
    (k : ℕ) (t : ⨂[ℂ] i, G i) :
    (constAction σ h x ^ k) (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk ((tupleAction σ 1 x ^ k) t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      constAction_mk, ih]

variable (P : InsertionData X (Option ι)) (σ : ∀ i, LevelModule hκ hκs ℓ (G i))

/-- **The forms of the branch are the highest vectors.** -/
theorem map_dualMap_highestSpace (a : Fin (n + 1) → ℕ) :
    (highestSpace (pointAction P σ) a).map (tupleRelations σ (pointTuples P)).mkQ.dualMap =
      pointBlocks P σ (upperTriangular (n + 2)) (weightForm a) := by
  ext φ
  rw [Submodule.mem_map, mem_pointBlocks]
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨(Submodule.mem_dualAnnihilator _).2 fun w hw => ?_, fun x hx =>
      LinearMap.ext fun t => ?_⟩
    · rw [LinearMap.dualMap_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hw,
        map_zero]
    · have h := LinearMap.congr_fun (mem_highestSpace_iff_upperTriangular.1 hψ x hx)
        (Submodule.Quotient.mk t)
      rw [LieHom.contragredient_apply, constAction_mk, neg_eq_iff_eq_neg] at h
      simpa using h
  · rintro ⟨hφ, hwt⟩
    have hle : tupleRelations σ (pointTuples P) ≤ LinearMap.ker φ := fun w hw =>
      (Submodule.mem_dualAnnihilator _).1 hφ w hw
    refine ⟨Submodule.liftQ _ φ hle, mem_highestSpace_iff_upperTriangular.2 fun x hx => ?_,
      Submodule.liftQ_mkQ _ φ hle⟩
    refine Submodule.linearMap_qext _ (LinearMap.ext fun t => ?_)
    have h := LinearMap.congr_fun (hwt x hx) t
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LieHom.contragredient_apply,
      constAction_mk, LinearMap.smul_apply, Submodule.liftQ_apply] at h ⊢
    rw [h, LinearMap.neg_apply, neg_neg, LinearMap.smul_apply]

variable {K : ℕ} [ConnectedSpace X] [Nonempty ι]
  (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace)

include htr

/-- The forms killed by the functions vanishing at `none` form a finite-dimensional space. -/
theorem finite_quotient_pointTuples (σ : ∀ i, LevelModule hκ hκs (K : ℂ) (G i)) {v : ∀ i, G i}
    {lab : ι → Fin (n + 1) → ℕ} (hσ : ∀ i, IsIntegrableModule (σ i) (lab i) (v i)) :
    Module.Finite ℂ ((⨂[ℂ] i, G i) ⧸ tupleRelations σ (pointTuples P)) := by
  obtain ⟨V, hfg, hstab, hgen, hnil⟩ := exists_stable_generators σ htr hσ
  exact P.forgetNone.finite_quotient_tupleRelations_pointExpansions _ σ P.point_none_notMem hfg
    hstab hgen span_single_union_mixedMatrix_eq_top hnil

/-- **The level bound at a branch.** There are no highest forms of a weight of level above
`K`. -/
theorem highestSpace_pointAction_eq_bot (σ : ∀ i, LevelModule hκ hκs (K : ℂ) (G i))
    {v : ∀ i, G i} {lab : ι → Fin (n + 1) → ℕ}
    (hσ : ∀ i, IsIntegrableModule (σ i) (lab i) (v i)) {a : Fin (n + 1) → ℕ}
    (ha : K < ∑ i, a i) : highestSpace (pointAction P σ) a = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun ψ hψ => ?_
  have hφ : (tupleRelations σ (pointTuples P)).mkQ.dualMap ψ ∈
      pointBlocks P σ (upperTriangular (n + 2)) (weightForm a) :=
    map_dualMap_highestSpace P σ a ▸ Submodule.mem_map_of_mem hψ
  have hlev := isLevelWeight_weightForm htr (le_refl (∑ i, a i))
  have hEE : κ (single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ))
      (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) = 0 :=
    (htr _ _).trans trace_highestRoot_mul_self
  obtain ⟨V, hfg, hstab, hgen, hnil⟩ := exists_stable_generators σ htr hσ
  have := P.finite_quotient_secondOrder
  refine LinearMap.dualMap_injective_of_surjective (Submodule.mkQ_surjective _)
    (((isHighestBlock_expansions_iff.2 hφ).eq_zero_of_forall_ne (m := ((∑ i, a i : ℕ) : ℂ))
      P.isExpansionSpace_expansions.isExpansionIdeal hlev.lie_eq_zero
      (F := single (Fin.last (n + 1)) 0 Fin.last_pos.ne' (1 : ℂ)) (highestRoot_lie_lie htr) hEE
      (by rw [form_single_symm htr Fin.last_pos.ne]; exact one_ne_zero)
      (single_mem_upperTriangular _ Fin.last_pos) hlev.apply_self
      ⟨(hlev.lie_self _).1, by rw [(hlev.lie_self _).2]; simp⟩ (fun k hk => ?_)
      (fun i => exists_pow_loop_apply_eq_zero _ (isSmoothModule_of_cyclic (hσ i).pos (hσ i).gen)
        hEE fun m => (hσ i).nil _ _ _ m)
      (exists_fg_vanishingPart_two _ hfg hstab hgen span_single_union_mixedMatrix_eq_top hnil)
      (P.exists_expansions_approx _ 2)).trans (map_zero _).symm)
  rw [sub_eq_iff_eq_add', ← Nat.cast_add, Nat.cast_inj] at hk
  omega

/-- **Blocks with the module of a weight at `none`** are the highest forms of this weight. -/
theorem exists_conformalBlocks_equiv_highestSpace {H : Option ι → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Module ℂ (H j)]
    (ρ : ∀ j, LevelModule hκ hκs (K : ℂ) (H j)) {v : ∀ j, H j}
    {lab : Option ι → Fin (n + 1) → ℕ} (hρ : ∀ j, IsIntegrableModule (ρ j) (lab j) (v j))
    (ha : ∑ i, lab none i ≤ K) :
    ∃ e : conformalBlocks P ρ ≃ₗ[ℂ] highestSpace (pointAction P fun i => ρ (some i)) (lab none),
      ∀ φ t, (e φ).1 (Submodule.Quotient.mk t) = φ.1 (insertNone (v none) t) := by
  set R := tupleRelations (fun i => ρ (some i)) (pointTuples P)
  have hlev := isLevelWeight_weightForm htr ha
  have hEE : κ (single (0 : Fin (n + 2)) (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ))
      (single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ)) = 0 :=
    (htr _ _).trans trace_highestRoot_mul_self
  obtain ⟨V, hfg, hstab, hgen, hnil⟩ :=
    exists_stable_generators (fun i => ρ (some i)) htr fun i => hρ (some i)
  have hfin := finite_quotient_pointTuples P htr (fun i => ρ (some i)) fun i => hρ (some i)
  obtain ⟨e, he⟩ := exists_conformalBlocks_equiv_pointBlocks (ρ := ρ) P
    (b := upperTriangular (n + 2)) (lam := weightForm (lab none))
    (E := single 0 (Fin.last (n + 1)) Fin.last_pos.ne (1 : ℂ))
    (F := single (Fin.last (n + 1)) 0 Fin.last_pos.ne' (1 : ℂ))
    (N₀ := K - ∑ i, lab none i) (m := (K : ℂ) - ((K - ∑ i, lab none i : ℕ) : ℂ))
    (sub_sub_cancel _ _) hlev.lie_eq_zero hlev.apply_self hlev.lie_self (highestRoot_lie_lie htr)
    hEE (by rw [form_single_symm htr Fin.last_pos.ne]; exact one_ne_zero)
    (single_mem_upperTriangular _ Fin.last_pos)
    (fun i => exists_pow_loop_apply_eq_zero _
      (isSmoothModule_of_cyclic (hρ _).pos (hρ _).gen) hEE fun m => (hρ _).nil _ _ _ m)
    hfg hstab hgen span_single_union_mixedMatrix_eq_top hnil
    (isHighestVector_of_highestWeight _ (hρ _).pos (hρ _).upper (hρ _).weight)
    (eq_top_of_op_mem _ (hρ _).gen) (simpleRelations (lab none))
    (fun N _ _ π w hw hz hrel => exists_hom_of_isHighestVector htr (hρ _).ne_zero (hρ _).pos
      (hρ _).upper (hρ _).weight (hρ _).gen (hρ _).nil π hw hz hrel)
    fun φ hφ p hp => by
      rw [← map_dualMap_highestSpace] at hφ
      obtain ⟨ψ, hψ, rfl⟩ := hφ
      obtain ⟨i, rfl⟩ := hp
      refine LinearMap.ext fun t => ?_
      have h := LinearMap.congr_fun (pow_succ_apply_eq_zero_of_mem_highestSpace hψ i)
        (Submodule.Quotient.mk t)
      rw [LieHom.contragredient_pow_apply, constAction_pow_mk, LinearMap.zero_apply,
        mul_eq_zero] at h
      exact h.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  let f : highestSpace (pointAction P fun i => ρ (some i)) (lab none) ≃ₗ[ℂ]
      pointBlocks P (fun i => ρ (some i)) (upperTriangular (n + 2)) (weightForm (lab none)) :=
    (Submodule.equivMapOfInjective R.mkQ.dualMap
      (LinearMap.dualMap_injective_of_surjective R.mkQ_surjective) _).trans
        (LinearEquiv.ofEq _ _ (map_dualMap_highestSpace P _ _))
  have hf : ∀ ψ t, (f ψ).1 t = ψ.1 (Submodule.Quotient.mk t) := fun ψ t => rfl
  exact ⟨e.trans f.symm, fun φ t => by
    rw [← he φ t, ← hf]; exact congrArg (fun z => z.1 t) (f.apply_symm_apply (e φ))⟩

end CFT.Propagation

namespace CFT

open Propagation

variable {n K : ℕ} {κ : LinearMap.BilinForm ℂ (sl (Fin (n + 2)) ℂ)}
  {hκ : κ.lieInvariant (sl (Fin (n + 2)) ℂ)} {hκs : κ.IsSymm}
  {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace ℂ X₁] [RiemannSurface X₁] [CompactSpace X₁]
  [ConnectedSpace X₁] {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Nonempty ι₁]
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace ℂ X₂] [RiemannSurface X₂] [CompactSpace X₂]
  [ConnectedSpace X₂] {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι₂] [Nonempty ι₂]
  {L : LevelLabel n K → Type*} [∀ a, AddCommGroup (L a)] [∀ a, Module ℂ (L a)]

/-- **The factorisation at a separating node.**  The blocks of the two surfaces glued at their
points `none` are the product, over the weights of level at most `K`, of the tensor products of
the blocks with the module of the weight at `none` on the first surface and of its dual on the
second. -/
theorem exists_separatingBlocks_equiv_pi (P₁ : InsertionData X₁ (Option ι₁))
    (P₂ : InsertionData X₂ (Option ι₂)) (π : ∀ a, LevelModule hκ hκs (K : ℂ) (L a))
    (htr : ∀ A B : sl (Fin (n + 2)) ℂ, κ A B = (A.1 * B.1).trace) {v : ∀ a, L a}
    (hπ : ∀ a, IsIntegrableModule (π a) a.1 (v a)) (lab : ι₁ ⊕ ι₂ → LevelLabel n K) :
    Nonempty ((tupleRelations (fun k => π (lab k))
        (sumTuples (pointTuples P₁) (pointTuples P₂) ⊔ ℂ ∙ 1)).dualAnnihilator ≃ₗ[ℂ]
      ∀ a : LevelLabel n K,
        (conformalBlocks P₁ fun j => π (Option.elim j a fun i => lab (.inl i))) ⊗[ℂ]
          (conformalBlocks P₂ fun j => π (Option.elim j a.rev fun i => lab (.inr i)))) := by
  set h₁ := P₁.forgetNone.isSplitPair_pointExpansions (P₁.point none)
  set h₂ := P₂.forgetNone.isSplitPair_pointExpansions (P₂.point none)
  have := finite_quotient_pointTuples P₁ htr (fun i => π (lab (.inl i))) fun i => hπ _
  have := finite_quotient_pointTuples P₂ htr (fun i => π (lab (.inr i))) fun i => hπ _
  set A := constAction (fun i => π (lab (.inl i))) h₁
  set B := constAction (fun j => π (lab (.inr j))) h₂
  obtain ⟨s, hs, ⟨eD⟩⟩ := exists_dualAnnihilator_diagRelations_equiv_pi A B
  let T : (Fin (n + 1) → ℕ) → Type _ := fun a =>
    highestSpace A.contragredient a ⊗[ℂ] highestSpace B.contragredient fun i => a i.rev
  have hsK : ∀ a : s, ∑ i, a.1 i ≤ K := fun a => not_lt.1 fun h => ((hs _).1 a.2).1
    (highestSpace_pointAction_eq_bot P₁ htr (fun i => π (lab (.inl i))) (fun i => hπ _) h)
  let R : (∀ a : LevelLabel n K, T a.1) →ₗ[ℂ] ∀ a : s, T a.1 :=
    LinearMap.pi fun a => LinearMap.proj (⟨a.1, hsK a⟩ : LevelLabel n K)
  have hR : Function.Bijective R := by
    refine ⟨fun u u' h => funext fun a => ?_, fun u => ⟨fun a => if ha : a.1 ∈ s then
      u ⟨a.1, ha⟩ else 0, funext fun a => dif_pos a.2⟩⟩
    by_cases ha : a.1 ∈ s
    · exact congrFun h ⟨a.1, ha⟩
    · have : Subsingleton (T a.1) := by
        rw [hs, not_and_or, not_ne_iff, not_ne_iff] at ha
        rcases ha with h0 | h0 <;> rw [← Submodule.subsingleton_iff_eq_bot] at h0 <;> infer_instance
      exact Subsingleton.elim _ _
  have hblock : ∀ a : LevelLabel n K, Nonempty (T a.1 ≃ₗ[ℂ]
      (conformalBlocks P₁ fun j => π (Option.elim j a fun i => lab (.inl i))) ⊗[ℂ]
        (conformalBlocks P₂ fun j => π (Option.elim j a.rev fun i => lab (.inr i)))) := fun a => by
    obtain ⟨e₁, -⟩ := exists_conformalBlocks_equiv_highestSpace P₁ htr
      (fun j => π (Option.elim j a fun i => lab (.inl i))) (fun j => hπ _) a.2
    obtain ⟨e₂, -⟩ := exists_conformalBlocks_equiv_highestSpace P₂ htr
      (fun j => π (Option.elim j a.rev fun i => lab (.inr i))) (fun j => hπ _) a.rev.2
    exact ⟨TensorProduct.congr e₁.symm e₂.symm⟩
  set e := sumCoinvariantsEquiv (fun k => π (lab k)) h₁ h₂
  exact ⟨(tupleRelations _ _).dualQuotEquivDualAnnihilator.symm.trans (e.symm.dualMap.trans
    ((diagRelations (factorsAction A B)).dualQuotEquivDualAnnihilator.trans (eD.trans
      ((LinearEquiv.ofBijective R hR).symm.trans
        (LinearEquiv.piCongrRight fun a => (hblock a).some)))))⟩

end CFT
