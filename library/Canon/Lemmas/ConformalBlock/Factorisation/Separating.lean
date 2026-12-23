/-
The coinvariants at a separating node of a nodal curve.
-/
import Canon.Lemmas.ConformalBlock.Factorisation.NodalAction
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# A separating node

Two compact connected Riemann surfaces with marked points are glued at one further point on each,
`a` and `b`.  The functions of the glued curve are the pairs with equal values at `a` and `b`.
Their coinvariants of a family of modules at all the marked points are those of the diagonal of
`g` in `Q₁ ⊗ Q₂`, where `Q₁` is the quotient of the tensor product of the modules of the first
surface by the functions vanishing at `a`, on which `g` acts by constants, and `Q₂` is the same
for the second surface.  This is the factorisation of conformal blocks at a separating node,
before the decomposition of the two representations into irreducible ones.

## Main definitions

* `CFT.sumTuples`: tuples on a disjoint union of labels from tuples on the parts.
* `CFT.factorsAction`: two copies of `g` acting on the factors of a tensor product.
* `CFT.constAction`: the action of `g` by constants.
* `CFT.sumQuotientEquiv`: the quotient by such tuples is a tensor product of quotients.

## Main results

* `CFT.sumQuotientEquiv_splitAction`: it carries the two copies of `g` to the two factors.
* `CFT.InsertionData.mem_sumTuples_nodeExpansions_sup_span_one`.
* `CFT.InsertionData.exists_separatingNode_equiv`.
* `CFT.InsertionData.finite_quotient_tupleRelations_pointExpansions`.
-/

open scoped TensorProduct Manifold
open Function LieAlgebra Submodule

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance] LieRing.ofAssociativeRing

namespace CFT

variable {ι ι' : Type*}

/-- The tuples on a disjoint union of labels whose two parts lie in given spaces. -/
def sumTuples (E₁ : Submodule ℂ (ι → LaurentSeries ℂ)) (E₂ : Submodule ℂ (ι' → LaurentSeries ℂ)) :
    Submodule ℂ (ι ⊕ ι' → LaurentSeries ℂ) :=
  E₁.comap (LinearMap.funLeft ℂ (LaurentSeries ℂ) Sum.inl) ⊓
    E₂.comap (LinearMap.funLeft ℂ (LaurentSeries ℂ) Sum.inr)

variable {E₁ : Submodule ℂ (ι → LaurentSeries ℂ)} {E₂ : Submodule ℂ (ι' → LaurentSeries ℂ)}

/-- A tuple on the disjoint union, part by part. -/
theorem mem_sumTuples {c : ι ⊕ ι' → LaurentSeries ℂ} :
    c ∈ sumTuples E₁ E₂ ↔ c ∘ Sum.inl ∈ E₁ ∧ c ∘ Sum.inr ∈ E₂ := Iff.rfl

variable [Fintype ι] [Fintype ι']

/-- The sum of the residue pairings over a disjoint union of points. -/
theorem tuplePairing_sum (c d : ι ⊕ ι' → LaurentSeries ℂ) :
    tuplePairing c d = tuplePairing (c ∘ Sum.inl) (d ∘ Sum.inl) +
      tuplePairing (c ∘ Sum.inr) (d ∘ Sum.inr) :=
  Fintype.sum_sum_type _

/-- Constants have no residue against constants. -/
theorem tuplePairing_one_one : tuplePairing (1 : ι → LaurentSeries ℂ) 1 = 0 :=
  Finset.sum_eq_zero fun i _ => by
    simp [LaurentSeries.residuePairing, LaurentSeries.constantPairing, Derivation.map_one_eq_zero]

/-- The constant `1` and `0` split any space of tuples without residues against the constants:
this is the action of `g` by constants. -/
theorem isSplitPair_one_zero {E : Submodule ℂ (ι → LaurentSeries ℂ)}
    (hres : ∀ d ∈ E, tuplePairing 1 d = 0) : IsSplitPair E 1 0 where
  mul_mem_fst d hd := by rwa [one_mul]
  mul_mem_snd d _ := by rw [zero_mul]; exact E.zero_mem
  pairing_fst := hres
  pairing_snd d _ := by simp [tuplePairing_def]
  sq_fst := by simp
  sq_snd := by simp
  mul_mem := by simp
  pairing_fst_fst := tuplePairing_one_one
  pairing_snd_snd := by simp [tuplePairing_def]
  pairing_fst_snd := by simp [tuplePairing_def]
  pairing_snd_fst := by simp [tuplePairing_def]

/-- The indicator tuples of the two parts split the tuples on a disjoint union. -/
theorem isSplitPair_sumTuples (h₁ : IsSplitPair E₁ 1 0) (h₂ : IsSplitPair E₂ 1 0) :
    IsSplitPair (sumTuples E₁ E₂) (Sum.elim 1 0) (Sum.elim 0 1) := by
  have hz₁ : (0 : ι → LaurentSeries ℂ) ∈ E₁ := E₁.zero_mem
  have hz₂ : (0 : ι' → LaurentSeries ℂ) ∈ E₂ := E₂.zero_mem
  have hmul : ∀ (u : ι → LaurentSeries ℂ) (v : ι' → LaurentSeries ℂ)
      (d : ι ⊕ ι' → LaurentSeries ℂ),
      (Sum.elim u v * d) ∘ Sum.inl = u * d ∘ Sum.inl ∧
        (Sum.elim u v * d) ∘ Sum.inr = v * d ∘ Sum.inr := fun u v d => ⟨rfl, rfl⟩
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, fun d hd => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [mem_sumTuples, (hmul 1 0 d).1, (hmul 1 0 d).2, one_mul, zero_mul]
    exact ⟨hd.1, hz₂⟩
  · rw [mem_sumTuples, (hmul 0 1 d).1, (hmul 0 1 d).2, zero_mul, one_mul]
    exact ⟨hz₁, hd.2⟩
  · rw [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr,
      h₁.pairing_fst _ (mem_sumTuples.1 hd).1,
      h₂.pairing_snd _ (mem_sumTuples.1 hd).2, add_zero]
  · rw [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr,
      h₁.pairing_snd _ (mem_sumTuples.1 hd).1,
      h₂.pairing_fst _ (mem_sumTuples.1 hd).2, add_zero]
  · convert (sumTuples E₁ E₂).zero_mem using 1
    funext k; rcases k with i | j <;> simp
  · convert (sumTuples E₁ E₂).zero_mem using 1
    funext k; rcases k with i | j <;> simp
  · convert (sumTuples E₁ E₂).zero_mem using 1
    funext k; rcases k with i | j <;> simp
  · rw [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr, h₁.pairing_fst_fst,
      h₂.pairing_snd_snd, add_zero]
  · rw [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr, h₁.pairing_snd_snd,
      h₂.pairing_fst_fst, add_zero]
  · simp only [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr, h₁.pairing_fst_snd,
      h₂.pairing_snd_fst, add_zero]
  · simp only [tuplePairing_sum, Sum.elim_comp_inl, Sum.elim_comp_inr, h₁.pairing_snd_fst,
      h₂.pairing_fst_snd, add_zero]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ}
  [DecidableEq ι] [DecidableEq ι']
  {H : ι ⊕ ι' → Type*} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
  (ρ : ∀ k, AffineLaurent.LevelModule hκ hκs ℓ (H k))

omit [Fintype ι] [Fintype ι'] [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)] in
/-- Changing a value on the left part. -/
theorem update_sumRec_inl (u : ∀ i, H (.inl i)) (v : ∀ j, H (.inr j)) (i : ι) (y : H (.inl i)) :
    update (Sum.rec u v : ∀ k, H k) (.inl i) y = Sum.rec (update u i y) v := by
  funext k
  cases k with
  | inl l => rcases eq_or_ne l i with rfl | h <;> simp [*]
  | inr l => simp

omit [Fintype ι] [Fintype ι'] [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)] in
/-- Changing a value on the right part. -/
theorem update_sumRec_inr (u : ∀ i, H (.inl i)) (v : ∀ j, H (.inr j)) (j : ι') (y : H (.inr j)) :
    update (Sum.rec u v : ∀ k, H k) (.inr j) y = Sum.rec u (update v j y) := by
  funext k
  cases k with
  | inl l => simp
  | inr l => rcases eq_or_ne l j with rfl | h <;> simp [*]

/-- A tuple acts on the tensor product over a disjoint union through its two parts. -/
theorem tupleAction_tmulEquivDep (c : ι ⊕ ι' → LaurentSeries ℂ) (x : g)
    (s : ⨂[ℂ] i, H (.inl i)) (t : ⨂[ℂ] j, H (.inr j)) :
    tupleAction ρ c x (PiTensorProduct.tmulEquivDep ℂ H (s ⊗ₜ t)) =
      PiTensorProduct.tmulEquivDep ℂ H
        (tupleAction (fun i => ρ (.inl i)) (c ∘ Sum.inl) x s ⊗ₜ t +
          s ⊗ₜ tupleAction (fun j => ρ (.inr j)) (c ∘ Sum.inr) x t) := by
  have key : ∀ u v, tupleAction ρ c x (PiTensorProduct.tmulEquivDep ℂ H
      (PiTensorProduct.tprod ℂ u ⊗ₜ PiTensorProduct.tprod ℂ v)) =
      PiTensorProduct.tmulEquivDep ℂ H
        (tupleAction (fun i => ρ (.inl i)) (c ∘ Sum.inl) x (PiTensorProduct.tprod ℂ u) ⊗ₜ
            PiTensorProduct.tprod ℂ v +
          PiTensorProduct.tprod ℂ u ⊗ₜ
            tupleAction (fun j => ρ (.inr j)) (c ∘ Sum.inr) x (PiTensorProduct.tprod ℂ v)) := by
    intro u v
    rw [PiTensorProduct.tmulEquivDep_apply, tupleAction_apply, tupleAction_apply, tupleAction_apply,
      LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, map_add, map_sum, map_sum, Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
    · rw [loopMap_apply, loopMap_apply, factorMap_tprod, factorMap_tprod,
        PiTensorProduct.tmulEquivDep_apply, update_sumRec_inl]
      rfl
    · rw [loopMap_apply, loopMap_apply, factorMap_tprod, factorMap_tprod,
        PiTensorProduct.tmulEquivDep_apply, update_sumRec_inr]
      rfl
  induction s using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    induction t using PiTensorProduct.induction_on with
    | smul_tprod q v =>
      simp only [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, key, map_add,
        smul_add]
    | add a b ha hb =>
      simp only [TensorProduct.tmul_add, map_add, ha, hb]
      abel
  | add a b ha hb =>
    simp only [TensorProduct.add_tmul, map_add, ha, hb]
    abel

section Factors

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- Two copies of `g` acting on the two factors of a tensor product. -/
def factorsAction (A₁ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (A₂ : g →ₗ⁅ℂ⁆ Module.End ℂ N) :
    g × g →ₗ⁅ℂ⁆ Module.End ℂ (M ⊗[ℂ] N) where
  toLinearMap := ((LinearMap.rTensorHom N).comp A₁.toLinearMap).coprod
    ((LinearMap.lTensorHom M).comp A₂.toLinearMap)
  map_lie' {x y} := TensorProduct.ext' fun m n => by
    simp [LieRing.of_associative_ring_bracket]
    abel

/-- The action on the two factors, written out. -/
theorem factorsAction_tmul (A₁ : g →ₗ⁅ℂ⁆ Module.End ℂ M) (A₂ : g →ₗ⁅ℂ⁆ Module.End ℂ N)
    (x : g × g) (m : M) (n : N) :
    factorsAction A₁ A₂ x (m ⊗ₜ n) = A₁ x.1 m ⊗ₜ n + m ⊗ₜ A₂ x.2 n := rfl

end Factors

/-- The action of `g` by constants on a quotient by tuples without residues against them. -/
def constAction {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (σ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (G i)) (h : IsSplitPair E₁ 1 0) :
    g →ₗ⁅ℂ⁆ Module.End ℂ ((⨂[ℂ] i, G i) ⧸ tupleRelations σ E₁) :=
  (splitAction σ h).comp (LieHom.inl ℂ g g)

/-- The action by constants on a class. -/
theorem constAction_mk {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (σ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (G i)) (h : IsSplitPair E₁ 1 0) (x : g)
    (w : ⨂[ℂ] i, G i) :
    constAction σ h x (Submodule.Quotient.mk w) = Submodule.Quotient.mk (tupleAction σ 1 x w) := by
  simp [constAction, splitAction_mk]

/-- The relations of the tuples of a disjoint union are those of the two parts. -/
theorem map_tupleRelations_sumTuples :
    (tupleRelations ρ (sumTuples E₁ E₂)).map
        (PiTensorProduct.tmulEquivDep ℂ H).symm.toLinearMap =
      LinearMap.range (TensorProduct.map (tupleRelations (fun i => ρ (.inl i)) E₁).subtype
          LinearMap.id) ⊔
        LinearMap.range (TensorProduct.map LinearMap.id
          (tupleRelations (fun j => ρ (.inr j)) E₂).subtype) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [Submodule.map_le_iff_le_comap, tupleRelations, span_le]
    rintro _ ⟨c, hc, x, w, rfl⟩
    obtain ⟨w, rfl⟩ := (PiTensorProduct.tmulEquivDep ℂ H).surjective w
    rw [SetLike.mem_coe, mem_comap, LinearEquiv.coe_coe]
    induction w with
    | zero => simp
    | tmul s t =>
      rw [tupleAction_tmulEquivDep, LinearEquiv.symm_apply_apply]
      exact add_mem_sup
        ⟨⟨_, tupleAction_apply_mem_tupleRelations (fun i => ρ (.inl i))
          (mem_sumTuples.1 hc).1 x s⟩ ⊗ₜ t, rfl⟩
        ⟨s ⊗ₜ ⟨_, tupleAction_apply_mem_tupleRelations (fun j => ρ (.inr j))
          (mem_sumTuples.1 hc).2 x t⟩, rfl⟩
    | add a b ha hb =>
      simp only [map_add]
      exact add_mem ha hb
  · rw [TensorProduct.range_map_eq_span_tmul, span_le]
    rintro _ ⟨⟨r, hr⟩, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.id_apply, subtype_apply]
    suffices tupleRelations (fun i => ρ (.inl i)) E₁ ≤
        ((tupleRelations ρ (sumTuples E₁ E₂)).map
          (PiTensorProduct.tmulEquivDep ℂ H).symm.toLinearMap).comap
            ((TensorProduct.mk ℂ _ _).flip t) from this hr
    refine span_le.2 ?_
    rintro _ ⟨c, hc, x, v, rfl⟩
    refine ⟨tupleAction ρ (Sum.elim c 0) x (PiTensorProduct.tmulEquivDep ℂ H (v ⊗ₜ t)),
      tupleAction_apply_mem_tupleRelations ρ
        (mem_sumTuples.2 ⟨by simpa using hc, by simp⟩) x _, ?_⟩
    rw [tupleAction_tmulEquivDep]
    simp
  · rw [TensorProduct.range_map_eq_span_tmul, span_le]
    rintro _ ⟨s, ⟨r, hr⟩, rfl⟩
    rw [SetLike.mem_coe, LinearMap.id_apply, subtype_apply]
    suffices tupleRelations (fun j => ρ (.inr j)) E₂ ≤
        ((tupleRelations ρ (sumTuples E₁ E₂)).map
          (PiTensorProduct.tmulEquivDep ℂ H).symm.toLinearMap).comap
            (TensorProduct.mk ℂ _ _ s) from this hr
    refine span_le.2 ?_
    rintro _ ⟨c, hc, x, v, rfl⟩
    refine ⟨tupleAction ρ (Sum.elim 0 c) x (PiTensorProduct.tmulEquivDep ℂ H (s ⊗ₜ v)),
      tupleAction_apply_mem_tupleRelations ρ
        (mem_sumTuples.2 ⟨by simp, by simpa using hc⟩) x _, ?_⟩
    rw [tupleAction_tmulEquivDep]
    simp

variable (E₁ E₂) in
/-- The quotient by the tuples of a disjoint union is the tensor product of the quotients. -/
def sumQuotientEquiv :
    ((⨂[ℂ] k, H k) ⧸ tupleRelations ρ (sumTuples E₁ E₂)) ≃ₗ[ℂ]
      ((⨂[ℂ] i, H (.inl i)) ⧸ tupleRelations (fun i => ρ (.inl i)) E₁) ⊗[ℂ]
        ((⨂[ℂ] j, H (.inr j)) ⧸ tupleRelations (fun j => ρ (.inr j)) E₂) :=
  (Submodule.Quotient.equiv _ _ (PiTensorProduct.tmulEquivDep ℂ H).symm
    (map_tupleRelations_sumTuples ρ)).trans (TensorProduct.quotientTensorQuotientEquiv _ _).symm

/-- The quotient equivalence on the class of a product. -/
theorem sumQuotientEquiv_mk (s : ⨂[ℂ] i, H (.inl i)) (t : ⨂[ℂ] j, H (.inr j)) :
    sumQuotientEquiv E₁ E₂ ρ
        (Submodule.Quotient.mk (PiTensorProduct.tmulEquivDep ℂ H (s ⊗ₜ t))) =
      Submodule.Quotient.mk s ⊗ₜ Submodule.Quotient.mk t := by
  simp [sumQuotientEquiv]

/-- The two copies of `g` act on the two factors, by constants. -/
theorem sumQuotientEquiv_splitAction (h₁ : IsSplitPair E₁ 1 0) (h₂ : IsSplitPair E₂ 1 0)
    (x : g × g) (q : (⨂[ℂ] k, H k) ⧸ tupleRelations ρ (sumTuples E₁ E₂)) :
    sumQuotientEquiv E₁ E₂ ρ (splitAction ρ (isSplitPair_sumTuples h₁ h₂) x q) =
      factorsAction (constAction (fun i => ρ (.inl i)) h₁) (constAction (fun j => ρ (.inr j)) h₂) x
        (sumQuotientEquiv E₁ E₂ ρ q) := by
  induction q using Submodule.Quotient.induction_on with
  | _ w =>
    obtain ⟨w, rfl⟩ := (PiTensorProduct.tmulEquivDep ℂ H).surjective w
    induction w with
    | zero => simp
    | tmul s t =>
      rw [splitAction_mk, tupleAction_tmulEquivDep, tupleAction_tmulEquivDep]
      simp [Submodule.Quotient.mk_add, sumQuotientEquiv_mk, factorsAction_tmul, constAction_mk,
        Sum.elim_comp_inl, Sum.elim_comp_inr]
    | add a b ha hb =>
      simp only [map_add, Submodule.Quotient.mk_add, ha, hb]

/-- The coinvariants of the tuples of a disjoint union and the constants are those of the
diagonal of `g` in the tensor product of the two quotients. -/
def sumCoinvariantsEquiv (h₁ : IsSplitPair E₁ 1 0) (h₂ : IsSplitPair E₂ 1 0) :
    ((⨂[ℂ] k, H k) ⧸ tupleRelations ρ (sumTuples E₁ E₂ ⊔ ℂ ∙ 1)) ≃ₗ[ℂ]
      (((⨂[ℂ] i, H (.inl i)) ⧸ tupleRelations (fun i => ρ (.inl i)) E₁) ⊗[ℂ]
          ((⨂[ℂ] j, H (.inr j)) ⧸ tupleRelations (fun j => ρ (.inr j)) E₂)) ⧸
        diagRelations (factorsAction (constAction (fun i => ρ (.inl i)) h₁)
          (constAction (fun j => ρ (.inr j)) h₂)) :=
  (Submodule.quotientQuotientEquivQuotient _ _ (tupleRelations_mono ρ le_sup_left)).symm.trans
    (Submodule.Quotient.equiv _ _ (sumQuotientEquiv E₁ E₂ ρ) (by
      rw [show (1 : ι ⊕ ι' → LaurentSeries ℂ) = (Sum.elim (1 : ι → LaurentSeries ℂ) 0 +
            Sum.elim (0 : ι → LaurentSeries ℂ) 1 : ι ⊕ ι' → LaurentSeries ℂ) by
          funext k; rcases k with i | j <;> simp,
        map_mkQ_tupleRelations_sup_span ρ (isSplitPair_sumTuples h₁ h₂), diagRelations,
        diagRelations, Submodule.map_iSup]
      refine iSup_congr fun x => ?_
      rw [← LinearMap.range_comp]
      have key : (sumQuotientEquiv E₁ E₂ ρ).toLinearMap ∘ₗ
          (splitAction ρ (isSplitPair_sumTuples h₁ h₂) (x, x)) =
        (factorsAction (constAction (fun i => ρ (.inl i)) h₁)
            (constAction (fun j => ρ (.inr j)) h₂) (x, x)) ∘ₗ
          (sumQuotientEquiv E₁ E₂ ρ).toLinearMap :=
        LinearMap.ext fun q => sumQuotientEquiv_splitAction ρ h₁ h₂ (x, x) q
      exact (congrArg LinearMap.range key).trans
        (LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _))))

/-- The coinvariants equivalence on the class of a product. -/
theorem sumCoinvariantsEquiv_mk (h₁ : IsSplitPair E₁ 1 0) (h₂ : IsSplitPair E₂ 1 0)
    (s : ⨂[ℂ] i, H (.inl i)) (t : ⨂[ℂ] j, H (.inr j)) :
    sumCoinvariantsEquiv ρ h₁ h₂
        (Submodule.Quotient.mk (PiTensorProduct.tmulEquivDep ℂ H (s ⊗ₜ t))) =
      Submodule.Quotient.mk (Submodule.Quotient.mk s ⊗ₜ Submodule.Quotient.mk t) := by
  rw [← sumQuotientEquiv_mk ρ s t]
  rfl

namespace InsertionData

variable {X₁ : Type*} [TopologicalSpace X₁] [ChartedSpace ℂ X₁] [RiemannSurface X₁]
  {X₂ : Type*} [TopologicalSpace X₂] [ChartedSpace ℂ X₂] [RiemannSurface X₂]
  (P₁ : InsertionData X₁ ι) (P₂ : InsertionData X₂ ι') (a : X₁) (b : X₂)

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- The functions of two surfaces glued at `a` and `b`: pairs with equal values there. -/
theorem mem_sumTuples_nodeExpansions_sup_span_one {d : ι ⊕ ι' → LaurentSeries ℂ} :
    d ∈ sumTuples (P₁.nodeExpansions a a) (P₂.nodeExpansions b b) ⊔ ℂ ∙ 1 ↔
      ∃ (f₁ : X₁ → ℂ) (f₂ : X₂ → ℂ),
        (∀ p ∉ Set.range P₁.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₁ p) ∧
        (∀ p ∉ Set.range P₂.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₂ p) ∧
        (∀ i, (d (.inl i)).IsExpansionAtZero (f₁ ∘ (P₁.coord i).symm)) ∧
        (∀ j, (d (.inr j)).IsExpansionAtZero (f₂ ∘ (P₂.coord j).symm)) ∧ f₁ a = f₂ b := by
  constructor
  · intro hd
    obtain ⟨e, ⟨⟨f, hf, he, hfa, -⟩, ⟨u, hu, hue, hub, -⟩⟩, w, hw, rfl⟩ := mem_sup.1 hd
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
    exact ⟨f + r • 1, u + r • 1, fun p hp => (hf p hp).add (mdifferentiableAt_const.const_smul r),
      fun p hp => (hu p hp).add (mdifferentiableAt_const.const_smul r),
      fun i => (he i).add_series ((P₁.isExpansionAtZero_one i).smul_series r),
      fun j => (hue j).add_series ((P₂.isExpansionAtZero_one j).smul_series r), by simp [hfa, hub]⟩
  · rintro ⟨f, u, hf, hu, hd₁, hd₂, hab⟩
    rw [show d = (d + (-f a) • 1) + f a • 1 by module]
    refine add_mem_sup ⟨⟨f + (-f a) • 1, fun p hp => (hf p hp).add
      (mdifferentiableAt_const.const_smul _),
      fun i => (hd₁ i).add_series ((P₁.isExpansionAtZero_one i).smul_series _), by simp, by simp⟩,
      ⟨u + (-f a) • 1, fun p hp => (hu p hp).add (mdifferentiableAt_const.const_smul _),
      fun j => (hd₂ j).add_series ((P₂.isExpansionAtZero_one j).smul_series _), by simp [hab],
      by simp [hab]⟩⟩ (smul_mem _ _ (mem_span_singleton_self _))

variable [CompactSpace X₁] [ConnectedSpace X₁] [Nonempty ι]

omit [DecidableEq ι] [ConnectedSpace X₁] [Nonempty ι] in
/-- Constants act on the quotient by the functions vanishing at a point. -/
theorem isSplitPair_pointExpansions : IsSplitPair (P₁.nodeExpansions a a) 1 0 :=
  isSplitPair_one_zero fun _ hd =>
    P₁.sum_residuePairing_eq_zero P₁.one_mem_expansions (P₁.nodeExpansions_le_expansions a a hd)

variable [CompactSpace X₂] [ConnectedSpace X₂] [Nonempty ι']

omit [ConnectedSpace X₁] [Nonempty ι] [ConnectedSpace X₂] [Nonempty ι'] in
/-- **The coinvariants at a separating node** are the coinvariants of the diagonal of `g` in the
tensor product of the quotients of the two sides by the functions vanishing at the node. -/
theorem exists_separatingNode_equiv :
    ∃ e : ((⨂[ℂ] k, H k) ⧸ tupleRelations ρ
        (sumTuples (P₁.nodeExpansions a a) (P₂.nodeExpansions b b) ⊔ ℂ ∙ 1)) ≃ₗ[ℂ]
      (((⨂[ℂ] i, H (.inl i)) ⧸ tupleRelations (fun i => ρ (.inl i)) (P₁.nodeExpansions a a))
          ⊗[ℂ]
          ((⨂[ℂ] j, H (.inr j)) ⧸ tupleRelations (fun j => ρ (.inr j)) (P₂.nodeExpansions b b))) ⧸
        diagRelations (factorsAction
          (constAction (fun i => ρ (.inl i)) (P₁.isSplitPair_pointExpansions a))
          (constAction (fun j => ρ (.inr j)) (P₂.isSplitPair_pointExpansions b))),
      ∀ s t, e (Submodule.Quotient.mk (PiTensorProduct.tmulEquivDep ℂ H (s ⊗ₜ t))) =
        Submodule.Quotient.mk (Submodule.Quotient.mk s ⊗ₜ Submodule.Quotient.mk t) :=
  ⟨sumCoinvariantsEquiv ρ _ _, sumCoinvariantsEquiv_mk ρ _ _⟩

/-- The quotient by the functions vanishing at one further point is finite-dimensional, under
the hypotheses of `finite_quotient_tupleRelations_nodeExpansions`. -/
theorem finite_quotient_tupleRelations_pointExpansions [Module.Finite ℂ g]
    {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (σ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (G i)) (ha : a ∉ Set.range P₁.point)
    {V : ∀ i, Submodule ℂ (G i)} (hV : ∀ i, (V i).FG)
    (hstab : ∀ i, ∀ c : LaurentSeries ℂ, (∀ n < 0, c.coeff n = 0) → ∀ x : g, ∀ v ∈ V i,
      (σ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ V i)
    (hgen : ∀ i, ∀ N : Submodule ℂ (G i), V i ≤ N → (∀ (c : LaurentSeries ℂ) (x : g), ∀ v ∈ N,
      (σ i).toLieHom (AffineLaurent.loop hκ hκs (c ⊗ₜ x)) v ∈ N) → N = ⊤)
    {Nil : Set g} (hspan : span ℂ Nil = ⊤)
    (hnil : ∀ i, ∀ x ∈ Nil, ∀ (n : ℕ) (v : G i), ∃ k,
      ((σ i).toLieHom (AffineLaurent.loop hκ hκs
        (HahnSeries.single (-(n + 1 : ℤ)) (1 : ℂ) ⊗ₜ x)) ^ k) v = 0) :
    Module.Finite ℂ ((⨂[ℂ] i, G i) ⧸ tupleRelations σ (P₁.nodeExpansions a a)) := by
  classical
  have : Infinite X₁ := by
    have h := infinite_of_mem_nhds _ ((chartAt ℂ a).open_target.mem_nhds
      ((chartAt ℂ a).map_source (mem_chart_source ℂ a)))
    rw [← (chartAt ℂ a).image_source_eq_target] at h
    exact (Set.Infinite.of_image _ h).to_subtype.of_injective Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := ((Set.finite_range P₁.point).insert a).infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hb
  have := P₁.finite_quotient_tupleRelations_nodeExpansions σ (Ne.symm hb.1) ha hb.2 hV hstab hgen
    hspan hnil
  have hle : P₁.nodeExpansions a b ≤ P₁.nodeExpansions a a := fun _ ⟨f, hf, he, hfa, _⟩ =>
    ⟨f, hf, he, hfa, hfa⟩
  exact Module.Finite.of_surjective (Submodule.factor (tupleRelations_mono σ hle))
    (Submodule.factor_surjective _)

end InsertionData

end CFT
