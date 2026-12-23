/-
Quantum seeds with relabelled indices.
-/
import Canon.Lemmas.Cluster.Reordering
import Canon.Other.Proofs.QuantumGroup.Cluster.UpperAlgebra

/-!
# The two presentations of quantum seeds

`Canon.QuantumSeed` and `Cluster.QuantumSeed` record the same data, with the compatibility
condition, the fractions and the mutation written differently. Along a renaming `e` of the indices
that respects the mutable ones they correspond, with their mutations, reorderings, quantum cluster
algebras and quantum upper cluster algebras.

## Main definitions and results

* `Cluster.QuantumSeed.ofOther`, `Cluster.QuantumSeed.toOther`
* `Cluster.QuantumSeed.isMutation_ofOther_iff`, `Cluster.QuantumSeed.isReindexing_iff_eq_reorder`
* `Cluster.QuantumSeed.clusterAlgebra_ofOther`, `Cluster.QuantumSeed.upperClusterAlgebra_ofOther`
-/

namespace Cluster.QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {ι κ : Type*} {ex : Finset ι} {ex' : Finset κ} (e : ι ≃ κ) (he : ∀ i, e i ∈ ex' ↔ i ∈ ex)

/-- The renaming on the mutable indices. -/
def indexEquiv : ex ≃ ex' := e.subtypeEquiv fun i => (he i).symm

@[simp] theorem coe_indexEquiv (i : ex) : (indexEquiv e he i : κ) = e i := rfl

@[simp] theorem coe_indexEquiv_symm (j : ex') : ((indexEquiv e he).symm j : ι) = e.symm j := rfl

/-- Renaming vectors does not change the set of values of a frame. -/
theorem range_comp_equiv {X : Type*} (M : (ι → ℤ) → X) :
    Set.range (fun β : κ → ℤ => M (β ∘ e)) = Set.range M :=
  ((Equiv.arrowCongr e.symm (Equiv.refl ℤ)).surjective).range_comp M

variable [Fintype ι] [Fintype κ]

/-- The pairing of renamed vectors is the pairing by the renamed matrix. -/
theorem dotProduct_mulVec_comp (A : Matrix ι ι ℤ) (α β : κ → ℤ) :
    (α ∘ e) ⬝ᵥ A *ᵥ (β ∘ e) = α ⬝ᵥ A.submatrix e.symm e.symm *ᵥ β := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp

variable [DecidableEq ι] [DecidableEq κ]

/-- A seed in the sense of `Canon.QuantumSeed` with its indices renamed by `e`. -/
def ofOther (Q : Canon.QuantumSeed v F ex) : QuantumSeed v F ex' where
  B := Q.B.submatrix e.symm (indexEquiv e he).symm
  Λ := Q.Λ.submatrix e.symm e.symm
  M β := Q.M (β ∘ e)
  principal_skew i j := Q.B_skew ((indexEquiv e he).symm i) ((indexEquiv e he).symm j)
  Λ_skew i j := Q.Λ_skew _ _
  compatible := by
    obtain ⟨d, hd, h⟩ := Q.compatible
    refine ⟨d ∘ e.symm, fun i => hd _, ?_⟩
    rw [submatrix_mul_equiv]
    ext i j
    rw [submatrix_apply, h, diagonal_mul]
    simp [e.symm.apply_eq_iff_eq]
  M_mul α β := by
    rw [Q.M_mul, dotProduct_mulVec_comp e]
    rfl
  M_linearIndependent :=
    Q.linearIndependent_M.comp _ (Equiv.arrowCongr e.symm (Equiv.refl ℤ)).injective
  M_fractions x := by
    rw [range_comp_equiv e]
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := Q.exists_fraction x
    exact ⟨b, hb, a, ha, hb0, hx⟩

/-- A seed in the sense of `Cluster.QuantumSeed` with its indices renamed back by `e`. -/
def toOther (S : QuantumSeed v F ex') : Canon.QuantumSeed v F ex where
  B := S.B.submatrix e (indexEquiv e he)
  Λ := S.Λ.submatrix e e
  M α := S.M (α ∘ e.symm)
  B_skew i j := S.principal_skew (indexEquiv e he i) (indexEquiv e he j)
  Λ_skew i j := S.Λ_skew _ _
  compatible := by
    obtain ⟨D, hD, h⟩ := S.compatible
    refine ⟨D ∘ e, fun i => hD _, fun i j => ?_⟩
    rw [submatrix_mul_equiv, submatrix_apply, h, diagonal_mul]
    simp
  M_mul α β := by
    rw [S.M_mul, dotProduct_mulVec_comp e.symm]
    rfl
  linearIndependent_M :=
    S.M_linearIndependent.comp _ (Equiv.arrowCongr e (Equiv.refl ℤ)).injective
  exists_fraction x := by
    rw [range_comp_equiv e.symm]
    obtain ⟨a, ha, b, hb, ha0, hx⟩ := S.M_fractions x
    exact ⟨b, hb, a, ha, ha0, hx⟩

theorem toOther_ofOther (Q : Canon.QuantumSeed v F ex) : toOther e he (ofOther e he Q) = Q := by
  ext <;> simp [ofOther, toOther, Function.comp_assoc]

theorem ofOther_toOther (S : QuantumSeed v F ex') : ofOther e he (toOther e he S) = S := by
  ext <;> simp [ofOther, toOther, Function.comp_assoc]

theorem ofOther_surjective : Function.Surjective (ofOther (v := v) (F := F) e he) :=
  fun S => ⟨toOther e he S, ofOther_toOther e he S⟩

theorem ofOther_injective : Function.Injective (ofOther (v := v) (F := F) e he) :=
  Function.LeftInverse.injective (toOther_ofOther e he)

/-- The mutations of renamed seeds are the renamed mutations. -/
theorem isMutation_ofOther_iff (i : ex) (Q Q' : Canon.QuantumSeed v F ex) :
    (ofOther e he Q).IsMutation (indexEquiv e he i) (ofOther e he Q') ↔
      Canon.QuantumSeed.IsMutationAt i Q Q' := by
  set S := ofOther e he Q with hS
  set S' := ofOther e he Q' with hS'
  set m := indexEquiv e he i with hm
  have hexp : ∀ g : ℤ → ℤ, (fun j => max (g (S.B j m)) 0 - (Pi.single (m : κ) 1 : κ → ℤ) j) ∘ e =
      -Pi.single (i : ι) 1 + fun j => max (g (Q.B j i)) 0 := fun g => by
    funext j
    simp [hS, hm, ofOther, Pi.single_apply, e.apply_eq_iff_eq, neg_add_eq_sub]
  have hpos : S.M (fun j => max (S.B j m) 0 - (Pi.single (m : κ) 1 : κ → ℤ) j) =
      Q.M (Q.exchangePos i) := congrArg Q.M (hexp id)
  have hneg : S.M (fun j => max (-S.B j m) 0 - (Pi.single (m : κ) 1 : κ → ℤ) j) =
      Q.M (Q.exchangeNeg i) := congrArg Q.M (hexp fun x => -x)
  have hsingle : (Pi.single (m : κ) 1 : κ → ℤ) ∘ e = Pi.single (i : ι) 1 := by
    funext j
    simp [hm, Pi.single_apply, e.apply_eq_iff_eq]
  -- the entries of the transported compatibility matrix
  have hne : ∀ j l : κ, j ≠ m → l ≠ m →
      ((mutationE S.B m)ᵀ * S.Λ * mutationE S.B m) j l = S.Λ j l := fun j l hj hl => by
    have h := S.dotProduct_mutationE m (Pi.single j 1) (Pi.single l 1)
    rw [S.mutE_of_eq_zero m (Pi.single_eq_of_ne hj.symm _),
      S.mutE_of_eq_zero m (Pi.single_eq_of_ne hl.symm _)] at h
    simpa [form] using h
  have hcol : ∀ j : κ, j ≠ m →
      ((mutationE S.B m)ᵀ * S.Λ * mutationE S.B m) j m = (Q.Λ *ᵥ Q.exchangeNeg i) (e.symm j) :=
    fun j hj => by
      have h := S.dotProduct_mutationE m (Pi.single j 1) (Pi.single (m : κ) 1)
      have h1 : S.mutE m (Pi.single (m : κ) 1) = S.ePlus m := by
        funext l
        by_cases hl : l = m
        · subst hl
          simp [mutE_apply_self, S.ePlus_self]
        · simp [S.mutE_apply_of_ne m _ hl, ePlus, hl]
      rw [S.mutE_of_eq_zero m (Pi.single_eq_of_ne hj.symm _), h1] at h
      obtain ⟨d, -, hd⟩ := Q.compatible
      have hij : e.symm j ≠ (i : ι) := fun h' => hj (by rw [hm, coe_indexEquiv, ← h']; simp)
      have h0 : (Q.Λ *ᵥ fun l => Q.B l i) (e.symm j) = 0 := (hd _ i).trans (if_neg hij)
      have hsum : Q.exchangePos i = Q.exchangeNeg i + fun l => Q.B l i := by
        funext l
        simp only [Canon.QuantumSeed.exchangePos, Canon.QuantumSeed.exchangeNeg, Pi.add_apply]
        rcases le_total 0 (Q.B l i) with hB | hB
        · rw [max_eq_left hB, max_eq_right (by linarith : -Q.B l i ≤ 0)]; ring
        · rw [max_eq_right hB, max_eq_left (by linarith : 0 ≤ -Q.B l i)]; ring
      have h2 : S.form (Pi.single j 1) (S.ePlus m) = (Q.Λ *ᵥ Q.exchangePos i) (e.symm j) := by
        rw [show Q.exchangePos i = S.ePlus m ∘ e from (hexp id).symm, form, single_dotProduct,
          one_mul]
        simp only [mulVec, dotProduct, hS, ofOther, submatrix_apply, Function.comp_apply]
        rw [← e.sum_comp]
        simp
      rw [h2, hsum, mulVec_add, Pi.add_apply, h0, add_zero] at h
      simpa using h
  constructor
  · rintro ⟨hB, hΛ, hM, hX⟩
    refine ⟨?_, fun α hα => ?_, ?_, fun j l hj hl => ?_, fun j hj => ?_⟩
    · ext j l
      have := congrFun (congrFun hB (e j)) (indexEquiv e he l)
      simpa [hS, hS', hm, ofOther, matrixMutation, Canon.mutateExchangeMatrix,
        e.apply_eq_iff_eq] using this
    · have := hM (α ∘ e.symm) (by simpa [hm] using hα)
      simpa [hS, hS', ofOther, Function.comp_assoc] using this
    · rw [← hpos, ← hneg, ← hX, ← hsingle]
      rfl
    · have := congrFun (congrFun hΛ (e j)) (e l)
      rw [hne _ _ (by simpa [hm] using hj) (by simpa [hm] using hl)] at this
      simpa [hS, hS', ofOther] using this
    · have := congrFun (congrFun hΛ (e j)) m
      rw [hcol _ (by simpa [hm] using hj)] at this
      simpa [hS', hm, ofOther] using this
  · intro h
    refine ⟨?_, ?_, fun β hβ => ?_, ?_⟩
    · ext j l
      show Q'.B (e.symm j) ((indexEquiv e he).symm l) = _
      rw [h.exchangeMatrix_eq]
      simp [hS, hm, ofOther, matrixMutation, Canon.mutateExchangeMatrix, Equiv.symm_apply_eq,
        ← Subtype.coe_inj]
    · have hlt : ∀ j l : κ, j ≠ m → S'.Λ j l = ((mutationE S.B m)ᵀ * S.Λ * mutationE S.B m) j l :=
        fun j l hj => by
          have hj' : e.symm j ≠ (i : ι) := fun h' => hj (by rw [hm, coe_indexEquiv, ← h']; simp)
          by_cases hl : l = m
          · rw [hl, hcol j hj, ← h.compatibilityMatrix_eq _ hj']
            simp [hS', hm, ofOther]
          · have hl' : e.symm l ≠ (i : ι) := fun h' => hl (by rw [hm, coe_indexEquiv, ← h']; simp)
            rw [hne j l hj hl]
            exact h.compatibilityMatrix_eq_of_ne _ _ hj' hl'
      ext j l
      by_cases hj : j = m
      · by_cases hl : l = m
        · subst hj hl
          have h1 := S'.Λ_skew m m
          have h2 := S.mutationE_skew m m m
          omega
        · rw [S'.Λ_skew, hlt l j hl, S.mutationE_skew m j l]
      · exact hlt j l hj
    · exact h.eq_of_apply_eq_zero _ (by simpa [hm] using hβ)
    · rw [hpos, hneg, ← h.clusterRelation, ← hsingle]
      rfl

/-- The reorderings of renamed seeds are the renamed reorderings. -/
theorem isReindexing_iff_eq_reorder (σ : Equiv.Perm ι) (Q Q' : Canon.QuantumSeed v F ex) :
    Canon.QuantumSeed.IsReindexing σ Q Q' ↔ ∃ hσ,
      ofOther e he Q' = (ofOther e he Q).reorder (e.permCongr σ) hσ := by
  constructor
  · intro h
    have hσ : ∀ j, e.permCongr σ j ∈ ex' ↔ j ∈ ex' := fun j => by
      simpa [← he] using h.mem_iff (e.symm j)
    refine ⟨hσ, (eq_reorder_iff hσ).2 ⟨hσ, fun j l l' hl => ?_, fun j l => ?_, fun β => ?_⟩⟩
    · have := h.exchangeMatrix_eq (e.symm j) ((indexEquiv e he).symm l)
        ((h.mem_iff _).2 ((indexEquiv e he).symm l).2)
      simp only [ofOther, submatrix_apply, Equiv.permCongr_apply, e.symm_apply_apply]
      rw [← this]
      congr 1
      exact Subtype.ext (by simp [hl])
    · simpa [ofOther] using h.compatibilityMatrix_eq (e.symm j) (e.symm l)
    · have := h.frame_eq (β ∘ e ∘ σ)
      simpa [ofOther, Function.comp_assoc, Function.comp_def] using this
  · rintro ⟨hσ, h⟩
    obtain ⟨-, hB, hΛ, hM⟩ := (eq_reorder_iff hσ).1 h
    refine ⟨fun j => ?_, fun j l hl => ?_, fun j l => ?_, fun α => ?_⟩
    · simpa [he] using hσ (e j)
    · have := hB (e j) (indexEquiv e he l) (indexEquiv e he ⟨σ l, hl⟩) (by simp)
      simpa [ofOther] using this
    · simpa [ofOther] using hΛ (e j) (e l)
    · have := hM (α ∘ σ.symm ∘ e.symm)
      simpa [ofOther, Function.comp_assoc, Function.comp_def] using this

/-- Renaming mutation equivalent seeds gives mutation equivalent seeds. -/
theorem mutationEquiv_ofOther {Q Q' : Canon.QuantumSeed v F ex}
    (h : Canon.QuantumSeed.MutationEquivalent Q Q') :
    MutationEquiv (ofOther e he Q) (ofOther e he Q') := by
  induction h with
  | rel x y hxy =>
    refine .rel _ _ ?_
    rcases hxy with ⟨i, hi⟩ | ⟨σ, hσ⟩
    · exact Or.inl ⟨_, (isMutation_ofOther_iff e he i x y).2 hi⟩
    · obtain ⟨hσ', h⟩ := (isReindexing_iff_eq_reorder e he σ x y).1 hσ
      exact Or.inr ⟨_, h ▸ isReordering_reorder _ _ hσ'⟩
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A seed that is mutation equivalent to a renamed seed is a renamed seed that is mutation
equivalent before the renaming. -/
theorem MutationEquiv.exists_ofOther {Q : Canon.QuantumSeed v F ex} {S' : QuantumSeed v F ex'}
    (h : MutationEquiv (ofOther e he Q) S') :
    ∃ Q', Canon.QuantumSeed.MutationEquivalent Q Q' ∧ S' = ofOther e he Q' := by
  have key : ∀ S₁ : QuantumSeed v F ex', Reachable (ofOther e he Q) S₁ →
      ∃ Q₁, Canon.QuantumSeed.MutationEquivalent Q Q₁ ∧ ofOther e he Q₁ = S₁ := by
    intro S₁ h₁
    induction h₁ with
    | refl => exact ⟨Q, .refl _, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, hi⟩ := hstep
      obtain ⟨Q₁, h₁, rfl⟩ := ih
      obtain ⟨Q₂, rfl⟩ := ofOther_surjective e he ‹_›
      obtain ⟨i, rfl⟩ := (indexEquiv e he).surjective i
      exact ⟨Q₂, .trans _ _ _ h₁ (.rel _ _ (Or.inl
        ⟨i, (isMutation_ofOther_iff e he i _ _).1 hi⟩)), rfl⟩
  obtain ⟨S₁, σ, hr, hσ⟩ := mutationEquiv_iff.1 h
  obtain ⟨Q₁, h₁, rfl⟩ := key S₁ hr
  obtain ⟨σ, rfl⟩ := e.permCongr.surjective σ
  obtain ⟨Q₂, hQ₂⟩ := ofOther_surjective e he ((ofOther e he Q₁).reorder _ hσ.1)
  exact ⟨Q₂, .trans _ _ _ h₁ (.rel _ _ (Or.inr
    ⟨σ, (isReindexing_iff_eq_reorder e he σ _ _).2 ⟨hσ.1, hQ₂⟩⟩)), hσ.eq_reorder.trans hQ₂.symm⟩

/-- Renaming does not change the based quantum torus. -/
theorem torus_ofOther (Q : Canon.QuantumSeed v F ex) :
    (ofOther e he Q).torus = Q.laurentTorus := by
  refine SetLike.ext fun x => ?_
  show x ∈ Submodule.span k (Set.range fun β : κ → ℤ => Q.M (β ∘ e)) ↔ x ∈ Submodule.span k _
  rw [range_comp_equiv e]

/-- Renaming does not change the quantum cluster algebra. -/
theorem clusterAlgebra_ofOther (Q : Canon.QuantumSeed v F ex) :
    (ofOther e he Q).clusterAlgebra = Q.quantumClusterAlgebra := by
  refine congrArg (Algebra.adjoin k) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨S', hS', β, hβ, rfl⟩
    obtain ⟨Q', hQ', rfl⟩ := hS'.exists_ofOther
    exact ⟨Q', β ∘ e, hQ', fun i hi => hβ _ ((he i).2 hi), rfl⟩
  · rintro ⟨Q', α, hQ', hα, rfl⟩
    refine ⟨ofOther e he Q', mutationEquiv_ofOther e he hQ', α ∘ e.symm,
      fun i hi => hα _ ((he _).1 (by simpa using hi)), ?_⟩
    show Q'.M α = Q'.M ((α ∘ e.symm) ∘ e)
    simp [Function.comp_assoc]

/-- Renaming does not change the quantum upper cluster algebra. -/
theorem upperClusterAlgebra_ofOther (Q : Canon.QuantumSeed v F ex) :
    (ofOther e he Q).upperClusterAlgebra = Q.quantumUpperClusterAlgebra := by
  refine le_antisymm (le_iInf₂ fun Q' hQ' => ?_) (le_iInf fun ⟨S', hS'⟩ => ?_)
  · rw [← torus_ofOther e he Q']
    exact iInf_le (fun S' : {S' // MutationEquiv (ofOther e he Q) S'} => S'.1.torus)
      ⟨_, mutationEquiv_ofOther e he hQ'⟩
  · obtain ⟨Q', hQ', rfl⟩ := hS'.exists_ofOther
    show _ ≤ (ofOther e he Q').torus
    rw [torus_ofOther]
    exact iInf₂_le Q' hQ'

end Cluster.QuantumSeed
