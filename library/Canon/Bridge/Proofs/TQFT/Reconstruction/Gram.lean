/-
The Gram matrix of the states of matchings.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Contraction

/-!
# The Gram matrix of the states of matchings

Two pairing states pair to the pairing of the tensors of their matchings: each loop contributes
the dimension of its colour.

## Main results

* `TensorReconstruction.Seed.pair_eq_pairing`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace TensorReconstruction

universe v u

variable {G : Type} (n : G → ℕ)

section Tensor

variable {L M : Type} [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] {c : L → G}
  {d : M → G}

omit [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] in
/-- Entries of matching tensors are equal when their matching conditions are equivalent. -/
theorem matchTensor_eq_of_iff {π : L → L} {ρ : M → M} {J : Index n c} {I : Index n d}
    (h : (∀ l, (J (π l)).val = (J l).val) ↔ ∀ m, (I (ρ m)).val = (I m).val) :
    matchTensor n c π J = matchTensor n d ρ I := by
  classical
  unfold matchTensor
  by_cases h' : ∀ l, (J (π l)).val = (J l).val
  · rw [if_pos h', if_pos (h.1 h')]
  · rw [if_neg h', if_neg fun h'' => h' (h.2 h'')]

omit [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M] in
/-- Relabelling the legs keeps the entry of a matching tensor. -/
theorem matchTensor_congr {π : L → L} {ρ : M → M} {J : Index n c} {I : Index n d} (σ : L ≃ M)
    (hπ : ∀ l, ρ (σ l) = σ (π l)) (hJ : ∀ l, (J l).val = (I (σ l)).val) :
    matchTensor n c π J = matchTensor n d ρ I := by
  classical
  unfold matchTensor
  refine if_congr (Iff.trans (forall_congr' fun l => ?_) (σ.forall_congr_right)) rfl rfl
  rw [hJ, hJ, hπ]

/-- The pairings of tensors of matchings are kept by renumbering. -/
theorem pairing_matchTensor_equiv (σ : L ≃ M) (h : ∀ l, d (σ l) = c l) {π π' : L → L}
    {ρ ρ' : M → M} (hπ : ∀ l, ρ (σ l) = σ (π l)) (hπ' : ∀ l, ρ' (σ l) = σ (π' l)) :
    pairing n c (matchTensor n c π) (matchTensor n c π') =
      pairing n d (matchTensor n d ρ) (matchTensor n d ρ') := by
  rw [pairing_apply, pairing_apply]
  let f : Index n d → Index n c := fun I l => Fin.cast (congrArg n (h l)) (I (σ l))
  refine (Fintype.sum_bijective f ⟨fun I I' e => funext fun m => ?_, fun J => ?_⟩ _ _ fun I =>
    (congrArg₂ (· * ·) (matchTensor_congr n (d := d) σ hπ (fun _ => rfl))
      (matchTensor_congr n (d := d) σ hπ' (fun _ => rfl))).symm).symm
  · obtain ⟨l, rfl⟩ := σ.surjective m
    exact Fin.cast_injective _ (congrFun e l)
  · refine ⟨fun m => Fin.cast (congrArg n (by rw [← h, σ.apply_symm_apply])) (J (σ.symm m)),
      funext fun l => Fin.ext ?_⟩
    show (J (σ.symm (σ l))).val = (J l).val
    rw [σ.symm_apply_apply]

/-- The tuple with one value on a pair in front. -/
def frontIndex {g : G} (k : Fin (n g)) (J : Index n c) : Index n (Sum.elim (pairFam g) c)
  | Sum.inl (Sum.inl _) => k
  | Sum.inl (Sum.inr _) => k
  | Sum.inr l => J l

/-- The pairing with the tensor of a matching with a pair in front. -/
theorem pairing_matchTensor_front (g : G) (π : (Unit ⊕ Unit) ⊕ L → (Unit ⊕ Unit) ⊕ L)
    (ρ : L → L) :
    pairing n (Sum.elim (pairFam g) c) (matchTensor n _ π)
        (matchTensor n _ (Sum.map Sum.swap ρ)) =
      ∑ k : Fin (n g), ∑ J : Index n c,
        matchTensor n (Sum.elim (pairFam g) c) π (frontIndex n k J) * matchTensor n c ρ J := by
  classical
  rw [pairing_apply, ← Fintype.sum_prod_type
    (f := fun p : Fin (n g) × Index n c =>
      matchTensor n (Sum.elim (pairFam g) c) π (frontIndex n p.1 p.2) * matchTensor n c ρ p.2)]
  refine (Fintype.sum_of_injective (fun p : Fin (n g) × Index n c => frontIndex n p.1 p.2)
    (fun p q e => Prod.ext (congrFun e (Sum.inl (Sum.inl ())))
      (funext fun l => congrFun e (Sum.inr l))) _ _ (fun J hJ => ?_) fun p => ?_).symm
  · refine mul_eq_zero_of_right _ (if_neg fun hc => hJ ⟨(J (Sum.inl (Sum.inl ())),
      fun l => J (Sum.inr l)), funext ?_⟩)
    rintro ((u | u) | l)
    · rfl
    · exact Fin.ext (hc (Sum.inl (Sum.inl ()))).symm
    · rfl
  · refine congrArg (matchTensor n (Sum.elim (pairFam g) c) π (frontIndex n p.1 p.2) * ·) ?_
    refine matchTensor_eq_of_iff n ⟨fun h => ?_, fun h l => h (Sum.inr l)⟩
    rintro ((u | u) | l)
    · rfl
    · rfl
    · exact h l

omit [Fintype L] [DecidableEq L] in
/-- A new pair with equal indices does not change the entry of a matching tensor. -/
theorem matchTensor_frontIndex_self {g : G} (π : L → L) (k : Fin (n g)) (J : Index n c) :
    matchTensor n (Sum.elim (pairFam g) c) (Sum.map Sum.swap π) (frontIndex n k J) =
      matchTensor n c π J := by
  classical
  unfold matchTensor
  refine if_congr ⟨fun h l => h (Sum.inr l), fun h => ?_⟩ rfl rfl
  rintro ((u | u) | l)
  exacts [rfl, rfl, h l]

end Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {X : G → C}

namespace Seed

variable (S : Seed X)

/-- A cup paired with itself is the dimension of its colour. -/
theorem value_cupPair (g : G) : S.pair (S.cupPair g) (S.cupPair g) = S.dim g := by
  have h : (mulIso (X := X) (single g) (single g)).inv =
      S.dag (mulIso (single g) (single g)).hom :=
    Eq.symm (S.isUnitary_mulIso _ _)
  rw [pair, cupPair, S.dag_comp, S.dag_comp, ← h, S.dag_tensor,
    Reversal.IsUnitary.dag_inv (S.isUnitary_singleIso g)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  exact S.value_loop g

variable {S}

/-- A pairing state cut by the reversed cup of two members that are no pair is a pairing state. -/
theorem IsPairing.exists_cut {g : G} {L : Type} [Fintype L] {c : L → G}
    {π : (Unit ⊕ Unit) ⊕ L → (Unit ⊕ Unit) ⊕ L} {x : State X (Sum.elim (pairFam g) c)}
    (hx : S.IsPairing (Sum.elim (pairFam g) c) π x)
    (hne : π (Sum.inl (Sum.inl ())) ≠ Sum.inl (Sum.inr ())) :
    ∃ (π' : L → L) (a : L), c a = g ∧ S.IsPairing c π' (x ≫ cutLeft (S.dag (S.cupPair g))) ∧
      ∀ (n : G → ℕ) (k : Fin (n g)) (J : Index n c),
        matchTensor n (Sum.elim (pairFam g) c) π (frontIndex n k J) =
          if k.val = (J a).val then matchTensor n c π' J else 0 := by
  classical
  have hm := hx.isMatching
  obtain ⟨g₁, L₁, _, c₁, π₁, y₁, σ₁, h₁, hy₁, hπ₁, ha₁, rfl⟩ :=
    hx.exists_front (π (Sum.inl (Sum.inl ())))
  have hb₁ : σ₁ (Sum.inl (Sum.inr ())) = Sum.inl (Sum.inl ()) := by
    refine (hπ₁ (Sum.inl (Sum.inl ()))).symm.trans ?_
    rw [ha₁, hm.involutive]
  obtain ⟨b, hb⟩ : ∃ b, σ₁ (Sum.inr b) = Sum.inl (Sum.inr ()) := by
    obtain ⟨(u | u) | b, hb⟩ := σ₁.surjective (Sum.inl (Sum.inr ()))
    · exact absurd (ha₁.symm.trans hb) hne
    · exact absurd (hb₁.symm.trans hb) (by simp)
    · exact ⟨b, hb⟩
  obtain ⟨g₂, L₂, _, c₂, π₂, y₂, σ₂, h₂, hy₂, hπ₂, ha₂, rfl⟩ := hy₁.exists_front b
  obtain rfl : g₁ = g := by
    have e := h₁ (Sum.inl (Sum.inr ()))
    rw [hb₁] at e
    exact e.symm
  obtain rfl : g₁ = g₂ := by
    have e := h₁ (Sum.inr b)
    rw [hb, ← ha₂] at e
    exact e.trans (h₂ (Sum.inl (Sum.inl ())))
  let U := Unit ⊕ Unit
  let Ψ : (U ⊕ U) ⊕ L₂ ≃ U ⊕ L :=
    (Equiv.sumAssoc U U L₂).trans (((Equiv.refl U).sumCongr σ₂).trans σ₁)
  let Φ : (U ⊕ U) ⊕ L₂ ≃ U ⊕ (U ⊕ L₂) :=
    ((shuffle Unit Unit Unit Unit).sumCongr (Equiv.refl L₂)).trans (Equiv.sumAssoc U U L₂)
  obtain ⟨θ, hθ⟩ := exists_restrict (Φ.symm.trans Ψ) (by
    rintro (u | u)
    · exact hb₁
    · exact (congrArg (fun e => σ₁ (Sum.inr e)) ha₂).trans hb)
  have hθc : ∀ l, c (θ l) = Sum.elim (pairFam g₁) c₂ l := fun l => by
    have e := congrArg (Sum.elim (pairFam g₁) c) (hθ l)
    refine e.symm.trans ?_
    rcases l with (u | u) | l
    · exact (h₁ _).trans rfl
    · exact (h₁ _).trans (h₂ _)
    · exact (h₁ _).trans (h₂ _)
  have hπθ : ∀ l, π (Sum.inr (θ l)) = (Φ.symm.trans Ψ)
      (Φ (Sum.map (Sum.map Sum.swap Sum.swap) π₂ (Φ.symm (Sum.inr l)))) := fun l => by
    rw [← hθ]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    show π (σ₁ _) = σ₁ _
    rw [hπ₁]
    refine congrArg σ₁ ?_
    rcases l with (u | u) | l
    · rfl
    · exact congrArg Sum.inr (hπ₂ _)
    · exact congrArg Sum.inr (hπ₂ _)
  let π' : L → L := θ ∘ Sum.map Sum.swap π₂ ∘ θ.symm
  have hπ' : ∀ l, π' (θ l) = θ (Sum.map Sum.swap π₂ l) := fun l => by simp [π']
  let a : L := θ (Sum.inl (Sum.inl ()))
  refine ⟨π', a, hθc _, ?_, fun n k J => ?_⟩
  · have hm₁ : ∀ l, Sum.elim (pairFam g₁) c₁ ((Equiv.refl U).sumCongr σ₂ l) =
        Sum.elim (pairFam g₁) (Sum.elim (pairFam g₁) c₂) l := by
      rintro (l | l)
      · rfl
      · exact h₂ l
    have hassoc : ∀ l, Sum.elim (pairFam g₁) (Sum.elim (pairFam g₁) c₂)
        (Equiv.sumAssoc U U L₂ l) = Sum.elim (Sum.elim (pairFam g₁) (pairFam g₁)) c₂ l := by
      rintro ((_ | _) | _) <;> rfl
    have hsh : ∀ l, Sum.elim (Sum.elim (pairFam g₁) (pairFam g₁)) c₂
        ((shuffle Unit Unit Unit Unit).sumCongr (Equiv.refl L₂) l) =
        Sum.elim (Sum.elim (pairFam g₁) (pairFam g₁)) c₂ l := by
      rintro (((_ | _) | (_ | _)) | _) <;> rfl
    have hm₂ : ∀ l, Sum.elim (pairFam g₁) c ((Equiv.refl U).sumCongr θ l) =
        Sum.elim (pairFam g₁) (Sum.elim (pairFam g₁) c₂) l := by
      rintro (l | l)
      · rfl
      · exact hθc l
    let y := mulState ((mulState (S.cupPair g₁) (S.cupPair g₁) ≫
      (TensorReconstruction.relabel (shuffle Unit Unit Unit Unit)
        (shuffle_colour _ _ _)).hom)) y₂ ≫ (TensorReconstruction.relabel _ hassoc).hom
    have hx' : mulState (S.cupPair g₁) (mulState (S.cupPair g₁) y₂ ≫
        (TensorReconstruction.relabel σ₂ h₂).hom) ≫ (TensorReconstruction.relabel σ₁ h₁).hom =
        y ≫ (TensorReconstruction.relabel _ hm₂).hom := by
      simp only [y]
      rw [← mulState_relabel_right _ _ σ₂ h₂ hm₁, ← mulState_assoc _ _ _ hassoc,
        ← mulState_relabel_left _ y₂ _ (shuffle_colour _ _ _) hsh]
      simp only [Category.assoc, relabel_trans]
      refine congrArg (_ ≫ ·) ((relabel_trans _ _ _ _).trans
        ((relabel_hom_congr (fun l => ?_) _ _).trans (relabel_trans _ _ _ _).symm))
      show Ψ l = (Equiv.refl U).sumCongr θ (Φ l)
      have e : Ψ l = (Φ.symm.trans Ψ) (Φ l) := by simp
      rw [e]
      rcases hl : Φ l with (u | u) | l'
      · exact hb₁
      · exact (congrArg (fun e => σ₁ (Sum.inr e)) ha₂).trans hb
      · exact hθ l'
    rw [hx', Category.assoc, relabel_cutLeft _ θ hθc hm₂, ← Category.assoc]
    simp only [y]
    rw [mulState_assoc_cutLeft, S.cupPair_splice]
    exact IsPairing.step g₁ hy₂ θ hθc fun l => hπ' l
  · have e0 : π (Sum.inl (Sum.inl ())) = Sum.inr a := ha₁.symm.trans (hθ (Sum.inl (Sum.inl ())))
    have e0' : π (Sum.inr a) = Sum.inl (Sum.inl ()) := by rw [← e0, hm.involutive]
    have e1' : π (Sum.inr (θ (Sum.inl (Sum.inr ())))) = Sum.inl (Sum.inr ()) :=
      (hπθ (Sum.inl (Sum.inr ()))).trans
        ((congrArg (fun e => σ₁ (Sum.inr e)) ha₂).trans hb)
    have e1 : π (Sum.inl (Sum.inr ())) = Sum.inr (θ (Sum.inl (Sum.inr ()))) := by
      conv_lhs => rw [← e1', hm.involutive]
    have e2 : ∀ l, π (Sum.inr (θ (Sum.inr l))) = Sum.inr (θ (Sum.inr (π₂ l))) := fun l =>
      (hπθ (Sum.inr l)).trans (hθ (Sum.inr (π₂ l)))
    have key : (∀ l, (frontIndex n k J (π l)).val = (frontIndex n k J l).val) ↔
        k.val = (J a).val ∧ ∀ l, (J (π' l)).val = (J l).val := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hka : k.val = (J a).val := by
          have := h (Sum.inr a)
          rw [e0'] at this
          exact this
        have hkb : k.val = (J (θ (Sum.inl (Sum.inr ())))).val := by
          have := h (Sum.inr (θ (Sum.inl (Sum.inr ()))))
          rw [e1'] at this
          exact this
        refine ⟨hka, θ.forall_congr_right.1 ?_⟩
        rintro ((u | u) | l) <;> rw [hπ']
        · exact hkb.symm.trans hka
        · exact hka.symm.trans hkb
        · have := h (Sum.inr (θ (Sum.inr l)))
          rw [e2] at this
          exact this
      · obtain ⟨hka, hJ⟩ := h
        have hkb : k.val = (J (θ (Sum.inl (Sum.inr ())))).val := by
          have := hJ a
          rw [hπ'] at this
          exact hka.trans this.symm
        rintro ((u | u) | l)
        · rw [e0]
          exact hka.symm
        · rw [e1]
          exact hkb.symm
        · obtain ⟨(u | u) | l, rfl⟩ := θ.surjective l
          · rw [e0']
            exact hka
          · rw [e1']
            exact hkb
          · rw [e2]
            have := hJ (θ (Sum.inr l))
            rw [hπ'] at this
            exact this
    by_cases hk : k.val = (J a).val
    · rw [if_pos hk]
      exact matchTensor_eq_of_iff n (key.trans (and_iff_right hk))
    · rw [if_neg hk, matchTensor, if_neg fun h => hk (key.1 h).1]

/-- **The Gram matrix of pairing states.** -/
theorem pair_eq_pairing {L : Type} [Fintype L] [inst : DecidableEq L] {c : L → G} {π ρ : L → L}
    {x y : State X c} (hx : S.IsPairing c π x) (hy : S.IsPairing c ρ y) :
    S.pair x y = pairing S.dim c (matchTensor S.dim c π) (matchTensor S.dim c ρ) := by
  revert inst
  induction hy with
  | @nil L _ _ c ρ =>
    intro inst
    rw [hx.unique (IsPairing.nil c π), pairing_apply, Fintype.sum_eq_single
      (fun l => isEmptyElim l) fun J h => absurd (Subsingleton.elim J _) h]
    unfold matchTensor
    rw [if_pos fun l : L => isEmptyElim l, if_pos fun l : L => isEmptyElim l, one_mul, pair,
      emptyState, Reversal.IsUnitary.dag_inv (S.isUnitary_emptyIso c), Iso.inv_hom_id, S.value_id]
  | @step L _ L' _ g c' ρ' y hy c ρ σ h hρ ih =>
    intro inst
    classical
    have h' : ∀ l, Sum.elim (pairFam g) c' (σ.symm l) = c l := fun l =>
      ((h (σ.symm l)).symm.trans (congrArg c (σ.apply_symm_apply l)))
    let π₀ := σ.symm ∘ π ∘ σ
    have hπ₀ : ∀ l, π (σ l) = σ (π₀ l) := fun l => by simp [π₀]
    have hx₀ : S.IsPairing (Sum.elim (pairFam g) c') π₀
        (x ≫ (TensorReconstruction.relabel σ.symm h').hom) :=
      hx.relabel σ.symm h' fun l => by simp [π₀]
    rw [← pairing_matchTensor_equiv S.dim σ h (π := π₀) (π' := Sum.map Sum.swap ρ') hπ₀ hρ]
    have hxx : S.pair x (mulState (S.cupPair g) y ≫ (TensorReconstruction.relabel σ h).hom) =
        S.pair (x ≫ (TensorReconstruction.relabel σ.symm h').hom) (mulState (S.cupPair g) y) := by
      rw [← S.pair_relabel σ h]
      refine congrArg (S.pair · _) ?_
      rw [Category.assoc, relabel_trans]
      exact ((congrArg (x ≫ ·) (relabel_hom_eq_id (fun l => σ.apply_symm_apply l) _)).trans
        (Category.comp_id x)).symm
    rw [hxx, pairing_matchTensor_front]
    have hcut : ∀ z : State X (Sum.elim (pairFam g) c'),
        S.pair z (mulState (S.cupPair g) y) =
          S.pair (z ≫ cutLeft (S.dag (S.cupPair g))) y := fun z => by
      rw [pair, pair, Reversal.dag_mulState, Category.assoc]
    by_cases hne : π₀ (Sum.inl (Sum.inl ())) = Sum.inl (Sum.inr ())
    · obtain ⟨g₁, L₁, _, c₁, π₁, y₁, σ₁, h₁, hy₁, hπ₁, ha₁, hx₁⟩ :=
        hx₀.exists_front (Sum.inl (Sum.inl ()))
      obtain rfl : g₁ = g := by
        have e := h₁ (Sum.inl (Sum.inl ()))
        rw [ha₁] at e
        exact e.symm
      have hb₁ : σ₁ (Sum.inl (Sum.inr ())) = Sum.inl (Sum.inr ()) := by
        refine (hπ₁ (Sum.inl (Sum.inl ()))).symm.trans ?_
        rw [ha₁, hne]
      obtain ⟨θ, hθ⟩ := exists_restrict σ₁ (by rintro (u | u); exacts [ha₁, hb₁])
      have hθc : ∀ l, c' (θ l) = c₁ l := fun l =>
        (congrArg (Sum.elim (pairFam g₁) c') (hθ l)).symm.trans (h₁ (Sum.inr l))
      have hm : ∀ l, Sum.elim (pairFam g₁) c' ((Equiv.refl _).sumCongr θ l) =
          Sum.elim (pairFam g₁) c₁ l := by
        rintro (l | l)
        · rfl
        · exact hθc l
      let π' := θ ∘ π₁ ∘ θ.symm
      have hy' : S.IsPairing c' π' (y₁ ≫ (TensorReconstruction.relabel θ hθc).hom) :=
        hy₁.relabel θ hθc fun l => by simp [π']
      have hπ' : ∀ l, π₀ l = Sum.map Sum.swap π' l := by
        rintro ((u | u) | l)
        · exact hne
        · exact (congrArg π₀ hne.symm).trans (hx₀.isMatching.involutive _)
        · obtain ⟨l, rfl⟩ := θ.surjective l
          conv_lhs => rw [← hθ, hπ₁]
          exact (hθ (π₁ l)).trans (congrArg Sum.inr (by simp [π']))
      rw [hx₁, relabel_hom_congr (τ := (Equiv.refl _).sumCongr θ) (by
          rintro ((u | u) | l)
          exacts [ha₁, hb₁, hθ l]) h₁ hm, mulState_relabel_right _ _ θ hθc hm, S.pair_mulState,
        value_cupPair, ih hy', funext hπ']
      simp only [matchTensor_frontIndex_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, pairing_apply]
    · obtain ⟨π', a, ha, hcx, hmt⟩ := hx₀.exists_cut hne
      rw [hcut, ih hcx, pairing_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_mul]
      refine congrArg (· * _) ?_
      simp only [hmt S.dim]
      exact ((Fintype.sum_eq_single (Fin.cast (congrArg S.dim ha) (J a)) fun k hk =>
        if_neg fun e => hk (Fin.ext e)).trans (if_pos rfl)).symm

end Seed

end TensorReconstruction
