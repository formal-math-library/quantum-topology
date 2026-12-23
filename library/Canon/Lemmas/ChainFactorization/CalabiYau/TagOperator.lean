/-
Absorbing operators on named intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.DiscFunctional
import Canon.Lemmas.ChainFactorization.CalabiYau.Retag

/-!
# Absorbing operators on named intervals

An operator without outputs, such as the functional of a disc, absorbs named intervals standing
after any others.  The Koszul rule for operators beside intervals becomes that for absorptions and
emissions of named intervals.

## Main definitions

* `ChainFactorization.UnitalExtendedCalabiYau.Absorber.ofOperator`: the absorption of an operator.

## Main results

* `Absorber.commutes_ofOperator`, `Emitter.passesAbsorber_ofOperator`: the Koszul rule.
-/

universe w u v t

open scoped TensorProduct

namespace ChainFactorization

variable {Λ : Type u} {K : Type w} [CommRing K]

namespace IntervalFunctor.Operator

variable {Φ : IntervalFunctor.{w, u, v} K Λ} {A B : List (Λ × Λ)} {p q : ℤ}

/-- Two absorbing operators commute. -/
theorem Commute.absorb {A' : List (Λ × Λ)} {f : Φ.Operator A [] p} {g : Φ.Operator A' [] q}
    (h : f.Commute g) (α : List (Λ × Λ)) (x : Φ.obj ((α ++ A) ++ A')) :
    f.app α (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A))) (g.app (α ++ A) x)) =
      (p * q).negOnePow • g.app α (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A')))
        (f.app (α ++ A') (Φ.perm (IntervalPerm.swapLast α A A') x))) := by
  have H := h α x
  simp only [between, LinearMap.comp_apply] at H
  have e : ∀ z, g.app (α ++ []) (Φ.perm (IntervalPerm.swapLast α A' []) z) =
      Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl []))
        (g.app α (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A'))) z)) := fun z => by
    rw [g.app_perm, ← Φ.perm_trans]
    congr 3
    refine IntervalPerm.ext_val fun i => ?_
    have := i.isLt
    simp only [List.length_append, List.length_nil] at this
    simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
      List.length_append, List.length_nil]
    (repeat' split_ifs) <;> omega
  rw [e] at H
  have H' := congrArg
    (Φ.perm ((IntervalPerm.ofEq (List.append_nil α)).append (IntervalPerm.refl []))) H
  rw [← Φ.perm_trans, LinearMap.map_smul_of_tower,
    IntervalPerm.append_ofEq_trans (List.append_nil α).symm, Φ.perm_refl] at H'
  rw [H', smul_smul, Int.units_mul_self, one_smul]
  simp only [← Φ.perm_trans]
  rw [← Φ.perm_refl (α ++ []) (f.app α _)]
  refine f.app_congr (IntervalPerm.ofEq (List.append_nil α).symm) ?_ ?_ _
  · refine IntervalPerm.ext_val fun i => ?_
    have := i.isLt
    simp only [List.length_append, List.length_nil] at this
    simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
      List.length_append, List.length_nil]
    (repeat' split_ifs) <;> omega
  · refine IntervalPerm.ext_val fun i => ?_
    have := i.isLt
    simp only [List.length_append, List.length_nil] at this
    simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
      List.length_append, List.length_nil]
    (repeat' split_ifs) <;> omega

/-- An emission done after an absorption is done before it. -/
theorem Commute.emit {c : Φ.Operator [] B p} {f : Φ.Operator A [] q} (h : f.Commute c)
    (α : List (Λ × Λ)) (x : Φ.obj (α ++ A)) :
    c.app α (f.app α x) =
      (p * q).negOnePow • Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ B)))
        (f.app (α ++ B) (Φ.perm (IntervalPerm.swapLast α A B) (c.app (α ++ A)
          (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A)).symm) x)))) := by
  have H := h α (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A)).symm) x)
  simp only [between, LinearMap.comp_apply] at H
  have e₁ : f.app (α ++ []) (Φ.perm (IntervalPerm.swapLast α A [])
        (Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ A)).symm) x)) =
      Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl []))
        (f.app α x) := by
    rw [f.app_perm, ← Φ.perm_trans]
    congr 3
    refine IntervalPerm.ext_val fun i => ?_
    rw [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append]
    have := i.isLt
    simp only [List.length_append, List.length_nil] at this ⊢
    split_ifs <;> simp only [IntervalPerm.val_refl, IntervalPerm.val_ofEq] at *
    all_goals omega
  have e₂ : ∀ z : Φ.obj (α ++ []), c.app (α ++ []) (Φ.perm (IntervalPerm.swapLast α [] [])
      (Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl [])) z)) =
      Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl B))
        (c.app α z) := fun z => by
    rw [c.app_perm, ← Φ.perm_trans]
    congr 3
    refine IntervalPerm.ext_val fun i => ?_
    have := i.isLt
    simp only [List.length_append, List.length_nil] at this
    simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
      IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
      List.length_append, List.length_nil]
    (repeat' split_ifs) <;> omega
  rw [e₁, e₂] at H
  have H' := congrArg
    (Φ.perm ((IntervalPerm.ofEq (List.append_nil α)).append (IntervalPerm.refl B))) H
  rw [← Φ.perm_trans, LinearMap.map_smul_of_tower,
    IntervalPerm.append_ofEq_trans (List.append_nil α).symm, Φ.perm_refl] at H'
  rw [H', mul_comm p q, ← Φ.perm_trans]
  refine congrArg _ (congrArg (fun σ => Φ.perm σ _) ?_)
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

end IntervalFunctor.Operator

namespace UnitalExtendedCalabiYau

open IntervalFunctor

variable {ι : Type t} {dim : ℤ} {Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim}
  {lab : ι → Λ × Λ} {A A' : List (Λ × Λ)} {p q : ℤ}

/-- An absorbing operator on named intervals. -/
noncomputable def Absorber.ofOperator (f : Φ.Operator A [] p) (T : List ι) (hT : T.map lab = A) :
    Absorber Φ lab where
  tags := T
  deg := p
  app S := Φ.perm (IntervalPerm.ofEq (List.append_nil (S.map lab))) ∘ₗ f.app (S.map lab) ∘ₗ
    Φ.perm (IntervalPerm.ofEq (show (S ++ T).map lab = S.map lab ++ A by simp [hT]))
  app_mem hx := Φ.perm_mem _ (f.app_mem (Φ.perm_mem _ hx))
  app_relabel {S S'} h hN x := by
    classical
    subst hT
    have hσ := IntervalPerm.keepsTags_ofPerm (lab := lab) h hN.of_append_left
    have hτ := hσ.append (IntervalPerm.keepsTags_refl (lab := lab) (S := T))
    rw [Φ.relabel_eq_perm (h.append_right T) hN hτ, Φ.relabel_eq_perm h hN.of_append_left hσ]
    generalize IntervalPerm.ofPerm lab h hN.of_append_left = σ
    simp only [LinearMap.comp_apply, ← Φ.perm_trans]
    refine f.app_congr σ (P' := IntervalPerm.ofEq (List.append_nil _)) ?_ ?_ x |>.symm
    · refine IntervalPerm.ext (Equiv.ext ?_)
      simp only [IntervalPerm.forall_append]
      refine ⟨fun a => Fin.ext ?_, fun b => b.elim0⟩
      simp [IntervalPerm.val_ofEq]
      congr 2
    · refine IntervalPerm.ext_val fun i => ?_
      simp [IntervalPerm.val_ofEq, IntervalPerm.val_append]

/-- A disc without inputs emitting named intervals, as an operator. -/
theorem Emitter.ofDisc_app {g : Disc Λ} (hg : g.source = []) (B : List ι)
    (hB : B.map lab = g.target) {S : List ι} (hS : S.Nodup) (x : Φ.obj (S.map lab)) :
    (Emitter.ofDisc g hg B hB).app S x =
      Φ.perm (IntervalPerm.ofEq (show S.map lab ++ g.target = (S ++ B).map lab by simp [hB]))
        (Φ.act g (S.map lab)
          (Φ.perm (IntervalPerm.ofEq (show S.map lab = S.map lab ++ g.source
            by simp [hg])) x)) := by
  show Φ.perm _ (Φ.act g (S.map lab) (Φ.perm _ (Φ.relabel lab S (S ++ []) x))) = _
  rw [Φ.relabel_eq_ofEq (List.append_nil S).symm hS, Φ.perm_ofEq_trans]

/-- Absorptions by commuting operators commute. -/
theorem Absorber.commutes_ofOperator {f : Φ.Operator A [] p} {g : Φ.Operator A' [] q}
    (h : f.Commute g) (T T' : List ι) (hT : T.map lab = A) (hT' : T'.map lab = A') :
    (Absorber.ofOperator f T hT).Commutes (Absorber.ofOperator g T' hT') := by
  intro S hN x
  subst hT hT'
  have hp : ((S ++ T) ++ T').Perm ((S ++ T') ++ T) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  show Φ.perm _ (f.app _ (Φ.perm _ (Φ.perm _ (g.app _ (Φ.perm _ x))))) =
    (p * q).negOnePow • Φ.perm _ (g.app _ (Φ.perm _ (Φ.perm _ (f.app _ (Φ.perm _
      (Φ.relabel lab ((S ++ T) ++ T') ((S ++ T') ++ T) x))))))
  erw [Φ.relabel_swapLast hN]
  have H := congrArg (Φ.perm (IntervalPerm.ofEq (List.append_nil (S.map lab))))
    (h.absorb (S.map lab) (Φ.perm (IntervalPerm.ofEq
      (show ((S ++ T) ++ T').map lab = (S.map lab ++ T.map lab) ++ T'.map lab by simp)) x))
  rw [LinearMap.map_smul_of_tower] at H
  have gen : ∀ (U V X X' : List (Λ × Λ)) (u₁ : U = S.map lab ++ T.map lab)
      (u₂ : V = S.map lab ++ T'.map lab) (h₁ : ((S ++ T) ++ T').map lab = U ++ T'.map lab)
      (h₂ : U ++ [] = X) (h₃ : X = S.map lab ++ T.map lab)
      (h₄ : ((S ++ T') ++ T).map lab = V ++ T.map lab)
      (h₅ : V ++ [] = X') (h₆ : X' = S.map lab ++ T'.map lab)
      (h₇ : (S.map lab ++ T'.map lab) ++ T.map lab = ((S ++ T') ++ T).map lab),
      Φ.perm (IntervalPerm.ofEq (List.append_nil (S.map lab))) (f.app (S.map lab)
        (Φ.perm (IntervalPerm.ofEq h₃) (Φ.perm (IntervalPerm.ofEq h₂)
          (g.app U (Φ.perm (IntervalPerm.ofEq h₁) x))))) =
      (p * q).negOnePow • Φ.perm (IntervalPerm.ofEq (List.append_nil (S.map lab)))
        (g.app (S.map lab) (Φ.perm (IntervalPerm.ofEq h₆) (Φ.perm (IntervalPerm.ofEq h₅)
          (f.app V (Φ.perm (IntervalPerm.ofEq h₄) (Φ.perm (IntervalPerm.ofEq h₇)
            (Φ.perm (IntervalPerm.swapLast (S.map lab) (T.map lab) (T'.map lab))
              (Φ.perm (IntervalPerm.ofEq (show ((S ++ T) ++ T').map lab =
              (S.map lab ++ T.map lab) ++ T'.map lab by simp)) x)))))))) := by
    rintro _ _ X X' rfl rfl _ h₂ h₃ _ h₅ h₆ _
    simp only [Φ.perm_ofEq_trans, Φ.perm_ofEq_self]
    exact H
  exact gen _ _ _ _ List.map_append List.map_append _ _ _ _ _ _ _

/-- An emission done after an absorption is done before it. -/
theorem Emitter.passesAbsorber_ofOperator {f : Φ.Operator A [] p} {g : Disc Λ}
    (hg : g.source = []) (hc : f.Commute (Φ.discOperator g)) (T B : List ι) (hT : T.map lab = A)
    (hB : B.map lab = g.target) :
    (Emitter.ofDisc (Φ := Φ) g hg B hB).PassesAbsorber (Absorber.ofOperator f T hT) := by
  intro S hN x
  subst hT
  change ((S ++ T) ++ B).Nodup at hN
  have hp : ((S ++ T) ++ B).Perm ((S ++ B) ++ T) := by
    simp only [List.append_assoc]
    exact List.perm_append_comm.append_left S
  rw [Emitter.ofDisc_app hg B hB hN.of_append_left.of_append_left]
  show _ = (g.deg dim * p).negOnePow • Φ.perm _ (f.app _ (Φ.perm _ (Φ.relabel lab ((S ++ T) ++ B)
    ((S ++ B) ++ T) ((Emitter.ofDisc g hg B hB).app (S ++ T) x))))
  erw [Emitter.ofDisc_app hg B hB hN.of_append_left]
  erw [Φ.relabel_swapLast hN]
  have gen : ∀ (σ τ U W : List (Λ × Λ)) (c : Φ.Operator σ τ (g.deg dim)) (_ : σ = [])
      (_ : τ = B.map lab) (_ : f.Commute c) (_ : U = S.map lab ++ T.map lab)
      (_ : W = S.map lab ++ B.map lab) (h₁ : (S ++ T).map lab = S.map lab ++ T.map lab)
      (h₂ : S.map lab ++ [] = S.map lab) (h₃ : S.map lab = S.map lab ++ σ)
      (h₄ : S.map lab ++ τ = (S ++ B).map lab) (h₅ : (S ++ T).map lab = U ++ σ)
      (h₆ : U ++ τ = ((S ++ T) ++ B).map lab)
      (h₇ : ((S ++ T) ++ B).map lab = (S.map lab ++ T.map lab) ++ B.map lab)
      (h₈ : (S.map lab ++ B.map lab) ++ T.map lab = ((S ++ B) ++ T).map lab)
      (h₉ : ((S ++ B) ++ T).map lab = W ++ T.map lab) (h₀ : W ++ [] = (S ++ B).map lab),
      Φ.perm (IntervalPerm.ofEq h₄) (c.app (S.map lab) (Φ.perm (IntervalPerm.ofEq h₃)
        (Φ.perm (IntervalPerm.ofEq h₂) (f.app (S.map lab) (Φ.perm (IntervalPerm.ofEq h₁) x))))) =
      (g.deg dim * p).negOnePow • Φ.perm (IntervalPerm.ofEq h₀) (f.app W
        (Φ.perm (IntervalPerm.ofEq h₉) (Φ.perm (IntervalPerm.ofEq h₈)
          (Φ.perm (IntervalPerm.swapLast (S.map lab) (T.map lab) (B.map lab))
            (Φ.perm (IntervalPerm.ofEq h₇) (Φ.perm (IntervalPerm.ofEq h₆)
              (c.app U (Φ.perm (IntervalPerm.ofEq h₅) x)))))))) := by
    rintro _ _ _ _ c rfl rfl hc rfl rfl h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀
    have H := congrArg (Φ.perm (IntervalPerm.ofEq h₄))
      (hc.emit (S.map lab) (Φ.perm (IntervalPerm.ofEq h₁) x))
    rw [LinearMap.map_smul_of_tower] at H
    simp only [Φ.perm_ofEq_trans, Φ.perm_ofEq_self] at H ⊢
    erw [Φ.perm_ofEq_trans] at H
    exact H
  exact gen _ _ _ _ (Φ.discOperator g) hg hB.symm hc List.map_append List.map_append
    _ _ _ _ _ _ _ _ _ _

namespace Absorber

/-- An absorbing operator on renamed tags. -/
theorem retags_ofOperator {ι' : Type*} {lab' : ι' → Λ × Λ} {j : ι → ι'}
    (hj : ∀ i, lab' (j i) = lab i) (f : Φ.Operator A [] p) (T : List ι) (hT : T.map lab = A) :
    Retags hj (Absorber.ofOperator f T hT)
      (Absorber.ofOperator f (T.map j) (by simp [← hT, map_lab_comp hj])) where
  tags_eq := rfl
  deg_eq := rfl
  app_eq S _ x := by
    subst hT
    have e : (S.map j).map lab' = S.map lab := by simp [map_lab_comp hj]
    show Φ.perm _ (f.app _ (Φ.perm _ _)) = retag hj S (Φ.perm _ (f.app _ (Φ.perm _ x)))
    simp only [retag, Φ.perm_ofEq_trans]
    have gen : ∀ (U : List (Λ × Λ)) (_ : U = S.map lab) (h₁ : (S ++ T).map lab = U ++ T.map lab)
        (h₂ : U ++ [] = (S.map j).map lab') (h₃ : (S ++ T).map lab = S.map lab ++ T.map lab)
        (h₄ : S.map lab ++ [] = (S.map j).map lab'),
        Φ.perm (IntervalPerm.ofEq h₂) (f.app U (Φ.perm (IntervalPerm.ofEq h₁) x)) =
          Φ.perm (IntervalPerm.ofEq h₄)
            (f.app (S.map lab) (Φ.perm (IntervalPerm.ofEq h₃) x)) := by
      rintro _ rfl _ _ _ _
      rfl
    erw [Φ.perm_ofEq_trans]
    exact gen _ e _ _ _ _

end Absorber

end UnitalExtendedCalabiYau

end ChainFactorization
