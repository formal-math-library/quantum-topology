import Canon.Algebra.CircuitAlgebra.DirectedLaws.Basic

namespace DirectedCircuitAlgebra.WiringDiagram

section Walks

variable {T U G : Type} [Fintype G]

/-- The walk from a tail reaches its head within the number of glued points. -/
theorem iterate_card_walkEquiv (F : T ⊕ G ≃ U ⊕ G) (t : T) :
    (Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (F (Sum.inl t)) =
      Sum.inl (walkEquiv F t) :=
  Sum.eq_left_iff_getLeft_eq.mpr ⟨walk_ends F t, rfl⟩

/-- A gluing whose steps are carried along by maps of heads and glued points, from a tail carried
to a tail, has its walks carried along by the map of heads. -/
theorem walkEquiv_map {T' U' G' : Type} [Fintype G'] (F : T ⊕ G ≃ U ⊕ G)
    (F' : T' ⊕ G' ≃ U' ⊕ G') (α : T → T') (β : U → U') (γ : G → G')
    (hinl : ∀ t, F' (Sum.inl (α t)) = Sum.map β γ (F (Sum.inl t)))
    (hinr : ∀ g, F' (Sum.inr (γ g)) = Sum.map β γ (F (Sum.inr g))) (t : T) :
    walkEquiv F' (α t) = β (walkEquiv F t) := by
  have semi : Function.Semiconj (Sum.map β γ) (Sum.elim Sum.inl fun g => F (Sum.inr g))
      (Sum.elim Sum.inl fun g => F' (Sum.inr g)) := by
    rintro (u | g)
    · rfl
    · exact (hinr g).symm
  refine walkEquiv_eq_of_iterate F' (α t) (β (walkEquiv F t)) (Fintype.card G) ?_
  rw [hinl, ← semi.iterate_right, iterate_card_walkEquiv]
  rfl

end Walks

section Staged

variable {T U G₁ G₂ : Type} [Fintype G₁] [Fintype G₂]

omit [Fintype G₁] [Fintype G₂] in
/-- The first stage of a gluing: its second set of glued points joins the tails and heads. -/
theorem stage_apply (F : T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂)) (x : (T ⊕ G₂) ⊕ G₁) :
    stageEquiv U G₁ G₂ (((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)) x) =
      F (stageEquiv T G₁ G₂ x) := by
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]

omit [Fintype G₂] in
/-- A point of the first stage whose image walks in the whole gluing to the head `u` walks in the
first stage to a point from which the second stage reaches `u`. -/
theorem staged_reach (F : T ⊕ (G₁ ⊕ G₂) ≃ U ⊕ (G₁ ⊕ G₂)) (u : U) (n : ℕ) :
    ∀ y : (U ⊕ G₂) ⊕ G₁,
      (Sum.elim Sum.inl fun g => F (Sum.inr g))^[n] (stageEquiv U G₁ G₂ y) = Sum.inl u →
      ∃ m z k,
        (Sum.elim Sum.inl fun g =>
            ((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)) (Sum.inr g))^[m] y =
          Sum.inl z ∧
        (Sum.elim Sum.inl fun g => walkEquiv
            ((stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm)) (Sum.inr g))^[k] z =
          Sum.inl u := by
  set F₁ := (stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm) with hF₁
  induction n with
  | zero =>
    intro y hy
    rw [Function.iterate_zero_apply] at hy
    obtain rfl : y = Sum.inl (Sum.inl u) := (stageEquiv U G₁ G₂).injective hy
    exact ⟨0, Sum.inl u, 0, rfl, rfl⟩
  | succ n ih =>
    rintro ((u' | g) | g) hy
    · exact ih _ (by rw [← hy, Function.iterate_succ_apply]; rfl)
    · obtain ⟨m, z, k, hm, hk⟩ := ih (F₁ (Sum.inl (Sum.inr g)))
        (by rw [← hy, Function.iterate_succ_apply, stage_apply]; rfl)
      have hz : walkEquiv F₁ (Sum.inr g) = z := walkEquiv_eq_of_iterate F₁ _ z m hm
      refine ⟨0, Sum.inr g, k + 1, rfl, ?_⟩
      rw [Function.iterate_succ_apply]
      show (Sum.elim Sum.inl fun g => walkEquiv F₁ (Sum.inr g))^[k] (walkEquiv F₁ (Sum.inr g)) = _
      rw [hz, hk]
    · obtain ⟨m, z, k, hm, hk⟩ := ih (F₁ (Sum.inr g))
        (by rw [← hy, Function.iterate_succ_apply, stage_apply]; rfl)
      exact ⟨m + 1, z, k, by rw [Function.iterate_succ_apply]; exact hm, hk⟩

/-- Walking through `G₁ ⊕ G₂` at once is walking through `G₁` first and then
through `G₂`. -/
theorem stagedWalk : StagedWalk := by
  intro T U G₁ G₂ _ _ F
  set F₁ := (stageEquiv T G₁ G₂).trans (F.trans (stageEquiv U G₁ G₂).symm) with hF₁
  refine Equiv.ext fun t => ?_
  obtain ⟨m, z, k, hm, hk⟩ := staged_reach F (walkEquiv F t) (Fintype.card (G₁ ⊕ G₂))
    (F₁ (Sum.inl (Sum.inl t))) (by rw [stage_apply]; exact iterate_card_walkEquiv F t)
  have hz : walkEquiv F₁ (Sum.inl t) = z := walkEquiv_eq_of_iterate F₁ _ z m hm
  exact walkEquiv_eq_of_iterate (walkEquiv F₁) t _ k (by rw [← hz] at hk; exact hk)

end Staged

/-- The arc half of `SpectatorWalk`: a passing bijection beside a gluing rides along its walks. -/
theorem spectatorWalk_arc (T U G A B : Type) [Fintype G] (F : T ⊕ G ≃ U ⊕ G) (E : A ≃ B) :
    walkEquiv (sumSpectator F E) = (walkEquiv F).sumCongr E := by
  refine Equiv.ext ?_
  rintro (t | a)
  · refine walkEquiv_map F (sumSpectator F E) Sum.inl Sum.inl _root_.id (fun t => ?_)
      (fun g => ?_) t
    · rcases h : F (Sum.inl t) with u | g <;> simp [sumSpectator, h]
    · rcases h : F (Sum.inr g) with u | g' <;> simp [sumSpectator, h]
  · exact walkEquiv_eq_of_iterate _ _ _ 0 rfl

/-- The arc half of `SigmaFamilyWalk`: gluings side by side walk side by side. -/
theorem sigmaFamilyWalk_arc (J : Type) [Fintype J] (T U G : J → Type) [∀ j, Fintype (G j)]
    (F : ∀ j, T j ⊕ G j ≃ U j ⊕ G j) :
    walkEquiv (sigmaGlue F) = Equiv.sigmaCongrRight (fun j => walkEquiv (F j)) := by
  refine Equiv.ext ?_
  rintro ⟨j, t⟩
  exact walkEquiv_map (F j) (sigmaGlue F) (Sigma.mk j) (Sigma.mk j) (Sigma.mk j) (fun _ => rfl)
    (fun _ => rfl) t

end DirectedCircuitAlgebra.WiringDiagram
