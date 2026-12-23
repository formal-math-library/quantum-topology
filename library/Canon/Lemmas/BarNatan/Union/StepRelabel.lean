/-
The entries of a relabelling of a union.
-/
import Canon.Lemmas.BarNatan.MovieRelabel
import Canon.Lemmas.BarNatan.RenamingCoherence
import Canon.Lemmas.BarNatan.Union.DisjointHom
import Canon.Lemmas.BarNatan.Union.Smoothing

/-!
# Relabellings of unions

A union of relabelled records is a relabelling of the union.  Between corresponding states it is
the disjoint union of the two relabellings, and its sign is the product of their signs, corrected
by the signs that carry the product orders of the crossings to the numberings of the unions.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.stateSign_mul_cubeInvSign_crossingMap`: the signs.
* `BarNatan.OrientedTangleDiagram.Union.ofRel_relabelCurve_crossingMap`: the cobordisms.
* `BarNatan.OrientedTangleDiagram.Union.relabelEntry_state`,
  `BarNatan.OrientedTangleDiagram.Union.relabelEntry_state_of_not`: the entries.
-/

noncomputable section

namespace BarNatan

/-- Renaming the coordinates keeps the sign of a reordering. -/
theorem cubeInvSign_comp_equiv {ι κ : Type} (e : ι ≃ κ) (lo lo' : LinearOrder κ) (s : κ → Bool) :
    cubeInvSign (@LinearOrder.lift' ι κ lo e e.injective) (@LinearOrder.lift' ι κ lo' e e.injective)
      (s ∘ e) =
      cubeInvSign lo lo' s := by
  unfold cubeInvSign cubeInv
  congr 1
  have h : {p : ι × ι | s (e p.1) = true ∧ s (e p.2) = true ∧ lo.lt (e p.1) (e p.2) ∧
        lo'.lt (e p.2) (e p.1)} = e.prodCongr e ⁻¹'
      {p : κ × κ | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1} := rfl
  exact (congrArg Set.ncard h).trans
    (Set.ncard_preimage_of_injective_subset_range (e.prodCongr e).injective
      fun p _ => (e.prodCongr e).surjective p)

namespace OrientedTangleDiagram.Union

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []} (u : Union X Y Z) (u' : Union X' Y' Z')
  {e : Fin X.numCrossings ≃ Fin X'.numCrossings} {f : Fin Y.numCrossings ≃ Fin Y'.numCrossings}
  {a : X.State} {a' : X'.State} {t : Y.State} {t' : Y'.State}

theorem crossingMap_inl (c : Fin X.numCrossings) :
    u.crossingMap u' e f (u.crossing (Sum.inl c)) = u'.crossing (Sum.inl (e c)) := by
  simp [crossingMap]

theorem crossingMap_inr (c : Fin Y.numCrossings) :
    u.crossingMap u' e f (u.crossing (Sum.inr c)) = u'.crossing (Sum.inr (f c)) := by
  simp [crossingMap]

/-- States of unions correspond when those of the parts do. -/
theorem state_corr_iff :
    (∀ c, u'.state a' t' (u.crossingMap u' e f c) = u.state a t c) ↔
      (∀ c, a' (e c) = a c) ∧ ∀ c, t' (f c) = t c := by
  rw [u.crossing.surjective.forall, Sum.forall]
  simp only [crossingMap_inl, crossingMap_inr, state_left, state_right]

/-- The product orders of corresponding unions differ as the orders of the parts do. -/
theorem cubeInvSign_crossingOrder :
    cubeInvSign u.crossingOrder
        (@LinearOrder.lift' _ _ u'.crossingOrder (u.crossingMap u' e f)
          (u.crossingMap u' e f).injective) (u.state a t) =
      cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a *
        cubeInvSign inferInstance (LinearOrder.lift' f f.injective) t := by
  unfold cubeInvSign cubeInv
  rw [← pow_add]
  congr 1
  let i : Fin X.numCrossings × Fin X.numCrossings → Fin Z.numCrossings × Fin Z.numCrossings :=
    Prod.map (u.crossing ∘ Sum.inl) (u.crossing ∘ Sum.inl)
  let j : Fin Y.numCrossings × Fin Y.numCrossings → Fin Z.numCrossings × Fin Z.numCrossings :=
    Prod.map (u.crossing ∘ Sum.inr) (u.crossing ∘ Sum.inr)
  let A : Set (Fin X.numCrossings × Fin X.numCrossings) :=
    {p | a p.1 = true ∧ a p.2 = true ∧ p.1 < p.2 ∧ e p.2 < e p.1}
  let B : Set (Fin Y.numCrossings × Fin Y.numCrossings) :=
    {p | t p.1 = true ∧ t p.2 = true ∧ p.1 < p.2 ∧ f p.2 < f p.1}
  have hlift : ∀ p q, (@LinearOrder.lift' _ _ u'.crossingOrder (u.crossingMap u' e f)
      (u.crossingMap u' e f).injective).lt p q ↔
        u'.crossingOrder.lt (u.crossingMap u' e f p) (u.crossingMap u' e f q) :=
    fun _ _ => Iff.rfl
  have h : {p : Fin Z.numCrossings × Fin Z.numCrossings | u.state a t p.1 = true ∧
      u.state a t p.2 = true ∧ u.crossingOrder.lt p.1 p.2 ∧
        (@LinearOrder.lift' _ _ u'.crossingOrder (u.crossingMap u' e f)
          (u.crossingMap u' e f).injective).lt p.2 p.1} = i '' A ∪ j '' B := by
    ext ⟨p, q⟩
    obtain ⟨c | c, rfl⟩ := u.crossing.surjective p <;>
      obtain ⟨c' | c', rfl⟩ := u.crossing.surjective q <;>
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Prod.exists, i, j, A, B,
        Prod.map_apply, Function.comp_apply, Prod.mk.injEq, u.crossing.injective.eq_iff,
        hlift, crossingMap_inl, crossingMap_inr, crossingOrder_lt_inl, crossingOrder_lt_inr,
        state_left, state_right, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, and_false, false_and, exists_false, or_false, false_or, and_true,
        existsAndEq]
  have hi : Function.Injective i :=
    (u.crossing.injective.comp Sum.inl_injective).prodMap
      (u.crossing.injective.comp Sum.inl_injective)
  have hj : Function.Injective j :=
    (u.crossing.injective.comp Sum.inr_injective).prodMap
      (u.crossing.injective.comp Sum.inr_injective)
  have hd : Disjoint (i '' A) (j '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, hq⟩
    exact Sum.inr_ne_inl (u.crossing.injective (Prod.ext_iff.1 hq).1)
  rw [h, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ hi,
    Set.ncard_image_of_injective _ hj]
  rfl

/-- **The signs of a relabelling of a union.** -/
theorem stateSign_mul_cubeInvSign_crossingMap (ha : ∀ c, a' (e c) = a c)
    (ht : ∀ c, t' (f c) = t c) :
    u'.stateSign a' t' * cubeInvSign inferInstance
        (LinearOrder.lift' (u.crossingMap u' e f) (u.crossingMap u' e f).injective) (u.state a t) =
      u.stateSign a t * (cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a *
        cubeInvSign inferInstance (LinearOrder.lift' f f.injective) t) := by
  let E := u.crossingMap u' e f
  let N' : LinearOrder (Fin Z.numCrossings) := LinearOrder.lift' E E.injective
  let P' : LinearOrder (Fin Z.numCrossings) :=
    @LinearOrder.lift' _ _ u'.crossingOrder E E.injective
  have hs : u'.state a' t' ∘ E = u.state a t := funext ((state_corr_iff u u').2 ⟨ha, ht⟩)
  have h' : u'.stateSign a' t' = cubeInvSign P' N' (u.state a t) := by
    rw [← hs]
    exact (cubeInvSign_comp_equiv E u'.crossingOrder Fin.instLinearOrder _).symm
  rw [← cubeInvSign_crossingOrder u u', h', stateSign]
  change cubeInvSign P' N' _ * cubeInvSign Fin.instLinearOrder N' _ = _
  have h₁ := cubeInvSign_mul_cubeInvSign u.crossingOrder Fin.instLinearOrder N' (u.state a t)
  have h₂ := cubeInvSign_mul_cubeInvSign u.crossingOrder P' N' (u.state a t)
  have h₃ := cubeInvSign_mul_self u.crossingOrder Fin.instLinearOrder (u.state a t)
  linear_combination (cubeInvSign P' N' (u.state a t) *
      cubeInvSign u.crossingOrder Fin.instLinearOrder (u.state a t)) * h₁ -
    (cubeInvSign P' N' (u.state a t) * cubeInvSign Fin.instLinearOrder N' (u.state a t)) * h₃ -
    (cubeInvSign P' N' (u.state a t) *
      cubeInvSign u.crossingOrder Fin.instLinearOrder (u.state a t)) * h₂ +
    (cubeInvSign u.crossingOrder Fin.instLinearOrder (u.state a t) *
      cubeInvSign u.crossingOrder P' (u.state a t)) * cubeInvSign_mul_self P' N' (u.state a t)

variable {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
  {s : Fin Y.numCrossings → Fin 4} {ρ : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops}

/-- A curve of a part, in the smoothing of the union. -/
theorem relabelCurve_inl (x : (X.smoothing a).Loop) (x' : (X'.smoothing a').Loop)
    (h : RelabelCurve e r π a a' x x') :
    RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t)
      (u'.state a' t') ((u.smoothingIso a t).loop (Sum.inl x))
      ((u'.smoothingIso a' t').loop (Sum.inl x')) := by
  rcases x with l | ⟨_, i⟩ | γ
  · rcases x' with l' | ⟨_, i⟩ | γ'
    · show u.loopMap u' π ρ (u.loop (Sum.inl l)) = u'.loop (Sum.inl l')
      rw [← (show π l = l' from h)]
      simp [loopMap]
    · exact i.elim0
    · exact h.elim
  · exact i.elim0
  · rcases x' with l' | ⟨_, i⟩ | γ'
    · exact h.elim
    · exact i.elim0
    · obtain ⟨c, p, h₁, h₂⟩ := h
      refine ⟨u.crossing (Sum.inl c), p,
        (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl (Sum.inl (Sum.inr ⟨c, p⟩)))
          (Sum.inl γ)).2 (.inl h₁), ?_⟩
      rw [crossingMap_inl, show u.turnMap r s (u.crossing (Sum.inl c)) = r c by simp [turnMap]]
      exact (u'.splitting.mk_eq_curveEquiv_iff _ _
        (Sum.inl (Sum.inl (Sum.inr ⟨e c, p + r c⟩))) (Sum.inl γ')).2 (.inl h₂)

/-- A curve of the second part, in the smoothing of the union. -/
theorem relabelCurve_inr (y : (Y.smoothing t).Loop) (y' : (Y'.smoothing t').Loop)
    (h : RelabelCurve f s ρ t t' y y') :
    RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t)
      (u'.state a' t') ((u.smoothingIso a t).loop (Sum.inr y))
      ((u'.smoothingIso a' t').loop (Sum.inr y')) := by
  rcases y with l | ⟨_, i⟩ | γ
  · rcases y' with l' | ⟨_, i⟩ | γ'
    · show u.loopMap u' π ρ (u.loop (Sum.inr l)) = u'.loop (Sum.inr l')
      rw [← (show ρ l = l' from h)]
      simp [loopMap]
    · exact i.elim0
    · exact h.elim
  · exact i.elim0
  · rcases y' with l' | ⟨_, i⟩ | γ'
    · exact h.elim
    · exact i.elim0
    · obtain ⟨c, p, h₁, h₂⟩ := h
      refine ⟨u.crossing (Sum.inr c), p,
        (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr (Sum.inl (Sum.inr ⟨c, p⟩)))
          (Sum.inr γ)).2 (.inr h₁), ?_⟩
      rw [crossingMap_inr, show u.turnMap r s (u.crossing (Sum.inr c)) = s c by simp [turnMap]]
      exact (u'.splitting.mk_eq_curveEquiv_iff _ _
        (Sum.inr (Sum.inl (Sum.inr ⟨f c, p + s c⟩))) (Sum.inr γ')).2 (.inr h₂)

variable (hX : X.IsRelabelling X' e r π) (hY : Y.IsRelabelling Y' f s ρ)

include hX hY in
/-- **The cobordism of a relabelling of a union** is the disjoint union of those of the parts. -/
theorem ofRel_relabelCurve_crossingMap (ha : ∀ c, a' (e c) = a c) (ht : ∀ c, t' (f c) = t c) :
    Cobordism.ofRel (RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ)
        (u.state a t) (u'.state a' t')) =
      ((Cobordism.ofRel (RelabelCurve e r π a a')).disjointUnion
        (Cobordism.ofRel (RelabelCurve f s ρ t t'))).transport (u.smoothingIso a t)
          (u'.smoothingIso a' t') := by
  obtain rfl : a' = cubeReindex e a := funext fun c => by
    rw [← e.apply_symm_apply c, ha, cubeReindex_apply]
  obtain rfl : t' = cubeReindex f t := funext fun c => by
    rw [← f.apply_symm_apply c, ht, cubeReindex_apply]
  have hZ := u.isRelabelling u' hX hY
  have hs : u'.state (cubeReindex e a) (cubeReindex f t) =
      cubeReindex (u.crossingMap u' e f) (u.state a t) := funext fun c => by
    obtain ⟨c, rfl⟩ := (u.crossingMap u' e f).surjective c
    rw [cubeReindex_apply]
    exact (state_corr_iff u u').2 ⟨ha, ht⟩ c
  have hxy : ∀ l, RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ)
      (u.state a t) (u'.state (cubeReindex e a) (cubeReindex f t)) l
      ((((u.smoothingIso a t).symm.trans
        ((TangleDiagram.relabelStateIso π e r hX.1 hX.2.1 a).union
          (TangleDiagram.relabelStateIso ρ f s hY.1 hY.2.1 t))).trans
            (u'.smoothingIso (cubeReindex e a) (cubeReindex f t))).loop l) := by
    intro l
    obtain ⟨x | y, rfl⟩ := (u.smoothingIso a t).loop.surjective l
    · have h := u.relabelCurve_inl u' (f := f) (s := s) (ρ := ρ) (t := t)
        (t' := cubeReindex f t) x _ ((relabelCurve_iff e r π hX.1 hX.2.1 a x _).2 rfl)
      convert h using 1
      exact congrArg (fun z => (u'.smoothingIso (cubeReindex e a) (cubeReindex f t)).loop
        (Sum.map _ _ z)) ((u.smoothingIso a t).loop.symm_apply_apply (Sum.inl x))
    · have h := u.relabelCurve_inr u' (e := e) (r := r) (π := π) (a := a)
        (a' := cubeReindex e a) y _ ((relabelCurve_iff f s ρ hY.1 hY.2.1 t y _).2 rfl)
      convert h using 1
      exact congrArg (fun z => (u'.smoothingIso (cubeReindex e a) (cubeReindex f t)).loop
        (Sum.map _ _ z)) ((u.smoothingIso a t).loop.symm_apply_apply (Sum.inr y))
  have huniq : ∀ w : Z'.State, w = cubeReindex (u.crossingMap u' e f) (u.state a t) →
      ∀ l, ∀ l₁ l₂ : (Z'.smoothing w).Loop,
        RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t) w
            l l₁ →
        RelabelCurve (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t) w
            l l₂ → l₁ = l₂ := by
    rintro _ rfl l l₁ l₂ h₁ h₂
    exact ((relabelCurve_iff _ _ _ hZ.1 hZ.2.1 (u.state a t) l l₁).1 h₁).symm.trans
      ((relabelCurve_iff _ _ _ hZ.1 hZ.2.1 (u.state a t) l l₂).1 h₂)
  rw [Cobordism.ofRel_eq_ofIso _ (relabelCurve_iff e r π hX.1 hX.2.1 a),
    Cobordism.ofRel_eq_ofIso _ (relabelCurve_iff f s ρ hY.1 hY.2.1 t)]
  refine Eq.trans ?_ (congrArg (Cobordism.transport _ _) (Cobordism.ofIso_disjointUnion _ _)).symm
  rw [Cobordism.transport_eq_comp, Cobordism.ofIso_trans, Cobordism.ofIso_trans]
  refine Cobordism.ofRel_eq_ofIso _ fun l l' => ⟨fun h => huniq _ hs l _ _ ?_ h, ?_⟩
  · exact hxy l
  · rintro rfl
    exact hxy l

include hX hY in
/-- **The entries of a relabelling of a union** between corresponding states. -/
theorem relabelEntry_state (ht : ∀ c, t' (f c) = t c)
    (z : Cobordism (X.smoothing a) (X'.smoothing a') →₀ ℤ)
    (hz : (CategoryTheory.Quotient.functor (localRel 0)).map
      (X := Cob3.freeOf (X.smoothing a)) (Y := Cob3.freeOf (X'.smoothing a')) z =
        relabelEntry e r π a a') :
    relabelEntry (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t)
        (u'.state a' t') =
      (u.stateSign a t * u'.stateSign a' t' *
          cubeInvSign inferInstance (LinearOrder.lift' f f.injective) t) •
        (CategoryTheory.Quotient.functor (localRel 0)).map
          (X := Cob3.freeOf (Z.smoothing (u.state a t)))
          (Y := Cob3.freeOf (Z'.smoothing (u'.state a' t')))
          (z.mapDomain fun C =>
            (C.disjointUnion (Cobordism.ofRel (RelabelCurve f s ρ t t'))).transport
            (u.smoothingIso a t) (u'.smoothingIso a' t')) := by
  obtain ⟨Φ, hΦ⟩ := Cob3l.exists_disjointUnion_hom (A := X.smoothing a) (A' := X'.smoothing a')
    (Cobordism.ofRel (RelabelCurve f s ρ t t')) (u.smoothingIso a t) (u'.smoothingIso a' t')
  refine Eq.trans ?_ (congrArg (HSMul.hSMul (u.stateSign a t * u'.stateSign a' t' *
    cubeInvSign inferInstance (LinearOrder.lift' f f.injective) t))
    ((Cob3l.map_mapDomain Φ _ hΦ z).trans (congrArg Φ hz))).symm
  by_cases ha : ∀ c, a' (e c) = a c
  · unfold relabelEntry
    rw [if_pos ha, if_pos ((state_corr_iff u u').2 ⟨ha, ht⟩), map_zsmul, hΦ,
      u.ofRel_relabelCurve_crossingMap u' hX hY ha ht]
    refine Eq.trans (congrArg (· • _) ?_) (smul_smul _ _ _).symm
    have h := stateSign_mul_cubeInvSign_crossingMap u u' (f := f) (t' := t') ha ht
    linear_combination (u'.stateSign a' t') * h -
      cubeInvSign inferInstance
        (LinearOrder.lift' (u.crossingMap u' e f) (u.crossingMap u' e f).injective) (u.state a t) *
        u'.stateSign_mul_self a' t'
  · unfold relabelEntry
    rw [if_neg ha, if_neg fun h => ha ((state_corr_iff u u').1 h).1, map_zero]
    exact (smul_zero _).symm

/-- Entries of a relabelling of a union between states that do not correspond vanish. -/
theorem relabelEntry_state_of_not (h : ¬ ((∀ c, a' (e c) = a c) ∧ ∀ c, t' (f c) = t c)) :
    relabelEntry (u.crossingMap u' e f) (u.turnMap r s) (u.loopMap u' π ρ) (u.state a t)
      (u'.state a' t') = 0 := by
  unfold relabelEntry
  exact if_neg fun h' => h ((state_corr_iff u u').1 h')

end OrientedTangleDiagram.Union

end BarNatan

end
