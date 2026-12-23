/-
The entries of the chain map of a relabelling of the record of a tangle diagram commute with the
differentials of the Khovanov brackets of the two records, and they are homogeneous.
-/
import Canon.Lemmas.BarNatan.Ends.Matching
import Canon.Lemmas.BarNatan.MovieRelabelDegree
import Canon.Lemmas.BarNatan.MovieSameCurve

/-!
# The chain map of a relabelling of a tangle diagram

A relabelling of the record of a tangle diagram renumbers the crossings by a bijection `e`, turns
the darts at each crossing `c` by `r c`, and renumbers the closed curves without crossings by a
bijection `π`.  The entries `BarNatan.tangleRelabelEntry e r π` of its chain map vanish between
states that do not correspond under `e`; between corresponding states they are the product
cobordism joining each closed curve to the same curve of the relabelled record, with the sign of
the reordering of the crossings with their `1`-smoothing.

## Main results

* `BarNatan.sameRelabelledCurve_iff`: between corresponding states, two closed curves are the same
  curve exactly when the renaming of loops `BarNatan.TangleDiagram.relabelStateIso` carries one to
  the other.
* `BarNatan.isChainMap_tangleRelabelEntry`: the entries of a relabelling commute with the
  differentials.
* `BarNatan.tangleRelabelEntry_mem_homogeneous`: the entries of a relabelling are homogeneous.
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool}

variable {X Y : OrientedTangleDiagram s} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
  (hp : ∀ x, Y.arcs.pair (TangleDiagram.relabel e r x) =
    TangleDiagram.relabel e r (X.arcs.pair x))
  (ho : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)))

/-- Between corresponding states of a record of a tangle diagram and of its relabelled record, a
closed curve of the first smoothing and a closed curve of the second one are the same curve exactly
when the renaming of the loops `TangleDiagram.relabelStateIso` carries the first to the second. -/
theorem sameRelabelledCurve_iff (a : X.State) (l : (X.smoothing a).Loop)
    (l' : (Y.smoothing (cubeReindex e a)).Loop) :
    SameRelabelledCurve e r π a (cubeReindex e a) l l' ↔
      (TangleDiagram.relabelStateIso π e r hp ho a).loop l = l' := by
  rcases l with n | u | γ
  · rcases l' with n' | u' | γ'
    · exact Sum.inl_injective.eq_iff.symm
    · exact u'.2.elim0
    · exact ⟨False.elim, fun h => Sum.inl_ne_inr h⟩
  · exact u.2.elim0
  · rcases l' with n' | u' | γ'
    · exact ⟨False.elim, fun h => Sum.inr_ne_inl h⟩
    · exact u'.2.elim0
    · change _ ↔ Sum.inr (Sum.inr (closedCurveEquiv _ _ _ _ _ _ _ γ)) = Sum.inr (Sum.inr γ')
      refine Iff.trans ?_ (Sum.inr_injective.eq_iff.trans Sum.inr_injective.eq_iff).symm
      constructor
      · rintro ⟨c, p, h1, h2⟩
        refine Subtype.ext ?_
        rw [← h2]
        exact ((mk_eq_closedCurveEquiv_iff _ _ _ _ _ _ _ (Sum.inl (Sum.inr ⟨c, p⟩)) γ).2 h1).symm
      · intro h
        obtain ⟨c, p, hz⟩ := ArcDiagram.exists_mk_inl_inr_eq_of_substLoop _ _ γ
        refine ⟨c, p, hz, ?_⟩
        rw [← h]
        exact (mk_eq_closedCurveEquiv_iff _ _ _ _ (TangleDiagram.relabelSubstEnd e r) _ _
          (Sum.inl (Sum.inr ⟨c, p⟩)) γ).2 hz

/-- The product cobordism of a relabelling at a state: the morphism of `Cob3l` from the smoothing
of a state of the record to the smoothing of the corresponding state of the relabelled record made
of a cylinder from each closed curve to the same curve of the relabelled record. -/
noncomputable def tangleRelabelHom (a : X.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing (cubeReindex e a)) :=
  Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho a))

/-- The entry of a relabelling between corresponding states is the product cobordism of the
relabelling, with the sign of the reordering of the crossings with their `1`-smoothing. -/
theorem tangleRelabelEntry_cubeReindex (a : X.State) :
    tangleRelabelEntry e r π a (cubeReindex e a) =
      cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a •
        tangleRelabelHom e r π hp ho a := by
  unfold tangleRelabelEntry
  rw [if_pos (fun c => cubeReindex_apply e a c),
    Cobordism.ofMatching_eq_ofIso _ (sameRelabelledCurve_iff e r π hp ho a)]
  rfl

omit hp ho in
/-- The entry of a relabelling between states that do not correspond vanishes. -/
theorem tangleRelabelEntry_eq_zero {a : X.State} {a' : Y.State} (h : a' ≠ cubeReindex e a) :
    tangleRelabelEntry e r π a a' = 0 := by
  unfold tangleRelabelEntry
  refine if_neg fun h' => h ?_
  funext c'
  have h1 := h' (e.symm c')
  rw [e.apply_symm_apply] at h1
  exact h1

/-- The product cobordisms of a relabelling commute with the maps of the cubes of the record and
of the relabelled record. -/
theorem tangleRelabelHom_comp_cubeEdgeMap (a b : X.State) :
    tangleRelabelHom e r π hp ho a ≫ Y.cubeEdgeMap (cubeReindex e a) (cubeReindex e b) =
      X.cubeEdgeMap a b ≫ tangleRelabelHom e r π hp ho b := by
  change Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho a)) ≫
      Cob3l.homMk (Y.cubeCob (fun c' => a (e.symm c')) (fun c' => b (e.symm c'))) =
    Cob3l.homMk (X.cubeCob a b) ≫
      Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho b))
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
    (TangleDiagram.cubeCob_relabel π e r hp ho a b)]

/-- The entries of the chain map of a relabelling of the record of a tangle diagram commute with
the differentials of the brackets of the record and of the relabelled record. -/
theorem isChainMap_tangleRelabelEntry {X Y : OrientedTangleDiagram s}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hp : ∀ x, Y.arcs.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (X.arcs.pair x))
    (ho : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3))) :
    IsChainMap X Y (tangleRelabelEntry e r π) := by
  intro j a _ a' _
  obtain ⟨b₀, rfl⟩ := cubeReindex_surjective e a'
  rw [Finset.sum_eq_single (cubeReindex e a) (fun b' _ hb' => by
      rw [tangleRelabelEntry_eq_zero e r π hb', Limits.zero_comp])
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single b₀ (fun b _ hb => by
      rw [tangleRelabelEntry_eq_zero e r π (fun h => hb (cubeReindex_injective e h).symm),
        Limits.comp_zero])
      (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hE : IsCubeEdge a b₀
  · rw [cubeEdge_eq _ _ ((isCubeEdge_cubeReindex e).2 hE), cubeEdge_eq _ _ hE,
      tangleRelabelEntry_cubeReindex e r π hp ho, tangleRelabelEntry_cubeReindex e r π hp ho,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      tangleRelabelHom_comp_cubeEdgeMap e r π hp ho,
      cubeSign_cubeReindex e (LinearOrder.lift' e e.injective) inferInstance
        (fun i j => Iff.rfl),
      cubeInvSign_mul_cubeSign inferInstance (LinearOrder.lift' e e.injective) hE,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm]
  · rw [cubeEdge_eq_zero _ _ (fun h => hE ((isCubeEdge_cubeReindex e).1 h)),
      cubeEdge_eq_zero _ _ hE, Limits.comp_zero, Limits.zero_comp]

/-- For the relabelling that changes nothing, two closed curves of a smoothing are the same curve
exactly when they are equal. -/
theorem sameRelabelledCurve_refl_iff (a : X.State) (l l' : (X.smoothing a).Loop) :
    SameRelabelledCurve (Equiv.refl _) 0 (Equiv.refl _) a a l l' ↔ l = l' := by
  rcases l with n | u | γ
  · rcases l' with n' | u' | γ'
    · exact Sum.inl_injective.eq_iff.symm
    · exact u'.2.elim0
    · exact ⟨False.elim, fun h => Sum.inl_ne_inr h⟩
  · exact u.2.elim0
  · rcases l' with n' | u' | γ'
    · exact ⟨False.elim, fun h => Sum.inr_ne_inl h⟩
    · exact u'.2.elim0
    · refine Iff.trans ?_ (Sum.inr_injective.eq_iff.trans Sum.inr_injective.eq_iff).symm
      constructor
      · rintro ⟨c, p, h1, h2⟩
        have h0 : p + (0 : Fin X.numCrossings → Fin 4) c = p := add_zero p
        rw [h0] at h2
        exact Subtype.ext (h1.symm.trans h2)
      · rintro rfl
        obtain ⟨c, p, hz⟩ := ArcDiagram.exists_mk_inl_inr_eq_of_substLoop _ _ γ
        have h0 : p + (0 : Fin X.numCrossings → Fin 4) c = p := add_zero p
        refine ⟨c, p, hz, ?_⟩
        rw [h0]
        exact hz

/-- The entries of the chain map of the relabelling that changes nothing, from a state to itself,
are identities. -/
theorem tangleRelabelEntry_refl (a : X.State) :
    tangleRelabelEntry (Equiv.refl _) 0 (Equiv.refl _) a a = 𝟙 (Cob3l.of (X.smoothing a)) := by
  have h1 : cubeInvSign inferInstance (LinearOrder.lift' (Equiv.refl (Fin X.numCrossings))
      (Equiv.refl _).injective) a = 1 := cubeInvSign_eq_one _ _ (fun i j h => h) a
  unfold tangleRelabelEntry
  rw [if_pos (show ∀ c, a (Equiv.refl _ c) = a c from fun c => rfl),
    Cobordism.ofMatching_eq_ofIso (Smoothing.Iso.refl _) (sameRelabelledCurve_refl_iff a), h1,
    one_smul, Cobordism.ofIso, Cobordism.transport_refl, Cob3l.homMk_id]

/-- A relabelling of the record of a tangle diagram keeps the sign of every crossing. -/
theorem OrientedTangleDiagram.IsRelabelling.sign_apply {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π)
    (c : Fin X.numCrossings) : Y.sign (e c) = X.sign c := by
  have hb : ∀ p : Fin 4, Y.start (Sum.inr ⟨e c, p + r c⟩) = X.start (Sum.inr ⟨c, p⟩) :=
    fun p => h.2.2.1 (Sum.inr ⟨c, p⟩)
  have key := beq_rotate_eq (fun p => X.start (Sum.inr ⟨c, p⟩))
    (fun q => Y.start (Sum.inr ⟨e c, q⟩)) (r c) (X.oddOver c) (X.start_opp c) hb
  unfold OrientedTangleDiagram.sign
  rw [h.2.1 c, key]

/-- A relabelling of the record of a tangle diagram keeps the numbers of negative and of positive
crossings. -/
theorem OrientedTangleDiagram.IsRelabelling.card_sign {X Y : OrientedTangleDiagram s}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) :
    Y.numNegative = X.numNegative ∧ Y.numPositive = X.numPositive := by
  constructor
  · unfold OrientedTangleDiagram.numNegative
    refine (Finset.card_equiv e fun c => ?_).symm
    rw [Finset.mem_filter, Finset.mem_filter, h.sign_apply c]
    simp
  · unfold OrientedTangleDiagram.numPositive
    refine (Finset.card_equiv e fun c => ?_).symm
    rw [Finset.mem_filter, Finset.mem_filter, h.sign_apply c]
    simp

/-- The entries of a relabelling are homogeneous of degree `0`: the entry from a state `a` to a
state `a'` is homogeneous of the difference of the degree shifts of the two smoothings. -/
theorem tangleRelabelEntry_mem_homogeneous {X Y : OrientedTangleDiagram s}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π)
    (a : X.State) (a' : Y.State) :
    tangleRelabelEntry e r π a a' ∈ Cob3l.homogeneous (X.smoothing a) (Y.smoothing a')
      (LocalEquiv.grade X a - LocalEquiv.grade Y a') := by
  by_cases ha : a' = cubeReindex e a
  · subst ha
    rw [tangleRelabelEntry_cubeReindex e r π h.1 h.2.1]
    refine zsmul_mem (Cob3l.homMk_mem_homogeneous_of_eq _
      ((Cobordism.degree_ofIso _).trans ?_)) _
    unfold LocalEquiv.grade
    rw [cubeHeight_cubeReindex, h.card_sign.1, h.card_sign.2]
    ring
  · rw [tangleRelabelEntry_eq_zero e r π ha]
    exact zero_mem _

end BarNatan
