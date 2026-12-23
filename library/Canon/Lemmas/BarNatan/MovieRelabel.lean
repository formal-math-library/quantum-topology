/-
The entries of the chain map of a relabelling of the code of a link diagram commute with the
differentials of the Khovanov brackets of the two codes.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.MovieOfRel
import Canon.Lemmas.BarNatan.PlanarRelabel
import Canon.Lemmas.BarNatan.CubeMatrix
import Canon.Lemmas.BarNatan.CubeReorder

/-!
# The chain map of a relabelling

A relabelling of the code of a link diagram renumbers the crossings by a bijection `e`, turns the
darts at each crossing `c` by `r c`, and renumbers the closed arcs by a bijection `π`.  The entries
`BarNatan.relabelEntry e r π` of its chain map vanish between states that do not correspond under
`e`; between corresponding states they are the product cobordism joining each closed curve to the
same curve of the relabelled code, with the sign of the reordering of the crossings with their
`1`-smoothing.

## Main results

* `BarNatan.relabelCurve_iff`: between corresponding states, two closed curves are the same curve
  exactly when the renaming of loops `BarNatan.TangleDiagram.relabelStateIso` carries one to the
  other.
* `BarNatan.relabelEntry_cubeReindex`, `BarNatan.relabelEntry_eq_zero`: the entries of a
  relabelling, between corresponding states and between the other pairs of states.
* `BarNatan.relabelHom_comp_cubeEdgeMap`: the product cobordisms of a relabelling commute with
  the maps of the two cubes.
* `BarNatan.isChainMap_relabelEntry`: the entries of a relabelling commute with the differentials.
* `BarNatan.relabelEntry_refl`: the entries of the relabelling that changes nothing, from a state
  to itself, are identities.

## Route

The smoothings of corresponding states of the two codes differ by a renaming of their loops, and
the cobordisms of the two cubes correspond under these renamings
(`BarNatan.TangleDiagram.cubeCob_relabel`); hence the product cobordisms of the renamings commute
with the maps of the cubes.  The signs of the edges of the cube of the relabelled code are those of
the cube of the code for the order of the crossings pulled back along `e`
(`BarNatan.cubeSign_cubeReindex`), and the signs of the edges for two orders of the crossings
differ by the quotient of the signs of the reordering at the two ends
(`BarNatan.cubeInvSign_mul_cubeSign`).
-/

open CategoryTheory

namespace BarNatan

/-- Every closed curve through crossings, of a smoothing composed in an arc diagram without
boundary points whose holes have four marked points each, passes through a marked point of the
diagram. -/
theorem ArcDiagram.exists_dart_mk_eq {n : ℕ} (D : ArcDiagram (Fin n) (fun _ => 4) 0)
    (O : Fin n → Smoothing 4)
    (γ : ClosedCurve (ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram)
      ArcDiagram.substSeam_involutive) :
    ∃ (c : Fin n) (p : Fin 4), Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases z with (q | ⟨c, p⟩) | ⟨i, (p | y)⟩
  · exact q.elim0
  · exact ⟨c, p, hz⟩
  · refine ⟨i, p, ?_⟩
    rw [← hz]
    exact Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_b _ _ _))
  · exact y.1.elim0

/-- Two orders of the coordinates of a cube that agree put no pair of ones of a vertex in opposite
order: the sign of the reordering is one. -/
theorem cubeInvSign_eq_one {ι : Type} (lo lo' : LinearOrder ι)
    (h : ∀ i j, lo.lt i j → lo'.lt i j) (s : ι → Bool) : cubeInvSign lo lo' s = 1 := by
  have h0 : {p : ι × ι | s p.1 = true ∧ s p.2 = true ∧ lo.lt p.1 p.2 ∧ lo'.lt p.2 p.1} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    exact @lt_asymm _ lo'.toPreorder _ _ (h _ _ h1) h2
  unfold cubeInvSign cubeInv
  rw [h0, Set.ncard_empty, pow_zero]

variable {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
  (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
  (hp : ∀ x, Y.arcs.pair (TangleDiagram.relabel e r x) =
    TangleDiagram.relabel e r (X.arcs.pair x))
  (ho : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3)))

/-- Between corresponding states of a code of a link diagram and of its relabelled code, a closed
curve of the first smoothing and a closed curve of the second one are the same curve exactly when
the renaming of the loops `TangleDiagram.relabelStateIso` carries the first to the second. -/
theorem relabelCurve_iff (a : X.State) (l : (X.smoothing a).Loop)
    (l' : (Y.smoothing (cubeReindex e a)).Loop) :
    RelabelCurve e r π a (cubeReindex e a) l l' ↔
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
        obtain ⟨c, p, hz⟩ := ArcDiagram.exists_dart_mk_eq _ _ γ
        refine ⟨c, p, hz, ?_⟩
        rw [← h]
        exact (mk_eq_closedCurveEquiv_iff _ _ _ _ (TangleDiagram.relabelSubstEnd e r) _ _
          (Sum.inl (Sum.inr ⟨c, p⟩)) γ).2 hz

/-- The product cobordism of a relabelling at a state: the morphism of `Cob3l` from the smoothing
of a state of the code to the smoothing of the corresponding state of the relabelled code made of
a cylinder from each closed curve to the same curve of the relabelled code. -/
noncomputable def relabelHom (a : X.State) :
    Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing (cubeReindex e a)) :=
  Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho a))

/-- The entry of a relabelling between corresponding states is the product cobordism of the
relabelling, with the sign of the reordering of the crossings with their `1`-smoothing. -/
theorem relabelEntry_cubeReindex (a : X.State) :
    relabelEntry e r π a (cubeReindex e a) =
      cubeInvSign inferInstance (LinearOrder.lift' e e.injective) a • relabelHom e r π hp ho a := by
  unfold relabelEntry
  rw [if_pos (fun c => cubeReindex_apply e a c),
    Cobordism.ofRel_eq_ofIso _ (relabelCurve_iff e r π hp ho a)]
  rfl

omit hp ho in
/-- The entry of a relabelling between states that do not correspond vanishes. -/
theorem relabelEntry_eq_zero {a : X.State} {a' : Y.State} (h : a' ≠ cubeReindex e a) :
    relabelEntry e r π a a' = 0 := by
  unfold relabelEntry
  refine if_neg fun h' => h ?_
  funext c'
  have h1 := h' (e.symm c')
  rw [e.apply_symm_apply] at h1
  exact h1

/-- The product cobordisms of a relabelling commute with the maps of the cubes of the code and
of the relabelled code. -/
theorem relabelHom_comp_cubeEdgeMap (a b : X.State) :
    relabelHom e r π hp ho a ≫ Y.cubeEdgeMap (cubeReindex e a) (cubeReindex e b) =
      X.cubeEdgeMap a b ≫ relabelHom e r π hp ho b := by
  change Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho a)) ≫
      Cob3l.homMk (Y.cubeCob (fun c' => a (e.symm c')) (fun c' => b (e.symm c'))) =
    Cob3l.homMk (X.cubeCob a b) ≫
      Cob3l.homMk (Cobordism.ofIso (TangleDiagram.relabelStateIso π e r hp ho b))
  rw [Cob3l.homMk_comp, Cob3l.homMk_comp, Cobordism.ofIso_comp_eq_comp_ofIso _ _ _ _
    (TangleDiagram.cubeCob_relabel π e r hp ho a b)]

/-- The entries of the chain map of a relabelling of the code of a link diagram commute with
the differentials of the brackets of the code and of the relabelled code. -/
theorem isChainMap_relabelEntry {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hp : ∀ x, Y.arcs.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (X.arcs.pair x))
    (ho : ∀ c, Y.oddOver (e c) = (X.oddOver c != decide (r c = 1 ∨ r c = 3))) :
    IsChainMap X Y (relabelEntry e r π) := by
  intro j a _ a' _
  obtain ⟨b₀, rfl⟩ := cubeReindex_surjective e a'
  rw [Finset.sum_eq_single (cubeReindex e a) (fun b' _ hb' => by
      rw [relabelEntry_eq_zero e r π hb', Limits.zero_comp])
      (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single b₀ (fun b _ hb => by
      rw [relabelEntry_eq_zero e r π (fun h => hb (cubeReindex_injective e h).symm),
        Limits.comp_zero])
      (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hE : IsCubeEdge a b₀
  · rw [cubeEdge_eq _ _ ((isCubeEdge_cubeReindex e).2 hE), cubeEdge_eq _ _ hE,
      relabelEntry_cubeReindex e r π hp ho, relabelEntry_cubeReindex e r π hp ho,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul,
      relabelHom_comp_cubeEdgeMap e r π hp ho,
      cubeSign_cubeReindex e (LinearOrder.lift' e e.injective) inferInstance
        (fun i j => Iff.rfl),
      cubeInvSign_mul_cubeSign inferInstance (LinearOrder.lift' e e.injective) hE,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm]
  · rw [cubeEdge_eq_zero _ _ (fun h => hE ((isCubeEdge_cubeReindex e).1 h)),
      cubeEdge_eq_zero _ _ hE, Limits.comp_zero, Limits.zero_comp]

/-- For the relabelling that changes nothing, two closed curves of a smoothing are the same curve
exactly when they are equal. -/
theorem relabelCurve_refl_iff (a : X.State) (l l' : (X.smoothing a).Loop) :
    RelabelCurve (Equiv.refl _) 0 (Equiv.refl _) a a l l' ↔ l = l' := by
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
        obtain ⟨c, p, hz⟩ := ArcDiagram.exists_dart_mk_eq _ _ γ
        have h0 : p + (0 : Fin X.numCrossings → Fin 4) c = p := add_zero p
        refine ⟨c, p, hz, ?_⟩
        rw [h0]
        exact hz

/-- The entries of the chain map of the relabelling that changes nothing, from a state to itself,
are identities. -/
theorem relabelEntry_refl (a : X.State) :
    relabelEntry (Equiv.refl _) 0 (Equiv.refl _) a a = 𝟙 (Cob3l.of (X.smoothing a)) := by
  have h1 : cubeInvSign inferInstance (LinearOrder.lift' (Equiv.refl (Fin X.numCrossings))
      (Equiv.refl _).injective) a = 1 := cubeInvSign_eq_one _ _ (fun i j h => h) a
  unfold relabelEntry
  rw [if_pos (show ∀ c, a (Equiv.refl _ c) = a c from fun c => rfl),
    Cobordism.ofRel_eq_ofIso (Smoothing.Iso.refl _) (relabelCurve_refl_iff a), h1, one_smul,
    Cobordism.ofIso, Cobordism.transport_refl, Cob3l.homMk_id]

end BarNatan
