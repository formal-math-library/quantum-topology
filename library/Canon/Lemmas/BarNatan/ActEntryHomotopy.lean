/-
The morphism that a planar arc diagram induces from a homotopy in its hole `0` is a homotopy.
-/
import Canon.Lemmas.BarNatan.ActEntryComp

/-!
# The morphism induced by a planar arc diagram, applied to a homotopy

The entries `BarNatan.wireActEntry` that a planar arc diagram `D` induces from entries `m`
between the smoothings of two diagrams in its hole `0` are compared with the differentials of
the brackets of the two composite diagrams, between two states of the same degree: the
differential followed by the induced entries, plus the induced entries followed by the
differential, are the entries induced from the differential followed by `m` plus `m` followed
by the differential.  The terms that change a crossing outside the hole `0` cancel in pairs.

## Main results

* `BarNatan.leftTerm_updateTail_add_rightTerm`: the cancellation outside the hole `0`.
* `BarNatan.sum_wireActEntry_comp_cubeEdge_add`: the statement for the entries.
-/

open CategoryTheory

namespace BarNatan

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable)
  {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The terms of the two sides that change a given crossing outside the hole `0` cancel,
between two states of the same degree. -/
theorem leftTerm_updateTail_add_rightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative = ∑ j, cubeHeight (u j) + L'.numNegative)
    (l : Fin d) (c : (T l).Crossing) :
    (if tailState T u' l c = true then
        leftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) +
      (if tailState T u l c = false then
        rightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0) = 0 := by
  have hO : L.HasComposedArcs := fun s q => L.planar.smoothing_pair _ q
  have hO' : L'.HasComposedArcs := fun s q => L'.planar.smoothing_pair _ q
  have key := update_false_iff_update_true (tailState T u) (tailState T u') l c
  have eL : leftTerm D hD m T u u'
        (updateTail T u' l (Function.update (tailState T u' l) c false)) =
      (entrySign T (L.numNegative + L'.numNegative) u *
        cubeSign (D.actOrder hD (pieces L' T))
          (cubeJoin (updateTail T u' l (Function.update (tailState T u' l) c false)))
          (cubeJoin u')) •
        if tailState T u =
            Function.update (tailState T u') l (Function.update (tailState T u' l) c false) then
          coreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [leftTerm_eq, tailState_updateTail, headState_updateTail, L'.cubeEdgeMap_self hO',
      Category.comp_id]
  have eR : rightTerm D hD m T u u'
        (updateTail T u l (Function.update (tailState T u l) c true)) =
      (cubeSign (D.actOrder hD (pieces L T)) (cubeJoin u)
          (cubeJoin (updateTail T u l (Function.update (tailState T u l) c true))) *
        entrySign T (L.numNegative + L'.numNegative)
          (updateTail T u l (Function.update (tailState T u l) c true))) •
        if Function.update (tailState T u) l (Function.update (tailState T u l) c true) =
            tailState T u' then
          coreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [rightTerm_eq, tailState_updateTail, headState_updateTail, L.cubeEdgeMap_self hO,
      Category.id_comp]
  by_cases hA : tailState T u' l c = true ∧ tailState T u =
      Function.update (tailState T u') l (Function.update (tailState T u' l) c false)
  · have hB := key.1 hA
    rw [if_pos hA.1, if_pos hB.1, eL, eR, if_pos hA.2, if_pos hB.2, ← add_smul]
    have hsR := cubeSign_updateTail D hD T u l c hB.1
    have htail : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) = tailState T u := by
      rw [tailState_updateTail]
      exact hA.2.symm
    have hc' : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) l c = false := by
      rw [htail]
      exact hB.1
    have hsL := cubeSign_updateTail D hD T _ l c hc'
    have hv' : Function.update (tailState T u l) c true = tailState T u' l := by
      have := congrFun hB.2 l
      rwa [Function.update_self] at this
    have hfam : updateTail T (updateTail T u' l (Function.update (tailState T u' l) c false)) l
        (Function.update (tailState T u l) c true) = u' := by
      rw [updateTail_updateTail, hv', updateTail_tailState]
    rw [htail, headState_updateTail, hfam] at hsL
    have hS : ∑ k, cubeHeight (tailState T u' k) = ∑ k, cubeHeight (tailState T u k) + 1 := by
      rw [← hB.2]
      exact sum_cubeHeight_update_true (tailState T u) l c hB.1
    have hsgn : entrySign T (L.numNegative + L'.numNegative)
          (updateTail T u l (Function.update (tailState T u l) c true)) =
        entrySign T (L.numNegative + L'.numNegative) u *
          (-1) ^ (L.numNegative + L'.numNegative) := by
      unfold entrySign
      rw [tailState_updateTail, hB.2, hS, mul_add, pow_add, mul_one]
    rw [sum_cubeHeight_pieces T u', sum_cubeHeight_pieces T u, hS] at hh
    have hpar : (-1 : ℤ) ^ (cubeHeight (headState T u') +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) =
        (-1) ^ (cubeHeight (headState T u) +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
          (-1) ^ (L.numNegative + L'.numNegative) * (-1) := by
      rw [← pow_add, ← pow_succ]
      have e : cubeHeight (headState T u) +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            (L.numNegative + L'.numNegative) + 1 =
          cubeHeight (headState T u') +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            2 * (L.numNegative + 1) := by
        omega
      rw [e, pow_add _ _ (2 * (L.numNegative + 1)), Even.neg_one_pow (even_two_mul _), mul_one]
    rw [hsL, hsR, hsgn, hpar]
    have hz : entrySign T (L.numNegative + L'.numNegative) u *
          ((-1) ^ (cubeHeight (headState T u) +
              ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
            (-1) ^ (L.numNegative + L'.numNegative) * (-1) *
            cubeSign inferInstance (tailState T u l)
              (Function.update (tailState T u l) c true)) +
        (-1) ^ (cubeHeight (headState T u) +
              ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
            cubeSign inferInstance (tailState T u l)
              (Function.update (tailState T u l) c true) *
          (entrySign T (L.numNegative + L'.numNegative) u *
            (-1) ^ (L.numNegative + L'.numNegative)) = 0 := by
      ring
    rw [hz, zero_smul]
  · have zL : (if tailState T u' l c = true then
          leftTerm D hD m T u u'
            (updateTail T u' l (Function.update (tailState T u' l) c false))
        else 0) = 0 := by
      by_cases h1 : tailState T u' l c = true
      · rw [if_pos h1, eL, if_neg (fun h2 => hA ⟨h1, h2⟩), smul_zero]
      · rw [if_neg h1]
    have zR : (if tailState T u l c = false then
          rightTerm D hD m T u u'
            (updateTail T u l (Function.update (tailState T u l) c true))
        else 0) = 0 := by
      by_cases h1 : tailState T u l c = false
      · rw [if_pos h1, eR, if_neg (fun h2 => hA (key.2 ⟨h1, h2⟩)), smul_zero]
      · rw [if_neg h1]
    rw [zL, zR, add_zero]

/-- Between the smoothings composed from the smoothings of the pieces and between two states of
the same degree, the entries followed by the differential plus the differential followed by the
entries: the terms that change a crossing outside the hole `0` cancel, and what remains is
composed from the same expression for the entries `m` in the hole `0`. -/
theorem sum_leftTerm_add_sum_rightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative = ∑ j, cubeHeight (u j) + L'.numNegative) :
    ∑ t', (if IsCubeEdge (cubeJoin t') (cubeJoin u') then leftTerm D hD m T u u' t' else 0) +
        ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then rightTerm D hD m T u u' t else 0) =
      if tailState T u = tailState T u' then
        entrySign T (L.numNegative + L'.numNegative) u •
          coreHom D hD T u u'
            (∑ b', m (headState T u) b' ≫
                cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u') +
              ∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
                m b (headState T u'))
      else 0 := by
  rw [sum_isCubeEdge_pieces_pred T u' (leftTerm D hD m T u u'),
    sum_isCubeEdge_pieces_succ T u (rightTerm D hD m T u u')]
  have htail : (∑ l, ∑ c, if tailState T u' l c = true then
        leftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) +
      (∑ l, ∑ c, if tailState T u l c = false then
        rightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun c _ => leftTerm_updateTail_add_rightTerm D hD m T u u' hh l c
  rw [add_add_add_comm, htail, add_zero]
  by_cases h : tailState T u = tailState T u'
  · rw [if_pos h, sum_leftTerm_updateHead D hD m T u u' h,
      sum_rightTerm_updateHead D hD m T u u' h, ← smul_add, ← map_add]
  · rw [if_neg h, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro c _
      rw [rightTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]
    · intro c _
      rw [leftTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]

/-- Between two families of states that agree outside the hole `0`, the morphism composed from
a morphism in the hole `0` and the maps of the cubes of the other pieces is the morphism
composed from it and the identities. -/
theorem coreHom_eq_deltaHom (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (h : tailState T u = tailState T u')
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) :
    coreHom D hD T u u' f = deltaHom D hD T u u' f := by
  refine congrArg (D.coblMap hD) (funext fun j => ?_)
  refine Fin.cases rfl (fun l => ?_) j
  have aux : ∀ (v v' : (T l).State), v = v' →
      (T l).cubeEdgeMap v v' = cubeDelta (fun w => Cob3l.of ((T l).smoothing w)) v v' := by
    intro v v' hv
    subst hv
    rw [(T l).cubeEdgeMap_self (fun s q => (T l).planar.smoothing_pair _ q), cubeDelta_self]
  exact aux _ _ (congrFun h l)

variable
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- An entry induced by the arc diagram only depends on the entry in the hole `0` between the
states that the two states of the composite diagrams have there. -/
theorem wireActEntry_congr
    {m₂ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State)
    (h : m (headState T (D.pieceState (pieces L T) a))
        (headState T (D.pieceState (pieces L' T) a')) =
      m₂ (headState T (D.pieceState (pieces L T) a))
        (headState T (D.pieceState (pieces L' T) a'))) :
    wireActEntry D hD m T ν ν' a a' = wireActEntry D hD m₂ T ν ν' a a' := by
  rw [wireActEntry_eq D hD m T, wireActEntry_eq D hD m₂ T, coblMap_actFamily_eq_deltaHom,
    coblMap_actFamily_eq_deltaHom, h]

/-- An entry induced from an entry zero in the hole `0` is zero. -/
theorem wireActEntry_eq_zero (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (h : m (headState T (D.pieceState (pieces L T) a))
      (headState T (D.pieceState (pieces L' T) a')) = 0) :
    wireActEntry D hD m T ν ν' a a' = 0 := by
  rw [wireActEntry_eq D hD m T, coblMap_actFamily_eq_deltaHom, h, map_zero, Limits.zero_comp,
    Limits.comp_zero, smul_zero]

/-- An entry induced by the arc diagram between two states that differ outside the hole `0` is
zero. -/
theorem wireActEntry_eq_zero_of_ne (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (h : tailState T (D.pieceState (pieces L T) a) ≠
      tailState T (D.pieceState (pieces L' T) a')) :
    wireActEntry D hD m T ν ν' a a' = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  have h0 : D.coblMap hD (actFamily m T (D.pieceState (pieces L T) a)
      (D.pieceState (pieces L' T) a')) = 0 := by
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T l).smoothing v))
      (tailState T (D.pieceState (pieces L T) a) l)
      (tailState T (D.pieceState (pieces L' T) a') l) = 0
    exact cubeDelta_of_ne _ hl
  rw [wireActEntry_eq D hD m T, h0, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- The entries induced by the arc diagram are additive in the entries in the hole `0`. -/
theorem wireActEntry_add
    (m₂ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State) :
    wireActEntry D hD (fun b b' => m b b' + m₂ b b') T ν ν' a a' =
      wireActEntry D hD m T ν ν' a a' + wireActEntry D hD m₂ T ν ν' a a' := by
  rw [wireActEntry_eq D hD m T, wireActEntry_eq D hD m₂ T, wireActEntry_eq D hD _ T,
    coblMap_actFamily_eq_deltaHom, coblMap_actFamily_eq_deltaHom, coblMap_actFamily_eq_deltaHom,
    map_add, Preadditive.add_comp, Preadditive.comp_add, smul_add]

/-- **The entries induced by an arc diagram, applied to a homotopy.**  Between two states of
the same degree, the induced entries followed by the differential, plus the differential
followed by the induced entries, are the entries induced from the entries `m` followed by the
differential plus the differential followed by `m`. -/
theorem sum_wireActEntry_comp_cubeEdge_add (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (hh : cubeHeight a' + L.numNegative = cubeHeight a + L'.numNegative) :
    ∑ b', wireActEntry D hD m T ν ν' a b' ≫
          cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' +
        ∑ b, cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
          wireActEntry D hD m T ν ν' b a' =
      wireActEntry D hD
        (fun x y => ∑ b', m x b' ≫ cubeEdge L'.cubeEdgeMap inferInstance b' y +
          ∑ b, cubeEdge L.cubeEdgeMap inferInstance x b ≫ m b y) T ν ν' a a' := by
  rw [Finset.sum_congr rfl fun b' _ => wireActEntry_comp_cubeEdge D hD m T ν ν' a b' a',
    Finset.sum_congr rfl fun b _ => cubeEdge_comp_wireActEntry D hD m T ν ν' a b a',
    ← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp, ← Preadditive.comp_add, ← Preadditive.add_comp]
  rw [D.cubeHeight_eq_sum_pieceState, D.cubeHeight_eq_sum_pieceState] at hh
  have h := sum_leftTerm_add_sum_rightTerm D hD m T (D.pieceState (pieces L T) a)
    (D.pieceState (pieces L' T) a') hh
  rw [← D.sum_pieceState hD (pieces L' T), ← D.sum_pieceState hD (pieces L T)] at h
  rw [h]
  by_cases ht : tailState T (D.pieceState (pieces L T) a) =
      tailState T (D.pieceState (pieces L' T) a')
  · rw [if_pos ht, coreHom_eq_deltaHom D hD T _ _ ht, wireActEntry_eq D hD _ T,
      coblMap_actFamily_eq_deltaHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  · rw [if_neg ht, Limits.zero_comp, Limits.comp_zero,
      wireActEntry_eq_zero_of_ne D hD _ T ν ν' a a' ht]

end Act

end BarNatan
