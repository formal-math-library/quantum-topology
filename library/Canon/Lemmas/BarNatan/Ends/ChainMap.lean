/-
The entries that a planar arc diagram with ends induces from the entries of a chain map in one of
its holes commute with the differentials of the Khovanov brackets.
-/
import Canon.Lemmas.BarNatan.Ends.Naturality
import Canon.Lemmas.BarNatan.MovieChainMap

/-!
# The entries of a step of a movie of tangle diagrams commute with the differentials

An elementary string interaction takes place in the hole `0` of a planar arc diagram `D` whose
other holes contain the rest of the tangle diagram.  If the entries `m` of the interaction commute
with the differentials of the brackets of the two local diagrams `L` and `L'`, then the entries
`BarNatan.wireEntry` that `D` induces commute with the differentials of the brackets of the two
composite diagrams.

The proof is that for the diagrams without ends: both sides are conjugated by the product
cobordisms along `SameClosedCurve`, and between the composed smoothings an edge of the cube of the
composite diagram changes one crossing of one piece.

## Main results

* `BarNatan.ArcDiagram.sameClosedCurveIso`: the smoothing of a composite diagram and the smoothing
  composed from the smoothings of the pieces are isomorphic in `Cob3l`.
* `BarNatan.ArcDiagram.cubeSign_partOrder`: the sign of an edge of the cube of a composite
  diagram in terms of the cube of the piece that contains the crossing.
* `BarNatan.isChainMap_wireEntry`: the entries induced by `D` commute with the differentials.
-/

open CategoryTheory

namespace BarNatan

/-! ### The states of a composite diagram -/

section State

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))

/-- The state of a composite diagram whose pieces are in given states. -/
def ArcDiagram.joinPartState (t : ∀ i, (P i).State) : (D.wireAct hD P).State :=
  cubeReindex (D.actCrossingEquiv hD P) (cubeJoin t)

/-- A state of a composite diagram is assembled from the states of its pieces. -/
theorem ArcDiagram.joinPartState_partState (a : (D.wireAct hD P).State) :
    D.joinPartState hD P (D.partState P a) = a := by
  funext c
  exact congrArg a ((D.actCrossingEquiv hD P).apply_symm_apply c)

/-- The states of the pieces in an assembled state. -/
theorem ArcDiagram.partState_joinPartState (t : ∀ i, (P i).State) :
    D.partState P (D.joinPartState hD P t) = t := by
  funext i c
  exact congrArg (cubeJoin t) ((D.actCrossingEquiv hD P).symm_apply_apply ⟨i, c⟩)

/-- The states of a composite diagram are the families of states of its pieces. -/
def ArcDiagram.partStateEquiv : (D.wireAct hD P).State ≃ ∀ i, (P i).State where
  toFun := D.partState P
  invFun := D.joinPartState hD P
  left_inv := D.joinPartState_partState hD P
  right_inv := D.partState_joinPartState hD P

/-- A sum over the states of a composite diagram is a sum over the families of states of its
pieces. -/
theorem ArcDiagram.sum_partState {M : Type*} [AddCommMonoid M] (F : (∀ i, (P i).State) → M) :
    ∑ a : (D.wireAct hD P).State, F (D.partState P a) = ∑ t, F t :=
  Equiv.sum_comp (D.partStateEquiv hD P) F

/-- The order of the crossings of the pieces of a composite diagram by their numbers in the
composite diagram. -/
@[instance_reducible]
noncomputable def ArcDiagram.partOrder : LinearOrder (Σ i, Fin (P i).numCrossings) :=
  LinearOrder.lift' (D.actCrossingEquiv hD P) (D.actCrossingEquiv hD P).injective

/-- The edges of the cube of a composite diagram, in terms of the states of the pieces. -/
theorem ArcDiagram.isCubeEdge_iff_partState (a b : (D.wireAct hD P).State) :
    IsCubeEdge a b ↔ IsCubeEdge (cubeJoin (D.partState P a)) (cubeJoin (D.partState P b)) := by
  conv_lhs => rw [← D.joinPartState_partState hD P a, ← D.joinPartState_partState hD P b]
  exact isCubeEdge_cubeReindex _

/-- The signs of the edges of the cube of a composite diagram, in terms of the states of the
pieces. -/
theorem ArcDiagram.cubeSign_eq_partState (a b : (D.wireAct hD P).State) :
    cubeSign inferInstance a b =
      cubeSign (D.partOrder hD P) (cubeJoin (D.partState P a)) (cubeJoin (D.partState P b)) := by
  conv_lhs => rw [← D.joinPartState_partState hD P a, ← D.joinPartState_partState hD P b]
  exact cubeSign_cubeReindex (D.actCrossingEquiv hD P) (D.partOrder hD P) inferInstance
    (fun _ _ => Iff.rfl) _ _

/-- The height of a state of a composite diagram is the sum of the heights of the states of the
pieces. -/
theorem ArcDiagram.cubeHeight_eq_sum_partState (a : (D.wireAct hD P).State) :
    cubeHeight a = ∑ i, cubeHeight (D.partState P a i) := by
  conv_lhs => rw [← D.joinPartState_partState hD P a]
  exact (cubeHeight_cubeReindex _ _).trans (cubeHeight_cubeJoin _)

/-- The sign of the edge of the cube of a composite diagram that changes a crossing of the
piece `i`: the sign of the edge in the cube of this piece, times `(-1)` to the number of
crossings of the earlier pieces with their `1`-smoothing. -/
theorem ArcDiagram.cubeSign_partOrder (t : ∀ i, (P i).State) (i : Fin d) (c : (P i).Crossing)
    (hc : t i c = false) :
    cubeSign (D.partOrder hD P) (cubeJoin t)
        (cubeJoin (Function.update t i (Function.update (t i) c true))) =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < i), cubeHeight (t l)) *
        cubeSign inferInstance (t i) (Function.update (t i) c true) :=
  cubeSign_cubeJoin (D.partOrder hD P) (fun _ => inferInstance)
    (fun i i' c c' h => show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i', c'⟩ from
      finSigmaFinEquiv_lt_of_fst_lt (n := fun i => (P i).numCrossings) i i' c c' h)
    (fun i c c' =>
      show D.actCrossingEquiv hD P ⟨i, c⟩ < D.actCrossingEquiv hD P ⟨i, c'⟩ ↔ c < c' from
      (show StrictMono fun c : Fin (P i).numCrossings =>
          finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings) from
        fun c c' h => finSigmaFinEquiv_lt_of_snd_lt (n := fun i => (P i).numCrossings)
          i c c' h).lt_iff_lt) t i c hc

end State

/-! ### The product cobordisms along `SameClosedCurve` -/

section SameClosedCurve

variable {d k : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks k) (hD : D.IsDrawable)
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

/-- The smoothing of a composite diagram in a state is isomorphic, in `Cob3l`, to the smoothing
that the arc diagram composes from the smoothings of the pieces: the product cobordisms along
`SameClosedCurve`, in the two directions, are inverse to each other. -/
noncomputable def ArcDiagram.sameClosedCurveIso (s : (D.wireAct hD P).State) :
    Cob3l.of ((D.wireAct hD P).smoothing s) ≅
      Cob3l.of (D.smoothing fun i =>
        (Cob3l.of ((P i).smoothing (D.partState P s i))).smoothing) where
  hom := Cob3l.homMk (Cobordism.ofMatching (D.SameClosedCurve P ν s))
  inv := Cob3l.homMk (Cobordism.ofMatching (Function.swap (D.SameClosedCurve P ν s)))
  hom_inv_id := Cobordism.homMk_ofMatching_comp_swap (D.smoothing_pair_partState hD P ν s) _
    (D.existsUnique_sameClosedCurve P ν s).1 (D.existsUnique_sameClosedCurve P ν s).2
  inv_hom_id := Cobordism.homMk_ofMatching_swap_comp (D.smoothing_pair_partState hD P ν s) _
    (D.existsUnique_sameClosedCurve P ν s).1 (D.existsUnique_sameClosedCurve P ν s).2

/-- The product cobordisms along `SameClosedCurve` carry the map of the cube of the composite
diagram between two states to the morphism that the arc diagram composes from the maps of the cubes
of the pieces. -/
theorem ArcDiagram.cubeEdgeMap_comp_sameClosedCurveIso_hom (s t : (D.wireAct hD P).State) :
    (D.wireAct hD P).cubeEdgeMap s t ≫ (D.sameClosedCurveIso hD P ν t).hom =
      (D.sameClosedCurveIso hD P ν s).hom ≫ D.coblMap hD
        (fun i => (P i).cubeEdgeMap (D.partState P s i) (D.partState P t i)) :=
  D.homMk_cubeCob_comp_sameClosedCurve hD P ν s t

/-- The product cobordisms back along `SameClosedCurve` carry the morphism that the arc diagram
composes from the maps of the cubes of the pieces to the map of the cube of the composite
diagram. -/
theorem ArcDiagram.sameClosedCurveIso_inv_comp_cubeEdgeMap (s t : (D.wireAct hD P).State) :
    (D.sameClosedCurveIso hD P ν s).inv ≫ (D.wireAct hD P).cubeEdgeMap s t =
      D.coblMap hD (fun i => (P i).cubeEdgeMap (D.partState P s i) (D.partState P t i)) ≫
        (D.sameClosedCurveIso hD P ν t).inv :=
  (comp_inv_eq_inv_comp (D.sameClosedCurveIso hD P ν s) (D.sameClosedCurveIso hD P ν t)
    (D.cubeEdgeMap_comp_sameClosedCurveIso_hom hD P ν s t)).symm

end SameClosedCurve

/-! ### The entries induced by an arc diagram -/

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hD : D.IsDrawable) (hO : D.IsOrientedBy (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-! #### The signs of the edges -/

/-- The sign of an edge of the cube of the composite diagram that changes a crossing in the
hole `0`. -/
theorem cubeSign_partOrder_updateHead (u : ∀ j, (pieces L T j).State) (c : L.Crossing)
    (hc : headState T u c = false) :
    cubeSign (D.partOrder hD (pieces L T)) (cubeJoin u)
        (cubeJoin (updateHead T u (Function.update (headState T u) c true))) =
      cubeSign inferInstance (headState T u) (Function.update (headState T u) c true) := by
  have h := D.cubeSign_partOrder hD (pieces L T) u 0 c hc
  have h0 : (Finset.univ.filter (· < (0 : Fin (d + 1)))) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ => Fin.not_lt_zero x
  rw [h0, Finset.sum_empty, pow_zero, one_mul] at h
  exact h

/-- The sign of an edge of the cube of the composite diagram that changes a crossing in the
hole `l + 1`. -/
theorem cubeSign_partOrder_updateTail (u : ∀ j, (pieces L T j).State) (l : Fin d)
    (c : (T l).Crossing) (hc : tailState T u l c = false) :
    cubeSign (D.partOrder hD (pieces L T)) (cubeJoin u)
        (cubeJoin (updateTail T u l (Function.update (tailState T u l) c true))) =
      (-1) ^ (cubeHeight (headState T u) +
          ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂)) *
        cubeSign inferInstance (tailState T u l) (Function.update (tailState T u l) c true) := by
  have h := D.cubeSign_partOrder hD (pieces L T) u l.succ c hc
  rw [sum_filter_lt_succ] at h
  exact h

/-! #### The morphisms in the holes -/

/-- The morphism that the arc diagram composes from a morphism in the hole `0` and the maps of
the cubes of the other pieces, as an additive map of the morphism in the hole `0`. -/
noncomputable def partCoreHom (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State) :
    (Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) →+
      (Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
        Cob3l.of (D.smoothing fun j =>
          (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing)) where
  toFun f := D.coblMap hD (coreFamily T u u' f)
  map_zero' :=
    (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' 0)).trans
      ((D.isSlotAdditive_coblOp hD).map_update_zero (coreFamily T u u' 0) 0)
  map_add' f g :=
    (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' (f + g))).trans
      (((D.isSlotAdditive_coblOp hD) _ _ (coreFamily T u u' 0) 0 f g).trans
        (congrArg₂ (· + ·) (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' f)).symm
          (congrArg (D.coblMap hD) (coreFamily_eq_update T u u' g)).symm))

/-- The morphism composed from an entry of `wireEntry` followed, hole by hole, by the maps of
the cubes of the pieces: the two states have to agree outside the hole `0`. -/
theorem partMap_actFamily_comp (u : ∀ j, (pieces L T j).State)
    (t' u' : ∀ j, (pieces L' T j).State) :
    D.coblMap hD (fun j => actFamily m T u t' j ≫ (pieces L' T j).cubeEdgeMap (t' j) (u' j)) =
      if tailState T u = tailState T t' then
        partCoreHom D hD T u u' (m (headState T u) (headState T t') ≫
          L'.cubeEdgeMap (headState T t') (headState T u'))
      else 0 := by
  by_cases h : tailState T u = tailState T t'
  · rw [if_pos h]
    refine congrArg (D.coblMap hD) (funext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · exact cubeDelta_comp_of_eq (fun v => Cob3l.of ((T l).smoothing v)) (congrFun h l)
        (fun r => (T l).cubeEdgeMap r (tailState T u' l))
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T u l)
      (tailState T t' l) ≫ (T l).cubeEdgeMap (tailState T t' l) (tailState T u' l) = 0
    rw [cubeDelta_of_ne _ hl, Limits.zero_comp]

/-- The morphism composed from the maps of the cubes of the pieces followed, hole by hole, by
an entry of `wireEntry`: the two states have to agree outside the hole `0`. -/
theorem partMap_comp_actFamily (u t : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) :
    D.coblMap hD (fun j => (pieces L T j).cubeEdgeMap (u j) (t j) ≫ actFamily m T t u' j) =
      if tailState T t = tailState T u' then
        partCoreHom D hD T u u' (L.cubeEdgeMap (headState T u) (headState T t) ≫
          m (headState T t) (headState T u'))
      else 0 := by
  by_cases h : tailState T t = tailState T u'
  · rw [if_pos h]
    refine congrArg (D.coblMap hD) (funext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · exact comp_cubeDelta_of_eq (fun v => Cob3l.of ((T l).smoothing v)) (congrFun h l)
        (fun r => (T l).cubeEdgeMap (tailState T u l) r)
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show (T l).cubeEdgeMap (tailState T u l) (tailState T t l) ≫
      cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T t l)
        (tailState T u' l) = 0
    rw [cubeDelta_of_ne _ hl, Limits.comp_zero]

/-- The term of the state `t'` in an entry followed by the differential, between the smoothings
composed from the smoothings of the pieces. -/
noncomputable def partLeftTerm (u : ∀ j, (pieces L T j).State)
    (u' t' : ∀ j, (pieces L' T j).State) :
    Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
      Cob3l.of (D.smoothing fun j =>
        (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing) :=
  (entrySign T (L.numNegative + L'.numNegative) u *
      cubeSign (D.partOrder hD (pieces L' T)) (cubeJoin t') (cubeJoin u')) •
    D.coblMap hD (fun j => actFamily m T u t' j ≫ (pieces L' T j).cubeEdgeMap (t' j) (u' j))

/-- The term of the state `t` in the differential followed by an entry, between the smoothings
composed from the smoothings of the pieces. -/
noncomputable def partRightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (t : ∀ j, (pieces L T j).State) :
    Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
      Cob3l.of (D.smoothing fun j =>
        (Cob3l.of ((pieces L' T j).smoothing (u' j))).smoothing) :=
  (cubeSign (D.partOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) *
      entrySign T (L.numNegative + L'.numNegative) t) •
    D.coblMap hD (fun j => (pieces L T j).cubeEdgeMap (u j) (t j) ≫ actFamily m T t u' j)

/-- A term of the entries followed by the differential vanishes unless the two states agree
outside the hole `0`, and is composed from a morphism in the hole `0`. -/
theorem partLeftTerm_eq (u : ∀ j, (pieces L T j).State) (u' t' : ∀ j, (pieces L' T j).State) :
    partLeftTerm D hD m T u u' t' =
      (entrySign T (L.numNegative + L'.numNegative) u *
          cubeSign (D.partOrder hD (pieces L' T)) (cubeJoin t') (cubeJoin u')) •
        if tailState T u = tailState T t' then
          partCoreHom D hD T u u' (m (headState T u) (headState T t') ≫
            L'.cubeEdgeMap (headState T t') (headState T u'))
        else 0 :=
  congrArg _ (partMap_actFamily_comp D hD m T u t' u')

/-- A term of the differential followed by the entries vanishes unless the two states agree
outside the hole `0`, and is composed from a morphism in the hole `0`. -/
theorem partRightTerm_eq (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (t : ∀ j, (pieces L T j).State) :
    partRightTerm D hD m T u u' t =
      (cubeSign (D.partOrder hD (pieces L T)) (cubeJoin u) (cubeJoin t) *
          entrySign T (L.numNegative + L'.numNegative) t) •
        if tailState T t = tailState T u' then
          partCoreHom D hD T u u' (L.cubeEdgeMap (headState T u) (headState T t) ≫
            m (headState T t) (headState T u'))
        else 0 :=
  congrArg _ (partMap_comp_actFamily D hD m T u t u')

/-! #### The two sides between the composed smoothings -/

/-- The terms of the states that differ from `u'` at a crossing in the hole `0` add up to the
morphism composed from the entries of `m` followed by the differential of `L'`. -/
theorem sum_partLeftTerm_updateHead (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T u') :
    ∑ c, (if headState T u' c = true then
        partLeftTerm D hD m T u u' (updateHead T u' (Function.update (headState T u') c false))
      else 0) =
      entrySign T (L.numNegative + L'.numNegative) u •
        partCoreHom D hD T u u' (∑ b', m (headState T u) b' ≫
          cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u')) := by
  have h1 : ∑ b', m (headState T u) b' ≫
        cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u') =
      ∑ c, if headState T u' c = true then
        cubeSign inferInstance (Function.update (headState T u') c false) (headState T u') •
          (m (headState T u) (Function.update (headState T u') c false) ≫
            L'.cubeEdgeMap (Function.update (headState T u') c false) (headState T u'))
      else 0 := by
    rw [← sum_isCubeEdge_pred (headState T u') (fun b' =>
      cubeSign inferInstance b' (headState T u') •
        (m (headState T u) b' ≫ L'.cubeEdgeMap b' (headState T u')))]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : IsCubeEdge b' (headState T u')
    · rw [cubeEdge_eq _ _ hb, if_pos hb, Preadditive.comp_zsmul]
    · rw [cubeEdge_eq_zero _ _ hb, if_neg hb, Limits.comp_zero]
  rw [h1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : headState T u' c = true
  · rw [if_pos hc, if_pos hc, partLeftTerm_eq, headState_updateHead, tailState_updateHead, if_pos h,
      map_zsmul, smul_smul]
    have hy : headState T (updateHead T u' (Function.update (headState T u') c false)) c =
        false := by
      rw [headState_updateHead, Function.update_self]
    have hs := cubeSign_partOrder_updateHead D hD T _ c hy
    rw [headState_updateHead, updateHead_updateHead, update_update_of_eq _ c true false hc,
      updateHead_headState] at hs
    rw [hs]
  · rw [if_neg hc, if_neg hc, map_zero, smul_zero]

/-- The terms of the states that differ from `u` at a crossing in the hole `0` add up to the
morphism composed from the differential of `L` followed by the entries of `m`. -/
theorem sum_partRightTerm_updateHead (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T u') :
    ∑ c, (if headState T u c = false then
        partRightTerm D hD m T u u' (updateHead T u (Function.update (headState T u) c true))
      else 0) =
      entrySign T (L.numNegative + L'.numNegative) u •
        partCoreHom D hD T u u' (∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
          m b (headState T u')) := by
  have h1 : ∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
        m b (headState T u') =
      ∑ c, if headState T u c = false then
        cubeSign inferInstance (headState T u) (Function.update (headState T u) c true) •
          (L.cubeEdgeMap (headState T u) (Function.update (headState T u) c true) ≫
            m (Function.update (headState T u) c true) (headState T u'))
      else 0 := by
    rw [← sum_isCubeEdge_succ (headState T u) (fun b =>
      cubeSign inferInstance (headState T u) b •
        (L.cubeEdgeMap (headState T u) b ≫ m b (headState T u')))]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : IsCubeEdge (headState T u) b
    · rw [cubeEdge_eq _ _ hb, if_pos hb, Preadditive.zsmul_comp]
    · rw [cubeEdge_eq_zero _ _ hb, if_neg hb, Limits.zero_comp]
  rw [h1, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : headState T u c = false
  · rw [if_pos hc, if_pos hc, partRightTerm_eq, headState_updateHead, tailState_updateHead,
      if_pos h, map_zsmul, smul_smul, entrySign_updateHead,
      cubeSign_partOrder_updateHead D hD T u c hc,
      mul_comm]
  · rw [if_neg hc, if_neg hc, map_zero, smul_zero]

/-- The terms of the two sides that change a crossing in the hole `0` have the same sum: there
the entries `m` commute with the differentials. -/
theorem sum_partLeftTerm_updateHead_eq (hm : IsChainMap L L' m) (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) :
    ∑ c, (if headState T u' c = true then
        partLeftTerm D hD m T u u' (updateHead T u' (Function.update (headState T u') c false))
      else 0) =
      ∑ c, (if headState T u c = false then
        partRightTerm D hD m T u u' (updateHead T u (Function.update (headState T u) c true))
      else 0) := by
  by_cases h : tailState T u = tailState T u'
  · rw [sum_partLeftTerm_updateHead D hD m T u u' h, sum_partRightTerm_updateHead D hD m T u u' h]
    rw [sum_cubeHeight_pieces T u', sum_cubeHeight_pieces T u, h] at hh
    refine congrArg _ (congrArg _ ?_)
    have hh' := congrArg (Nat.cast : ℕ → ℤ) hh
    push_cast at hh'
    refine hm ((cubeHeight (headState T u) : ℤ) - L.numNegative) (headState T u) ?_
      (headState T u') ?_
    · rw [cubeLayer, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by ring⟩
    · rw [cubeLayer, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by linarith⟩
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro c _
      rw [partRightTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]
    · intro c _
      rw [partLeftTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]

/-- The terms of the two sides that change a given crossing outside the hole `0` agree. -/
theorem partLeftTerm_updateTail_eq (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) (l : Fin d) (c : (T l).Crossing) :
    (if tailState T u' l c = true then
        partLeftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) =
      if tailState T u l c = false then
        partRightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0 := by
  have hO : L.HasComposedArcs := fun s q => L.planar.smoothing_pair _ q
  have hO' : L'.HasComposedArcs := fun s q => L'.planar.smoothing_pair _ q
  have key := update_false_iff_update_true (tailState T u) (tailState T u') l c
  have eL : partLeftTerm D hD m T u u'
        (updateTail T u' l (Function.update (tailState T u' l) c false)) =
      (entrySign T (L.numNegative + L'.numNegative) u *
        cubeSign (D.partOrder hD (pieces L' T))
          (cubeJoin (updateTail T u' l (Function.update (tailState T u' l) c false)))
          (cubeJoin u')) •
        if tailState T u =
            Function.update (tailState T u') l (Function.update (tailState T u' l) c false) then
          partCoreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [partLeftTerm_eq, tailState_updateTail, headState_updateTail, L'.cubeEdgeMap_self hO',
      Category.comp_id]
  have eR : partRightTerm D hD m T u u'
        (updateTail T u l (Function.update (tailState T u l) c true)) =
      (cubeSign (D.partOrder hD (pieces L T)) (cubeJoin u)
          (cubeJoin (updateTail T u l (Function.update (tailState T u l) c true))) *
        entrySign T (L.numNegative + L'.numNegative)
          (updateTail T u l (Function.update (tailState T u l) c true))) •
        if Function.update (tailState T u) l (Function.update (tailState T u l) c true) =
            tailState T u' then
          partCoreHom D hD T u u' (m (headState T u) (headState T u')) else 0 := by
    rw [partRightTerm_eq, tailState_updateTail, headState_updateTail, L.cubeEdgeMap_self hO,
      Category.id_comp]
  by_cases hA : tailState T u' l c = true ∧ tailState T u =
      Function.update (tailState T u') l (Function.update (tailState T u' l) c false)
  · have hB := key.1 hA
    rw [if_pos hA.1, if_pos hB.1, eL, eR, if_pos hA.2, if_pos hB.2]
    congr 1
    have hsR := cubeSign_partOrder_updateTail D hD T u l c hB.1
    have htail : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) = tailState T u := by
      rw [tailState_updateTail]
      exact hA.2.symm
    have hc' : tailState T (updateTail T u' l
        (Function.update (tailState T u' l) c false)) l c = false := by
      rw [htail]
      exact hB.1
    have hsL := cubeSign_partOrder_updateTail D hD T _ l c hc'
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
          (-1) ^ (L.numNegative + L'.numNegative) := by
      rw [← pow_add]
      have e : cubeHeight (headState T u) +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            (L.numNegative + L'.numNegative) =
          cubeHeight (headState T u') +
            ∑ l₂ ∈ Finset.univ.filter (· < l), cubeHeight (tailState T u l₂) +
            2 * L.numNegative := by
        omega
      rw [e, pow_add _ _ (2 * L.numNegative), pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hsL, hsR, hsgn, hpar]
    ring
  · have zL : (if tailState T u' l c = true then
          partLeftTerm D hD m T u u'
            (updateTail T u' l (Function.update (tailState T u' l) c false))
        else 0) = 0 := by
      by_cases h1 : tailState T u' l c = true
      · rw [if_pos h1, eL, if_neg (fun h2 => hA ⟨h1, h2⟩), smul_zero]
      · rw [if_neg h1]
    have zR : (if tailState T u l c = false then
          partRightTerm D hD m T u u'
            (updateTail T u l (Function.update (tailState T u l) c true))
        else 0) = 0 := by
      by_cases h1 : tailState T u l c = false
      · rw [if_pos h1, eR, if_neg (fun h2 => hA (key.2 ⟨h1, h2⟩)), smul_zero]
      · rw [if_neg h1]
    rw [zL, zR]

/-- Between the smoothings composed from the smoothings of the pieces, the entries followed by
the differential and the differential followed by the entries have the same sum. -/
theorem sum_partLeftTerm_eq_sum_partRightTerm (hm : IsChainMap L L' m)
    (u : ∀ j, (pieces L T j).State) (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative =
      ∑ j, cubeHeight (u j) + 1 + L'.numNegative) :
    ∑ t', (if IsCubeEdge (cubeJoin t') (cubeJoin u') then partLeftTerm D hD m T u u' t' else 0) =
      ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then partRightTerm D hD m T u u' t else 0) := by
  rw [sum_isCubeEdge_pieces_pred T u' (partLeftTerm D hD m T u u'),
    sum_isCubeEdge_pieces_succ T u (partRightTerm D hD m T u u')]
  exact congrArg₂ (· + ·) (sum_partLeftTerm_updateHead_eq D hD m T hm u u' hh)
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ =>
      partLeftTerm_updateTail_eq D hD m T u u' hh l c)

/-! #### The entries and the differentials -/

variable
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- An entry of `wireEntry`: the morphism composed from the entry in the hole `0`, between the
isomorphisms along `SameClosedCurve`, with its sign. -/
theorem wireEntry_eq (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State) :
    wireEntry D hD m T ν ν' a a' =
      entrySign T (L.numNegative + L'.numNegative) (D.partState (pieces L T) a) •
        ((D.sameClosedCurveIso hD (pieces L T) ν a).hom ≫
          D.coblMap hD (actFamily m T (D.partState (pieces L T) a)
            (D.partState (pieces L' T) a')) ≫
          (D.sameClosedCurveIso hD (pieces L' T) ν' a').inv) :=
  rfl

/-- An entry followed by a signed edge map of the cube of the second composite diagram, between
the smoothings composed from the smoothings of the pieces. -/
theorem wireEntry_comp_cubeEdge (a : (D.wireAct hD (pieces L T)).State)
    (b' a' : (D.wireAct hD (pieces L' T)).State) :
    wireEntry D hD m T ν ν' a b' ≫
        cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' =
      (D.sameClosedCurveIso hD (pieces L T) ν a).hom ≫
        (if IsCubeEdge (cubeJoin (D.partState (pieces L' T) b'))
            (cubeJoin (D.partState (pieces L' T) a')) then
          partLeftTerm D hD m T (D.partState (pieces L T) a) (D.partState (pieces L' T) a')
            (D.partState (pieces L' T) b')
        else 0) ≫
        (D.sameClosedCurveIso hD (pieces L' T) ν' a').inv := by
  by_cases h : IsCubeEdge b' a'
  · rw [cubeEdge_eq _ _ h, if_pos ((D.isCubeEdge_iff_partState hD (pieces L' T) b' a').1 h),
      wireEntry_eq D hD m T, D.cubeSign_eq_partState hD (pieces L' T) b' a']
    refine (zsmul_comp_zsmul_of_comm _ _ _ _ _ _ _ _
      (D.sameClosedCurveIso_inv_comp_cubeEdgeMap hD (pieces L' T) ν'
        b' a')).trans ?_
    rw [← D.coblMap_comp hD]
    rfl
  · rw [cubeEdge_eq_zero _ _ h,
      if_neg (fun h' => h ((D.isCubeEdge_iff_partState hD (pieces L' T) b' a').2 h')),
      Limits.comp_zero, Limits.zero_comp, Limits.comp_zero]

/-- A signed edge map of the cube of the first composite diagram followed by an entry, between
the smoothings composed from the smoothings of the pieces. -/
theorem cubeEdge_comp_wireEntry (a b : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State) :
    cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
        wireEntry D hD m T ν ν' b a' =
      (D.sameClosedCurveIso hD (pieces L T) ν a).hom ≫
        (if IsCubeEdge (cubeJoin (D.partState (pieces L T) a))
            (cubeJoin (D.partState (pieces L T) b)) then
          partRightTerm D hD m T (D.partState (pieces L T) a) (D.partState (pieces L' T) a')
            (D.partState (pieces L T) b)
        else 0) ≫
        (D.sameClosedCurveIso hD (pieces L' T) ν' a').inv := by
  by_cases h : IsCubeEdge a b
  · rw [cubeEdge_eq _ _ h, if_pos ((D.isCubeEdge_iff_partState hD (pieces L T) a b).1 h),
      wireEntry_eq D hD m T, D.cubeSign_eq_partState hD (pieces L T) a b]
    refine (zsmul_comp_zsmul_of_comm' _ _ _ _ _ _ _ _
      (D.cubeEdgeMap_comp_sameClosedCurveIso_hom hD (pieces L T) ν
        a b)).trans ?_
    rw [← D.coblMap_comp hD]
    rfl
  · rw [cubeEdge_eq_zero _ _ h,
      if_neg (fun h' => h ((D.isCubeEdge_iff_partState hD (pieces L T) a b).2 h')),
      Limits.zero_comp, Limits.zero_comp, Limits.comp_zero]

/-- The entries commute with the differentials, between two states of which the second is one
degree higher. -/
theorem sum_wireEntry_comp_cubeEdge (hm : IsChainMap L L' m)
    (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (hh : cubeHeight a' + L.numNegative = cubeHeight a + 1 + L'.numNegative) :
    ∑ b', wireEntry D hD m T ν ν' a b' ≫
        cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' =
      ∑ b, cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
        wireEntry D hD m T ν ν' b a' := by
  rw [Finset.sum_congr rfl fun b' _ => wireEntry_comp_cubeEdge D hD m T ν ν' a b' a',
    Finset.sum_congr rfl fun b _ => cubeEdge_comp_wireEntry D hD m T ν ν' a b a',
    ← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp]
  rw [D.cubeHeight_eq_sum_partState, D.cubeHeight_eq_sum_partState] at hh
  have h := sum_partLeftTerm_eq_sum_partRightTerm D hD m T hm (D.partState (pieces L T) a)
    (D.partState (pieces L' T) a') hh
  rw [← D.sum_partState hD (pieces L' T), ← D.sum_partState hD (pieces L T)] at h
  exact congrArg _ (congrArg (· ≫ _) h)

include hO in
/-- If the entries `m` between the smoothings of `L` and `L'` commute with the differentials,
so do the entries that `D` induces between the composite diagrams. -/
theorem isChainMap_wireEntry (hm : IsChainMap L L' m) :
    IsChainMap (D.wireActOriented hD hO (withActive L T))
      (D.wireActOriented hD hO (withActive L' T)) (wireEntry D hD m T ν ν') := by
  intro j a ha a' ha'
  have n1 : (D.wireActOriented hD hO (withActive L T)).numNegative =
      L.numNegative + ∑ l, (T l).numNegative :=
    (D.numNegative_wireActOriented hD hO (withActive L T)).trans
      (Fin.sum_univ_succ (fun i => (withActive L T i).numNegative))
  have n2 : (D.wireActOriented hD hO (withActive L' T)).numNegative =
      L'.numNegative + ∑ l, (T l).numNegative :=
    (D.numNegative_wireActOriented hD hO (withActive L' T)).trans
      (Fin.sum_univ_succ (fun i => (withActive L' T i).numNegative))
  have h1 : ((cubeHeight (ι := (D.wireAct hD (pieces L T)).Crossing) a : ℕ) : ℤ) =
      j + (D.wireActOriented hD hO (withActive L T)).numNegative := (Finset.mem_filter.1 ha).2
  have h2 : ((cubeHeight (ι := (D.wireAct hD (pieces L' T)).Crossing) a' : ℕ) : ℤ) =
      j + 1 + (D.wireActOriented hD hO (withActive L' T)).numNegative := (Finset.mem_filter.1 ha').2
  rw [n1] at h1
  rw [n2] at h2
  push_cast at h1 h2
  refine sum_wireEntry_comp_cubeEdge D hD m T ν ν' hm a a' ?_
  omega

end Act

end BarNatan
