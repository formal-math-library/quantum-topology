/-
The morphism that a planar arc diagram with ends induces from a morphism in its hole `0`: chain
maps go to chain maps, identities to identities, and composites to composites.
-/
import Canon.Lemmas.BarNatan.ActEntryComp
import Canon.Lemmas.BarNatan.Ends.ChainMap

/-!
# The morphism induced by a planar arc diagram with ends

Facts about `BarNatan.OrientedPlanarArcCode.tangleActEntry`, the entries of the morphism
`D(Ψ, I, …, I)` between the brackets of two composite tangle diagrams.

## Main results

* `BarNatan.OrientedPlanarArcCode.isChainMap_tangleActEntry`: entries that commute with the
  differentials induce entries that commute with the differentials.
* `BarNatan.OrientedPlanarArcCode.tangleActEntry_eq_zero_of_ne`: an entry between states that
  differ outside the hole `0` is zero.
* `BarNatan.OrientedPlanarArcCode.tangleActEntry_zero`: zero entries induce zero entries.
* `BarNatan.OrientedPlanarArcCode.tangleActEntry_cubeDelta`: the identity induces the identity.
* `BarNatan.OrientedPlanarArcCode.sum_tangleActEntry_comp_tangleActEntry`: the morphism induced by
  a planar arc diagram respects composition.
-/

open CategoryTheory

namespace BarNatan

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A morphism induces a morphism: if the entries `f` between the smoothings of `L` and of `L'`
commute with the differentials of the two brackets, then the entries that `D` induces commute
with the differentials of the brackets of the two composite diagrams. -/
theorem isChainMap_tangleActEntry (hf : IsChainMap L L' f) :
    IsChainMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
      (D.tangleActEntry f T J ν hJ J' ν' hJ') := by
  have h := isChainMap_wireEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1
    D.oriented f T ν ν' hf
  have h' : D.tangleActEntry f T J ν hJ J' ν' hJ' =
      wireEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 f T ν ν' :=
    funext fun a => funext fun a' => D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a'
  rw [h']
  exact h

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The entry that `D` induces between two states that differ at a crossing outside the hole
`0` is zero: the morphism is the identity in the other holes. -/
theorem tangleActEntry_eq_zero_of_ne {j : Fin d}
    (h : pieceState (withActive L T) a j.succ ≠ pieceState (withActive L' T) a' j.succ) :
    D.tangleActEntry f T J ν hJ J' ν' hJ' a a' = 0 := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  refine (D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a').trans ?_
  have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
      (actFamily f T
        (pieceState (withActive L T) a)
        (pieceState (withActive L' T) a')) = 0 := by
    refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ j.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T j).smoothing v))
      (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ) = 0
    exact cubeDelta_of_ne _ h
  exact zsmul_comp_comp_eq_zero _ _ _ h0

/-- Zero entries induce zero entries. -/
theorem tangleActEntry_zero :
    D.tangleActEntry (fun (b : L.State) (b' : L'.State) =>
      (0 : Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))) T J ν hJ J' ν' hJ' a a' = 0 := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  refine (D.tangleActEntry_eq _ T J ν hJ J' ν' hJ' a a').trans ?_
  have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
      (actFamily (fun (b : L.State) (b' : L'.State) =>
          (0 : Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))) T
        (pieceState (withActive L T) a)
        (pieceState (withActive L' T) a')) = 0 := by
    refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ 0 ?_
    show (0 : Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
      Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) = 0
    rfl
  exact zsmul_comp_comp_eq_zero _ _ _ h0

/-- The identity induces the identity: the entries that `D` induces from the identity of the
bracket of `L` are those of the identity of the bracket of the composite diagram. -/
theorem tangleActEntry_cubeDelta (a a' : (D.composite (withActive L T) J ν hJ).State) :
    D.tangleActEntry (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T J ν hJ J ν
        hJ a a' =
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a a' := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  by_cases h : a = a'
  · subst h
    refine Eq.trans ?_ (cubeDelta_self
      (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a).symm
    refine (D.tangleActEntry_eq _ T J ν hJ J ν hJ a a).trans ?_
    have hs : entrySign T (L.numNegative + L.numNegative) (pieceState (withActive L T) a) = 1 :=
      Even.neg_one_pow (Even.mul_right (Even.add_self L.numNegative) _)
    have hf : actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
        (pieceState (withActive L T) a) (pieceState (withActive L T) a) = fun j => 𝟙 _ := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact cubeDelta_self (fun u => Cob3l.of (L.smoothing u)) (pieceState (withActive L T) a 0)
      · exact cubeDelta_self (fun u => Cob3l.of ((T l).smoothing u))
          (pieceState (withActive L T) a l.succ)
    have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
        (actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
          (pieceState (withActive L T) a) (pieceState (withActive L T) a)) = 𝟙 _ :=
      (congrArg (D.toPlanarArcCode.toArcDiagram.coblMap hD) hf).trans
        (D.toPlanarArcCode.toArcDiagram.coblMap_id hD _)
    exact zsmul_hom_comp_inv_eq_id
      (D.toPlanarArcCode.toArcDiagram.sameClosedCurveIso hD (pieces L T) ν a) hs h0
  · refine Eq.trans ?_ (cubeDelta_of_ne
      (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) h).symm
    obtain ⟨j, hj⟩ : ∃ j, pieceState (withActive L T) a j ≠ pieceState (withActive L T) a' j := by
      by_contra hne
      exact h ((D.toPlanarArcCode.toArcDiagram.partStateEquiv hD (pieces L T)).injective
        (funext fun j => not_not.1 (not_exists.1 hne j)))
    revert hj
    refine Fin.cases (fun hj => ?_) (fun l hj => ?_) j
    · refine (D.tangleActEntry_eq _ T J ν hJ J ν hJ a a').trans ?_
      have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
          (actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
            (pieceState (withActive L T) a) (pieceState (withActive L T) a')) = 0 := by
        refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ 0 ?_
        show cubeDelta (fun u => Cob3l.of (L.smoothing u)) (pieceState (withActive L T) a 0)
          (pieceState (withActive L T) a' 0) = 0
        exact cubeDelta_of_ne _ hj
      exact zsmul_comp_comp_eq_zero _ _ _ h0
    · exact D.tangleActEntry_eq_zero_of_ne _ T J ν hJ J ν hJ a a' hj

end OrientedPlanarArcCode

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hD : D.IsDrawable)
  {L L' L'' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (m' : ∀ (b' : L'.State) (b'' : L''.State),
    Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L''.smoothing b''))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The morphism that the arc diagram composes from a morphism in the hole `0` and, in every
other hole, from the identity if the two states agree there and from zero if not, as an
additive map of the morphism in the hole `0`. -/
noncomputable def partDeltaHom (u : ∀ j, (pieces L T j).State) (u'' : ∀ j, (pieces L'' T j).State) :
    (Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L''.smoothing (headState T u''))) →+
      (Cob3l.of (D.smoothing fun j => (Cob3l.of ((pieces L T j).smoothing (u j))).smoothing) ⟶
        Cob3l.of (D.smoothing fun j =>
          (Cob3l.of ((pieces L'' T j).smoothing (u'' j))).smoothing)) where
  toFun f := D.coblMap hD (deltaFamily T u u'' f)
  map_zero' :=
    (congrArg (D.coblMap hD) (deltaFamily_eq_update T u u'' 0)).trans
      ((D.isSlotAdditive_coblOp hD).map_update_zero (deltaFamily T u u'' 0) 0)
  map_add' f g :=
    (congrArg (D.coblMap hD) (deltaFamily_eq_update T u u'' (f + g))).trans
      (((D.isSlotAdditive_coblOp hD) _ _ (deltaFamily T u u'' 0) 0 f g).trans
        (congrArg₂ (· + ·) (congrArg (D.coblMap hD) (deltaFamily_eq_update T u u'' f)).symm
          (congrArg (D.coblMap hD) (deltaFamily_eq_update T u u'' g)).symm))

/-- The morphism composed from the entries `f` is the additive map `partDeltaHom` at the entry of
`f` in the hole `0`. -/
theorem partMap_actFamily_eq_partDeltaHom (u : ∀ j, (pieces L T j).State)
    (u'' : ∀ j, (pieces L'' T j).State)
    (f : ∀ (b : L.State) (b'' : L''.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L''.smoothing b'')) :
    D.coblMap hD (actFamily f T u u'') =
      partDeltaHom D hD T u u'' (f (headState T u) (headState T u'')) :=
  rfl

/-- The morphism composed from a sum of entries in the hole `0` is the sum of the morphisms
composed from the entries. -/
theorem partMap_actFamily_sum {α : Type*} (t : Finset α) (u : ∀ j, (pieces L T j).State)
    (u'' : ∀ j, (pieces L'' T j).State)
    (f : α → ∀ (b : L.State) (b'' : L''.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L''.smoothing b'')) :
    D.coblMap hD (actFamily (fun b b'' => ∑ y ∈ t, f y b b'') T u u'') =
      ∑ y ∈ t, D.coblMap hD (actFamily (f y) T u u'') := by
  rw [partMap_actFamily_eq_partDeltaHom, map_sum]
  rfl

/-- The morphisms composed from the entries of two matrices, one after the other: the states in
the middle have to agree with the first ones outside the hole `0`, and then the composite is
composed from the composite of the two entries in the hole `0`. -/
theorem partMap_actFamily_comp_actFamily (u : ∀ j, (pieces L T j).State)
    (t' : ∀ j, (pieces L' T j).State) (u'' : ∀ j, (pieces L'' T j).State) :
    D.coblMap hD (actFamily m T u t') ≫ D.coblMap hD (actFamily m' T t' u'') =
      if tailState T u = tailState T t' then
        D.coblMap hD (actFamily (fun b b'' => m b (headState T t') ≫ m' (headState T t') b'')
          T u u'')
      else 0 := by
  rw [← D.coblMap_comp hD]
  by_cases h : tailState T u = tailState T t'
  · rw [if_pos h]
    refine congrArg (D.coblMap hD) (funext fun j => ?_)
    refine Fin.cases ?_ (fun l => ?_) j
    · rfl
    · exact cubeDelta_comp_of_eq (fun v => Cob3l.of ((T l).smoothing v)) (congrFun h l)
        (fun r => cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) r (tailState T u'' l))
  · rw [if_neg h]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T u l)
      (tailState T t' l) ≫ cubeDelta (fun v => Cob3l.of ((T l).smoothing v))
        (tailState T t' l) (tailState T u'' l) = 0
    rw [cubeDelta_of_ne _ hl, Limits.zero_comp]

variable
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)
  (ν'' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L'' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L'' T j).arcs)

/-- An entry induced from `m` followed by an entry induced from `m'`: zero unless the state in
the middle agrees with the first one outside the hole `0`, and then the entry induced from the
composite of the two entries in the hole `0`, without its sign. -/
theorem wireEntry_comp_wireEntry (a : (D.wireAct hD (pieces L T)).State)
    (b' : (D.wireAct hD (pieces L' T)).State) (a'' : (D.wireAct hD (pieces L'' T)).State) :
    wireEntry D hD m T ν ν' a b' ≫ wireEntry D hD m' T ν' ν'' b' a'' =
      if tailState T (D.partState (pieces L T) a) =
          tailState T (D.partState (pieces L' T) b') then
        entrySign T (L.numNegative + L''.numNegative) (D.partState (pieces L T) a) •
          ((D.sameClosedCurveIso hD (pieces L T) ν a).hom ≫
            D.coblMap hD (actFamily
              (fun b b'' => m b (headState T (D.partState (pieces L' T) b')) ≫
                m' (headState T (D.partState (pieces L' T) b')) b'') T
              (D.partState (pieces L T) a) (D.partState (pieces L'' T) a'')) ≫
            (D.sameClosedCurveIso hD (pieces L'' T) ν'' a'').inv)
      else 0 := by
  rw [wireEntry_eq D hD m T, wireEntry_eq D hD m' T]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    Iso.inv_hom_id_assoc, smul_smul]
  rw [← Category.assoc (D.coblMap hD _) (D.coblMap hD _),
    partMap_actFamily_comp_actFamily D hD m m' T]
  by_cases h : tailState T (D.partState (pieces L T) a) =
      tailState T (D.partState (pieces L' T) b')
  · rw [if_pos h, if_pos h, entrySign_congr T _ _ _ h, mul_comm,
      entrySign_mul_entrySign T L.numNegative L'.numNegative L''.numNegative]
  · rw [if_neg h, if_neg h, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- **The entries induced by an arc diagram respect composition**: the matrix product of the
entries induced from `m` and of the entries induced from `m'` has the entries induced from the
matrix product of `m` and `m'`. -/
theorem sum_wireEntry_comp_wireEntry (a : (D.wireAct hD (pieces L T)).State)
    (a'' : (D.wireAct hD (pieces L'' T)).State) :
    ∑ b', wireEntry D hD m T ν ν' a b' ≫ wireEntry D hD m' T ν' ν'' b' a'' =
      wireEntry D hD (fun b b'' => ∑ y, m b y ≫ m' y b'') T ν ν'' a a'' := by
  rw [Finset.sum_congr rfl fun b' _ => wireEntry_comp_wireEntry D hD m m' T ν ν' ν'' a b' a'',
    D.sum_partState hD (pieces L' T) (fun t' =>
      if tailState T (D.partState (pieces L T) a) = tailState T t' then
        entrySign T (L.numNegative + L''.numNegative) (D.partState (pieces L T) a) •
          ((D.sameClosedCurveIso hD (pieces L T) ν a).hom ≫
            D.coblMap hD (actFamily
              (fun b b'' => m b (headState T t') ≫ m' (headState T t') b'') T
              (D.partState (pieces L T) a) (D.partState (pieces L'' T) a'')) ≫
            (D.sameClosedCurveIso hD (pieces L'' T) ν'' a'').inv)
      else 0),
    ← Equiv.sum_comp (headTailEquiv T L').symm, Fintype.sum_prod_type]
  simp only [headTailEquiv]
  rw [wireEntry_eq D hD _ T, partMap_actFamily_sum D hD T Finset.univ,
    Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_ite_eq Finset.univ (tailState T (D.partState (pieces L T) a)) _ |>.trans
    (if_pos (Finset.mem_univ _))

end Act

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' L'' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (g : ∀ (b' : L'.State) (b'' : L''.State),
    Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L''.smoothing b''))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {m'' : ℕ} (J'' : D.PieceRegion (withActive L'' T) → Fin m'')
  (ν'' : Fin (Fintype.card (D.SeamLoop (withActive L'' T))) ≃ D.SeamLoop (withActive L'' T))
  (hJ'' : D.IsRegionGluing (withActive L'' T) J'')

/-- **The morphism induced by a planar arc diagram respects composition**,
`D(Ψ, I, …, I) D(Φ, I, …, I) = D(Ψ Φ, I, …, I)`: the matrix product of the entries that `D`
induces from the entries `f` between the smoothings of `L` and `L'` and from the entries `g`
between the smoothings of `L'` and `L''` has the entries that `D` induces from the matrix
product of `f` and `g`. -/
theorem sum_tangleActEntry_comp_tangleActEntry (a : (D.composite (withActive L T) J ν hJ).State)
    (a'' : (D.composite (withActive L'' T) J'' ν'' hJ'').State) :
    ∑ b', D.tangleActEntry f T J ν hJ J' ν' hJ' a b' ≫
        D.tangleActEntry g T J' ν' hJ' J'' ν'' hJ'' b' a'' =
      D.tangleActEntry (fun b b'' => ∑ y, f b y ≫ g y b'') T J ν hJ J'' ν'' hJ'' a a'' := by
  rw [D.tangleActEntry_eq _ T J ν hJ J'' ν'' hJ'' a a'',
    ← sum_wireEntry_comp_wireEntry D.toPlanarArcCode.toArcDiagram
      D.toPlanarArcCode.isRegions.1 f g T ν ν' ν'' a a'']
  exact Finset.sum_congr rfl fun b' _ => congrArg₂ (· ≫ ·)
    (D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a b')
    (D.tangleActEntry_eq g T J' ν' hJ' J'' ν'' hJ'' b' a'')

end OrientedPlanarArcCode

end BarNatan
