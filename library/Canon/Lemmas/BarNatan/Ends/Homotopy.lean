/-
The morphism that a planar arc diagram with ends induces from a homotopy equivalence in its hole `0`
is a homotopy equivalence.
-/
import Canon.Lemmas.BarNatan.ActEntryEquiv
import Canon.Lemmas.BarNatan.Ends.Degree

/-!
# The morphism induced by a planar arc diagram with ends from a homotopy equivalence

A planar arc diagram `D` with ends and tangle diagrams in its holes except the hole `0` induce a
morphism `D(Ψ, I, …, I)` from every morphism `Ψ` in the hole `0`.  If `Ψ` is a homotopy equivalence,
then so is the induced morphism, and the homotopies are the induced ones.  For diagrams without ends
this is done in `Canon.Lemmas.BarNatan.ActEntryEquiv`.

## Main results

* `BarNatan.sum_wireEntry_comp_cubeEdge_add`: the entries induced from a homotopy.
* `BarNatan.OrientedPlanarArcCode.tangleActCubeEquivData`: the entries of a homotopy equivalence
  between the brackets of `L` and `L'` induce the entries of a homotopy equivalence between the
  brackets of the two composite tangle diagrams.
* `BarNatan.OrientedPlanarArcCode.isIso_quotient_map_bracketMap_tangleActEntry`: an isomorphism
  modulo homotopy induces an isomorphism modulo homotopy.
* `BarNatan.OrientedPlanarArcCode.quotient_map_bracketMap_tangleActEntry_comp_of_eq`: the chain maps
  induced from the two chain maps of a homotopy equivalence are inverse to each other modulo
  homotopy.
-/

open CategoryTheory

namespace BarNatan

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hD : D.IsDrawable)
  {L L' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The terms of the two sides that change a given crossing outside the hole `0` cancel,
between two states of the same degree. -/
theorem partLeftTerm_updateTail_add_partRightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative = ∑ j, cubeHeight (u j) + L'.numNegative)
    (l : Fin d) (c : (T l).Crossing) :
    (if tailState T u' l c = true then
        partLeftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) +
      (if tailState T u l c = false then
        partRightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0) = 0 := by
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
    rw [if_pos hA.1, if_pos hB.1, eL, eR, if_pos hA.2, if_pos hB.2, ← add_smul]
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
    rw [zL, zR, add_zero]

/-- Between the smoothings composed from the smoothings of the pieces and between two states of
the same degree, the entries followed by the differential plus the differential followed by the
entries: the terms that change a crossing outside the hole `0` cancel, and what remains is
composed from the same expression for the entries `m` in the hole `0`. -/
theorem sum_partLeftTerm_add_sum_partRightTerm (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (hh : ∑ j, cubeHeight (u' j) + L.numNegative = ∑ j, cubeHeight (u j) + L'.numNegative) :
    ∑ t', (if IsCubeEdge (cubeJoin t') (cubeJoin u') then partLeftTerm D hD m T u u' t' else 0) +
        ∑ t, (if IsCubeEdge (cubeJoin u) (cubeJoin t) then partRightTerm D hD m T u u' t else 0) =
      if tailState T u = tailState T u' then
        entrySign T (L.numNegative + L'.numNegative) u •
          partCoreHom D hD T u u'
            (∑ b', m (headState T u) b' ≫
                cubeEdge L'.cubeEdgeMap inferInstance b' (headState T u') +
              ∑ b, cubeEdge L.cubeEdgeMap inferInstance (headState T u) b ≫
                m b (headState T u'))
      else 0 := by
  rw [sum_isCubeEdge_pieces_pred T u' (partLeftTerm D hD m T u u'),
    sum_isCubeEdge_pieces_succ T u (partRightTerm D hD m T u u')]
  have htail : (∑ l, ∑ c, if tailState T u' l c = true then
        partLeftTerm D hD m T u u' (updateTail T u' l (Function.update (tailState T u' l) c false))
      else 0) +
      (∑ l, ∑ c, if tailState T u l c = false then
        partRightTerm D hD m T u u' (updateTail T u l (Function.update (tailState T u l) c true))
      else 0) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun c _ =>
      partLeftTerm_updateTail_add_partRightTerm D hD m T u u' hh l c
  rw [add_add_add_comm, htail, add_zero]
  by_cases h : tailState T u = tailState T u'
  · rw [if_pos h, sum_partLeftTerm_updateHead D hD m T u u' h,
      sum_partRightTerm_updateHead D hD m T u u' h, ← smul_add, ← map_add]
  · rw [if_neg h, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro c _
      rw [partRightTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]
    · intro c _
      rw [partLeftTerm_eq, tailState_updateHead, if_neg h, smul_zero, ite_self]

/-- Between two families of states that agree outside the hole `0`, the morphism composed from
a morphism in the hole `0` and the maps of the cubes of the other pieces is the morphism
composed from it and the identities. -/
theorem partCoreHom_eq_partDeltaHom (u : ∀ j, (pieces L T j).State)
    (u' : ∀ j, (pieces L' T j).State)
    (h : tailState T u = tailState T u')
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L'.smoothing (headState T u'))) :
    partCoreHom D hD T u u' f = partDeltaHom D hD T u u' f := by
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
theorem wireEntry_congr
    {m₂ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')}
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State)
    (h : m (headState T (D.partState (pieces L T) a))
        (headState T (D.partState (pieces L' T) a')) =
      m₂ (headState T (D.partState (pieces L T) a))
        (headState T (D.partState (pieces L' T) a'))) :
    wireEntry D hD m T ν ν' a a' = wireEntry D hD m₂ T ν ν' a a' := by
  rw [wireEntry_eq D hD m T, wireEntry_eq D hD m₂ T, partMap_actFamily_eq_partDeltaHom,
    partMap_actFamily_eq_partDeltaHom, h]

/-- An entry induced from an entry zero in the hole `0` is zero. -/
theorem wireEntry_eq_zero (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (h : m (headState T (D.partState (pieces L T) a))
      (headState T (D.partState (pieces L' T) a')) = 0) :
    wireEntry D hD m T ν ν' a a' = 0 := by
  rw [wireEntry_eq D hD m T, partMap_actFamily_eq_partDeltaHom, h, map_zero, Limits.zero_comp,
    Limits.comp_zero, smul_zero]

/-- An entry induced by the arc diagram between two states that differ outside the hole `0` is
zero. -/
theorem wireEntry_eq_zero_of_ne (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (h : tailState T (D.partState (pieces L T) a) ≠
      tailState T (D.partState (pieces L' T) a')) :
    wireEntry D hD m T ν ν' a a' = 0 := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h
  have h0 : D.coblMap hD (actFamily m T (D.partState (pieces L T) a)
      (D.partState (pieces L' T) a')) = 0 := by
    refine (D.isSlotAdditive_coblOp hD).map_eq_zero _ l.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T l).smoothing v))
      (tailState T (D.partState (pieces L T) a) l)
      (tailState T (D.partState (pieces L' T) a') l) = 0
    exact cubeDelta_of_ne _ hl
  rw [wireEntry_eq D hD m T, h0, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- The entries induced by the arc diagram are additive in the entries in the hole `0`. -/
theorem wireEntry_add
    (m₂ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State) :
    wireEntry D hD (fun b b' => m b b' + m₂ b b') T ν ν' a a' =
      wireEntry D hD m T ν ν' a a' + wireEntry D hD m₂ T ν ν' a a' := by
  rw [wireEntry_eq D hD m T, wireEntry_eq D hD m₂ T, wireEntry_eq D hD _ T,
    partMap_actFamily_eq_partDeltaHom, partMap_actFamily_eq_partDeltaHom,
    partMap_actFamily_eq_partDeltaHom,
    map_add, Preadditive.add_comp, Preadditive.comp_add, smul_add]

/-- **The entries induced by an arc diagram, applied to a homotopy.**  Between two states of
the same degree, the induced entries followed by the differential, plus the differential
followed by the induced entries, are the entries induced from the entries `m` followed by the
differential plus the differential followed by `m`. -/
theorem sum_wireEntry_comp_cubeEdge_add (a : (D.wireAct hD (pieces L T)).State)
    (a' : (D.wireAct hD (pieces L' T)).State)
    (hh : cubeHeight a' + L.numNegative = cubeHeight a + L'.numNegative) :
    ∑ b', wireEntry D hD m T ν ν' a b' ≫
          cubeEdge (D.wireAct hD (pieces L' T)).cubeEdgeMap inferInstance b' a' +
        ∑ b, cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a b ≫
          wireEntry D hD m T ν ν' b a' =
      wireEntry D hD
        (fun x y => ∑ b', m x b' ≫ cubeEdge L'.cubeEdgeMap inferInstance b' y +
          ∑ b, cubeEdge L.cubeEdgeMap inferInstance x b ≫ m b y) T ν ν' a a' := by
  rw [Finset.sum_congr rfl fun b' _ => wireEntry_comp_cubeEdge D hD m T ν ν' a b' a',
    Finset.sum_congr rfl fun b _ => cubeEdge_comp_wireEntry D hD m T ν ν' a b a',
    ← Preadditive.comp_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← Preadditive.sum_comp, ← Preadditive.comp_add, ← Preadditive.add_comp]
  rw [D.cubeHeight_eq_sum_partState, D.cubeHeight_eq_sum_partState] at hh
  have h := sum_partLeftTerm_add_sum_partRightTerm D hD m T (D.partState (pieces L T) a)
    (D.partState (pieces L' T) a') hh
  rw [← D.sum_partState hD (pieces L' T), ← D.sum_partState hD (pieces L T)] at h
  rw [h]
  by_cases ht : tailState T (D.partState (pieces L T) a) =
      tailState T (D.partState (pieces L' T) a')
  · rw [if_pos ht, partCoreHom_eq_partDeltaHom D hD T _ _ ht, wireEntry_eq D hD _ T,
      partMap_actFamily_eq_partDeltaHom, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  · rw [if_neg ht, Limits.zero_comp, Limits.comp_zero,
      wireEntry_eq_zero_of_ne D hD _ T ν ν' a a' ht]

end Act

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
  (hD : D.IsDrawable)
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
  (k : ∀ (b b₂ : L.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L.smoothing b₂))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- **The entries induced by an arc diagram from a chain map with a one-sided inverse up to
homotopy.**  If the entries `f` followed by the entries `g` are the identity up to the homotopy
with the entries `k`, degree by degree, then the same holds for the entries that the arc
diagram induces from `f`, `g` and `k` between the composite diagrams.  Here `N` stands for the
number of negative crossings outside the hole `0`. -/
theorem sum_cubeLayer_wireEntry_comp_wireEntry
    (hfg : ∀ j : ℤ, ∀ s ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ u ∈ cubeLayer L.Crossing L.numNegative j,
      ∑ t ∈ cubeLayer L'.Crossing L'.numNegative j, f s t ≫ g t u =
        ∑ s', cubeEdge L.cubeEdgeMap inferInstance s s' ≫ k s' u +
          ∑ u', k s u' ≫ cubeEdge L.cubeEdgeMap inferInstance u' u +
          cubeDelta (fun v => Cob3l.of (L.smoothing v)) s u)
    (N : ℕ) (j : ℤ) (a a₂ : (D.wireAct hD (pieces L T)).State)
    (ha : a ∈ cubeLayer (D.wireAct hD (pieces L T)).Crossing ((L.numNegative + N : ℕ) : ℤ) j)
    (ha₂ : a₂ ∈ cubeLayer (D.wireAct hD (pieces L T)).Crossing ((L.numNegative + N : ℕ) : ℤ) j) :
    ∑ b' ∈ cubeLayer (D.wireAct hD (pieces L' T)).Crossing ((L'.numNegative + N : ℕ) : ℤ) j,
        wireEntry D hD f T ν ν' a b' ≫ wireEntry D hD g T ν' ν b' a₂ =
      ∑ s', cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a s' ≫
          wireEntry D hD k T ν ν s' a₂ +
        ∑ u', wireEntry D hD k T ν ν a u' ≫
          cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance u' a₂ +
        wireEntry D hD (fun b b₂ => cubeDelta (fun v => Cob3l.of (L.smoothing v)) b b₂) T ν ν
          a a₂ := by
  classical
  have hA : (cubeHeight a : ℤ) = j + ((L.numNegative + N : ℕ) : ℤ) :=
    (mem_cubeLayer_iff a _ j).1 ha
  have hA₂ : (cubeHeight a₂ : ℤ) = j + ((L.numNegative + N : ℕ) : ℤ) :=
    (mem_cubeLayer_iff a₂ _ j).1 ha₂
  have hhh : cubeHeight a₂ + L.numNegative = cubeHeight a + L.numNegative := by omega
  rw [D.cubeHeight_eq_sum_partState, sum_cubeHeight_pieces T] at hA hA₂
  push_cast at hA hA₂
  -- the entries of `f` between states of the same degree
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : ∀ (b : L.State) (b' : L'.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'),
      ∀ b b', f₀ b b' = if b' ∈ cubeLayer L'.Crossing L'.numNegative
        ((cubeHeight b : ℤ) - L.numNegative) then f b b' else 0 := ⟨_, fun _ _ => rfl⟩
  have h1 : ∑ b' ∈ cubeLayer (D.wireAct hD (pieces L' T)).Crossing
        ((L'.numNegative + N : ℕ) : ℤ) j,
        wireEntry D hD f T ν ν' a b' ≫ wireEntry D hD g T ν' ν b' a₂ =
      ∑ b', wireEntry D hD f₀ T ν ν' a b' ≫ wireEntry D hD g T ν' ν b' a₂ := by
    unfold cubeLayer
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases ht : tailState T (D.partState (pieces L T) a) =
        tailState T (D.partState (pieces L' T) b')
    · have hB : (cubeHeight b' : ℤ) =
          (cubeHeight (headState T (D.partState (pieces L' T) b')) : ℤ) +
          ∑ l, (cubeHeight (tailState T (D.partState (pieces L T) a) l) : ℤ) := by
        rw [D.cubeHeight_eq_sum_partState, sum_cubeHeight_pieces T, ht]
        push_cast
        rfl
      have hiff : headState T (D.partState (pieces L' T) b') ∈
          cubeLayer L'.Crossing L'.numNegative
            ((cubeHeight (headState T (D.partState (pieces L T) a)) : ℤ) - L.numNegative) ↔
          (cubeHeight b' : ℤ) = j + ((L'.numNegative + N : ℕ) : ℤ) := by
        rw [mem_cubeLayer_iff, hB]
        push_cast
        constructor <;> intro h <;> linarith
      by_cases hb : (cubeHeight b' : ℤ) = j + ((L'.numNegative + N : ℕ) : ℤ)
      · rw [if_pos hb]
        refine congrArg (· ≫ _) (wireEntry_congr D hD f T ν ν' a b' ?_)
        rw [hf₀, if_pos (hiff.2 hb)]
      · rw [if_neg hb, wireEntry_eq_zero D hD f₀ T ν ν' a b'
          (by rw [hf₀, if_neg fun h => hb (hiff.1 h)]), Limits.zero_comp]
    · rw [wireEntry_eq_zero_of_ne D hD f T ν ν' a b' ht,
        wireEntry_eq_zero_of_ne D hD f₀ T ν ν' a b' ht, Limits.zero_comp, ite_self]
  rw [h1, sum_wireEntry_comp_wireEntry D hD f₀ g T ν ν' ν a a₂,
    add_comm (∑ s', cubeEdge (D.wireAct hD (pieces L T)).cubeEdgeMap inferInstance a s' ≫
      wireEntry D hD k T ν ν s' a₂),
    sum_wireEntry_comp_cubeEdge_add D hD k T ν ν a a₂ hhh, ← wireEntry_add]
  by_cases ht : tailState T (D.partState (pieces L T) a) =
      tailState T (D.partState (pieces L T) a₂)
  · refine wireEntry_congr D hD _ T ν ν a a₂ ?_
    have hs : headState T (D.partState (pieces L T) a) ∈ cubeLayer L.Crossing L.numNegative
        ((cubeHeight (headState T (D.partState (pieces L T) a)) : ℤ) - L.numNegative) := by
      rw [mem_cubeLayer_iff]
      exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
    have hu : headState T (D.partState (pieces L T) a₂) ∈ cubeLayer L.Crossing L.numNegative
        ((cubeHeight (headState T (D.partState (pieces L T) a)) : ℤ) - L.numNegative) := by
      rw [mem_cubeLayer_iff]
      rw [← ht] at hA₂
      linarith
    have h2 := hfg _ _ hs _ hu
    rw [add_comm (∑ s', cubeEdge L.cubeEdgeMap inferInstance
      (headState T (D.partState (pieces L T) a)) s' ≫
        k s' (headState T (D.partState (pieces L T) a₂)))] at h2
    refine Eq.trans ?_ h2
    rw [← Finset.univ_inter (cubeLayer L'.Crossing L'.numNegative
      ((cubeHeight (headState T (D.partState (pieces L T) a)) : ℤ) - L.numNegative)),
      ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hf₀]
    split_ifs
    · rfl
    · exact Limits.zero_comp
  · rw [wireEntry_eq_zero_of_ne D hD _ T ν ν a a₂ ht,
      wireEntry_eq_zero_of_ne D hD _ T ν ν a a₂ ht]

end Act

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
  {L L' : OrientedTangleDiagram s₀}
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **The morphism induced by a planar arc diagram from a chain map with a one-sided inverse up
to homotopy.**  If the entries `f` followed by the entries `g` are the identity of the bracket
of `L` up to the homotopy with the entries `k`, degree by degree, then the entries that `D`
induces from `f`, followed by those that it induces from `g`, are the identity of the bracket
of the composite diagram up to the homotopy with the entries that `D` induces from `k`. -/
theorem sum_cubeLayer_tangleActEntry_comp_tangleActEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
    (k : ∀ (b b₂ : L.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L.smoothing b₂))
    (hfg : ∀ j : ℤ, ∀ s ∈ cubeLayer L.Crossing L.numNegative j,
      ∀ u ∈ cubeLayer L.Crossing L.numNegative j,
      ∑ t ∈ cubeLayer L'.Crossing L'.numNegative j, f s t ≫ g t u =
        ∑ s', cubeEdge L.cubeEdgeMap inferInstance s s' ≫ k s' u +
          ∑ u', k s u' ≫ cubeEdge L.cubeEdgeMap inferInstance u' u +
          cubeDelta (fun v => Cob3l.of (L.smoothing v)) s u)
    (j : ℤ) (a : (D.composite (withActive L T) J ν hJ).State)
    (ha : a ∈ cubeLayer (D.composite (withActive L T) J ν hJ).Crossing
      (D.composite (withActive L T) J ν hJ).numNegative j)
    (a₂ : (D.composite (withActive L T) J ν hJ).State)
    (ha₂ : a₂ ∈ cubeLayer (D.composite (withActive L T) J ν hJ).Crossing
      (D.composite (withActive L T) J ν hJ).numNegative j) :
    ∑ b' ∈ cubeLayer (D.composite (withActive L' T) J' ν' hJ').Crossing
        (D.composite (withActive L' T) J' ν' hJ').numNegative j,
        D.tangleActEntry f T J ν hJ J' ν' hJ' a b' ≫
          D.tangleActEntry g T J' ν' hJ' J ν hJ b' a₂ =
      ∑ s', cubeEdge (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance a s' ≫
          D.tangleActEntry k T J ν hJ J ν hJ s' a₂ +
        ∑ u', D.tangleActEntry k T J ν hJ J ν hJ a u' ≫
          cubeEdge (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance u' a₂ +
        cubeDelta (fun v => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing v))
          a a₂ := by
  rw [numNegative_composite_pieces D T J ν hJ] at ha ha₂
  have e1 : D.tangleActEntry f T J ν hJ J' ν' hJ' =
      wireEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 f T ν ν' :=
    funext fun a => funext fun a' => D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a'
  have e2 : D.tangleActEntry g T J' ν' hJ' J ν hJ =
      wireEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 g T ν' ν :=
    funext fun a => funext fun a' => D.tangleActEntry_eq g T J' ν' hJ' J ν hJ a a'
  have e3 : D.tangleActEntry k T J ν hJ J ν hJ =
      wireEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 k T ν ν :=
    funext fun a => funext fun a' => D.tangleActEntry_eq k T J ν hJ J ν hJ a a'
  rw [← D.tangleActEntry_cubeDelta T J ν hJ a a₂, D.tangleActEntry_eq _ T J ν hJ J ν hJ a a₂, e1,
    e2, e3,
    numNegative_composite_pieces D T J' ν' hJ']
  exact sum_cubeLayer_wireEntry_comp_wireEntry D.toPlanarArcCode.toArcDiagram
    D.toPlanarArcCode.isRegions.1 f g k T ν ν' hfg (∑ l, (T l).numNegative) j a a₂ ha ha₂

/-- **The entries of a homotopy equivalence, placed into a planar arc diagram.**  The entries
of a homotopy equivalence between the brackets of `L` and `L'` induce, through `D`, the entries
of a homotopy equivalence between the brackets of the two composite diagrams: the two chain
maps and the two homotopies are the ones that `D` induces. -/
noncomputable def tangleActCubeEquivData
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative) :
    CubeEquivData (D.composite (withActive L T) J ν hJ).cubeEdgeMap inferInstance
      (D.composite (withActive L T) J ν hJ).numNegative
      (D.composite (withActive L' T) J' ν' hJ').cubeEdgeMap inferInstance
      (D.composite (withActive L' T) J' ν' hJ').numNegative where
  hom := D.tangleActEntry E.hom T J ν hJ J' ν' hJ'
  inv := D.tangleActEntry E.inv T J' ν' hJ' J ν hJ
  k := D.tangleActEntry E.k T J ν hJ J ν hJ
  k' := D.tangleActEntry E.k' T J' ν' hJ' J' ν' hJ'
  hom_comm := D.isChainMap_tangleActEntry E.hom T J ν hJ J' ν' hJ' E.hom_comm
  inv_comm := D.isChainMap_tangleActEntry E.inv T J' ν' hJ' J ν hJ E.inv_comm
  hom_inv := D.sum_cubeLayer_tangleActEntry_comp_tangleActEntry T J ν hJ J' ν' hJ' E.hom E.inv
    E.k E.hom_inv
  inv_hom := D.sum_cubeLayer_tangleActEntry_comp_tangleActEntry T J' ν' hJ' J ν hJ E.inv E.hom
    E.k' E.inv_hom

/-- **The planar algebra operations respect homotopy equivalences**, for the morphism
`D(Ψ, I, …, I)`: if the chain map with the entries `f` between the brackets of `L` and `L'` is
an isomorphism modulo homotopy, then so is the chain map with the entries that `D` induces from
`f`, between the brackets of the two composite diagrams, for all orders of their states. -/
theorem isIso_quotient_map_bracketMap_tangleActEntry
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (hf : IsChainMap L L' f) (so₀ : LinearOrder L.State) (so₀' : LinearOrder L'.State)
    (h : IsIso ((KomH.quotient (Mat_ (Cob3l s₀.length))).map (bracketHom L L' so₀ so₀' f)))
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    IsIso ((KomH.quotient (Mat_ (Cob3l s.length))).map
      (bracketMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
        so so' (D.tangleActEntry f T J ν hJ J' ν' hJ')
        (D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf))) := by
  have hL := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable L.toTangleDiagram
  have hL' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable L'.toTangleDiagram
  obtain ⟨g, ⟨H⟩, ⟨H'⟩⟩ :=
    exists_homotopy_of_isIso_quotient_map_bracketHom L L' so₀ so₀' f hL hL' hf h
  obtain ⟨g', hg'⟩ := exists_cubeMatrix_eq (X := fun a => Cob3l.of (L'.smoothing a))
    (Y := fun a => Cob3l.of (L.smoothing a)) so₀' L'.numNegative so₀ L.numNegative (fun j => j)
    fun j => g.f j
  obtain ⟨E, hE, -⟩ := exists_cubeEquivData_of_homotopy _ g H H' f
    (fun j => cubeComplexHom_f _ _ _ _ _ _ _ _ f hf j) g' hg'
  subst hE
  rw [bracketMap_eq_bracketHom]
  have hC := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L T) J ν hJ).toTangleDiagram
  have hC' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram
  obtain ⟨K⟩ := (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).nonempty_homotopy
    (hC.map_functor (Cob3l.quotient _)) (hC'.map_functor (Cob3l.quotient _)) so so'
  obtain ⟨K'⟩ := (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).symm.nonempty_homotopy
    (hC'.map_functor (Cob3l.quotient _)) (hC.map_functor (Cob3l.quotient _)) so' so
  exact isIso_quotient_map_bracketHom _ _ so so' _
    (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).inv hC hC'
    (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).hom_comm
    (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).inv_comm K K'

/-- **The morphisms induced by a planar arc diagram from two mutually inverse homotopy
equivalences are mutually inverse modulo homotopy.**  For the entries of a homotopy equivalence
between the brackets of `L` and `L'`, the chain map with the entries that `D` induces from its
first chain map, followed by the chain map with the entries that `D` induces from its second
chain map, is the identity of the bracket of the composite diagram, modulo homotopy. -/
theorem quotient_map_bracketMap_tangleActEntry_comp
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketMap (D.composite (withActive L T) J ν hJ)
          (D.composite (withActive L' T) J' ν' hJ') so so'
          (D.tangleActEntry E.hom T J ν hJ J' ν' hJ')
          (D.isChainMap_tangleActEntry E.hom T J ν hJ J' ν' hJ' E.hom_comm)) ≫
      (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketMap (D.composite (withActive L' T) J' ν' hJ')
          (D.composite (withActive L T) J ν hJ) so' so
          (D.tangleActEntry E.inv T J' ν' hJ' J ν hJ)
          (D.isChainMap_tangleActEntry E.inv T J' ν' hJ' J ν hJ E.inv_comm)) = 𝟙 _ := by
  rw [bracketMap_eq_bracketHom, bracketMap_eq_bracketHom]
  have hC := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L T) J ν hJ).toTangleDiagram
  have hC' := TangleDiagram.isCommCube_cubeFreeMap_of_isDrawable
    (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram
  obtain ⟨K⟩ := (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).nonempty_homotopy
    (hC.map_functor (Cob3l.quotient _)) (hC'.map_functor (Cob3l.quotient _)) so so'
  exact quotient_map_bracketHom_comp_eq_id _ _ so so' _ _ hC hC'
    (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).hom_comm
    (D.tangleActCubeEquivData T J ν hJ J' ν' hJ' E).inv_comm K

/-- The chain maps that `D` induces from two families of entries that are the two chain maps of
the entries of a homotopy equivalence compose to the identity modulo homotopy. -/
theorem quotient_map_bracketMap_tangleActEntry_comp_of_eq
    (E : CubeEquivData L.cubeEdgeMap inferInstance L.numNegative L'.cubeEdgeMap inferInstance
      L'.numNegative)
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (g : ∀ (b' : L'.State) (b : L.State), Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L.smoothing b))
    (hf : IsChainMap L L' f) (hg : IsChainMap L' L g) (hE : E.hom = f) (hE' : E.inv = g)
    (so : LinearOrder (D.composite (withActive L T) J ν hJ).State)
    (so' : LinearOrder (D.composite (withActive L' T) J' ν' hJ').State) :
    (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketMap (D.composite (withActive L T) J ν hJ)
          (D.composite (withActive L' T) J' ν' hJ') so so'
          (D.tangleActEntry f T J ν hJ J' ν' hJ')
          (D.isChainMap_tangleActEntry f T J ν hJ J' ν' hJ' hf)) ≫
      (KomH.quotient (Mat_ (Cob3l s.length))).map
        (bracketMap (D.composite (withActive L' T) J' ν' hJ')
          (D.composite (withActive L T) J ν hJ) so' so
          (D.tangleActEntry g T J' ν' hJ' J ν hJ)
          (D.isChainMap_tangleActEntry g T J' ν' hJ' J ν hJ hg)) = 𝟙 _ := by
  subst hE hE'
  exact D.quotient_map_bracketMap_tangleActEntry_comp T J ν hJ J' ν' hJ' E so so'

end OrientedPlanarArcCode

end BarNatan
