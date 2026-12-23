/-
The morphism that a planar arc diagram induces from a morphism in its hole `0` respects
composition.
-/
import Canon.Lemmas.BarNatan.ActEntry

/-!
# The morphism induced by a planar arc diagram respects composition

The entries `BarNatan.OrientedPlanarArcCode.actEntry` of the morphism `D(Ψ, I, …, I)` between
the brackets of two composite diagrams are functorial in `Ψ`: the matrix product of the entries
induced from `Ψ` and from `Φ` is the matrix of the entries induced from the matrix product of
`Ψ` and `Φ`.

## Main results

* `BarNatan.sum_wireActEntry_comp_wireActEntry`: the statement on the wiring diagram.
* `BarNatan.OrientedPlanarArcCode.sum_actEntry_comp_actEntry`: the statement for the records of
  the composite diagrams.
-/

open CategoryTheory

namespace BarNatan

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (hD : D.IsDrawable)
  {L L' L'' : OrientedTangleDiagram s₀}
  (m : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (m' : ∀ (b' : L'.State) (b'' : L''.State),
    Cob3l.of (L'.smoothing b') ⟶ Cob3l.of (L''.smoothing b''))
  (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The families of states of the pieces are the pairs of a state of the diagram in the hole `0`
and a family of states of the diagrams in the other holes. -/
def headTailEquiv (L : OrientedTangleDiagram s₀) :
    (∀ j, (pieces L T j).State) ≃ L.State × (∀ l, (T l).State) where
  toFun u := (headState T u, tailState T u)
  invFun p := Fin.cons (α := fun j => (pieces L T j).State) p.1 p.2
  left_inv _ := funext fun j => Fin.cases rfl (fun _ => rfl) j
  right_inv _ := rfl

/-- The family of morphisms with a given morphism in the hole `0` and, in every other hole, the
identity if the two states agree there and zero if not. -/
noncomputable def deltaFamily (u : ∀ j, (pieces L T j).State) (u'' : ∀ j, (pieces L'' T j).State)
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L''.smoothing (headState T u''))) :
    ∀ j, Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L'' T j).smoothing (u'' j)) :=
  Fin.cases
    (motive := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L'' T j).smoothing (u'' j)))
    f (fun l => cubeDelta (fun v => Cob3l.of ((T l).smoothing v)) (tailState T u l)
      (tailState T u'' l))

/-- The family `deltaFamily` is its value at the zero morphism with the hole `0` changed. -/
theorem deltaFamily_eq_update (u : ∀ j, (pieces L T j).State)
    (u'' : ∀ j, (pieces L'' T j).State)
    (f : Cob3l.of (L.smoothing (headState T u)) ⟶ Cob3l.of (L''.smoothing (headState T u''))) :
    deltaFamily T u u'' f =
      Function.update (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
        Cob3l.of ((pieces L'' T j).smoothing (u'' j))) (deltaFamily T u u'' 0) 0 f := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · exact (Function.update_self (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L'' T j).smoothing (u'' j))) 0 f (deltaFamily T u u'' 0)).symm
  · exact (Function.update_of_ne (β := fun j => Cob3l.of ((pieces L T j).smoothing (u j)) ⟶
      Cob3l.of ((pieces L'' T j).smoothing (u'' j))) (Fin.succ_ne_zero l) f
      (deltaFamily T u u'' 0)).symm

/-- The morphism that the arc diagram composes from a morphism in the hole `0` and, in every
other hole, from the identity if the two states agree there and from zero if not, as an
additive map of the morphism in the hole `0`. -/
noncomputable def deltaHom (u : ∀ j, (pieces L T j).State) (u'' : ∀ j, (pieces L'' T j).State) :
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

/-- The morphism composed from the entries `f` is the additive map `deltaHom` at the entry of `f`
in the hole `0`. -/
theorem coblMap_actFamily_eq_deltaHom (u : ∀ j, (pieces L T j).State)
    (u'' : ∀ j, (pieces L'' T j).State)
    (f : ∀ (b : L.State) (b'' : L''.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L''.smoothing b'')) :
    D.coblMap hD (actFamily f T u u'') =
      deltaHom D hD T u u'' (f (headState T u) (headState T u'')) :=
  rfl

/-- The morphism composed from a sum of entries in the hole `0` is the sum of the morphisms
composed from the entries. -/
theorem coblMap_actFamily_sum {α : Type*} (t : Finset α) (u : ∀ j, (pieces L T j).State)
    (u'' : ∀ j, (pieces L'' T j).State)
    (f : α → ∀ (b : L.State) (b'' : L''.State),
      Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L''.smoothing b'')) :
    D.coblMap hD (actFamily (fun b b'' => ∑ y ∈ t, f y b b'') T u u'') =
      ∑ y ∈ t, D.coblMap hD (actFamily (f y) T u u'') := by
  rw [coblMap_actFamily_eq_deltaHom, map_sum]
  rfl

/-- The morphisms composed from the entries of two matrices, one after the other: the states in
the middle have to agree with the first ones outside the hole `0`, and then the composite is
composed from the composite of the two entries in the hole `0`. -/
theorem coblMap_actFamily_comp_actFamily (u : ∀ j, (pieces L T j).State)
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

/-- The sign of an entry only depends on the states outside the hole `0`. -/
theorem entrySign_congr (n : ℕ) (u : ∀ j, (pieces L T j).State)
    (t' : ∀ j, (pieces L' T j).State) (h : tailState T u = tailState T t') :
    entrySign T n t' = entrySign T n u := by
  unfold entrySign
  rw [h]

/-- The signs of the entries of two matrices, one after the other, multiply to the sign of the
entries of their product. -/
theorem entrySign_mul_entrySign (n n' n'' : ℕ) (u : ∀ j, (pieces L T j).State) :
    entrySign T (n + n') u * entrySign T (n' + n'') u = entrySign T (n + n'') u := by
  unfold entrySign
  rw [← pow_add]
  have e : (n + n') * ∑ l, cubeHeight (tailState T u l) +
      (n' + n'') * ∑ l, cubeHeight (tailState T u l) =
      (n + n'') * ∑ l, cubeHeight (tailState T u l) +
        2 * (n' * ∑ l, cubeHeight (tailState T u l)) := by ring
  rw [e, pow_add, Even.neg_one_pow (even_two_mul _), mul_one]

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
theorem wireActEntry_comp_wireActEntry (a : (D.wireAct hD (pieces L T)).State)
    (b' : (D.wireAct hD (pieces L' T)).State) (a'' : (D.wireAct hD (pieces L'' T)).State) :
    wireActEntry D hD m T ν ν' a b' ≫ wireActEntry D hD m' T ν' ν'' b' a'' =
      if tailState T (D.pieceState (pieces L T) a) =
          tailState T (D.pieceState (pieces L' T) b') then
        entrySign T (L.numNegative + L''.numNegative) (D.pieceState (pieces L T) a) •
          ((D.sameCurveIso hD (pieces L T) ν a).hom ≫
            D.coblMap hD (actFamily
              (fun b b'' => m b (headState T (D.pieceState (pieces L' T) b')) ≫
                m' (headState T (D.pieceState (pieces L' T) b')) b'') T
              (D.pieceState (pieces L T) a) (D.pieceState (pieces L'' T) a'')) ≫
            (D.sameCurveIso hD (pieces L'' T) ν'' a'').inv)
      else 0 := by
  rw [wireActEntry_eq D hD m T, wireActEntry_eq D hD m' T]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
    Iso.inv_hom_id_assoc, smul_smul]
  rw [← Category.assoc (D.coblMap hD _) (D.coblMap hD _),
    coblMap_actFamily_comp_actFamily D hD m m' T]
  by_cases h : tailState T (D.pieceState (pieces L T) a) =
      tailState T (D.pieceState (pieces L' T) b')
  · rw [if_pos h, if_pos h, entrySign_congr T _ _ _ h, mul_comm,
      entrySign_mul_entrySign T L.numNegative L'.numNegative L''.numNegative]
  · rw [if_neg h, if_neg h, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- **The entries induced by an arc diagram respect composition**: the matrix product of the
entries induced from `m` and of the entries induced from `m'` has the entries induced from the
matrix product of `m` and `m'`. -/
theorem sum_wireActEntry_comp_wireActEntry (a : (D.wireAct hD (pieces L T)).State)
    (a'' : (D.wireAct hD (pieces L'' T)).State) :
    ∑ b', wireActEntry D hD m T ν ν' a b' ≫ wireActEntry D hD m' T ν' ν'' b' a'' =
      wireActEntry D hD (fun b b'' => ∑ y, m b y ≫ m' y b'') T ν ν'' a a'' := by
  rw [Finset.sum_congr rfl fun b' _ => wireActEntry_comp_wireActEntry D hD m m' T ν ν' ν'' a b' a'',
    D.sum_pieceState hD (pieces L' T) (fun t' =>
      if tailState T (D.pieceState (pieces L T) a) = tailState T t' then
        entrySign T (L.numNegative + L''.numNegative) (D.pieceState (pieces L T) a) •
          ((D.sameCurveIso hD (pieces L T) ν a).hom ≫
            D.coblMap hD (actFamily
              (fun b b'' => m b (headState T t') ≫ m' (headState T t') b'') T
              (D.pieceState (pieces L T) a) (D.pieceState (pieces L'' T) a'')) ≫
            (D.sameCurveIso hD (pieces L'' T) ν'' a'').inv)
      else 0),
    ← Equiv.sum_comp (headTailEquiv T L').symm, Fintype.sum_prod_type]
  simp only [headTailEquiv]
  rw [wireActEntry_eq D hD _ T, coblMap_actFamily_sum D hD T Finset.univ,
    Preadditive.sum_comp, Preadditive.comp_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_ite_eq Finset.univ (tailState T (D.pieceState (pieces L T) a)) _ |>.trans
    (if_pos (Finset.mem_univ _))

end Act

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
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
theorem sum_actEntry_comp_actEntry (a : (D.composite (withActive L T) J ν hJ).State)
    (a'' : (D.composite (withActive L'' T) J'' ν'' hJ'').State) :
    ∑ b', D.actEntry f T J ν hJ J' ν' hJ' a b' ≫ D.actEntry g T J' ν' hJ' J'' ν'' hJ'' b' a'' =
      D.actEntry (fun b b'' => ∑ y, f b y ≫ g y b'') T J ν hJ J'' ν'' hJ'' a a'' := by
  rw [D.actEntry_eq _ T J ν hJ J'' ν'' hJ'' a a'',
    ← sum_wireActEntry_comp_wireActEntry D.toPlanarArcCode.toArcDiagram
      D.toPlanarArcCode.isRegions.1 f g T ν ν' ν'' a a'']
  exact Finset.sum_congr rfl fun b' _ => congrArg₂ (· ≫ ·)
    (D.actEntry_eq f T J ν hJ J' ν' hJ' a b') (D.actEntry_eq g T J' ν' hJ' J'' ν'' hJ'' b' a'')

end OrientedPlanarArcCode

end BarNatan
