import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.Main

/-!
# The split bar shape

A bar resolution with free left module extends along the inclusion of its index category, the
intervals of letters with both ends kept, in the category of the nonempty words of letters with
only the last one kept. That inclusion has a left adjoint, prepending a first letter, and the
word of one letter is terminal. So bar cocones that extend along this shape are colimit cocones.

## Main definitions

* `HigherFusion.SplitColimits.SplitIndex`: the index category of split bar resolutions.
* `HigherFusion.SplitColimits.SplitIndex.fromCocone`: its map from the shape of bar cocones.

## Main results

* `HigherFusion.SplitColimits.isColimitCocone_of_splitIndex`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat

namespace HigherFusion.SplitColimits

/-- The object `n` is the word of `n + 1` letters, of which the last is kept. -/
def SplitIndex : Type :=
  ℕ

namespace SplitIndex

/-- The number of letters before the last. -/
def n (X : SplitIndex) : ℕ :=
  X

/-- The morphisms of the split index category: monotone maps of letters that keep the last. -/
@[ext]
structure Hom (X Y : SplitIndex) where
  /-- The map of letters. -/
  toOrderHom : Fin (X.n + 1) →o Fin (Y.n + 1)
  /-- It keeps the last letter. -/
  map_last : toOrderHom (Fin.last _) = Fin.last _

instance : SmallCategory SplitIndex where
  Hom := Hom
  id _ := ⟨OrderHom.id, rfl⟩
  comp f g := ⟨g.toOrderHom.comp f.toOrderHom, by simp [f.map_last, g.map_last]⟩

/-- The intervals of letters with both ends kept, as words with the last letter kept. -/
def forgetFirst : BarIndex ⥤ SplitIndex where
  obj j := (j.n + 1 : ℕ)
  map f := ⟨f.toOrderHom, f.map_last⟩

/-- A first letter prepended. -/
def prepend : SplitIndex ⥤ BarIndex where
  obj b := b.n
  map {b b'} f :=
    ⟨⟨Fin.cons 0 (Fin.succ ∘ f.toOrderHom), fun i j h => by
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          cases j using Fin.cases with
          | zero => simp at h
          | succ j =>
            exact Fin.succ_le_succ_iff.2 (f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h))⟩,
      rfl, by
        change Fin.cons (α := fun _ => Fin (b'.n + 2)) 0 (Fin.succ ∘ f.toOrderHom)
          (Fin.last (b.n + 1)) = _
        rw [← Fin.succ_last, Fin.cons_succ]
        exact (congrArg Fin.succ f.map_last).trans (Fin.succ_last _)⟩
  map_id b := by
    refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun i => ?_))
    cases i using Fin.cases <;> rfl
  map_comp f g := by
    refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun i => ?_))
    cases i using Fin.cases <;> rfl

/-- Prepending a first letter is left adjoint to forgetting it. -/
def prependAdjunction : prepend ⊣ forgetFirst :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b j =>
        { toFun := fun f => ⟨⟨fun x => f.toOrderHom x.succ,
              fun x y h => f.toOrderHom.monotone (Fin.succ_le_succ_iff.2 h)⟩,
            (congrArg f.toOrderHom (Fin.succ_last _)).trans f.map_last⟩
          invFun := fun g =>
            ⟨⟨Fin.cons 0 g.toOrderHom, fun i i' h => by
                cases i using Fin.cases with
                | zero => exact Fin.zero_le _
                | succ i =>
                  cases i' using Fin.cases with
                  | zero => simp at h
                  | succ i' => exact g.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩,
              rfl, by
                change Fin.cons (α := fun _ => Fin (j.n + 2)) 0 g.toOrderHom
                  (Fin.last (b.n + 1)) = _
                rw [← Fin.succ_last]
                exact (Fin.cons_succ _ _ _).trans g.map_last⟩
          left_inv := fun f => by
            refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun i => ?_))
            cases i using Fin.cases
            exacts [f.map_first.symm, rfl]
          right_inv := fun g => Hom.ext (OrderHom.ext _ _ (funext fun x => rfl)) }
      homEquiv_naturality_left_symm := fun f g => by
        refine BarIndex.Hom.ext (OrderHom.ext _ _ (funext fun i => ?_))
        cases i using Fin.cases <;> rfl
      homEquiv_naturality_right := fun f g => rfl }

/-- The word of the kept letter alone. -/
def point : SplitIndex :=
  (0 : ℕ)

/-- The word of one letter is terminal. -/
def isTerminalPoint : IsTerminal point :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨OrderHom.const _ (Fin.last _), rfl⟩)
    (fun _ _ => Hom.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))

/-- The shape of bar cocones in the split index category: the tip is the word of one letter. -/
def fromCocone : WithTerminal BarIndex ⥤ SplitIndex :=
  WithTerminal.lift forgetFirst (fun _ => isTerminalPoint.from _)
    fun _ _ _ => isTerminalPoint.hom_ext _ _

end SplitIndex

/-- **Bar cocones that extend along the split shape are colimit cocones.** -/
theorem isColimitCocone_of_splitIndex {X : NUpleSimplicialSpace.{0} 2}
    (hX : IsCompleteNFoldSegal X) (c : CoherentMap (chainShape (WithTerminal BarIndex)) X)
    (e : CoherentMap (chainShape SplitIndex) X)
    (he : SSet.π₀.mk
        ((coherentNat.precomp (chainShapeMap SplitIndex.fromCocone) X).app (op ⦋0⦌) e) =
      SSet.π₀.mk c) :
    IsColimitCocone barConeIncl c :=
  isColimitCocone_of_adjunction hX SplitIndex.fromCocone
    (SplitIndex.prependAdjunction.ofNatIsoRight (WithTerminal.inclLift _ _ _).symm)
    SplitIndex.isTerminalPoint c e he

end HigherFusion.SplitColimits
