/-
Forward composites between merged states as merged cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Merging
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Pushes
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Component
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StepScanned
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Unique.Forward

/-!
# Forward composites between merged states

The pairs of a merged state may be sorted by their colours.  Sorted, a move behind the newest
colour pushes its component beside the push of the rest, so forward composites between merged
states are merged cells once a transposition, a join and a birth at bouquets are.

## Main results

* `Push.isMergedCell_sorted`, `Push.IsMergedCell.component`: merged cells behind a component.
* `Push.exists_bouquet_perm`: every list of colours is sorted as those of a bouquet.
* `Push.IsBareMove.isMergedPush`, `Push.Forward.isMergedCell`.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A cell read behind a factor. -/
theorem behind_read {B : Type*} [Bicategory B] {o : B} {S U V X Y P Q : o ⟶ o} (A : U ≅ S ≫ X)
    (A' : V ≅ S ≫ Y) (M : X ≅ P) (M' : Y ≅ Q) {z : U ⟶ V} {w : X ⟶ Y}
    (hz : z ≫ A'.hom = A.hom ≫ S ◁ w) :
    (A ≪≫ whiskerLeftIso S M).inv ≫ z ≫ (A' ≪≫ whiskerLeftIso S M').hom =
      S ◁ (M.inv ≫ w ≫ M'.hom) := by
  simp [reassoc_of% hz]

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}

/-- Further pairs in two portions. -/
theorem TailMove.withPairs_append (T : TailMove D q r) (ys : List (Fin q × Fin q)) :
    ∀ xs : List (Fin q × Fin q), T.withPairs (xs ++ ys) = (T.withPairs ys).withPairs xs
  | [] => rfl
  | (a, b) :: xs => congrArg (TailMove.cons · a b) (withPairs_append T ys xs)

/-- The colours of a list are its newest, then the older ones shifted, up to order. -/
theorem perm_sorted : ∀ l : List (Fin (q + 1)),
    l.Perm (List.replicate (newestCount l) 0 ++ (olders l).map Fin.succ)
  | [] => .refl _
  | c :: l => by
    induction c using Fin.cases with
    | zero => exact (perm_sorted l).cons 0
    | succ c => exact ((perm_sorted l).cons c.succ).trans List.perm_middle.symm

/-- **Every list of colours is, up to order, that of a bouquet.** -/
theorem exists_bouquet_perm : ∀ (q : ℕ) (l : List (Fin q)),
    ∃ (hs : List ℕ) (e : hs.length = q), l.Perm ((bouquetColours hs).map (Fin.cast e))
  | 0, l => ⟨[], rfl, by
    cases l with
    | nil => rfl
    | cons c => exact c.elim0⟩
  | q + 1, l => by
    obtain ⟨hs, rfl, hp⟩ := exists_bouquet_perm q (olders l)
    refine ⟨newestCount l :: hs, rfl, (perm_sorted l).trans ?_⟩
    rw [Fin.cast_refl, List.map_id] at hp ⊢
    exact (hp.map Fin.succ).append_left _

variable {h : D.RigidityLaw}

/-- Composites of standard cells between equal composites. -/
theorem IsComposite.eqToHom_conj
    {S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}
    {as as' bs bs' : List ℕ} (ea : as = as') (eb : bs = bs')
    {z : StandardHandle.closed D as' ⟶ StandardHandle.closed D bs}
    (hz : IsComposite D S₀ z) :
    IsComposite D S₀ (eqToHom (congrArg (StandardHandle.closed D) ea) ≫ z ≫
      eqToHom (congrArg (StandardHandle.closed D) eb)) := by
  subst ea eb
  simpa using hz

variable {hR : D.IsRibbon}

/-- **Merged cells between sorted states are read through their components.** -/
theorem isMergedCell_sorted (g g' : ℕ) (l : List (Fin q)) (l' : List (Fin r))
    {S₀ : ∀ hs hs' : List ℕ, (StandardHandle.closed D hs ⟶ StandardHandle.closed D hs') → Prop}
    {z : (⟨q + 1, PUnit.unit, loops q g ++ (loopsOf l).map fun x => (x.1.succ, x.2.succ)⟩ :
        State.{u} []).value D ⟶
      (⟨r + 1, PUnit.unit, loops r g' ++ (loopsOf l').map fun x => (x.1.succ, x.2.succ)⟩ :
        State.{u} []).value D}
    (hz : IsComposite D S₀ (hs := g :: handleCounts q l) (hs' := g' :: handleCounts r l')
      ((componentState D h g ⟨q, PUnit.unit, loopsOf l⟩ ≪≫
          whiskerLeftIso _ (mergedIso D h q l)).inv ≫ z ≫
        (componentState D h g' ⟨r, PUnit.unit, loopsOf l'⟩ ≪≫
          whiskerLeftIso _ (mergedIso D h r l')).hom)) :
    IsMergedCell D h S₀ _ _ z := by
  refine ⟨List.replicate g 0 ++ l.map Fin.succ, List.replicate g' 0 ++ l'.map Fin.succ,
    loopsOf_sorted g l, loopsOf_sorted g' l', ?_⟩
  have key : ∀ {X X' Y Y' : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit}
      {cs ds cs' ds' : List ℕ} (eX : X = X') (eY : Y = Y') (ec : cs' = cs) (ed : ds = ds')
      (M : X' ≅ StandardHandle.closed D cs') (M' : Y' ≅ StandardHandle.closed D ds')
      (A : X ≅ StandardHandle.closed D cs) (B : Y ≅ StandardHandle.closed D ds) (z : X ⟶ Y),
      eqToHom eX ≫ M.hom = A.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ec.symm) →
      eqToHom eY ≫ M'.hom = B.hom ≫ eqToHom (congrArg (StandardHandle.closed D) ed) →
      M.inv ≫ eqToHom eX.symm ≫ z ≫ eqToHom eY ≫ M'.hom =
        eqToHom (congrArg (StandardHandle.closed D) ec) ≫ (A.inv ≫ z ≫ B.hom) ≫
          eqToHom (congrArg (StandardHandle.closed D) ed) := by
    rintro X X' Y Y' cs ds cs' ds' rfl rfl rfl rfl M M' A B z e₁ e₂
    obtain rfl : M = A := Iso.ext (by simpa using e₁)
    obtain rfl : M' = B := Iso.ext (by simpa using e₂)
    simp
  rw [key _ _ (handleCounts_sorted g l) (handleCounts_sorted g' l').symm _ _
    (componentState D h g ⟨q, PUnit.unit, loopsOf l⟩ ≪≫
      whiskerLeftIso _ (mergedIso D h q l))
    (componentState D h g' ⟨r, PUnit.unit, loopsOf l'⟩ ≪≫
      whiskerLeftIso _ (mergedIso D h r l')) z
    (mergedIso_sorted D h g l) (mergedIso_sorted D h g' l')]
  exact IsComposite.eqToHom_conj (handleCounts_sorted g l) (handleCounts_sorted g' l').symm hz

/-- **A merged cell behind a component is merged.** -/
theorem IsMergedCell.component (g : ℕ) {ps : List (Fin q × Fin q)} {ps' : List (Fin r × Fin r)}
    {w : (⟨q, PUnit.unit, ps⟩ : State.{u} []).value D ⟶
      (⟨r, PUnit.unit, ps'⟩ : State.{u} []).value D}
    (hw : IsMergedCell D h (IsStandardCell D hR) _ _ w)
    {z : (⟨q + 1, PUnit.unit, loops q g ++ ps.map fun x => (x.1.succ, x.2.succ)⟩ :
        State.{u} []).value D ⟶
      (⟨r + 1, PUnit.unit, loops r g ++ ps'.map fun x => (x.1.succ, x.2.succ)⟩ :
        State.{u} []).value D}
    (hz : z ≫ (componentState D h g ⟨r, PUnit.unit, ps'⟩).hom =
      (componentState D h g ⟨q, PUnit.unit, ps⟩).hom ≫ MappingClass.surface D g ◁ w) :
    IsMergedCell D h (IsStandardCell D hR) _ _ z := by
  obtain ⟨l, l', hl, hl', hw⟩ := hw
  change List (Fin q) at l
  change List (Fin r) at l'
  obtain rfl : ps = loopsOf l := hl
  obtain rfl : ps' = loopsOf l' := hl'
  refine isMergedCell_sorted g g l l' ?_
  simp only [eqToHom_refl, Category.id_comp] at hw
  exact (congrArg (IsComposite D (IsStandardCell D hR))
    (behind_read _ _ (mergedIso D h q l) (mergedIso D h r l') hz)).mpr (hw.behind g)

variable
  (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
  (hinv : ∀ {k : ℕ} (c d : Fin k), c ≠ d →
    (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _)
  (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
  (htr : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.transpose D hs.length []) (bouquetColours (a :: b :: hs)))
  (hjo : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.join D hs.length []) (bouquetColours (a :: b :: hs)))
  (hbi : ∀ hs : List ℕ, IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.birth D hs.length []) (bouquetColours hs))

include hnat hinv hsame ht hj ha htr hjo hbi

/-- **A move without pairs pushes each merged state to a merged cell.** -/
theorem IsBareMove.isMergedPush {T : TailMove D q r} (hT : IsBareMove D T) :
    ∀ l : List (Fin q), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) T l := by
  intro l
  have perm : ∀ {q r : ℕ} {T : TailMove D q r}, IsBareMove D T → ∀ {l l' : List (Fin q)},
      l.Perm l' → IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) T l' →
        IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR) T l :=
    fun hT _ _ hp hl => (IsMergedPush.iff_of_perm hnat hinv hsame hT.source_eq hT.target_eq
      (isBraidNatural_map ht hj ha hT.isColourMove.isTailMove) hp).2 hl
  induction hT with
  | transpose q =>
    obtain ⟨hs, e, hp⟩ := exists_bouquet_perm _ l
    match hs, e with
    | a :: b :: hs, e =>
      obtain rfl : hs.length = q := Nat.succ.inj (Nat.succ.inj e)
      rw [Fin.cast_refl, List.map_id] at hp
      exact perm (.transpose _) hp (htr a b hs)
  | join q =>
    obtain ⟨hs, e, hp⟩ := exists_bouquet_perm _ l
    match hs, e with
    | a :: b :: hs, e =>
      obtain rfl : hs.length = q := Nat.succ.inj (Nat.succ.inj e)
      rw [Fin.cast_refl, List.map_id] at hp
      exact perm (.join _) hp (hjo a b hs)
  | birth q =>
    obtain ⟨hs, rfl, hp⟩ := exists_bouquet_perm _ l
    rw [Fin.cast_refl, List.map_id] at hp
    exact perm (.birth _) hp (hbi hs)
  | @behind q r T hT ih =>
    refine perm hT.behind (perm_sorted l) ?_
    unfold IsMergedPush at ih ⊢
    have hm := ih (olders l)
    rw [← loopsOf_sorted, TailMove.withPairs_append, ← TailMove.behind_withPairs]
    generalize hU : T.withPairs (loopsOf (olders l)) = U at hm ⊢
    have e : ∀ g, (U.behind.withPairs (loops q g)).source =
        loops q g ++ U.source.map (fun x => (x.1.succ, x.2.succ)) :=
      fun g => TailMove.withPairs_source _ _
    have e' : ∀ g, (U.behind.withPairs (loops q g)).target =
        loops r g ++ U.target.map (fun x => (x.1.succ, x.2.succ)) := fun g => by
      rw [TailMove.withPairs_target]
      simp [TailMove.behind, ColourMap.mapPairs, loops, Forest.ColourMap.behind,
        Forest.behindFun]
    have at_rfl : ∀ {q r : ℕ} {V : TailMove D q r} {ps ps'} (e : V.source = ps)
        (e' : V.target = ps'),
        IsMergedCell D h (IsStandardCell D hR) _ _ (V.pushAt.{w, v, u₁, u} e e') →
        IsMergedCell D h (IsStandardCell D hR) _ _
          (V.push (L := ([] : List PUnit.{u + 1})) PUnit.unit) := by
      intro q r V ps ps' e e' hV
      subst e e'
      rwa [TailMove.pushAt_rfl] at hV
    refine at_rfl (e _) (e' _) ?_
    rw [← TailMove.pushAt_rfl] at hm
    exact hm.component _ (componentState_pushAt U h _ (e _) (e' _))

/-- **A forward composite between merged states is a merged cell.** -/
theorem Forward.isMergedCell {s t : State.{u} []} {f : Fin s.count → Fin t.count}
    {z : s.value D ⟶ t.value D} (hz : Forward D s t f z) (hs : s.IsMerged) :
    t.IsMerged ∧ IsMergedCell D h (IsStandardCell D hR) s t z := by
  induction hz with
  | id => exact ⟨hs, isMergedCell_id hs⟩
  | @append q r T f y hy hT ih =>
    obtain ⟨hm, hc⟩ := ih
    refine ⟨?_, hc.comp ?_⟩
    · intro p hp
      change p ∈ T.target at hp
      rw [hT.target_eq] at hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact congrArg T.map.toFun (hm x hx)
    · obtain ⟨T₀, ps, h₀, rfl⟩ := hT.exists_bare
      obtain ⟨l, hl⟩ := hm.exists_colours
      change (T₀.withPairs ps).source = loopsOf l at hl
      rw [TailMove.withPairs_source, h₀.source_eq, List.append_nil] at hl
      have key : ∀ (l : List (Fin q)) (ps : List (Fin q × Fin q)), ps = loopsOf l →
          IsMergedCell D h (IsStandardCell D hR)
            (⟨q, PUnit.unit, (T₀.withPairs ps).source⟩ : State.{u} [])
            ⟨r, PUnit.unit, (T₀.withPairs ps).target⟩
            ((T₀.withPairs ps).push (L := ([] : List PUnit.{u + 1})) PUnit.unit) := by
        rintro l _ rfl
        exact h₀.isMergedPush hnat hinv hsame ht hj ha htr hjo hbi l
      exact key l ps hl

end BordismPresentation.Push
