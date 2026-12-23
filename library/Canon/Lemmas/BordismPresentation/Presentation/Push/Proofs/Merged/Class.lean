/-
Steps between merged states as composites of standard cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Cut.Depth
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Births
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Planar
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Pulls
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Interchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Split.Join

/-!
# The class of merged cells

Composites of standard cells, read between merged states, form a class to which every step without
letters reduces.  Forward composites between merged states lie in it, two with the same colours
differ by a planar loop, and planar loops of merged states lie in it, so planar loops of all
states, splits and pulls reduce as well.

## Main results

* `Push.isMergeBase_mergedCell`, `Push.reduces_planar`, `Push.isMergeClass_mergedCell`.
* `Push.isComposite_of_step`: steps between bouquets are composites of standard cells.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {hR : D.IsRibbon}
  {h : D.RigidityLaw} (hl : HasLayerLaws.{w, v, u₁, u} D) (he : HasEndsLaws.{w, v, u₁, u} D)
  (hB : D.BiadjointLaw) (hu : Forest.UnitsAgree D.leftUnit D.rightUnit)
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
  (hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit)
  (hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h)
  (hspan : ∀ (q g : ℕ) (ps : List (Fin q × Fin q)),
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hR g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)))
  (htr : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.transpose D hs.length []) (bouquetColours (a :: b :: hs)))
  (hjo : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPush.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.join D hs.length []) (bouquetColours (a :: b :: hs)))

include hnat in
/-- Exchanges of different colours cancel. -/
theorem exchange_cancel {k : ℕ} (c d : Fin k) (hcd : c ≠ d) :
    (ColourMap.pair D c c).pairNat d d ≪≫ (ColourMap.pair D d d).pairNat c c = Iso.refl _ :=
  pairNat_cancel D hcd.symm (hnat c) (hnat d)

include hl he hB hu hb ht hj ha hnat hsame hspan htr hjo

/-- **Merged cells are a base for reducing steps.** -/
theorem isMergeBase_mergedCell :
    IsMergeBase.{w, v, u₁, u} D (IsMergedCell D h (IsStandardCell D hR)) where
  comp := IsMergedCell.comp
  forward hm hz := (hz.isMergedCell hnat (exchange_cancel hnat) hsame ht hj ha htr hjo
    (fun hs => isMergedPush_birth hu _) hm).2
  unique hy hz hm := by
    obtain ⟨w, hw, e⟩ := Forward.exists_planar hb hB hu ht hj ha hy hz
    exact ⟨w, hw.isMergedCell hl he hnat (exchange_cancel hnat) hsame hspan hm, e⟩

variable
  (hcarried : ∀ {q r : ℕ} (M : DropMove D q r), M.IsGood → ∀ (ps : List (Fin q × Fin q))
    {x : EndsAut D (⟨q, PUnit.unit, ps⟩ : State.{u} [])},
    x ∈ segments D (endsColouring ps (L := ([] : List PUnit.{u + 1})) PUnit.unit) →
    ∃ x' ∈ segments D (endsColouring (M.map.mapPairs ps) (L := ([] : List PUnit.{u + 1}))
        PUnit.unit),
      (endsHom D ps (L := ([] : List PUnit.{u + 1})) PUnit.unit x).hom ≫
          M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps =
        M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps ≫
          (endsHom D (M.map.mapPairs ps) (L := ([] : List PUnit.{u + 1})) PUnit.unit x').hom)

omit hb htr hjo in
include hcarried in
/-- **Planar loops reduce**, as maps of colours carry twists of segments to such twists. -/
theorem reduces_planar {s : State.{u} []} {z : s.value D ⟶ s.value D} (hz : IsPlanar D s z) :
    Reduces D (IsMergedCell D h (IsStandardCell D hR)) z := by
  obtain ⟨x, hx, rfl⟩ := hz.exists_segments hl he
  obtain ⟨m, f, J, hJ⟩ := exists_isMerging D s
  obtain ⟨M, hM, -, e⟩ := hJ.forward.exists_isGood hB hu ht hj ha
  obtain ⟨q, c, ps⟩ := s
  obtain ⟨r, c', ps'⟩ := m
  change DropMove D q r at M
  obtain rfl : ps' = M.map.mapPairs ps := congrArg Sigma.fst e
  obtain rfl : J = M.push (L := ([] : List PUnit.{u + 1})) PUnit.unit ps :=
    eq_of_heq (Sigma.ext_iff.1 e).2
  obtain ⟨x', hx', e'⟩ := hcarried M hM ps hx
  obtain ⟨l, hl'⟩ := hJ.merged.exists_colours
  change List (Fin r) at l
  change M.map.mapPairs ps = loopsOf l at hl'
  have key : ∀ qs : List (Fin r × Fin r), qs = loopsOf l →
      ∀ y ∈ segments D (endsColouring qs (L := ([] : List PUnit.{u + 1})) PUnit.unit),
        IsMergedCell D h (IsStandardCell D hR) (⟨r, PUnit.unit, qs⟩ : State.{u} [])
          ⟨r, PUnit.unit, qs⟩ (endsHom D qs (L := ([] : List PUnit.{u + 1})) PUnit.unit y).hom := by
    rintro _ rfl y hy
    exact isMergedCell_endsHom hl he hnat (exchange_cancel hnat) hsame hspan r l hy
  exact ⟨_, _, f, f, _, _, _, hJ, hJ, key _ hl' x' hx', e'⟩

variable (hM : D.ModularityLaw) (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
  (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
  (hBS : HasBirthSquares D) (hBSS : HasBirthSlideSquares D) (hJS : HasJoinSquares D)
  (hAS : HasAssocSquares D) (hSS : HasSlideSquares D)
  (hjl : ∀ (a b : ℕ) (hs : List ℕ), IsMergedPull.{w, v, u₁, u} D h (IsStandardCell D hR)
    (.join D hs.length []) (bouquetColours (a :: b :: hs)))
  (hpush : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
    Reduces D (IsMergedCell D h (IsStandardCell D hR))
      (T.push (L := ([] : List PUnit.{u + 1})) PUnit.unit))
  (hpull : ∀ {q r : ℕ} {T : TailMove D q r}, IsPairMove D T →
    Reduces D (IsMergedCell D h (IsStandardCell D hR))
      (T.pull (L := ([] : List PUnit.{u + 1})) PUnit.unit))

include hcarried hM hP hT hBS hBSS hJS hAS hSS hjl hpush hpull

/-- **Every step without letters reduces to merged cells.** -/
theorem isMergeClass_mergedCell :
    IsMergeClass.{w, v, u₁, u} D (IsMergedCell D h (IsStandardCell D hR)) where
  toIsMergeBase := isMergeBase_mergedCell hl he hB hu hb ht hj ha hnat hsame hspan htr hjo
  split hc := fun ⟨_, _, hab, e, _⟩ =>
    (isMergeBase_mergedCell hl he hB hu hb ht hj ha hnat hsame hspan htr hjo).reduces_split
      hR hM hb ht hj ha hP hT hpush hpull
      (reduces_planar hl he hB hu ht hj ha hnat hsame hspan hcarried) hc hab e
  cut hc hcut :=
    (isMergeBase_mergedCell hl he hB hu hb ht hj ha hnat hsame hspan htr hjo).reduces_cut
      hBS hBSS hJS hAS hSS (fun _ _ hm => (isMergedCell_birth hu hm).2)
      (isMergedCell_pullAt_join hnat (exchange_cancel hnat) hsame hj hjl) hc hcut
  pairPush := hpush
  pairPull := hpull
  planar := reduces_planar hl he hB hu ht hj ha hnat hsame hspan hcarried

/-- **A step between bouquets is, read through their values, a composite of standard cells.** -/
theorem isComposite_of_step {hs hs' : List ℕ}
    {z : (bouquet.{u} hs).value D ⟶ (bouquet.{u} hs').value D}
    (hz : Step D (bouquet.{u} hs) (bouquet hs') z) :
    IsComposite D (IsStandardCell D hR)
      ((bouquetIso D h hs).inv ≫ z ≫ (bouquetIso D h hs').hom) := by
  have hm : ∀ hs : List ℕ, (bouquet.{u} hs).IsMerged := fun hs p hp => by
    change p ∈ bouquetPairs hs at hp
    rw [bouquetPairs_eq] at hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
    rfl
  exact IsMergedCell.composite_bouquet ((isMergeClass_mergedCell hl he hB hu hb ht hj ha hnat hsame
    hspan htr hjo hcarried hM hP hT hBS hBSS hJS hAS hSS hjl hpush hpull).mem_of_step (hm hs)
      (hm hs') hz)

end BordismPresentation.Push
