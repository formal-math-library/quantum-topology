/-
Composites of classes presented by words: the two words with a row of clasps between them.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Word
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.ClaspProduct
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Straight
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CircleLinkingExists
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.BesideSame
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Existence

/-!
# Composites of words

If two words of slabs present two composable Lagrangian classes, the lower word, a row of clasps
and the upper word together present the composite.

## Main definitions and results

* `FiniteTypeFoundations.claspSlabs`, `FiniteTypeFoundations.IsClaspRow.slabWord_eq`.
* `FiniteTypeFoundations.PresentsWord.comp`.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

open CylinderLie (leftBracketedWord length_word)

variable {g f h : ℕ}

/-- The signs of arcs side by side are those of the first ones and of the others. -/
theorem pairSigns_add (a b : ℕ) : pairSigns (a + b) = pairSigns a ++ pairSigns b := by
  rw [pairSigns, pairSigns, pairSigns, ← List.flatten_append, List.replicate_append_replicate]

/-- The slabs of a row of `g` clasps, the last one lowest. -/
def claspSlabs (g : ℕ) : List (Slab RibbonCat.sig) :=
  (List.range g).reverse.flatMap fun i => QTangleDecomposition.tangleT.slabWord.map fun s =>
    (s.addRight (pairSigns (g - 1 - i))).addLeft (pairSigns i)

/-- Two rows of clasps side by side, the right one lower. -/
theorem claspSlabs_add (a b : ℕ) :
    claspSlabs (a + b) = (claspSlabs b).map (Slab.addLeft (pairSigns a)) ++
      (claspSlabs a).map (Slab.addRight (pairSigns b)) := by
  simp only [claspSlabs, List.range_add, List.reverse_append, ← List.map_reverse,
    List.flatMap_append, List.flatMap_map, List.map_flatMap, List.map_map]
  congr 1 <;> refine List.flatMap_congr fun i hi => ?_ <;>
    refine List.map_congr_left fun s _ => ?_ <;>
    have hi' : i < _ := List.mem_range.1 (List.mem_reverse.1 hi)
  · rw [show a + b - 1 - (a + i) = b - 1 - i by omega, pairSigns_add]
    simp [Slab.addLeft, Slab.addRight]
  · rw [show a + b - 1 - i = (a - 1 - i) + b by omega, pairSigns_add]
    simp [Slab.addLeft, Slab.addRight]

/-- The ends and slabs of a row of clasps do not depend on its bracketing. -/
theorem IsClaspRow.slabWord_eq {DT : QTangleDecomposition (ArcIndex g g)} {x : NonAssocWord Unit}
    (hx : IsClaspRow DT x) :
    boundarySigns DT.top = pairSigns g ∧ boundarySigns DT.bottom = pairSigns g ∧
      DT.slabWord = claspSlabs g := by
  induction hx with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | single =>
    refine ⟨rfl, rfl, ?_⟩
    show QTangleDecomposition.tangleT.slabWord = _
    simp [claspSlabs, pairSigns, Slab.addLeft, Slab.addRight]
  | @beside a b A B D v w _ _ hD hA hB =>
    have hs : ∀ u u' : NonAssocWord Bool,
        boundarySigns (u * u') = boundarySigns u ++ boundarySigns u' := fun u u' => by
      simp only [boundarySigns, Kontsevich.Level.signList_mul, List.map_append]
    refine ⟨?_, ?_, ?_⟩
    · show boundarySigns D.top = _
      rw [hD.top, hs, hA.1, hB.1, pairSigns_add]
    · show boundarySigns D.bottom = _
      rw [hD.bottom, hs, hA.2.1, hB.2.1, pairSigns_add]
    · show D.slabWord = _
      rw [hD.slabWord_eq, hA.2.1, hB.1, hA.2.2, hB.2.2, claspSlabs_add]

namespace PresentsWord

/-- A word from and to the signs of pairs is that of a diagram of a straight presentation with
any bracketings. -/
theorem exists_straight {W : List (Slab RibbonCat.sig)} {x : CobordismClass g f}
    (hx : PresentsWord (pairSigns f) (pairSigns g) W x) (u u' : NonAssocWord Unit)
    (hu : u.length = g) (hu' : u'.length = f) :
    ∃ (c : ℕ) (S : FramedTangleB (g + f) c) (B : BottomTopTangle g f) (M : Cobordism g f)
      (D : QTangleDecomposition (ArcIndex g f ⊕ Fin c)),
      IsStraightPresentation S B (fun _ => 1) ∧ B.Presents M ∧ Quot.mk _ M = x ∧
      D.Presents (presentationComponents g f c) S ∧ D.top = bulletWord u ∧
      D.bottom = bulletWord u' ∧
      ∃ (hD : IsPath (pairSigns f) D.slabWord (pairSigns g))
        (hW : IsPath (pairSigns f) W (pairSigns g)),
        RibbonCat.ofWord D.slabWord hD = RibbonCat.ofWord W hW := by
  obtain ⟨c, S₀, D₀, hS₀, hP₀, hx, hv, hD₀, hW, he⟩ := hx
  obtain ⟨S, B, hiso, hS⟩ := hS₀.exists_isStraightPresentation
  obtain ⟨M, hM⟩ := B.exists_presents
  have hxM : Quot.mk _ M = x :=
    (hx.eq_of_freeEndIsotopic hiso.symm ⟨B, M, hS.isSurgeryPresentation, hM, rfl⟩).symm
  obtain ⟨D, hD, ht, hb⟩ :=
    QTangleDecomposition.exists_presents_boundary hS.isSurgeryPresentation u u' hu hu'
  have hb' : boundarySigns D.bottom = pairSigns f := by
    rw [hb, boundarySigns_bulletWord, hu']; rfl
  have ht' : boundarySigns D.top = pairSigns g := by
    rw [ht, boundarySigns_bulletWord, hu]; rfl
  have hp : IsPath (pairSigns f) D.slabWord (pairSigns g) := hb' ▸ ht' ▸ D.isPath_slabWord
  refine ⟨c, S, B, M, D, hS, hM, hxM, hD, ht, hb, hp, hW, .trans ?_ he⟩
  have cast : ∀ {a b : List Bool} {E : QTangleDecomposition (ArcIndex g f ⊕ Fin c)}
      {T : FramedTangleB (g + f) c}, boundarySigns E.bottom = a → boundarySigns E.top = b →
      E.Presents (presentationComponents g f c) T → ∀ h : IsPath a E.slabWord b,
      (FramedHom.stacking.wordClass E.slabWord h).IsClassOf T := by
    rintro a b E T rfl rfl hE h
    exact hE.isClassOf_slabWord
  exact FramedHom.stacking.ofWord_eq_of_wordClass_eq _ _ hp hD₀ ((cast hb' ht' hD hp).eq
    ((cast hv (isPath_target_eq (hv ▸ D₀.isPath_slabWord) hD₀) hP₀ hD₀).of_freeEndIsotopic
      hiso.symm))

/-- **Words compose**: the lower word, a row of clasps and the upper word present the
composite of any two classes. -/
theorem comp_class {Wx Wy : List (Slab RibbonCat.sig)} {x : CobordismClass h g}
    {y : CobordismClass g f} (hx : PresentsWord (pairSigns g) (pairSigns h) Wx x)
    (hy : PresentsWord (pairSigns f) (pairSigns g) Wy y) :
    PresentsWord (pairSigns f) (pairSigns h) (Wy ++ claspSlabs g ++ Wx)
      (CobordismClass.comp x y) := by
  obtain ⟨l, SN, BN, N, DN, hSN, hN, hxN, hDN, htN, hbN, hpN, hWx, heN⟩ :=
    hx.exists_straight (leftBracketedWord h) (leftBracketedWord g) (length_word h)
      (length_word g)
  obtain ⟨k, SM, BM, M, DM, hSM, hM, hyM, hDM, htM, hbM, hpM, hWy, heM⟩ :=
    hy.exists_straight (leftBracketedWord g) (leftBracketedWord f) (length_word g)
      (length_word f)
  obtain ⟨LkN, hLkN⟩ := exists_isCircleLinkingMatrix SN
  obtain ⟨LkM, hLkM⟩ := exists_isCircleLinkingMatrix SM
  obtain ⟨DT, hrow, -⟩ := exists_claspDiagram 1 (leftBracketedWord g) (length_word g)
  obtain ⟨P, TP, n, S, Lk, D, m, D₂, c, c₂, -, hP, -, hTP, hS, -, hD, hs, hs₂, -⟩ :=
    stackPresents M N BM BN SM SN LkM LkN DM DN DT _ hM hSM hLkM
      hDM hN hSN hLkN hDN (length_word g) hrow htM hbN
  obtain ⟨htT, hbT, hT⟩ := hrow.slabWord_eq
  have hpT : IsPath (pairSigns g) (claspSlabs g) (pairSigns g) := by
    have h := DT.isPath_slabWord
    rw [htT, hbT, hT] at h
    exact h
  have hword : D.slabWord = DM.slabWord ++ claspSlabs g ++ DN.slabWord := by
    rw [← hT]
    simp only [QTangleDecomposition.slabWord, hs.levels, hs₂.levels, List.map_append,
      List.reverse_append, List.flatten_append, List.append_assoc]
  have hbD : boundarySigns D.bottom = pairSigns f := by
    rw [hs.bottom, hs₂.bottom, hbM, boundarySigns_bulletWord, length_word]; rfl
  refine ⟨n, S, D, hS.hasStandardEnds, hD, ⟨TP, P, hS, hTP, hP.trans ?_⟩, hbD,
    hword ▸ (hpM.append hpT).append hpN, (hWy.append hpT).append hWx, ?_⟩
  · rw [hxN, hyM]
  · simp only [hword]
    rw [RibbonCat.ofWord_append (hpM.append hpT) hpN, RibbonCat.ofWord_append hpM hpT,
      RibbonCat.ofWord_append (hWy.append hpT) hWx, RibbonCat.ofWord_append hWy hpT, heN, heM]

/-- The case of Lagrangian classes. -/
theorem comp {Wx Wy : List (Slab RibbonCat.sig)} {x : LagrangianClass h g}
    {y : LagrangianClass g f} (hx : PresentsWord (pairSigns g) (pairSigns h) Wx x.1)
    (hy : PresentsWord (pairSigns f) (pairSigns g) Wy y.1) :
    PresentsWord (pairSigns f) (pairSigns h) (Wy ++ claspSlabs g ++ Wx)
      (LagrangianClass.comp x y).1 :=
  comp_class hx hy

end PresentsWord

end FiniteTypeFoundations

end
