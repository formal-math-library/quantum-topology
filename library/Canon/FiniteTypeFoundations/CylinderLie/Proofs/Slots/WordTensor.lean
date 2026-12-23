/-
Juxtapositions of classes presented by words.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WordStack
import Canon.FiniteTypeFoundations.Cobordism.TensorClass
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedPresents
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Exists
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Juxtapositions of words

If two words of slabs present two Lagrangian classes, the right word between the bottom ends of
the left one and nothing, and above it the left word with the top ends of the right one after it,
present the juxtaposition.  Words on disjoint strands change places.

## Main results

* `FiniteTypeFoundations.ofWord_interchange`, `FiniteTypeFoundations.PresentsWord.tensor`.
-/

open CategoryTheory MonoidalCategory TangleB
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

/-- Words on disjoint strands change places. -/
theorem ofWord_interchange {a a' b b' : List Bool} {A B : List (Slab RibbonCat.sig)}
    (hA : IsPath a A a') (hB : IsPath b B b')
    (h : IsPath (a ++ b) (A.map (Slab.addRight b) ++ B.map (Slab.addLeft a')) (a' ++ b'))
    (h' : IsPath (a ++ b) (B.map (Slab.addLeft a) ++ A.map (Slab.addRight b')) (a' ++ b')) :
    RibbonCat.ofWord _ h = RibbonCat.ofWord _ h' := by
  rw [RibbonCat.ofWord_append (hA.addRight b) (hB.addLeft a'),
    RibbonCat.ofWord_append (hB.addLeft a) (hA.addRight b'),
    RibbonCat.ofWord_map_addRight b hA, RibbonCat.ofWord_map_addLeft a' hB,
    RibbonCat.ofWord_map_addLeft a hB, RibbonCat.ofWord_map_addRight b' hA]
  exact (whisker_exchange _ _).symm

namespace PresentsWord

variable {g f h k : ℕ}

/-- **Words juxtapose**: the right word, and above it the left one, present the juxtaposition. -/
theorem tensor {Wx Wy : List (Slab RibbonCat.sig)} {x : LagrangianClass g f}
    {y : LagrangianClass h k} (hx : PresentsWord (pairSigns f) (pairSigns g) Wx x.1)
    (hy : PresentsWord (pairSigns k) (pairSigns h) Wy y.1) :
    PresentsWord (pairSigns (f + k)) (pairSigns (g + h))
      (Wy.map (Slab.addLeft (pairSigns f)) ++ Wx.map (Slab.addRight (pairSigns h)))
      (LagrangianClass.tensor x y).1 := by
  obtain ⟨c, S, T, M, A, hS, hT, hxM, hA, htA, hbA, hpA, hWx, heA⟩ :=
    hx.exists_straight (CylinderLie.leftBracketedWord g) (CylinderLie.leftBracketedWord f)
      (CylinderLie.length_word g) (CylinderLie.length_word f)
  obtain ⟨c', S', T', N, B, hS', hT', hyN, hB, htB, hbB, hpB, hWy, heB⟩ :=
    hy.exists_straight (CylinderLie.leftBracketedWord h) (CylinderLie.leftBracketedWord k)
      (CylinderLie.length_word h) (CylinderLie.length_word k)
  obtain ⟨P, hP⟩ := Cobordism.exists_isTensor M N
  obtain ⟨R, ι, κ, hJux, hR⟩ := BottomTopTangle.exists_presents_tensor hT hT' hP
  obtain ⟨L, hL⟩ := exists_isCircleLinkingMatrix S
  obtain ⟨L', hL'⟩ := exists_isCircleLinkingMatrix S'
  obtain ⟨D, hD⟩ := QTangleDecomposition.exists_isBeside A B
  obtain ⟨S₃, hS₃, -, hD₃⟩ := hJux.exists_presents_beside hS.isSurgeryPresentation
    hS'.isSurgeryPresentation hL hL' hA hB hD
  have hbA' : boundarySigns A.bottom = pairSigns f := by
    rw [hbA, boundarySigns_bulletWord, CylinderLie.length_word]; rfl
  have htB' : boundarySigns B.top = pairSigns h := by
    rw [htB, boundarySigns_bulletWord, CylinderLie.length_word]; rfl
  have hbD : boundarySigns D.bottom = pairSigns (f + k) := by
    rw [hD.bottom, hbA, hbB, ← map_mul, boundarySigns_bulletWord, NonAssocWord.length_mul,
      CylinderLie.length_word, CylinderLie.length_word]
    rfl
  have hword : D.slabWord = B.slabWord.map (Slab.addLeft (pairSigns f)) ++
      A.slabWord.map (Slab.addRight (pairSigns h)) := by
    rw [hD.slabWord_eq, hbA', htB']
  have p₁ := hpB.addLeft (pairSigns f)
  have p₂ := hpA.addRight (pairSigns h)
  have q₁ := hWy.addLeft (pairSigns f)
  have q₂ := hWx.addRight (pairSigns h)
  rw [pairSigns_add, pairSigns_add]
  refine ⟨c + c', S₃, D.renamed (sideComponents g f c h k c'), hS₃.hasStandardEnds, hD₃,
    ⟨R, P, hS₃, hR, ?_⟩, hbD.trans (pairSigns_add f k), ?_, q₁.append q₂, ?_⟩
  · show _ = CobordismClass.tensor x.1 y.1
    rw [← hxM, ← hyN, CobordismClass.tensor_mk hP]
  · show IsPath _ D.slabWord _
    exact hword ▸ p₁.append p₂
  · refine (RibbonCat.ofWord_congr hword _ (p₁.append p₂)).trans ?_
    rw [RibbonCat.ofWord_append p₁ p₂, RibbonCat.ofWord_append q₁ q₂,
      RibbonCat.ofWord_map_addLeft _ hpB p₁, RibbonCat.ofWord_map_addLeft _ hWy q₁,
      RibbonCat.ofWord_map_addRight _ hpA p₂, RibbonCat.ofWord_map_addRight _ hWx q₂, heA, heB]

end PresentsWord

end FiniteTypeFoundations

end
