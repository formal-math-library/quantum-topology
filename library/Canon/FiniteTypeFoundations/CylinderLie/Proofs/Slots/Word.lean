/-
Words of slabs with a braid inserted in a slot present classes of cobordisms.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.Crossings
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Unique
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Stacking.WordDrawing

/-!
# Insertion of braids in slots

A word of slabs presents one class, and a pure braid inserted in a slot matters only as a braid.

## Main definitions

* `FiniteTypeFoundations.IsDeep`.

## Main results

* `FiniteTypeFoundations.PresentsWord.eq_of_ofWord_eq`: a word presents one class, and only its
  morphism matters.
-/

open TangleB
open Autonomous.WordCat (Slab IsPath)
open Canon (BraidGroup BraidWord)
open Canon.BraidGroup (ofWord pureBraidGroup)

noncomputable section

namespace FiniteTypeFoundations

variable {g f n k : ℕ}

/-- A braid word is of depth `k`: its braid is in the term `k`, counted from `0`, of the lower
central series of the pure braids. -/
def IsDeep (k : ℕ) {n : ℕ} (x : BraidWord n) : Prop :=
  ofWord x ∈ (pureBraidGroup n).lowerCentralSeries k

/-- A deep braid is pure. -/
theorem IsDeep.mem_pureBraidGroup {x : BraidWord n} (h : IsDeep k x) :
    ofWord x ∈ pureBraidGroup n :=
  Subgroup.lowerCentralSeries_le_self _ k h

/-- Depth is kept by every smaller number. -/
theorem IsDeep.mono {x : BraidWord n} {j : ℕ} (h : IsDeep k x) (hj : j ≤ k) : IsDeep j x :=
  Subgroup.lowerCentralSeries_antitone _ hj h

variable {v w : List Bool} {W W' W₁ W₂ : List (Slab RibbonCat.sig)} {x y : CobordismClass g f}
  {M : List Bool}

namespace PresentsWord

/-- A word which presents a class is a path. -/
theorem isPath (h : PresentsWord v w W x) : IsPath v W w := by
  obtain ⟨-, -, -, -, -, -, -, -, hW, -⟩ := h
  exact hW

/-- A tangle with standard ends and a diagram presents the word of its diagram. -/
theorem of_diagram {c : ℕ} {S : FramedTangleB (g + f) c}
    {D : QTangleDecomposition (ArcIndex g f ⊕ Fin c)} (hS : HasStandardEnds S)
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin c))) S)
    (hx : IsPresentedClass S x) :
    PresentsWord (boundarySigns D.bottom) (boundarySigns D.top) D.slabWord x :=
  ⟨c, S, D, hS, hD, hx, rfl, D.isPath_slabWord, D.isPath_slabWord, rfl⟩

/-- Only the morphism of a word matters. -/
theorem congr (h : PresentsWord v w W x) (h' : IsPath v W' w)
    (e : ∀ hW : IsPath v W w, RibbonCat.ofWord W hW = RibbonCat.ofWord W' h') :
    PresentsWord v w W' x := by
  obtain ⟨c, S, D, hS, hP, hx, hv, hD, hW, he⟩ := h
  exact ⟨c, S, D, hS, hP, hx, hv, hD, h', he.trans (e hW)⟩

/-- **Words with one morphism present one class.** -/
theorem eq_of_ofWord_eq (h : PresentsWord v w W x) (h' : PresentsWord v w W' y)
    (e : ∀ (hW : IsPath v W w) (hW' : IsPath v W' w),
      RibbonCat.ofWord W hW = RibbonCat.ofWord W' hW') : x = y := by
  obtain ⟨c, S, D, -, hP, hx, rfl, hD, hW, he⟩ := h
  obtain ⟨c', S', D', -, hP', hy, hv', hD', hW', he'⟩ := h'
  obtain rfl : boundarySigns D.top = w := isPath_target_eq D.isPath_slabWord hD
  have htop : boundarySigns D'.top = boundarySigns D.top :=
    isPath_target_eq (hv' ▸ D'.isPath_slabWord) hD'
  have hC : (FramedHom.stacking.wordClass D.slabWord hD).IsClassOf S := hP.isClassOf_slabWord
  have hC' : (FramedHom.stacking.wordClass D'.slabWord hD').IsClassOf S' :=
    (show ∀ (a b : List Bool) (_ : boundarySigns D'.bottom = a) (_ : boundarySigns D'.top = b)
        (h : IsPath a D'.slabWord b), (FramedHom.stacking.wordClass D'.slabWord h).IsClassOf S' by
      rintro a b rfl rfl h
      exact hP'.isClassOf_slabWord) _ _ hv' htop hD'
  have heq : FramedHom.stacking.wordClass D.slabWord hD =
      FramedHom.stacking.wordClass D'.slabWord hD' := by
    rw [← FramedHom.Stacking.real_ofWord, ← FramedHom.Stacking.real_ofWord,
      he.trans ((e hW hW').trans he'.symm)]
  rw [← heq] at hC'
  obtain ⟨-, rfl⟩ := hC.components hC'
  exact hx.eq_of_freeEndIsotopic (hC.freeEndIsotopic hC') hy

/-- A word presents one class. -/
theorem unique (h : PresentsWord v w W x) (h' : PresentsWord v w W y) : x = y :=
  h.eq_of_ofWord_eq h' fun _ _ => rfl

end PresentsWord

/-- Crossings above others join the part of the word above the slot. -/
theorem insertAt_append (a b : List (ℕ × Bool)) :
    insertAt W₁ M (a ++ b) W₂ = insertAt W₁ M a (crossingSlabs b (permuteBy a M) ++ W₂) := by
  simp [insertAt, crossingSlabs_append, List.append_assoc]

/-- Crossings below others join the part of the word below the slot. -/
theorem insertAt_append' (a b : List (ℕ × Bool)) :
    insertAt W₁ M (a ++ b) W₂ = insertAt (W₁ ++ crossingSlabs a M) (permuteBy a M) b W₂ := by
  simp [insertAt, crossingSlabs_append, List.append_assoc]

/-- A word with a pure braid inserted is a path. -/
theorem isPath_insertAt {b : BraidWord n} (hb : ofWord b ∈ pureBraidGroup n) (hM : M.length = n)
    (h₁ : IsPath v W₁ M) (h₂ : IsPath M W₂ w) : IsPath v (insertAt W₁ M (positions b) W₂) w :=
  (h₁.append (isPath_crossingSlabs_of_pure hb hM)).append h₂

/-- Only the braid of the inserted word matters. -/
theorem PresentsWord.insertAt_congr {b b' : BraidWord n} (e : ofWord b = ofWord b')
    (hb : ofWord b ∈ pureBraidGroup n) (hM : M.length = n) (h₁ : IsPath v W₁ M)
    (h₂ : IsPath M W₂ w) (h : PresentsWord v w (insertAt W₁ M (positions b) W₂) x) :
    PresentsWord v w (insertAt W₁ M (positions b') W₂) x := by
  have hp := isPath_crossingSlabs_of_pure hb hM
  have hp' := isPath_crossingSlabs_of_pure (v := b') (e ▸ hb) hM
  refine h.congr ((h₁.append hp').append h₂) fun _ => ?_
  show RibbonCat.ofWord _ ((h₁.append hp).append h₂) = _
  rw [RibbonCat.ofWord_append (h₁.append hp) h₂, RibbonCat.ofWord_append h₁ hp,
    ofWord_crossingSlabs_congr e hM hp hp']
  rfl

end FiniteTypeFoundations
