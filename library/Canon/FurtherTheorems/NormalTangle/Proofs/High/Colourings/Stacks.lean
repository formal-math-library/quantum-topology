/-
Colourings of stacks of framed tangles.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Vertical
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Stacks
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Colourings of stacks of framed tangles

A colouring of a stack is a pair of colourings of the two parts that agree in the middle.

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_of_isStack`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b c : List Bool} {L : FramedCurves k a c} {M : FramedCurves k a b}
  {N : FramedCurves k b c} {S : Type*} [MulAction ℤˣ S] {t : ℝ}

/-- The two tangles of a stack are pressed to its two parts. -/
theorem exists_presses (h : L.IsStack M N) : ∃ t ∈ Ioo (0 : ℝ) 1,
    Presses (fun r => min r t) (Ici t) M L ∧ Presses (fun r => max r t) (Iic t) N L := by
  obtain ⟨t, ht, hM, hN, hLM, hLN⟩ := h.exists_cut
  refine ⟨t, ht, ⟨by fun_prop, fun r hr => ⟨le_min hr.1 ht.1.le, (min_le_left _ _).trans hr.2⟩,
    ordConnected_Ici, ⟨b, hM⟩, fun r => ?_, ?_⟩, ⟨by fun_prop,
    fun r hr => ⟨hr.1.trans (le_max_left _ _), max_le hr.2 ht.2.le⟩, ordConnected_Iic, ⟨b, hN⟩,
    fun r => ?_, ?_⟩⟩
  · rcases le_total r t with hr | hr
    · exact .inl (min_eq_left hr)
    · exact .inr ⟨hr, (min_eq_right hr).ge⟩
  · rintro x ⟨r, hr⟩
    exact hLM x (hr ▸ min_le_right r t)
  · rcases le_total r t with hr | hr
    · exact .inr ⟨hr, (max_eq_right hr).le⟩
    · exact .inl (max_eq_left hr)
  · rintro x ⟨r, hr⟩
    exact hLN x (hr ▸ le_max_right r t)

/-- The rows in the middle agree. -/
theorem map_top_eq_map_bottom (ht : t ∈ Ioo (0 : ℝ) 1) (h : Presses (fun r => min r t) (Ici t) M L)
    (h' : Presses (fun r => max r t) (Iic t) N L) :
    (top M).map h.keepsBases.map = (bottom N).map h'.keepsBases.map := by
  have h1 := h.isRow (isRow_top M)
  have h2 := h'.isRow (isRow_bottom N)
  rw [min_eq_right ht.2.le] at h1
  rw [max_eq_right ht.1.le] at h2
  exact h1.eq h2

/-- Two colourings that agree in the middle. -/
theorem existsUnique_colouring_of_isStack (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : Presses (fun r => min r t) (Ici t) M L) (h' : Presses (fun r => max r t) (Iic t) N L)
    {C : Colouring M S} {D : Colouring N S} (hCD : (top M).map C.colour = (bottom N).map D.colour) :
    ∃! E : Colouring L S, h.keepsBases.pull E = C ∧ h'.keepsBases.pull E = D := by
  refine existsUnique_colouring_of_pieces _ _ (fun z => ?_) (fun _ _ => h.colour_eq C)
    (fun _ _ => h'.colour_eq D) fun y y' e => ?_
  · rcases le_total (z.1.1 height) t with hz | hz
    · exact .inl (h.exists_map_eq (min_eq_left hz))
    · exact .inr (h'.exists_map_eq (max_eq_left hz))
  · have h1 : min (y.1.1 height) t = max (y'.1.1 height) t := by
      simpa [KeepsBases.map] using congrArg (fun z : lifts L => z.1.1 height) e
    have h2 : mapCoord height (fun r => min r t) y.1.1 height = min 1 t := by
      rw [mapCoord_self, min_eq_right ht.2.le]
      exact le_antisymm (min_le_right _ _) (h1 ▸ le_max_right _ _)
    obtain ⟨_, h3, h4⟩ := ((h.isRow (isRow_top M)).mem_iff _ (h.keepsBases.map y).2.1).1 h2
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h3
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨ε, hε⟩ := exists_smul_eq h4
    have h5 := List.getElem_of_eq (map_top_eq_map_bottom ht h h') (i := i) (by simpa using hi)
    have h6 := List.getElem_of_eq hCD (i := i) (by simpa using hi)
    rw [List.getElem_map, List.getElem_map] at h5 h6
    rw [h.colour_eq C (y' := ε • (top M)[i]) hε.symm, C.colour_smul, h6, ← D.colour_smul]
    refine h'.colour_eq D (Eq.trans ?_ (hε.trans e))
    exact congrArg (ε • ·) h5.symm

/-- A finite set is counted by the fibres of a map. -/
theorem card_eq_finsum_fibre {X Y : Type*} [Finite X] (φ : X → Y) :
    Nat.card X = ∑ᶠ y, Nat.card {x // φ x = y} := by
  classical
  have := Fintype.ofFinite X
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image φ) _ fun y hy => ?_,
    Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_image φ]
  · exact Finset.sum_congr rfl fun y _ => by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · obtain ⟨⟨x, rfl⟩⟩ := (Nat.card_ne_zero.1 hy).1
    simp

/-- **Stacks.** -/
theorem numColourings_of_isStack [Finite (Colouring L S)] (h : L.IsStack M N) (x z : List S) :
    numColourings L x z = ∑ᶠ y, numColourings M x y * numColourings N y z := by
  obtain ⟨t, ht, hM, hN⟩ := exists_presses h
  have hb : bottom L = _ := (isRow_bottom L).eq (min_eq_left ht.1.le ▸ hM.isRow (isRow_bottom M))
  have ht' : top L = _ := (isRow_top L).eq (max_eq_left ht.2.le ▸ hN.isRow (isRow_top N))
  have h1 : ∀ E : Colouring L S, ((bottom L).map E.colour = x ∧ (top L).map E.colour = z) ↔
      (bottom M).map (hM.keepsBases.pull E).colour = x ∧
        (top N).map (hN.keepsBases.pull E).colour = z := fun E => by
    rw [hb, ht', List.map_map, List.map_map]
    rfl
  have h2 : ∀ E : Colouring L S, (top M).map (hM.keepsBases.pull E).colour =
      (bottom N).map (hN.keepsBases.pull E).colour := fun E => by
    have := congrArg (List.map E.colour) (map_top_eq_map_bottom ht hM hN)
    rwa [List.map_map, List.map_map] at this
  rw [numColourings, card_eq_finsum_fibre fun E => (top M).map (hM.keepsBases.pull E.1).colour]
  refine finsum_congr fun y => ?_
  rw [numColourings, numColourings, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun E => (⟨hM.keepsBases.pull E.1.1, ((h1 E.1.1).1 E.1.2).1, E.2⟩,
      ⟨hN.keepsBases.pull E.1.1, (h2 E.1.1).symm.trans E.2, ((h1 E.1.1).1 E.1.2).2⟩))
    ⟨fun E E' e => ?_, fun ⟨C, D⟩ => ?_⟩)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Subtype.ext (Subtype.ext ((existsUnique_colouring_of_isStack ht hM hN (h2 E'.1.1)).unique
      ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩ ⟨rfl, rfl⟩))
  · obtain ⟨E, ⟨hC, hD⟩, -⟩ := existsUnique_colouring_of_isStack ht hM hN (C.2.2.trans D.2.1.symm)
    exact ⟨⟨⟨E, (h1 E).2 (by rw [hC, hD]; exact ⟨C.2.1, D.2.2⟩)⟩, by rw [hC]; exact C.2.2⟩,
      Prod.ext (Subtype.ext hC) (Subtype.ext hD)⟩

end FieldTheoryResults.FramedCurves
