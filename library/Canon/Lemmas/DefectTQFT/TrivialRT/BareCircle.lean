/-
The circle around a line without sheets.
-/
import Canon.DefectTQFT.Bord.Spheres
import Canon.Lemmas.DefectTQFT.Bord.MapLabel
import Canon.Lemmas.DefectTQFT.TrivialRT.Tables

/-!
# The circle around a line without sheets

A circle in one region is isomorphic to the reversed one.

## Main result

* `DefectTQFT.class_reverse_bareCircle`
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex

local instance (i : Fin 4) : DecidableEq (bulkLabels.{u} 3 i) :=
  fun _ _ => isTrue (Subtype.ext (Subsingleton.elim _ _))

/-- The label of the region. -/
private abbrev theRegion : bulkLabels.{u} 3 3 := ⟨⟨⟩, rfl⟩

/-- A circle in one region. -/
private abbrev bareCircle : StratifiedComplex (bulkLabels.{u} 3) 2 :=
  circleSphere (L := bulkLabels.{u} 3) (n := 0) (fun i => i.elim0) fun _ => theRegion

private def bareSign (u : Finset ℕ) : ℤˣ :=
  if u = {0, 2} then -1 else 1

private theorem isTabulated_bareCircle : (bareCircle.{u}).IsTabulated (range 3) bareSign := by
  have hv : ∀ v, ((bareCircle.{u}).label {v}).isSome → v ∈ range 3 := fun v h => by
    change (circleLabel (L := bulkLabels.{u} 3) (n := 0) (fun i => i.elim0) (fun _ => theRegion)
      {v}).isSome at h
    simp only [circleLabel] at h
    split_ifs at h with h₁ h₂ h₃
    · have := congrArg Finset.card h₁
      rw [card_singleton, card_pair (by decide)] at this
      omega
    · simpa [circleSize] using h₂.2
    · simp at h₃
    · simp at h
  refine ⟨fun v h => hv v h, fun u hu => (if_pos hu).trans ?_⟩
  obtain ⟨x, hx, hc⟩ := hu
  have hx3 : (x.1 : ℕ) = 3 := congrArg Fin.val x.2.2
  have h1 : u.card ≠ 1 := by omega
  change (if u = {0, 2} then -1 else if u.card = 1 then _ else 1) = _
  rw [if_neg h1]
  rfl

private theorem isTabulated_reverse :
    (bareCircle.{u}).reverse.IsTabulated (range 3) fun s => -bareSign s :=
  ⟨isTabulated_bareCircle.{u}.1, fun u hu => by
    rw [orient_reverse (isTop_reverse.1 hu), isTabulated_bareCircle.{u}.2 u (isTop_reverse.1 hu)]⟩

private theorem equivalent_reverse : Equivalent (bareCircle.{u}).reverse bareCircle.{u} := by
  refine isTabulated_reverse.{u}.equivalent isTabulated_bareCircle.{u} (fun v => (3 - v) % 3)
    ?_ ?_ ?_ ?_
  all_goals decide +kernel

/-- **A circle in one region** is isomorphic to the reversed one. -/
theorem class_reverse_bareCircle {L : Fin 4 → Type u} (wall : Fin 0 → L 2 × ℤˣ) (r : L 3) :
    Class.mk (circleSphere wall fun _ => r).reverse = Class.mk (circleSphere wall fun _ => r) := by
  let f : ∀ i, bulkLabels.{u} 3 i → L i := fun i x => x.2 ▸ r
  have hw : wall = fun i => i.elim0 := funext fun i => i.elim0
  have hl : ∀ s, ((bareCircle.{u}).mapLabel f).label s =
      (circleSphere (L := L) (n := 0) (fun i => i.elim0) fun _ => r).label s := fun s => by
    simp only [StratifiedComplex.mapLabel, bareCircle, circleSphere, circleLabel, circleVertexLabel]
    split_ifs <;> first | rfl | omega
  have h : (bareCircle.{u}).mapLabel f = circleSphere wall fun _ => r := by
    subst hw
    refine ext_of_isTop hl fun s hs => ?_
    obtain ⟨x, hx, hc⟩ := hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    refine (if_pos ⟨y, hy, hc⟩).trans ((if_pos ⟨_, (hl s).symm.trans hx, hc⟩).trans ?_).symm
    simp [circleVertexSign]
  rw [← h, ← mapLabel_reverse]
  exact class_mk_eq_mk_iff.2 (equivalent_reverse.{u}.mapLabel f)

end DefectTQFT
