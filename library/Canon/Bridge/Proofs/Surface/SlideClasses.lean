/-
Powers of the twists followed by the flat slide, up to homotopy relative to the points.
-/
import Canon.Bridge.Proofs.Surface.ShiftedSlide
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide.Conjugate

/-!
# Powers of the flat composite up to homotopy relative to the marked points

The twists in the handles followed by the flat slide act on the arcs between the marked points
as those of the other part of the library do.  So no power is homotopic to the identity relative to the
points, and powers of two of them which are conjugate by a map fixing the points have the same
turns.

## Main definitions

* `QuantumRep.flatPowerMap`: a power of the composite as a continuous map.

## Main results

* `QuantumRep.not_homotopicRel_id_flatPowerMap`: no power is trivial;
* `QuantumRep.range_eq_of_homotopicRel_conj`: conjugate powers have the same turns.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface

variable {g : ℕ}

/-- The action on loop classes depends on the map only up to homotopy fixing the base point. -/
theorem pointClassMap_congr_homotopicRel {f f' : C(Surface g, Surface g)} {P : Set (Surface g)}
    (hff : f.HomotopicRel f' P) {a b : Surface g} (haP : a ∈ P) (ha : a ∈ quarter g (true, true))
    (hb : b ∈ quarter g (true, true)) (h : f a = b) (h' : f' a = b) (v : Fin g → ℤ × ℤ) :
    pointClassMap f ha hb h v = pointClassMap f' ha hb h' v := by
  obtain ⟨γ, rfl⟩ := exists_handleClass_eq v
  simp only [pointClassMap_handleClass]
  refine congrArg (fun y => (handleClass g (basedLoop hb y)).toAdd) ?_
  obtain ⟨δ, hδ⟩ : ∃ δ, (basedLoop ha).symm γ = δ := ⟨_, rfl⟩
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, comp_apply, hδ,
    FundamentalGroup.mapOfEq_apply]
  induction δ using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨F⟩ := hff
  refine Path.Homotopic.Quotient.eq.2 ⟨?_⟩
  refine ⟨⟨⟨fun q => F (q.1, p q.2), by fun_prop⟩, fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩
  · exact F.apply_zero _
  · exact F.apply_one _
  · have hp : p s ∈ P := by rcases hs with rfl | rfl <;> simpa using haP
    exact F.eq_fst t hp

/-- A power of the twists followed by the flat slide. -/
def flatPowerMap (hg : 0 < g) (n : ℕ) (k : ℕ → ℤ) (m : ℕ) : C(Surface g, Surface g) :=
  ⟨(⇑(flatWordSlide hg n k))^[m], (flatWordSlide hg n k).continuous.iterate m⟩

/-- Relative to the points a power is homotopic to that power of the composite of the other
part of the library. -/
theorem homotopicRel_flatPowerMap (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) (m : ℕ)
    (Φ : C(Surface g, Surface g))
    (hΦ : ⇑Φ = (⇑(wordSlide hg n k : Surface g ≃ₜ Surface g))^[m]) :
    (flatPowerMap (g := g) (by omega) n k m).HomotopicRel Φ
      (slidePoints (g := g) (by omega) n : Set (Surface g)) :=
  (homotopicRel_flatWordSlide hg n k).iterate_fixing (fun p hp => by
    obtain ⟨i, hi, rfl⟩ := mem_slidePoints.1 (Finset.mem_coe.1 hp)
    exact flatWordSlide_slidePoint hg hi k) m rfl hΦ

/-- A power shifts the arcs between the points as the power of the twists, conjugated by the
turns. -/
theorem shiftsArcs_flatPowerMap (hg : 2 ≤ g) (n : ℕ) (k : ℕ → ℤ) (m : ℕ) :
    ShiftsArcs (flatPowerMap (g := g) (by omega) n k m)
      (slidePoints (g := g) (by omega) n : Set (Surface g))
      (⇑(loopAction (handleWord g k g) (handleWord_base k g)))^[m]
      (iterateShift (loopAction (handleWord g k g) (handleWord_base k g))
        (slideShift (by omega) n) m) := by
  let Φ : C(Surface g, Surface g) :=
    ⟨(⇑(wordSlide hg n k : Surface g ≃ₜ Surface g))^[m], (Homeomorph.continuous _).iterate m⟩
  obtain ⟨H⟩ := (homotopicRel_flatPowerMap hg n k m Φ rfl).symm
  have hs := ((shiftsArcs_wordSlide hg n k).iterate m (f' := Φ) rfl).mono
    (subset_insert _ (slidePoints (g := g) (by omega) n : Set (Surface g)))
  exact hs.congr_homotopy H.toHomotopy fun a ha t => (H.eq_fst t ha).trans (hs a ha).1

/-- No positive power is homotopic to the identity relative to the points. -/
theorem not_homotopicRel_id_flatPowerMap (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) {k : ℕ → ℤ}
    (hk : ∀ j < g, k j ≠ 0) {m : ℕ} (hm : 0 < m) :
    ¬ (ContinuousMap.id (Surface g)).HomotopicRel (flatPowerMap (g := g) (by omega) n k m)
      (slidePoints (g := g) (by omega) n : Set (Surface g)) := by
  intro hid
  have hp : slidePoint (g := g) (by omega) n 0 ∈
      (slidePoints (g := g) (by omega) n : Set (Surface g)) :=
    Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩)
  have ha := (slidePoint_mem hg n 0).1
  have hs := shiftsArcs_flatPowerMap hg n k m
  let v : Fin g → ℤ × ℤ := fun _ => (1, 0)
  have h1 : (Canon.handleShear fun j : Fin g => k j)^[m] v = v := by
    rw [← hs.pointClassMap_eq hp ha v,
      ← pointClassMap_congr_homotopicRel hid hp ha ha (ContinuousMap.id_apply _)]
    obtain ⟨γ, hγ⟩ := exists_handleClass_eq v
    rw [← hγ, pointClassMap_handleClass]
    exact congrArg (fun y => (handleClass g y).toAdd) (pointAction_id ha γ)
  have h2 := Canon.HandleShear.eq_zero_of_iterate_eq (k := fun j : Fin g => k j)
    (fun j => hk j j.isLt) hm.ne' h1
  simpa [v] using congrFun h2 ⟨0, by omega⟩

/-- Powers conjugate by a map fixing the points, one perhaps inverted, of two composites that
share the least turn have the same turns. -/
theorem range_eq_of_homotopicRel_conj (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) {k k' : ℕ → ℤ}
    (h0 : k 0 = k' 0) (hpos : 0 < k 0) (hk : ∀ j < g, k 0 ≤ k j) (hk' : ∀ j < g, k' 0 ≤ k' j)
    {m l : ℕ} (hm : m ≠ 0) (hl : l ≠ 0) (c : Surface g ≃ₜ Surface g)
    (hc : ∀ p ∈ (slidePoints (g := g) (by omega) n : Set (Surface g)), c p = p)
    (h : ((c : C(Surface g, Surface g)).comp (flatPowerMap (g := g) (by omega) n k m)).HomotopicRel
          ((flatPowerMap (g := g) (by omega) n k' l).comp c)
          (slidePoints (g := g) (by omega) n : Set (Surface g)) ∨
        ((flatPowerMap (g := g) (by omega) n k' l).comp
          ((c : C(Surface g, Surface g)).comp
            (flatPowerMap (g := g) (by omega) n k m))).HomotopicRel c
          (slidePoints (g := g) (by omega) n : Set (Surface g))) :
    Set.range (fun j : Fin g => k j) = Set.range (fun j : Fin g => k' j) := by
  have hp : slidePoint (g := g) (by omega) n 0 ∈
      (slidePoints (g := g) (by omega) n : Set (Surface g)) :=
    Finset.mem_coe.2 (mem_slidePoints.2 ⟨0, hn, rfl⟩)
  have ha := (slidePoint_mem hg n 0).1
  have hs := shiftsArcs_flatPowerMap hg n k m
  have hs' := shiftsArcs_flatPowerMap hg n k' l
  let γ : C(Surface g, Surface g) := c
  let γ' : C(Surface g, Surface g) := c.symm
  have hγ : γ (slidePoint (g := g) (by omega) n 0) = slidePoint (by omega) n 0 := hc _ hp
  have hγ' : γ' (slidePoint (g := g) (by omega) n 0) = slidePoint (by omega) n 0 :=
    c.injective ((c.apply_symm_apply _).trans (hc _ hp).symm)
  let T : (Fin g → ℤ × ℤ) ≃+ (Fin g → ℤ × ℤ) :=
    AddEquiv.mk'
      ⟨pointClassMap γ ha ha hγ, pointClassMap γ' ha ha hγ',
        pointClassMap_pointClassMap γ γ' _ _ _ _
          (ContinuousMap.ext fun x => c.symm_apply_apply x),
        pointClassMap_pointClassMap γ' γ _ _ _ _
          (ContinuousMap.ext fun x => c.apply_symm_apply x)⟩
      (map_add (pointClassMap γ ha ha hγ))
  refine Canon.HandleShear.range_eq_of_conj_iterate (k := fun j : Fin g => k j)
    (k' := fun j : Fin g => k' j) (i₀ := (⟨0, by omega⟩ : Fin g))
    (i₀' := (⟨0, by omega⟩ : Fin g)) (fun j => hk j j.isLt) (fun j => hk' j j.isLt) h0 hpos
    hm hl T ?_
  rcases h with h | h
  · refine .inl fun v => ?_
    show pointClassMap γ _ _ _ _ = _^[l] (pointClassMap γ _ _ _ v)
    rw [← hs.pointClassMap_eq hp ha, ← hs'.pointClassMap_eq hp ha,
      ← pointClassMap_comp _ γ ha ha ha _ hγ, ← pointClassMap_comp γ _ ha ha ha hγ]
    exact pointClassMap_congr_homotopicRel h hp ha ha _ _ v
  · refine .inr fun v => ?_
    show _^[l] (pointClassMap γ _ _ _ _) = pointClassMap γ _ _ _ v
    rw [← hs.pointClassMap_eq hp ha, ← hs'.pointClassMap_eq hp ha,
      ← pointClassMap_comp _ γ ha ha ha _ hγ, ← pointClassMap_comp _ _ ha ha ha _ (hs' _ hp).1]
    exact pointClassMap_congr_homotopicRel h hp ha ha _ _ v

end QuantumRep
