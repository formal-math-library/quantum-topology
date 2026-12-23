/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Anchors
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.GlueSum

/-!
# The insertions at the common surface of glued complexes

The exponents that two parts give to the triangles of the whole differ from those of the glued
choices by powers moved around the vertices of the common surface.

## Main results

* `DefectTQFT.GraphChoices.sum_surfaceFactorWith_moves`: moving several powers around vertices;
* `DefectTQFT.IsGluing.sum_stateSum_mul_eq`: the state sums of two parts multiply to that of the
  glued choices.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

namespace GraphChoices

variable {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

open Classical in
/-- Powers of the insertion may be moved around vertices of surfaces. -/
theorem sum_surfaceFactorWith_moves
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    [Fintype (∀ f : Flag K, Fin f.1.label.rank)] {ι : Type*} (S : Finset ι) (v : ι → ℕ)
    (T T' : ι → SurfaceCell K) (hT : ∀ i ∈ S, SurfaceJoined K {v i} (T i) (T' i))
    (F : (∀ f : Flag K, Fin f.1.label.rank) → k)
    (hF : ∀ a a', (∀ (f : Flag K) (e : LineCell K), f.2.1 = e.cell → a f = a' f) → F a = F a')
    (n : SurfaceCell K → ℤ) (m : ι → ℤ) (cin : ObjectColouring M) (cout : ObjectColouring N) :
    ∑ a, F a * surfaceFactorWith M N fi fo
        (fun t => n t + ∑ i ∈ S, if T i = t then m i else 0) cin cout a =
      ∑ a, F a * surfaceFactorWith M N fi fo
        (fun t => n t + ∑ i ∈ S, if T' i = t then m i else 0) cin cout a := by
  induction S using Finset.induction generalizing n with
  | empty => rfl
  | @insert i S hi ih =>
    have key : ∀ (U : ι → SurfaceCell K) (T₀ : SurfaceCell K),
        (fun t => n t + ((if T₀ = t then m i else 0) + ∑ j ∈ S, if U j = t then m j else 0)) =
          Function.update (fun t => n t + ∑ j ∈ S, if U j = t then m j else 0) T₀
            ((n T₀ + ∑ j ∈ S, if U j = T₀ then m j else 0) + m i) := fun U T₀ => by
      funext t
      rcases eq_or_ne t T₀ with rfl | ht
      · rw [Function.update_self, if_pos rfl]
        ring
      · rw [Function.update_of_ne ht, if_neg ht.symm, zero_add]
    simp only [sum_insert hi, key]
    rw [sum_surfaceFactorWith_joined hfac (hT i (mem_insert_self i S)) F hF _ (m i) cin cout,
      ← key T, ← key T']
    have := ih (fun j hj => hT j (mem_insert_of_mem hj))
      (fun t => n t + if T' i = t then m i else 0)
    simpa only [add_assoc] using this

end GraphChoices

/-- The exponents of a part of a split complex, as sums over the vertices of the whole. -/
theorem IsSplitComplex.triangleExponent_eq {X Y K : StratifiedComplex (trivialRTLabel k) 0}
    (h : IsSplitComplex X Y K) (M N : StratifiedComplex (trivialRTLabel k) 1) (fi fo : ℕ → ℕ)
    (c : GraphChoices X) (t₀ : SurfaceCell X) [Fintype (SurfaceVertex K)]
    [DecidableEq (SurfaceCell K)] (lift : ∀ z : SurfaceVertex K, {z.1.1} ∈ X.faces →
      SurfaceVertex X) (hlift : ∀ z hz, (lift z hz).1 = z.1)
    [∀ z : SurfaceVertex K, Decidable ({z.1.1} ∈ X.faces)] :
    c.triangleExponent M N fi fo t₀ = 2 + ∑ z : SurfaceVertex K,
      if hz : {z.1.1} ∈ X.faces then
        (if h.surfaceCell (c.anchor (lift z hz)) = h.surfaceCell t₀ then
          (simplexWeight M N fi fo {z.1.1} : ℤ) else 0)
      else 0 := by
  classical
  have := Fintype.ofFinite (SurfaceVertex X)
  rw [triangleExponent, finsum_eq_sum_of_fintype]
  refine congrArg ((2 : ℤ) + ·) ?_
  refine sum_of_injOn h.surfaceVertex (fun z _ z' _ he =>
    Subtype.ext (congrArg (fun w : SurfaceVertex K => w.1) he :)) (fun _ _ => mem_univ _)
    (fun z _ hz => ?_) fun z _ => ?_
  · rw [dif_neg]
    intro hzX
    exact hz ⟨lift z hzX, mem_univ _, Subtype.ext (hlift z hzX)⟩
  · have hz : {(h.surfaceVertex z).1.1} ∈ X.faces := mem_faces.2 (by
      change (X.label {z.1.1}).isSome
      rw [z.2]; rfl)
    rw [dif_pos hz, show lift (h.surfaceVertex z) hz = z from Subtype.ext (hlift _ hz)]
    exact (if_congr h.surfaceCell_injective.eq_iff rfl rfl).symm

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

/-- The state sums of two parts multiply to that of the glued choices. -/
theorem sum_stateSum_mul_eq
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' P.faces))
    (hjoin : ∀ v σ (T T' : SurfaceCell K), K.label {v} = some ⟨2, σ⟩ → v ∈ T.cell → v ∈ T'.cell →
      T.label = σ → T'.label = σ → SurfaceJoined K {v} T T')
    [Fintype (ObjectColouring C)] (cin : ObjectColouring M) (cout : ObjectColouring P) :
    ∑ b : ObjectColouring C, d.1.stateSum fi g cin b * d'.1.stateSum g fo b cout =
      (h.choices d d').stateSum fi fo cin cout := by
  classical
  have := Fintype.ofFinite (∀ f : Flag K, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence K, Fin i.1.label.rank)
  have := Fintype.ofFinite (SurfaceVertex K)
  set c := h.choices d d' with hc
  let both : Finset (SurfaceVertex K) := {z | {z.1.1} ∈ A.faces ∧ {z.1.1} ∈ B.faces}
  let zA : ∀ z : SurfaceVertex K, {z.1.1} ∈ A.faces → SurfaceVertex A := fun z hz =>
    ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2⟩
  let zB : ∀ z : SurfaceVertex K, {z.1.1} ∈ B.faces → SurfaceVertex B := fun z hz =>
    ⟨z.1, (h.sub_right.label_eq _ hz).symm.trans z.2⟩
  let TB : SurfaceVertex K → SurfaceCell K := fun z =>
    if hz : {z.1.1} ∈ B.faces then h.symm.surfaceCell (d'.1.anchor (zB z hz)) else c.anchor z
  have hanchorA : ∀ z hz, c.anchor z = h.surfaceCell (d.1.anchor (zA z hz)) := fun z hz =>
    h.toIsSplitComplex.glue_anchor (zA z hz)
  have hanchorB : ∀ z hz, {z.1.1} ∉ A.faces →
      c.anchor z = h.symm.surfaceCell (d'.1.anchor (zB z hz)) := fun z hz hA =>
    h.toIsSplitComplex.glue_anchor_right (zB z hz) hA
  have hd : ∀ (x : SurfaceCell A) (y : SurfaceCell B), h.surfaceCell x ≠ h.symm.surfaceCell y :=
    fun x y he => absurd (h.surfaceCell_bijective.1 (a₁ := .inl x) (a₂ := .inr y) he) (by simp)
  have hexp : h.partExponent d.1 d'.1 = fun t => (c.triangleExponent M P fi fo t -
      ∑ z ∈ both, if c.anchor z = t then (1 : ℤ) else 0) +
        ∑ z ∈ both, if TB z = t then (1 : ℤ) else 0 := by
    funext t
    have hK : c.triangleExponent M P fi fo t = 2 + ∑ z : SurfaceVertex K,
        if c.anchor z = t then (simplexWeight M P fi fo {z.1.1} : ℤ) else 0 := by
      rw [triangleExponent, finsum_eq_sum_of_fintype]
    have hP : h.partExponent d.1 d'.1 t = 2 + ∑ z : SurfaceVertex K,
        ((if hz : {z.1.1} ∈ A.faces then
            (if h.surfaceCell (d.1.anchor (zA z hz)) = t then
              (simplexWeight M C fi g {z.1.1} : ℤ) else 0) else 0) +
          if hz : {z.1.1} ∈ B.faces then
            (if h.symm.surfaceCell (d'.1.anchor (zB z hz)) = t then
              (simplexWeight C P g fo {z.1.1} : ℤ) else 0) else 0) := by
      obtain ⟨t₀ | t₀, rfl⟩ := h.surfaceCell_bijective.2 t <;>
        simp only [Sum.elim_inl, Sum.elim_inr]
      · rw [h.partExponent_left,
          h.toIsSplitComplex.triangleExponent_eq M C fi g d.1 t₀ zA fun _ _ => rfl]
        refine congrArg ((2 : ℤ) + ·) (sum_congr rfl fun z _ => ?_)
        refine (add_zero _).symm.trans (congrArg₂ (· + ·) rfl ?_)
        by_cases hz : {z.1.1} ∈ B.faces
        · refine Eq.symm ((dif_pos hz).trans ?_)
          exact if_neg fun he => hd _ _ he.symm
        · symm; exact dif_neg hz
      · rw [h.partExponent_right,
          h.symm.triangleExponent_eq C P g fo d'.1 t₀ zB fun _ _ => rfl]
        refine congrArg ((2 : ℤ) + ·) (sum_congr rfl fun z _ => ?_)
        refine (zero_add _).symm.trans (congrArg₂ (· + ·) ?_ rfl)
        by_cases hz : {z.1.1} ∈ A.faces
        · refine Eq.symm ((dif_pos hz).trans ?_)
          exact if_neg fun he => hd _ _ he
        · symm; exact dif_neg hz
    rw [hK, hP, show both = univ.filter fun z => {z.1.1} ∈ A.faces ∧ {z.1.1} ∈ B.faces from rfl,
      sum_filter, sum_filter, add_sub_assoc, add_assoc, ← sum_sub_distrib, ← sum_add_distrib]
    refine congrArg ((2 : ℤ) + ·) (sum_congr rfl fun z _ => ?_)
    by_cases hA : {z.1.1} ∈ A.faces <;> by_cases hB : {z.1.1} ∈ B.faces
    · obtain ⟨h₁, h₂, h₃⟩ := h.simplexWeight_mid hA hB
      simp only [TB, dif_pos hA, dif_pos hB, if_pos (And.intro hA hB), h₁, h₂, h₃,
        hanchorA z hA]
      split_ifs <;> rfl
    · simp only [dif_pos hA, dif_neg hB, if_neg fun h' : _ ∧ _ => hB h'.2, sub_zero, add_zero,
        hanchorA z hA, h.simplexWeight_left hA hB]
    · simp only [dif_neg hA, dif_pos hB, if_neg fun h' : _ ∧ _ => hA h'.1, sub_zero, add_zero,
        zero_add, hanchorB z hB hA, h.simplexWeight_right hB hA]
    · exact absurd ((h.cover (mem_faces.2 (by rw [z.2]; rfl) : {z.1.1} ∈ K.faces))) (by simp_all)
  rw [h.sum_stateSum_mul d d' cin cout, ← hc, stateSum_eq_sum]
  refine congrArg (_ * ·) ?_
  simp only [summand_eq_mul, surfaceFactor_eq, ← mul_sum]
  set F : (∀ f : Flag K, Fin f.1.label.rank) → k := fun a =>
    ∑ x, c.edgeFactor fi fo cin cout a x
  have hF : ∀ a a', (∀ (f : Flag K) (e : LineCell K), f.2.1 = e.cell → a f = a' f) →
      F a = F a' := fun a a' h' => sum_congr rfl fun x _ => edgeFactor_congr c cin cout h' x
  calc ∑ a, surfaceFactorWith M P fi fo (h.partExponent d.1 d'.1) cin cout a * F a
      = ∑ a, F a * surfaceFactorWith M P fi fo (h.partExponent d.1 d'.1) cin cout a :=
        sum_congr rfl fun a _ => mul_comm _ _
    _ = ∑ a, F a * surfaceFactorWith M P fi fo (fun t => (c.triangleExponent M P fi fo t -
          ∑ z ∈ both, if c.anchor z = t then (1 : ℤ) else 0) +
            ∑ z ∈ both, if c.anchor z = t then (1 : ℤ) else 0) cin cout a := by
        rw [hexp]
        refine sum_surfaceFactorWith_moves hfac both (fun z => z.1.1) TB c.anchor
          (fun z hz => ?_) F hF _ (fun _ => 1) cin cout
        obtain ⟨hA, hB⟩ : {z.1.1} ∈ A.faces ∧ {z.1.1} ∈ B.faces := (mem_filter.1 hz).2
        have h₁ := d.anchor_mem (zA z hA)
        have h₂ := d'.anchor_mem (zB z hB)
        simp only [TB, dif_pos hB, hanchorA z hA]
        exact hjoin z.1.1 z.1.2 _ _ z.2 h₂.1 h₁.1 h₂.2 h₁.2
    _ = _ := sum_congr rfl fun a _ => by
        simp only [sub_add_cancel]
        exact mul_comm _ _

end IsGluing

end DefectTQFT

end
