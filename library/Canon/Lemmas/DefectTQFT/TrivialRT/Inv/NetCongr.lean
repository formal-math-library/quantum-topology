/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Net

/-!
# Data of the ends that agree at the ends

The value and the fitting of choices use the data of the ends only at the simplices in the ends.

## Main results

* `DefectTQFT.GraphChoices.IsFitting.congr`, `DefectTQFT.GraphChoices.netValue_congr`.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT.GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0} {E E' : NetEnds k}

/-- The choices fit with data of the ends that agree at the ends. -/
theorem IsFitting.congr {c : GraphChoices K} (h : c.IsFitting E) (hfaces : E'.faces = E.faces)
    (hnum : ∀ e : LineCell K, ∀ v ∈ e.cell, {v} ∈ E.faces → ∀ s ∈ E.faces, v ∈ s → s.card = 2 →
      E'.number v s = E.number v s) : c.IsFitting E' where
  isSymmetry := h.isSymmetry
  anchor_mem := h.anchor_mem
  turn_line v x hx hv := h.turn_line v x hx (hfaces ▸ hv)
  turn_end e v t t₁ s hv hvE hj hs hc hvs hst := by
    rw [hnum e v hv (hfaces ▸ hvE) s (hfaces ▸ hs) hvs hc]
    exact h.turn_end e v t t₁ s hv (hfaces ▸ hvE) hj (hfaces ▸ hs) hc hvs hst
  turn_point := h.turn_point

/-- The value with data of the ends that agree at the ends is the same. -/
theorem netValue_congr (c : GraphChoices K) (hfaces : E'.faces = E.faces)
    (hlet : ∀ σ, ∀ s ∈ E.faces, s.card = 2 → E'.letter σ s = E.letter σ s)
    (hpt : ∀ e : LineCell K, ∀ v ∈ e.cell, {v} ∈ E.faces → E'.point v = E.point v) :
    c.netValue E' = c.netValue E := by
  classical
  have hw : E'.weight = E.weight := funext fun s => by rw [NetEnds.weight, NetEnds.weight, hfaces]
  rw [netValue, netValue, show netSlots K E' = netSlots K E by rw [netSlots, netSlots, hfaces],
    show c.netSummand E' = c.netSummand E from funext fun α => ?_]
  rw [netSummand, netSummand]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (prod_congr rfl fun s _ => ?_)
    (finprod_congr fun e => ?_)) rfl
  · rw [faceAt, faceAt, show c.triangleAt E' α s = c.triangleAt E α s by
        simp only [triangleAt, netExponent, hw],
      show regionAt K E' s = regionAt K E s by simp only [regionAt, hw],
      show edgeAt K E' α s = edgeAt K E α s by
        simp only [edgeAt, hw, hfaces]
        split_ifs with h₁ h₂
        · simp only [hlet _ s h₂ h₁]
        all_goals rfl]
  · have hsite : ∀ v ∈ e.cell, c.siteIndexAt E' α e v = c.siteIndexAt E α e v := fun v hv => by
      simp only [siteIndexAt, hfaces]
      split_ifs with h
      · exact hpt e v hv h
      · rfl
    rw [lineAt, lineAt, hsite _ (head_mem e), hsite _ (tail_mem e)]

end DefectTQFT.GraphChoices
