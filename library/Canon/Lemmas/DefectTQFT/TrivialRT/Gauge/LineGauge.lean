/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.PointGauge
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.EndLines
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.Facets

/-!
# The lines of two decorations with the same numberings

At a vertex inside a line one edge arrives and one leaves.  Decorations with the same numberings
along the lines have the same rotation from the one to the other, and the same rotations at the
ends; so they have the same contractions there.

## Main results

* `DefectTQFT.StratifiedComplex.HasFacets.exists_line_edges`: the edges at a vertex inside a line;
* `DefectTQFT.Decoration.lineVertexWeight_eq`: two decorations with the same numberings at such a
  vertex;
* `DefectTQFT.GraphChoices.endEntry_eq_of_end`: the same at the ends.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- At a vertex inside a line one edge arrives and one leaves. -/
theorem StratifiedComplex.HasFacets.exists_line_edges {E : Set (Finset ℕ)}
    (hfac : K.HasFacets E) {v : ℕ} {x : LineMultimodule k}
    (hv : K.label {v} = some ⟨1, x⟩) (hE : {v} ∉ E) :
    ∃ e₁ e₂ : LineCell K, v ∈ e₁.cell ∧ v ∈ e₂.cell ∧ e₁ ≠ e₂ ∧
      (∀ e : LineCell K, v ∈ e.cell → e = e₁ ∨ e = e₂) ∧ IsHead e₁ v ∧ ¬ IsHead e₂ v ∧
      e₁.label = x ∧ e₂.label = x := by
  have hlab : ∀ e : LineCell K, v ∈ e.cell → e.label = x := fun e he => by
    rcases hfac.frontier e.label_eq (singleton_subset_iff.2 he) hv with h | h
    · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
    · exact absurd h (lt_irrefl _)
  obtain ⟨a, b, hab, hco, hsign⟩ := hfac.exists_two {v} hE _ hv (by simp)
  have hedge : ∀ d, K.IsCoface {v} d → ∃ e : LineCell K, e.cell = {v, d} := fun d hd => by
    obtain ⟨hdv, hl⟩ := hd
    refine ⟨LineCell.mk {v, d} x (by rw [pair_comm]; exact hl.trans hv) ?_, rfl⟩
    rw [card_pair (by simpa [eq_comm] using hdv)]
  obtain ⟨ea, hea⟩ := hedge a ((hco a).2 (.inl rfl))
  obtain ⟨eb, heb⟩ := hedge b ((hco b).2 (.inr rfl))
  have hva : v ∈ ea.cell := by simp [hea]
  have hvb : v ∈ eb.cell := by simp [heb]
  have hne : ea ≠ eb := fun h => hab <| by
    have hb' : b ∈ ({v, a} : Finset ℕ) := hea ▸ h ▸ heb.symm ▸ by simp
    rw [mem_insert, mem_singleton] at hb'
    refine (hb'.resolve_left ?_).symm
    simpa using ((hco b).2 (.inr rfl)).1
  have hall : ∀ e : LineCell K, v ∈ e.cell → e = ea ∨ e = eb := fun e he => by
    obtain ⟨d, hd⟩ : ∃ d, e.cell.erase v = {d} :=
      card_eq_one.1 (by rw [card_erase_of_mem he, show e.cell.card = 2 from e.card_eq])
    have hins : e.cell = {v, d} := by rw [← hd, insert_erase he]
    have hdv : d ≠ v := ne_of_mem_erase (hd ▸ mem_singleton_self d)
    have hc : K.IsCoface {v} d := ⟨by simpa using hdv, by
      rw [pair_comm, ← hins, e.label_eq, hlab e he, hv]⟩
    rcases (hco d).1 hc with rfl | rfl
    · exact .inl (LineCell.ext_cell (hins.trans hea.symm))
    · exact .inr (LineCell.ext_cell (hins.trans heb.symm))
  have hhead : ∀ (e : LineCell K) (d : ℕ), e.cell = {v, d} → d ≠ v →
      (IsHead e v ↔ K.cofaceSign {v} d = -1) := fun e d he hdv => by
    simp only [IsHead, cofaceSign, natSign, he, sort_singleton, List.singleton_append,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, inversions, List.countP_cons,
      List.countP_nil, mem_insert, mem_singleton, true_or, true_and, forall_eq_or_imp, forall_eq,
      le_refl, decide_eq_true_eq]
    rcases lt_or_gt_of_ne hdv with h | h <;>
      rcases Int.units_eq_one_or (K.orient {v, d}) with h' | h'
      <;> simp [h, h.not_gt, h.le, not_le.2, h']
  have ha := hhead ea a hea (by simpa using ((hco a).2 (.inl rfl)).1)
  have hb := hhead eb b heb (by simpa using ((hco b).2 (.inr rfl)).1)
  rcases Int.units_eq_one_or (K.cofaceSign {v} a) with h | h <;> rw [h] at hsign
  · refine ⟨eb, ea, hvb, hva, hne.symm, fun e he => (hall e he).symm, hb.2 hsign, fun hh => ?_,
      hlab _ hvb, hlab _ hva⟩
    exact absurd (h.symm.trans (ha.1 hh)) (by decide)
  · refine ⟨ea, eb, hva, hvb, hne, hall, ha.2 h, fun hh => ?_, hlab _ hva, hlab _ hvb⟩
    rw [neg_neg] at hsign
    exact absurd (hsign.symm.trans (hb.1 hh)) (by decide)

namespace GraphChoices

/-- Rotations with one permutation have one entry. -/
theorem endEntry_eq_of_pow_eq (c c' : GraphChoices K)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) {e : LineCell K} {v : ℕ} (y : ℕ)
    (hs : e.label.IsSymmetry (c.turn e v)) (hs' : e.label.IsSymmetry (c'.turn e v))
    (h : finRotate e.label.size ^ c'.turn e v = finRotate e.label.size ^ c.turn e v) :
    c'.endEntry x e v y = c.endEntry x e v y := by
  unfold endEntry
  split_ifs
  · exact LineMultimodule.rotationEntry_eq_of_pow_eq hs' hs h _ _
  · exact LineMultimodule.rotationEntry_eq_of_pow_eq (hs'.mul_left _) (hs.mul_left _)
      (by rw [finRotate_pow_pred_mul, finRotate_pow_pred_mul, h]) _ _

end GraphChoices

namespace Decoration

variable {μ : ObjectMarking M} {ν : ObjectMarking N}

/-- Decorations with the same numberings have the same contraction at a vertex inside a line. -/
theorem lineVertexWeight_eq (d d' : Decoration K fi fo μ ν) (hm : d'.marking = d.marking)
    (hfac : K.HasFacets ((·.image fi) '' M.faces ∪ (·.image fo) '' N.faces))
    (hjoin : ∀ (v : ℕ) (l : LineMultimodule k), K.label {v} = some ⟨1, l⟩ →
      {v} ∉ (·.image fi) '' M.faces → {v} ∉ (·.image fo) '' N.faces →
      ∀ (e e' : LineCell K), v ∈ e.cell → v ∈ e'.cell →
        ∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
          ∃ t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}, SurfaceJoined K {v} t.1 t'.1)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) (z : LineVertex K M N fi fo) :
    d'.1.lineVertexWeight M N fi fo x z = d.1.lineVertexWeight M N fi fo x z := by
  obtain ⟨⟨v, l⟩, hv, hi, ho⟩ := z
  obtain ⟨e₁, e₂, h₁, h₂, hne, hall, hh, ht, hl₁, hl₂⟩ :=
    hfac.exists_line_edges hv fun h => h.elim hi ho
  have hsym : ∀ (D : Decoration K fi fo μ ν) (e : LineCell K), v ∈ e.cell → e.label = l →
      l.IsSymmetry (D.turn e v) := fun D e he hl => hl ▸ D.turn_isSymmetry e v he
  rw [GraphChoices.lineVertexWeight_eq d'.1 x _ h₁ h₂ hne hall hh ht hl₁ hl₂ (hsym d' _ h₁ hl₁)
      (hsym d' _ h₂ hl₂),
    GraphChoices.lineVertexWeight_eq d.1 x _ h₁ h₂ hne hall hh ht hl₁ hl₂ (hsym d _ h₁ hl₁)
      (hsym d _ h₂ hl₂)]
  refine LineMultimodule.rotationEntry_eq_of_pow_eq
    (((hsym d' _ h₂ hl₂).mul_left _).add (hsym d' _ h₁ hl₁))
    (((hsym d _ h₂ hl₂).mul_left _).add (hsym d _ h₁ hl₁)) ?_ _ _
  rw [pow_add, pow_add, finRotate_pow_pred_mul, finRotate_pow_pred_mul]
  refine Equiv.ext fun i => ?_
  have hn₁ : e₁.label.size = l.size := by rw [hl₁]
  have hn₂ : e₂.label.size = l.size := by rw [hl₂]
  set t := (d.marking e₁).number.symm (Fin.cast hn₁.symm i) with htdef
  obtain ⟨t', hj⟩ := hjoin v l hv hi ho e₁ e₂ h₁ h₂ t
  set j := Fin.cast hn₂ ((d.marking e₂).number t') with hjdef
  have key : ∀ D : Decoration K fi fo μ ν, D.marking = d.marking →
      (finRotate l.size ^ D.turn e₁ v) i = (finRotate l.size ^ D.turn e₂ v) j := fun D hD => by
    refine Fin.ext ?_
    have h := D.turn_line hv hi ho e₁ e₂ t t' h₁ h₂ hj
    rw [hD, htdef, Equiv.apply_symm_apply] at h
    rw [finRotate_pow_val_congr hn₁.symm (i := i) (j := Fin.cast hn₁.symm i) rfl,
      finRotate_pow_val_congr hn₂.symm (i := j) (j := (d.marking e₂).number t') rfl]
    exact h
  simp only [Equiv.Perm.mul_apply]
  refine Equiv.Perm.inv_eq_iff_eq.2 ?_
  rw [key d' hm, key d rfl, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

end Decoration

namespace GraphChoices

/-- Decorations with the same numberings have the same entries at a point of an end. -/
theorem endEntry_eq_of_end {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ} {κ : ℤˣ}
    (hcone : ∀ a ∈ O.complex.vertices, EquivalentRel (O.complex.link a).faces
      (K.link (f a), f) (O.complex.endCone a κ, (· + 1)))
    {π : ObjectMarking O.complex} (c c' : GraphChoices K) (hm : c'.marking = c.marking)
    (hs : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c.turn e v))
    (hs' : ∀ e : LineCell K, ∀ v ∈ e.cell, e.label.IsSymmetry (c'.turn e v))
    (hturn : ∀ (e : LineCell K) (p : LineCell O.complex) (v : ℕ)
      (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell O.complex // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        p.cell.image f = {v} → v ∈ e.cell → SurfaceJoined K {v} t.1 t₁ →
        t₀.1.cell.image f ⊆ t₁.cell →
        (((finRotate _ ^ c.turn e v) ((c.marking e).number t)) : ℕ) = (π p).number t₀)
    (hturn' : ∀ (e : LineCell K) (p : LineCell O.complex) (v : ℕ)
      (t : {t : SurfaceCell K // e.cell ⊆ t.cell})
      (t₀ : {t : SurfaceCell O.complex // p.cell ⊆ t.cell}) (t₁ : SurfaceCell K),
        p.cell.image f = {v} → v ∈ e.cell → SurfaceJoined K {v} t.1 t₁ →
        t₀.1.cell.image f ⊆ t₁.cell →
        (((finRotate _ ^ c'.turn e v) ((c'.marking e).number t)) : ℕ) = (π p).number t₀)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) {e : LineCell K} {v : ℕ} (hev : v ∈ e.cell)
    (p : LineCell O.complex) (hp : p.cell.image f = {v}) (y : ℕ) :
    c'.endEntry x e v y = c.endEntry x e v y := by
  refine GraphChoices.endEntry_eq_of_pow_eq c c' x y (hs e v hev) (hs' e v hev) ?_
  obtain ⟨a, ha⟩ := card_eq_one.1 (show p.cell.card = 1 by have := p.card_eq; omega)
  obtain rfl : f a = v := by simpa [ha] using hp
  refine Equiv.ext fun i => ?_
  obtain ⟨t₀, t₁, hj, hsub, hval⟩ := exists_turn_eq_of_end hcone
    (fun b σ h => exists_edge_of_surface_vertex h) c hturn ha e hev
    ((c.marking e).number.symm i)
  have hval' := hturn' e p (f a) ((c.marking e).number.symm i) t₀ t₁ hp hev hj hsub
  rw [hm, ← hval] at hval'
  simpa [Equiv.apply_symm_apply] using Fin.ext hval'

end GraphChoices

end DefectTQFT
