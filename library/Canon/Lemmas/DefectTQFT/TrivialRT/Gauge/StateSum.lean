/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Existence
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Anchors
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.EdgeMatrix
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.LineGauge
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets

/-!
# The state sum does not depend on the decoration

Two decorations of one complex with the same markings of the ends have one state sum: the
numberings along the lines differ by rotations, which the two turns of an edge absorb; what is
left are symmetries of the spheres at the points, under which the elements of the labels do not
move, and the choice of the triangles at the vertices inside surfaces.

## Main results

* `DefectTQFT.GraphChoices.edgeFactor_congr_marking`: equal numberings give equal factors;
* `DefectTQFT.Decoration.exists_marking_eq`: a decoration with the numberings of another and the
  same factors;
* `DefectTQFT.Decoration.stateSum_eq_of`: two decorations have one state sum;
* `DefectTQFT.Decoration.stateSum_eq`: the same for decorated bordisms.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}

namespace GraphChoices

variable {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- Choices with equal numberings and equal contractions have equal factors at the lines. -/
theorem edgeFactor_congr_marking (c c' : GraphChoices K) (hm : c'.marking = c.marking)
    (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank)
    (hl : ∀ z, c'.lineVertexWeight M N fi fo x z = c.lineVertexWeight M N fi fo x z)
    (hp : ∀ z, c'.pointWeight x z = c.pointWeight x z)
    (hi : ∀ (e : LineCell K), ∀ v ∈ e.cell, ∀ p : LineCell M, p.cell.image fi = {v} →
      ∀ y, c'.endEntry x e v y = c.endEntry x e v y)
    (ho : ∀ (e : LineCell K), ∀ v ∈ e.cell, ∀ p : LineCell N, p.cell.image fo = {v} →
      ∀ y, c'.endEntry x e v y = c.endEntry x e v y) :
    c'.edgeFactor fi fo cin cout a x = c.edgeFactor fi fo cin cout a x := by
  have hw : ∀ e, c'.lineWeight a x e = c.lineWeight a x e := fun e => by
    simp only [lineWeight, sheetVec, hm]
  have hin : c'.lineEndWeight x fi cin = c.lineEndWeight x fi cin :=
    finprod_congr fun q => hi q.1.2.1 _ q.1.2.2.2 q.1.1 q.2 _
  have hout : c'.lineEndWeight x fo cout = c.lineEndWeight x fo cout :=
    finprod_congr fun q => ho q.1.2.1 _ q.1.2.2.2 q.1.1 q.2 _
  simp only [edgeFactor, hw, hl, hp, hin, hout]

end GraphChoices

namespace Decoration

variable {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ} {μ : ObjectMarking M}
  {ν : ObjectMarking N}

/-- A decoration with the numberings of another, the triangles and identifications at points of
the given one, and the same sum over the indices on the ends of edges. -/
theorem exists_marking_eq (d d' : Decoration K fi fo μ ν)
    (hnext : ∀ (e : LineCell K) (t : SurfaceCell K), e.cell ⊆ t.cell →
      ∃ t', IsNextSheet e t t')
    (hc : d'.1.IsContractedOnce fi fo M N) :
    ∃ d₁ : Decoration K fi fo μ ν, d₁.marking = d.marking ∧ d₁.anchor = d'.anchor ∧
      ∀ (cin : ObjectColouring M) (cout : ObjectColouring N)
        (a : ∀ f : Flag K, Fin f.1.label.rank) [Fintype (∀ i : Incidence K, Fin i.1.label.rank)],
        ∑ x, d'.1.edgeFactor fi fo cin cout a x = ∑ x, d₁.1.edgeFactor fi fo cin cout a x := by
  choose r hr hrm using fun e => Marking.exists_eq_rotate (hnext e) (d.marking e) (d'.marking e)
  have hval : ∀ (e : LineCell K) (v : ℕ) (t : {t : SurfaceCell K // e.cell ⊆ t.cell}),
      (finRotate _ ^ (d'.turn e v + r e)) ((d.marking e).number t) =
        (finRotate _ ^ d'.turn e v) ((d'.marking e).number t) := fun e v t => by
    rw [pow_add, Equiv.Perm.mul_apply, hrm]
  let c₁ : GraphChoices K :=
    (d.marking, fun e v => d'.turn e v + r e, d'.anchor, d'.pointIso)
  refine ⟨⟨c₁, fun e v hv => (d'.turn_isSymmetry e v hv).add (hr e), d'.anchor_mem,
    fun v x hv hi ho e e' t t' he he' ht => ?_, fun e p v t t₀ t₁ hp he ht ht₀ => ?_,
    fun e p v t t₀ t₁ hp he ht ht₀ => ?_, fun z e p t t₀ u he hu ht => ?_⟩, rfl, rfl,
    fun cin cout a _ => ?_⟩
  · exact (congrArg Fin.val (hval e v t)).trans
      ((d'.turn_line hv hi ho e e' t t' he he' ht).trans (congrArg Fin.val (hval e' v t')).symm)
  · exact (congrArg Fin.val (hval e v t)).trans (d'.turn_in e p t t₀ t₁ hp he ht ht₀)
  · exact (congrArg Fin.val (hval e v t)).trans (d'.turn_out e p t t₀ t₁ hp he ht ht₀)
  · exact (congrArg Fin.val (hval e _ t)).trans (d'.turn_point z e p t t₀ he hu ht)
  · exact d'.1.sum_edgeFactor_eq fi fo c₁.1 c₁.2.1 c₁.2.2.1 hc cin cout a fun e y y' =>
      edgeMatrix_eq_of_rotated c₁ a e d'.1 (hr e) (hrm e)
        (fun v hv => (d'.turn_isSymmetry e v hv).add (hr e)) (d'.turn_isSymmetry e)
        (fun v _ => rfl) y y'

end Decoration

namespace Decoration

variable {M N : DefectObj (trivialRTData k)} {fi fo : ℕ → ℕ}
  {μ : ObjectMarking M.complex} {ν : ObjectMarking N.complex}

/-- Two decorations of a complex have one state sum, given the local structure of a decorated
bordism. -/
theorem stateSum_eq_of {κ κ' : ℤˣ}
    (hfac : K.HasFacets ((·.image fi) '' M.complex.faces ∪ (·.image fo) '' N.complex.faces))
    (hcin : ∀ a ∈ M.complex.vertices, EquivalentRel (M.complex.link a).faces
      (K.link (fi a), fi) (M.complex.endCone a κ, (· + 1)))
    (hcout : ∀ a ∈ N.complex.vertices, EquivalentRel (N.complex.link a).faces
      (K.link (fo a), fo) (N.complex.endCone a κ', (· + 1)))
    (hone : ∀ c : GraphChoices K, c.IsContractedOnce fi fo M.complex N.complex)
    (hnext : ∀ (e : LineCell K) (t : SurfaceCell K), e.cell ⊆ t.cell → ∃ t', IsNextSheet e t t')
    (hsurf : ∀ v σ (T T' : SurfaceCell K), K.label {v} = some ⟨2, σ⟩ → v ∈ T.cell → v ∈ T'.cell →
      T.label = σ → T'.label = σ → SurfaceJoined K {v} T T')
    (hjoin : ∀ (v : ℕ) (l : LineMultimodule k), K.label {v} = some ⟨1, l⟩ →
      {v} ∉ (·.image fi) '' M.complex.faces → {v} ∉ (·.image fo) '' N.complex.faces →
      ∀ (e e' : LineCell K), v ∈ e.cell → v ∈ e'.cell →
        ∀ t : {t : SurfaceCell K // e.cell ⊆ t.cell},
          ∃ t' : {t : SurfaceCell K // e'.cell ⊆ t.cell}, SurfaceJoined K {v} t.1 t'.1)
    (d d' : Decoration K fi fo μ ν) :
    d.1.stateSum fi fo (M := M.complex) (N := N.complex) = d'.1.stateSum fi fo := by
  classical
  funext cin cout
  obtain ⟨d₁, hm, han, hsum⟩ := d.exists_marking_eq d' hnext (hone _)
  rw [← GraphChoices.stateSum_anchor_eq hfac hsurf d.1 d'.anchor d.anchor_mem d'.anchor_mem cin
    cout]
  have := Fintype.ofFinite (∀ f : Flag K, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence K, Fin i.1.label.rank)
  refine (stateSum_eq_sum _ _ _ _ _).trans (Eq.trans ?_ (stateSum_eq_sum _ _ _ _ _).symm)
  refine congrArg₂ _ rfl (sum_congr rfl fun a _ => ?_)
  refine (sum_congr rfl fun x _ => summand_eq_mul _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (sum_congr rfl fun x _ => summand_eq_mul _ _ _ _ _ _ _).symm)
  rw [← mul_sum, ← mul_sum]
  refine congrArg₂ _ rfl (Eq.trans ?_ (hsum cin cout a).symm)
  refine sum_congr rfl fun x _ => ?_
  refine (edgeFactor_congr_marking d.1 d₁.1 hm cin cout a x
    (fun z => d.lineVertexWeight_eq d₁ hm hfac hjoin x z)
    (fun z => d.pointWeight_eq d₁ hm x z) (fun e v hv p hp y => ?_)
    fun e v hv p hp y => ?_).symm
  · exact endEntry_eq_of_end hcin d.1 d₁.1 hm d.turn_isSymmetry d₁.turn_isSymmetry
      (fun e p v t t₀ t₁ => d.turn_in e p t t₀ t₁) (fun e p v t t₀ t₁ => d₁.turn_in e p t t₀ t₁)
      x hv p hp y
  · exact endEntry_eq_of_end hcout d.1 d₁.1 hm d.turn_isSymmetry d₁.turn_isSymmetry
      (fun e p v t t₀ t₁ => d.turn_out e p t t₀ t₁) (fun e p v t t₀ t₁ => d₁.turn_out e p t t₀ t₁)
      x hv p hp y

/-- **The state sum of a decorated bordism does not depend on the decoration.** -/
theorem stateSum_eq {W : Prebordism M N} (hW : W.IsDecorated)
    (d d' : Decoration W.complex W.inMap W.outMap μ ν) :
    d.1.stateSum W.inMap W.outMap (M := M.complex) (N := N.complex) =
      d'.1.stateSum W.inMap W.outMap :=
  stateSum_eq_of hW.hasFacets hW.cone_in hW.cone_out hW.isContractedOnce
    (fun e t ht => hW.exists_isNextSheet e t ht)
    (fun _ _ _ _ h h₁ h₂ h₃ h₄ => hW.surfaceJoined_of_mem h h₁ h₂ h₃ h₄)
    (fun _ _ hv hi ho e e' he he' t => hW.exists_surfaceJoined_line hv hi ho e e' he he' t)
    d d'

end Decoration

end DefectTQFT
