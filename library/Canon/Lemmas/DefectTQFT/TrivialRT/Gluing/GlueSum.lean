/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.GlueCells
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.SplitFactors

/-!
# The state sum of glued choices

Summing the product of the state sums of two parts over the colourings of their common surface
gives the state sum of the glued choices on the whole, with the exponents of the insertion at the
triangles that the parts give.

## Main definitions

* `DefectTQFT.IsGluing.partExponent`: these exponents.

## Main results

* `DefectTQFT.IsGluing.sum_stateSum_mul`: the identity.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

open StratifiedComplex GraphChoices

variable {k : Type u} [Field k]

/-- The contraction at the points of an end, point by point. -/
theorem lineEndWeight_eq_prod {K : StratifiedComplex (trivialRTLabel k) 0} (c : GraphChoices K)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) {O : StratifiedComplex (trivialRTLabel k) 1}
    (f : ℕ → ℕ) (col : ObjectColouring O) :
    c.lineEndWeight x f col = ∏ᶠ p : LineCell O, ∏ᶠ e : {e : LineCell K // f (endPoint p) ∈ e.cell},
      c.endEntry x e.1 (f (endPoint p)) (col.2 p) := by
  classical
  have := Fintype.ofFinite (LineCell O)
  have := fun p : LineCell O => Fintype.ofFinite {e : LineCell K // f (endPoint p) ∈ e.cell}
  simp only [finprod_eq_prod_of_fintype]
  rw [← Fintype.prod_sigma', ← finprod_eq_prod_of_fintype, lineEndWeight]
  refine (finprod_eq_of_bijective
    (fun q : Σ p : LineCell O, {e : LineCell K // f (endPoint p) ∈ e.cell} =>
      (⟨(q.1, ⟨q.2.1, f (endPoint q.1), q.2.2⟩),
        (congrArg (·.image f) (cell_eq_endPoint q.1)).trans (image_singleton _ _)⟩ :
        {q : LineCell O × (Σ e : LineCell K, {v : ℕ // v ∈ e.cell}) //
          q.1.cell.image f = {q.2.2.1}}))
    ⟨fun q q' he => ?_, fun ⟨⟨p, e, v, hv⟩, hp⟩ => ?_⟩ fun _ => rfl).symm
  · obtain ⟨p, e, he'⟩ := q
    obtain ⟨p', e', he''⟩ := q'
    obtain rfl : p = p' := congrArg (fun r => r.1.1) he
    obtain rfl : e = e' := congrArg (fun r => r.1.2.1) he
    rfl
  · obtain rfl : f (endPoint p) = v := by
      rw [cell_eq_endPoint p, image_singleton, singleton_inj] at hp
      exact hp
    exact ⟨⟨p, e, hv⟩, rfl⟩

/-- The coordinate of one side of a cut edge and the element of the other contract to the edge. -/
theorem sum_coord_cut {σ τ ρ : SurfaceLabel k} (hτ : τ = σ) (hρ : ρ = σ) (x y : ℕ) :
    ((∑ i : Fin σ.rank, τ.coord i (eulerPow τ (-1) * τ.copairingVec x) *
        ρ.coord y (eulerPow ρ (-1) * ρ.vec i)) = τ.coord y (eulerPow τ (-2) * τ.copairingVec x)) ∧
      (∑ i : Fin σ.rank, τ.coord i (eulerPow τ (-1) * τ.copairingVec x) *
        ρ.coord y (eulerPow ρ (-1) * ρ.vec i)) =
        ρ.coord x (eulerPow ρ (-2) * ρ.copairingVec y) := by
  subst hτ hρ
  have h : (∑ i : Fin ρ.rank, ρ.coord i (eulerPow ρ (-1) * ρ.copairingVec x) *
      ρ.coord y (eulerPow ρ (-1) * ρ.vec i)) = ρ.coord y (eulerPow ρ (-2) * ρ.copairingVec x) := by
    rw [show (-2 : ℤ) = -1 + -1 from rfl, eulerPow_add, mul_assoc]
    conv_rhs => rw [← ρ.toSurfaceAlgebra.sum_coord_smul_vec (eulerPow ρ (-1) * ρ.copairingVec x),
      ← Fin.sum_univ_eq_sum_range fun i =>
        ρ.coord i (eulerPow ρ (-1) * ρ.copairingVec x) • ρ.vec i, mul_sum, map_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact ⟨h, h.trans (SurfaceAlgebra.coord_mul_copairingVec_comm _ (SameStrata.eulerPow_comm _ _)
    _ _)⟩

namespace IsGluing

variable {A B K : StratifiedComplex (trivialRTLabel k) 0}
  {M C P : StratifiedComplex (trivialRTLabel k) 1} {fi g fo : ℕ → ℕ}
  (h : IsGluing A B K M C P fi g fo) {μ : ObjectMarking M} {ν : ObjectMarking C}
  {π : ObjectMarking P} (d : Decoration A fi g μ ν) (d' : Decoration B g fo ν π)

/-! ### The state sum -/

/-- The exponents of the insertion at the triangles that the two parts give. -/
def partExponent (cA : GraphChoices A) (cB : GraphChoices B) (t : SurfaceCell K) : ℤ :=
  Sum.elim (cA.triangleExponent M C fi g) (cB.triangleExponent C P g fo)
    ((Equiv.ofBijective _ h.surfaceCell_bijective).symm t)

theorem partExponent_left (cA : GraphChoices A) (cB : GraphChoices B) (t : SurfaceCell A) :
    h.partExponent cA cB (h.surfaceCell t) = cA.triangleExponent M C fi g t := by
  rw [partExponent, show h.surfaceCell t = Equiv.ofBijective _ h.surfaceCell_bijective (.inl t)
    from rfl, Equiv.symm_apply_apply]
  rfl

theorem partExponent_right (cA : GraphChoices A) (cB : GraphChoices B) (t : SurfaceCell B) :
    h.partExponent cA cB (h.symm.surfaceCell t) = cB.triangleExponent C P g fo t := by
  rw [partExponent, show h.symm.surfaceCell t =
    Equiv.ofBijective _ h.surfaceCell_bijective (.inr t) from rfl, Equiv.symm_apply_apply]
  rfl

variable {cA : GraphChoices A} {cB : GraphChoices B} {c : GraphChoices K}
  (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank)

/-- The surface factor of the whole from those of the parts, summed over the colouring of the
edges of the common surface. -/
theorem surfaceFactorWith_eq [Fintype (SurfaceCell C)] [DecidableEq (SurfaceCell C)]
    (cin : ObjectColouring M) (cout : ObjectColouring P) :
    surfaceFactorWith M P fi fo (h.partExponent cA cB) cin cout a =
      ((∏ᶠ t, cA.triangleWeight M C fi g (h.flagRestrict a) t) *
        (∏ᶠ q : SameStrata.EdgePair A,
          edgeWeight M C fi g (h.flagRestrict a) q.1.1 q.1.2.1 q.1.2.2) *
        surfaceEndWeight (h.flagRestrict a) fi True cin) *
      ((∏ᶠ t, cB.triangleWeight C P g fo (h.symm.flagRestrict a) t) *
        (∏ᶠ q : SameStrata.EdgePair B,
          edgeWeight C P g fo (h.symm.flagRestrict a) q.1.1 q.1.2.1 q.1.2.2) *
        surfaceEndWeight (h.symm.flagRestrict a) fo False cout) *
      ∏ s : SurfaceCell C, ∑ b : Fin s.label.rank,
        ((h.midLeft s).label.coord b (eulerPow (h.midLeft s).label (-1) *
            (h.midLeft s).label.copairingVec
              (flagIndex (h.flagRestrict a) (h.midLeft s) (s.cell.image g))) *
          (h.midRight s).label.coord
              (flagIndex (h.symm.flagRestrict a) (h.midRight s) (s.cell.image g))
            (eulerPow (h.midRight s).label (-1) * (h.midRight s).label.vec b)) := by
  classical
  have hends : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {X Y : StratifiedComplex
      (trivialRTLabel k) 0} (hXY : IsSplitComplex X Y K) (f : ℕ → ℕ),
      (∀ v ∈ O.vertices, f v ∉ Y.vertices) → ∀ (p : Prop) [Decidable p] (col : ObjectColouring O),
      surfaceEndWeight a f p col = surfaceEndWeight (hXY.flagRestrict a) f p col := by
    intro O X Y hXY f hf p _ col
    refine (finprod_eq_of_bijective
      (fun q : {q : SurfaceCell O × SurfaceCell X // q.1.cell.image f ⊆ q.2.cell} =>
        (⟨(q.1.1, hXY.surfaceCell q.1.2), q.2⟩ :
          {q : SurfaceCell O × SurfaceCell K // q.1.cell.image f ⊆ q.2.cell}))
      ⟨fun q q' he => ?_, fun ⟨⟨s, t⟩, hq⟩ => ?_⟩ fun _ => rfl).symm
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (congrArg (fun r => r.1) h1 :)
        (hXY.surfaceCell_injective (congrArg Prod.snd h1)))
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces s.mem_faces
      obtain ⟨t₀, rfl⟩ := hXY.exists_surfaceCell t (hXY.mem_left t.mem_faces
        (singleton_subset_iff.2 (hq (mem_image_of_mem f hv))) (singleton_nonempty _)
        (hf v (mem_vertices_of_mem s.mem_faces hv)))
      exact ⟨⟨(s, t₀), hq⟩, rfl⟩
  rw [surfaceFactorWith, finprod_eq_mul_of_bijective h.surfaceCell_bijective,
    finprod_eq_mul_of_bijective h.edgePair_bijective,
    finprod_eq_mul_of_bijective (i := Sum.inl) (j := Sum.inr)
      (by rw [Sum.elim_inl_inr]; exact Function.bijective_id),
    hends h.toIsSplitComplex fi (fun v hv => (h.in_mem v hv).2) True cin,
    hends h.symm fo (fun v hv => (h.out_mem v hv).2) False cout]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [finprod_congr (g := fun t => cA.triangleWeight M C fi g (h.flagRestrict a) t) fun t => ?_,
    finprod_congr (g := fun t => cB.triangleWeight C P g fo (h.symm.flagRestrict a) t)
      fun t => ?_,
    finprod_congr (f := fun q => edgeWeight M P fi fo a (h.edgePair q).1.1 _ _)
      (g := fun q : SameStrata.EdgePair A =>
        edgeWeight M C fi g (h.flagRestrict a) q.1.1 q.1.2.1 q.1.2.2) fun q => ?_,
    finprod_congr (f := fun q => edgeWeight M P fi fo a (h.symm.edgePair q).1.1 _ _)
      (g := fun q : SameStrata.EdgePair B =>
        edgeWeight C P g fo (h.symm.flagRestrict a) q.1.1 q.1.2.1 q.1.2.2) fun q => ?_,
    prod_congr rfl (g := fun s : SurfaceCell C =>
      edgeWeight M P fi fo a (h.midPair s).1.1 (h.midPair s).1.2.1 (h.midPair s).1.2.2)
      fun s _ => ?mid,
    finprod_eq_prod_of_fintype (fun s : SurfaceCell C => _)]
  case mid =>
    have hw := (h.simplexWeight_mid (h.image_mid_mem s.mem_faces).1
      (h.image_mid_mem s.mem_faces).2).1
    rcases h.midPair_eq s with he | he <;>
      rw [he] <;> dsimp only <;> simp only [edgeWeight, hw]
    · exact (sum_coord_cut (σ := s.label) (h.midLeft_spec s).2.1 (h.midRight_spec s).2.1 _ _).1
    · exact (sum_coord_cut (σ := s.label) (h.midLeft_spec s).2.1 (h.midRight_spec s).2.1 _ _).2
  · ring
  · change edgeWeight M P fi fo a (h.symm.surfaceCell q.1.1) (h.symm.surfaceCell q.1.2.1)
      q.1.2.2 = _
    simp only [edgeWeight]
    rw [h.simplexWeight_right (mem_faces.2 (by
      obtain ⟨σ, hσ⟩ := q.2.2.2.2.1; rw [hσ]; rfl)) (h.notMem_of_pair_right q)]
    rfl
  · change edgeWeight M P fi fo a (h.surfaceCell q.1.1) (h.surfaceCell q.1.2.1) q.1.2.2 = _
    simp only [edgeWeight]
    rw [h.simplexWeight_left (mem_faces.2 (by
      obtain ⟨σ, hσ⟩ := q.2.2.2.2.1; rw [hσ]; rfl)) (h.notMem_of_pair q)]
    rfl
  · rw [h.symm.triangleWeightWith_eq, h.partExponent_right]
    rfl
  · rw [h.triangleWeightWith_eq, h.partExponent_left]
    rfl

variable (hA : h.Extends c cA) (hB : h.symm.Extends c cB)
include hA hB

/-- The edge factor of the whole from those of the parts, summed over the colouring of the points
of the common surface. -/
theorem edgeFactor_eq [Fintype (LineCell C)] [DecidableEq (LineCell C)]
    (cin : ObjectColouring M) (cout : ObjectColouring P) :
    c.edgeFactor fi fo cin cout a x =
      ((∏ᶠ e, cA.lineWeight (h.flagRestrict a) (h.incidenceRestrict x) e) *
        ((∏ᶠ z, cA.lineVertexWeight M C fi g (h.incidenceRestrict x) z) *
          (∏ᶠ z, cA.pointWeight (h.incidenceRestrict x) z) *
          cA.lineEndWeight (h.incidenceRestrict x) fi cin)) *
      ((∏ᶠ e, cB.lineWeight (h.symm.flagRestrict a) (h.symm.incidenceRestrict x) e) *
        ((∏ᶠ z, cB.lineVertexWeight C P g fo (h.symm.incidenceRestrict x) z) *
          (∏ᶠ z, cB.pointWeight (h.symm.incidenceRestrict x) z) *
          cB.lineEndWeight (h.symm.incidenceRestrict x) fo cout)) *
      ∏ p : LineCell C, ∑ b : Fin p.label.rank,
        ((∏ᶠ e : {e : LineCell A // g (endPoint p) ∈ e.cell},
            cA.endEntry (h.incidenceRestrict x) e.1 (g (endPoint p)) b) *
          ∏ᶠ e : {e : LineCell B // g (endPoint p) ∈ e.cell},
            cB.endEntry (h.symm.incidenceRestrict x) e.1 (g (endPoint p)) b) := by
  classical
  have hends : ∀ {O : StratifiedComplex (trivialRTLabel k) 1} {X Y : StratifiedComplex
      (trivialRTLabel k) 0} {hXY : IsSplitComplex X Y K} {cX : GraphChoices X}
      (_ : hXY.Extends c cX) (f : ℕ → ℕ),
      (∀ v ∈ O.vertices, f v ∉ Y.vertices) → ∀ col : ObjectColouring O,
      c.lineEndWeight x f col = cX.lineEndWeight (hXY.incidenceRestrict x) f col := by
    intro O X Y hXY cX hX f hf col
    refine (finprod_eq_of_bijective
      (fun q : {q : LineCell O × Incidence X // q.1.cell.image f = {q.2.2.1}} =>
        (⟨(q.1.1, hXY.incidence q.1.2), q.2⟩ :
          {q : LineCell O × Incidence K // q.1.cell.image f = {q.2.2.1}}))
      ⟨fun q q' he => ?_, fun ⟨⟨s, e, v, hv⟩, hq⟩ => ?_⟩
      fun q => (IsSplitComplex.endEntry_eq x hX q.1.2.1 _ _).symm).symm
    · have h1 := congrArg (fun r => r.1) he
      exact Subtype.ext (Prod.ext (congrArg (fun r => r.1) h1 :)
        ((hXY.incidence_bijective.1.comp Sum.inl_injective) (congrArg Prod.snd h1)))
    · obtain ⟨w, hw⟩ := nonempty_of_mem_faces s.mem_faces
      have hwv : f w = v := mem_singleton.1 (hq ▸ mem_image_of_mem f hw)
      obtain ⟨e₀, rfl⟩ := hXY.exists_lineCell e (hXY.mem_left e.mem_faces
        (singleton_subset_iff.2 hv) (singleton_nonempty _)
        (hwv ▸ hf w (mem_vertices_of_mem s.mem_faces hw)))
      exact ⟨⟨(s, ⟨e₀, v, hv⟩), hq⟩, rfl⟩
  rw [edgeFactor, finprod_eq_mul_of_bijective h.lineCell_bijective,
    finprod_eq_mul_of_bijective h.lineVertex_bijective,
    finprod_eq_mul_of_bijective (i := Sum.inl) (j := Sum.inr)
      (by rw [Sum.elim_inl_inr]; exact Function.bijective_id),
    finprod_eq_mul_of_bijective h.pointVertex_bijective,
    hends hA fi (fun v hv => (h.in_mem v hv).2) cin,
    hends hB fo (fun v hv => (h.out_mem v hv).2) cout]
  simp only [Sum.elim_inl, Sum.elim_inr, IsSplitComplex.lineWeight_eq a x hA,
    IsSplitComplex.lineWeight_eq a x hB, IsSplitComplex.pointWeight_eq x hA,
    IsSplitComplex.pointWeight_eq x hB]
  have hvert : ∀ {X Y : StratifiedComplex (trivialRTLabel k) 0} {hXY : IsSplitComplex X Y K}
      {cX : GraphChoices X} (_ : hXY.Extends c cX) {v : ℕ}, v ∉ Y.vertices → ∀ y,
      (∏ᶠ e : {e : LineCell K // v ∈ e.cell}, c.endEntry x e.1 v y) =
        ∏ᶠ e : {e : LineCell X // v ∈ e.cell}, cX.endEntry (hXY.incidenceRestrict x) e.1 v y := by
    intro X Y hXY cX hX v hv y
    refine (finprod_eq_of_bijective
      (fun e : {e : LineCell X // v ∈ e.cell} =>
        (⟨hXY.lineCell e.1, e.2⟩ : {e : LineCell K // v ∈ e.cell}))
      ⟨fun e e' he => Subtype.ext (hXY.lineCell_injective (congrArg Subtype.val he)),
        fun ⟨e, hve⟩ => ?_⟩ fun e => (IsSplitComplex.endEntry_eq x hX e.1 v y).symm).symm
    obtain ⟨e₀, rfl⟩ := hXY.exists_lineCell e
      (hXY.mem_left e.mem_faces (singleton_subset_iff.2 hve) (singleton_nonempty v) hv)
    exact ⟨⟨e₀, hve⟩, rfl⟩
  rw [finprod_congr (g := fun z => cA.lineVertexWeight M C fi g (h.incidenceRestrict x) z)
      fun z => ?_,
    finprod_congr (g := fun z => cB.lineVertexWeight C P g fo (h.symm.incidenceRestrict x) z)
      fun z => ?_,
    prod_congr rfl (g := fun p : LineCell C => c.lineVertexWeight M P fi fo x (h.midVertex p))
      fun p _ => ?mid,
    finprod_eq_prod_of_fintype (fun p : LineCell C => _)]
  case mid =>
    refine (sum_congr rfl fun y _ => ?_).symm
    change (∏ᶠ e : {e : LineCell K // g (endPoint p) ∈ e.cell},
      c.endEntry x e.1 (g (endPoint p)) y) = _
    rw [finprod_eq_mul_of_bijective
      (i := fun e : {e : LineCell A // g (endPoint p) ∈ e.cell} =>
        (⟨h.lineCell e.1, e.2⟩ : {e : LineCell K // g (endPoint p) ∈ e.cell}))
      (j := fun e : {e : LineCell B // g (endPoint p) ∈ e.cell} =>
        (⟨h.symm.lineCell e.1, e.2⟩ : {e : LineCell K // g (endPoint p) ∈ e.cell}))
      ⟨fun e e' he => ?_, fun ⟨e, hve⟩ => ?_⟩]
    · simp only [IsSplitComplex.endEntry_eq x hA, IsSplitComplex.endEntry_eq x hB]
    · rcases e with e | e <;> rcases e' with e' | e' <;>
        have h1 := congrArg Subtype.val he <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
      · rw [Subtype.ext (h.lineCell_injective h1)]
      · exact absurd (h.lineCell_bijective.1 (a₁ := .inl e.1) (a₂ := .inr e'.1) h1) (by simp)
      · exact absurd (h.lineCell_bijective.1 (a₁ := .inr e.1) (a₂ := .inl e'.1) h1) (by simp)
      · rw [Subtype.ext (h.symm.lineCell_injective h1)]
    · obtain ⟨e₀ | e₀, rfl⟩ := h.lineCell_bijective.2 e
      exacts [⟨.inl ⟨e₀, hve⟩, rfl⟩, ⟨.inr ⟨e₀, hve⟩, rfl⟩]
  · ring
  · exact sum_congr rfl fun y _ => hvert hB (h.lineVertexRight_notMem z) y
  · exact sum_congr rfl fun y _ => hvert hA (h.lineVertex_notMem z) y

omit hA hB

/-- Summing over the colourings of the common surface gives the state sum of the glued choices,
with the exponents of the parts. -/
theorem sum_stateSum_mul [Fintype (ObjectColouring C)]
    [Fintype (∀ f : Flag K, Fin f.1.label.rank)] [Fintype (∀ i : Incidence K, Fin i.1.label.rank)]
    (cin : ObjectColouring M) (cout : ObjectColouring P) :
    ∑ b : ObjectColouring C, d.1.stateSum fi g cin b * d'.1.stateSum g fo b cout =
      (h.choices d d').regionWeight M P fi fo *
        ∑ a, ∑ x, surfaceFactorWith M P fi fo (h.partExponent d.1 d'.1) cin cout a *
          (h.choices d d').edgeFactor fi fo cin cout a x := by
  classical
  have := Fintype.ofFinite (SurfaceCell C)
  have := Fintype.ofFinite (LineCell C)
  have := Fintype.ofFinite (∀ f : Flag A, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence A, Fin i.1.label.rank)
  have := Fintype.ofFinite (∀ f : Flag B, Fin f.1.label.rank)
  have := Fintype.ofFinite (∀ i : Incidence B, Fin i.1.label.rank)
  set R := (h.choices d d').regionWeight M P fi fo
  have hR : R = d.1.regionWeight M C fi g * d'.1.regionWeight C P g fo :=
    h.regionWeight_eq _ _ _
  calc ∑ b, d.1.stateSum fi g cin b * d'.1.stateSum g fo b cout
      = ∑ b, R * ∑ a, ∑ a', ∑ x, ∑ x',
          d.1.summand fi g cin b a x * d'.1.summand g fo b cout a' x' :=
        sum_congr rfl fun b _ => by
          rw [GraphChoices.stateSum_eq_sum, GraphChoices.stateSum_eq_sum, hR, mul_mul_mul_comm]
          simp only [Fintype.sum_mul_sum]
    _ = R * ∑ a, ∑ a', ∑ x, ∑ x', ∑ b,
          d.1.summand fi g cin b a x * d'.1.summand g fo b cout a' x' := by
        rw [← mul_sum, sum_comm]
        refine congrArg (R * ·) (sum_congr rfl fun a _ => ?_)
        rw [sum_comm]
        refine sum_congr rfl fun a' _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_comm
    _ = _ := by
        rw [← h.sum_indices fun a a' => ∑ x, ∑ x', ∑ b,
          d.1.summand fi g cin b a x * d'.1.summand g fo b cout a' x']
        refine congrArg (R * ·) (sum_congr rfl fun a _ => ?_)
        rw [← h.sum_incidences fun x x' => ∑ b, d.1.summand fi g cin b (h.flagRestrict a) x *
          d'.1.summand g fo b cout (h.symm.flagRestrict a) x']
        refine sum_congr rfl fun x _ => ?_
        rw [h.surfaceFactorWith_eq a cin cout, h.edgeFactor_eq (cA := d.1) (cB := d'.1) a x
          h.glue_extends h.glue_extends_right cin cout]
        rw [mul_mul_mul_comm, Fintype.prod_sum, Fintype.prod_sum, Fintype.sum_mul_sum,
          ← Fintype.sum_prod_type', mul_sum]
        refine sum_congr (Finset.ext fun b => by simp) fun b _ => ?_
        obtain ⟨b₁, b₂⟩ := b
        have hout : surfaceEndWeight (h.flagRestrict a) g False ((b₁, b₂) : ObjectColouring C) =
            ∏ s, (h.midLeft s).label.coord (b₁ s) (eulerPow (h.midLeft s).label (-1) *
              (h.midLeft s).label.copairingVec
                (flagIndex (h.flagRestrict a) (h.midLeft s) (s.cell.image g))) := by
          rw [← finprod_eq_prod_of_fintype, surfaceEndWeight]
          refine (finprod_eq_of_bijective (fun s : SurfaceCell C =>
            (⟨(s, h.midLeft s), (h.midLeft_spec s).1⟩ :
              {q : SurfaceCell C × SurfaceCell A // q.1.cell.image g ⊆ q.2.cell}))
            ⟨fun s s' he => congrArg (fun r => r.1.1) he, fun ⟨⟨s, t⟩, hq⟩ =>
              ⟨s, Subtype.ext (Prod.ext rfl ((h.midLeft_spec s).2.2 t hq).symm)⟩⟩
            fun s => ?_).symm
          exact (if_neg not_false).symm
        have hin : surfaceEndWeight (h.symm.flagRestrict a) g True
            ((b₁, b₂) : ObjectColouring C) =
            ∏ s, (h.midRight s).label.coord
              (flagIndex (h.symm.flagRestrict a) (h.midRight s) (s.cell.image g))
              (eulerPow (h.midRight s).label (-1) * (h.midRight s).label.vec (b₁ s)) := by
          rw [← finprod_eq_prod_of_fintype, surfaceEndWeight]
          refine (finprod_eq_of_bijective (fun s : SurfaceCell C =>
            (⟨(s, h.midRight s), (h.midRight_spec s).1⟩ :
              {q : SurfaceCell C × SurfaceCell B // q.1.cell.image g ⊆ q.2.cell}))
            ⟨fun s s' he => congrArg (fun r => r.1.1) he, fun ⟨⟨s, t⟩, hq⟩ =>
              ⟨s, Subtype.ext (Prod.ext rfl ((h.midRight_spec s).2.2 t hq).symm)⟩⟩
            fun s => ?_).symm
          exact (if_pos trivial).symm
        simp only [summand_eq_mul, surfaceFactor, edgeFactor, hout, hin,
          lineEndWeight_eq_prod _ _ g, finprod_eq_prod_of_fintype (α := LineCell C),
          prod_mul_distrib]
        ring

end IsGluing

end DefectTQFT

end
