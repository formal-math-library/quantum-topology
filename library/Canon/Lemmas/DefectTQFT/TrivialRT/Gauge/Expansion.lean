/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Rotation
import Canon.Lemmas.DefectTQFT.TrivialRT.SlotSum

/-!
# The indices on the ends of edges of lines

Every end of an edge of a line is contracted at exactly one place: a vertex inside a line, a
point, or an end of the complex.  The sum over the indices on these ends is then one over the
indices at those places of products of matrices, one for each edge.

## Main definitions

* `DefectTQFT.GraphChoices.IsContractedOnce`: each end of an edge has exactly one such place;
* `DefectTQFT.GraphChoices.edgeMatrix`: the matrix of an edge between the numberings at its ends.

## Main results

* `DefectTQFT.GraphChoices.summand_eq_mul`: the summand split into its two kinds of factors;
* `DefectTQFT.GraphChoices.sum_edgeFactor_eq`: choices with the same matrices of edges give the
  same sum over the indices on the ends of edges.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT.GraphChoices

variable {k : Type u} [Field k] {K : StratifiedComplex (trivialRTLabel k) 0}
  {M N : StratifiedComplex (trivialRTLabel k) 1} (c : GraphChoices K) (fi fo : ℕ → ℕ)

theorem exists_head_tail (e : LineCell K) :
    ∃ h t, e.cell = {h, t} ∧ h ≠ t ∧ IsHead e h ∧ ¬ IsHead e t := by
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 (e.card_eq : e.cell.card = 2)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm (he.trans (pair_comm a b)) (by omega)
  have ha : ¬ ∀ w ∈ e.cell, w ≤ a := fun h => (h b (by simp [he])).not_gt hlt
  have hb : ∀ w ∈ e.cell, w ≤ b := by simp [he, hlt.le]
  by_cases ho : K.orient e.cell = 1
  · exact ⟨b, a, he.trans (pair_comm a b), hab.symm, ⟨by simp [he], iff_of_true hb ho⟩,
      fun h => ha (h.2.2 ho)⟩
  · exact ⟨a, b, he, hab, ⟨by simp [he], iff_of_false ha ho⟩, fun h => ho (h.2.1 hb)⟩

/-- The head of an edge of a line. -/
def head (e : LineCell K) : ℕ := (exists_head_tail e).choose

/-- The tail of an edge of a line. -/
def tail (e : LineCell K) : ℕ := (exists_head_tail e).choose_spec.choose

theorem cell_eq_head_tail (e : LineCell K) : e.cell = {head e, tail e} :=
  (exists_head_tail e).choose_spec.choose_spec.1

theorem head_ne_tail (e : LineCell K) : head e ≠ tail e :=
  (exists_head_tail e).choose_spec.choose_spec.2.1

theorem isHead_head (e : LineCell K) : IsHead e (head e) :=
  (exists_head_tail e).choose_spec.choose_spec.2.2.1

theorem not_isHead_tail (e : LineCell K) : ¬ IsHead e (tail e) :=
  (exists_head_tail e).choose_spec.choose_spec.2.2.2

theorem head_mem (e : LineCell K) : head e ∈ e.cell := (isHead_head e).1

theorem tail_mem (e : LineCell K) : tail e ∈ e.cell := by simp [cell_eq_head_tail e]

/-- An end of an edge is its head or its tail. -/
theorem eq_head_or_tail (e : LineCell K) {v : ℕ} (hv : v ∈ e.cell) :
    v = head e ∨ v = tail e := by
  simpa [cell_eq_head_tail e] using hv

/-- The product of the actions of the sheets on an edge. -/
def sheetsProd (a : ∀ f : Flag K, Fin f.1.label.rank) (e : LineCell K) :
    Module.End k e.label.carrier :=
  (List.ofFn fun i => e.label.act i (c.sheetVec a e i)).prod

theorem lineWeight_eq (a : ∀ f : Flag K, Fin f.1.label.rank)
    (x : ∀ i : Incidence K, Fin i.1.label.rank) (e : LineCell K) :
    c.lineWeight a x e = e.label.coord (x ⟨e, head e, head_mem e⟩)
      (c.sheetsProd a e (e.label.vec (x ⟨e, tail e, tail_mem e⟩))) := by
  classical
  have hh : endIndex x e (head e) = x ⟨e, head e, head_mem e⟩ := dif_pos (head_mem e)
  have ht : endIndex x e (tail e) = x ⟨e, tail e, tail_mem e⟩ := dif_pos (tail_mem e)
  rw [lineWeight, sum_congr (cell_eq_head_tail e) fun v _ =>
    sum_congr (cell_eq_head_tail e) fun _ _ => rfl, sum_pair (head_ne_tail e),
    sum_pair (head_ne_tail e), sum_pair (head_ne_tail e),
    if_neg (fun h => h.2 rfl), if_pos ⟨isHead_head e, (head_ne_tail e).symm⟩,
    if_neg (fun h => not_isHead_tail e h.1), if_neg (fun h => not_isHead_tail e h.1), hh, ht]
  simp only [zero_add, add_zero]
  rfl

theorem endEntry_head (x : ∀ i : Incidence K, Fin i.1.label.rank) (e : LineCell K) (y : ℕ) :
    c.endEntry x e (head e) y =
      e.label.rotationEntry (c.turn e (head e)) y (x ⟨e, head e, head_mem e⟩) := by
  rw [endEntry, if_pos (isHead_head e), endIndex, dif_pos (head_mem e)]

theorem endEntry_tail (x : ∀ i : Incidence K, Fin i.1.label.rank) (e : LineCell K) (y : ℕ) :
    c.endEntry x e (tail e) y =
      e.label.rotationEntry ((e.label.size - 1) * c.turn e (tail e))
        (x ⟨e, tail e, tail_mem e⟩) y := by
  rw [endEntry, if_neg (not_isHead_tail e), endIndex, dif_pos (tail_mem e)]

/-- The matrix of an edge between indices in the numberings at its head and at its tail. -/
def edgeMatrix (a : ∀ f : Flag K, Fin f.1.label.rank) (e : LineCell K) (y y' : ℕ) : k :=
  ∑ p : Fin e.label.rank × Fin e.label.rank,
    e.label.rotationEntry (c.turn e (head e)) y p.1 *
      e.label.coord p.1 (c.sheetsProd a e (e.label.vec p.2)) *
      e.label.rotationEntry ((e.label.size - 1) * c.turn e (tail e)) p.2 y'

/-- The factors of a summand at triangles and edges of surfaces and at the edges of the ends. -/
def surfaceFactor (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) : k :=
  (∏ᶠ t : SurfaceCell K, c.triangleWeight M N fi fo a t) *
    (∏ᶠ q : {q : SurfaceCell K × SurfaceCell K × Finset ℕ //
        q.2.2.card = 2 ∧ q.2.2 ⊆ q.1.cell ∧ q.2.2 ⊆ q.2.1.cell ∧
        (∃ σ, K.label q.2.2 = some ⟨2, σ⟩) ∧
        (q.1.cell \ q.2.2).sum id < (q.2.1.cell \ q.2.2).sum id},
      edgeWeight M N fi fo a q.1.1 q.1.2.1 q.1.2.2) *
    surfaceEndWeight a fi True cin * surfaceEndWeight a fo False cout

/-- The factors of a summand that contain the indices on the ends of edges of lines. -/
def edgeFactor (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank) : k :=
  (∏ᶠ e : LineCell K, c.lineWeight a x e) *
    ((∏ᶠ z : LineVertex K M N fi fo, c.lineVertexWeight M N fi fo x z) *
      (∏ᶠ z : PointVertex K, c.pointWeight x z) *
      c.lineEndWeight x fi cin * c.lineEndWeight x fo cout)

/-- A summand as the product of its two kinds of factors. -/
theorem summand_eq_mul (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank) :
    c.summand fi fo cin cout a x =
      c.surfaceFactor fi fo cin cout a * c.edgeFactor fi fo cin cout a x := by
  unfold summand surfaceFactor edgeFactor
  ring

/-- Identifications of the links of the points with the spheres of their labels. -/
abbrev PointIsos (K : StratifiedComplex (trivialRTLabel k) 0) : Type (u + 1) :=
  ∀ z : PointVertex K, (K.link z.1.1).Iso (z.1.2.linkModel (K.orient {z.1.1}))

/-- The places at which the ends of edges of lines are contracted. -/
abbrev ContractionSite (Φ : PointIsos K) (M N : StratifiedComplex (trivialRTLabel k) 1) :
    Type (u + 1) :=
  (Σ z : LineVertex K M N fi fo, {e : LineCell K // z.1.1 ∈ e.cell}) ⊕
    (Σ z : PointVertex K, {q : LineCell K × LineCell z.1.2.sphere //
      z.1.1 ∈ q.1.cell ∧ (Φ z).MapsTo (q.1.cell.erase z.1.1) q.2.cell}) ⊕
    {q : LineCell M × Incidence K // q.1.cell.image fi = {q.2.2.1}} ⊕
    {q : LineCell N × Incidence K // q.1.cell.image fo = {q.2.2.1}}

/-- The end of an edge that is contracted at a place. -/
def siteIncidence {Φ : PointIsos K} : ContractionSite fi fo Φ M N → Incidence K
  | .inl p => ⟨p.2.1, p.1.1.1, p.2.2⟩
  | .inr (.inl p) => ⟨p.2.1.1, p.1.1.1, p.2.2.1⟩
  | .inr (.inr (.inl q)) => q.1.2
  | .inr (.inr (.inr q)) => q.1.2

/-- Each end of an edge of a line is contracted at exactly one place. -/
def IsContractedOnce (M N : StratifiedComplex (trivialRTLabel k) 1) : Prop :=
  Function.Bijective (siteIncidence fi fo (Φ := c.pointIso) (M := M) (N := N))

instance finite_lineVertex : Finite (LineVertex K M N fi fo) :=
  haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  Finite.of_injective (fun z : LineVertex K M N fi fo => (⟨{z.1.1}, by simp [z.2.1]⟩ :
    {s // (K.label s).isSome})) fun ⟨⟨v, x⟩, hz, _⟩ ⟨⟨v', x'⟩, hz', _⟩ h => by
      obtain rfl : v = v' := singleton_injective (congrArg Subtype.val h)
      cases hz.symm.trans hz'
      rfl

instance finite_pointVertex : Finite (PointVertex K) :=
  haveI : Finite {s // (K.label s).isSome} := K.finite_faces.to_subtype
  Finite.of_injective (fun z : PointVertex K => (⟨{z.1.1}, by simp [z.2]⟩ :
    {s // (K.label s).isSome})) fun ⟨⟨v, x⟩, hz⟩ ⟨⟨v', x'⟩, hz'⟩ h => by
      obtain rfl : v = v' := singleton_injective (congrArg Subtype.val h)
      cases hz.symm.trans hz'
      rfl

/-- The index that indices at the vertices and colourings of the ends put at a place. -/
def siteIndex {Φ : PointIsos K} (cin : ObjectColouring M) (cout : ObjectColouring N)
    (Y : ∀ z : LineVertex K M N fi fo, Fin z.1.2.rank)
    (Y' : ∀ z : PointVertex K, PointColouring z.1.2.sphere) :
    ContractionSite fi fo Φ M N → ℕ
  | .inl p => Y p.1
  | .inr (.inl p) => Y' p.1 p.2.1.2
  | .inr (.inr (.inl q)) => cin.2 q.1.1
  | .inr (.inr (.inr q)) => cout.2 q.1.1

/-- The sum over the indices on the ends of edges, written with the matrices of the edges. -/
theorem sum_edgeFactor (hc : c.IsContractedOnce fi fo M N)
    (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) [Fintype (∀ i : Incidence K, Fin i.1.label.rank)]
    [Fintype (LineCell K)] [Fintype (LineVertex K M N fi fo)] [DecidableEq (LineVertex K M N fi fo)]
    [Fintype (PointVertex K)] [DecidableEq (PointVertex K)]
    [∀ z : PointVertex K, Fintype (PointColouring z.1.2.sphere)] :
    ∑ x, c.edgeFactor fi fo cin cout a x =
      ∑ Y, ∑ Y', (∏ z : PointVertex K, z.1.2.element (K.orient {z.1.1}) (Y' z)) *
        ∏ e : LineCell K, c.edgeMatrix a e
          (siteIndex fi fo cin cout Y Y'
            ((Equiv.ofBijective _ hc).symm ⟨e, head e, head_mem e⟩))
          (siteIndex fi fo cin cout Y Y'
            ((Equiv.ofBijective _ hc).symm ⟨e, tail e, tail_mem e⟩)) := by
  classical
  have := fun z : LineVertex K M N fi fo => Fintype.ofFinite {e : LineCell K // z.1.1 ∈ e.cell}
  have := fun z : PointVertex K => Fintype.ofFinite {q : LineCell K × LineCell z.1.2.sphere //
    z.1.1 ∈ q.1.cell ∧ (c.pointIso z).MapsTo (q.1.cell.erase z.1.1) q.2.cell}
  have := Fintype.ofFinite {q : LineCell M × Incidence K // q.1.cell.image fi = {q.2.2.1}}
  have := Fintype.ofFinite {q : LineCell N × Incidence K // q.1.cell.image fo = {q.2.2.1}}
  set ε := Equiv.ofBijective _ hc with hε
  let entry (x : ∀ i : Incidence K, Fin i.1.label.rank) (p : ContractionSite fi fo c.pointIso M N)
      (y : ℕ) : k :=
    c.endEntry x (siteIncidence fi fo p).1 (siteIncidence fi fo p).2.1 y
  -- expand the contractions at vertices
  have hexp : ∀ x, (∏ᶠ z : LineVertex K M N fi fo, c.lineVertexWeight M N fi fo x z) *
      (∏ᶠ z : PointVertex K, c.pointWeight x z) *
      c.lineEndWeight x fi cin * c.lineEndWeight x fo cout =
      ∑ Y, ∑ Y', (∏ z : PointVertex K, z.1.2.element (K.orient {z.1.1}) (Y' z)) *
        ∏ p, entry x p (siteIndex fi fo cin cout Y Y' p) := by
    intro x
    simp only [lineVertexWeight, pointWeight, lineEndWeight, finprod_eq_prod_of_fintype,
      finsum_eq_sum_of_fintype]
    rw [Fintype.prod_sum, Fintype.prod_sum]
    simp only [sum_mul, mul_sum, Fintype.prod_sum_type, prod_mul_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun Y _ => sum_congr rfl fun Y' _ => ?_
    rw [← Fintype.prod_sigma', ← Fintype.prod_sigma']
    simp only [entry, siteIncidence, siteIndex]
    ring
  -- collect the two ends of each edge
  have hcollect : ∀ x Y Y', ∏ p, entry x p (siteIndex fi fo cin cout Y Y' p) =
      ∏ e : LineCell K,
        c.endEntry x e (head e)
            (siteIndex fi fo cin cout Y Y' (ε.symm ⟨e, head e, head_mem e⟩)) *
          c.endEntry x e (tail e)
            (siteIndex fi fo cin cout Y Y' (ε.symm ⟨e, tail e, tail_mem e⟩)) := by
    intro x Y Y'
    rw [← ε.symm.prod_comp, Fintype.prod_sigma]
    refine prod_congr rfl fun e _ => ?_
    rw [show (univ : Finset {v // v ∈ e.cell}) =
        {⟨head e, head_mem e⟩, ⟨tail e, tail_mem e⟩} from ?_, prod_pair ?_]
    · have h : ∀ i, entry x (ε.symm i) = c.endEntry x i.1 i.2.1 := fun i =>
        congrArg (fun j : Incidence K => c.endEntry x j.1 j.2.1) (ε.apply_symm_apply i)
      simp only [h]
    · exact fun h => head_ne_tail e (congrArg Subtype.val h)
    · refine (eq_univ_of_forall fun v => ?_).symm
      rcases eq_head_or_tail e v.2 with h | h <;> simp [Subtype.ext_iff, h]
  simp only [edgeFactor, finprod_eq_prod_of_fintype (fun e : LineCell K => c.lineWeight a _ e),
    hexp, hcollect, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y' _ => ?_
  simp only [mul_left_comm _ (∏ z : PointVertex K, z.1.2.element _ _), ← mul_sum,
    ← prod_mul_distrib]
  congr 1
  -- sum over the two indices of each edge separately
  let E : (∀ i : Incidence K, Fin i.1.label.rank) ≃
      ∀ e : LineCell K, Fin e.label.rank × Fin e.label.rank :=
    { toFun := fun x e => (x ⟨e, head e, head_mem e⟩, x ⟨e, tail e, tail_mem e⟩)
      invFun := fun p i => if i.2.1 = head i.1 then (p i.1).1 else (p i.1).2
      left_inv := fun x => funext fun ⟨e, v, hv⟩ => by
        rcases eq_head_or_tail e hv with rfl | rfl
        · exact if_pos rfl
        · exact if_neg (head_ne_tail e).symm
      right_inv := fun p => funext fun e => by
        simp only [if_pos, if_neg (head_ne_tail e).symm] }
  unfold edgeMatrix
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv E _ _ fun x => prod_congr rfl fun e _ => ?_
  rw [lineWeight_eq, endEntry_head, endEntry_tail]
  simp only [E, Equiv.coe_fn_mk]
  ring

/-- Choices with the same identifications at points and the same matrices of edges give the same
sum over the indices on the ends of edges. -/
theorem sum_edgeFactor_eq (m : ∀ e : LineCell K, Marking e) (t : LineCell K → ℕ → ℕ)
    (an : SurfaceVertex K → SurfaceCell K) (hc : c.IsContractedOnce fi fo M N)
    (cin : ObjectColouring M) (cout : ObjectColouring N)
    (a : ∀ f : Flag K, Fin f.1.label.rank) [Fintype (∀ i : Incidence K, Fin i.1.label.rank)]
    (hM : ∀ e y y', c.edgeMatrix a e y y' = edgeMatrix (m, t, an, c.pointIso) a e y y') :
    ∑ x, c.edgeFactor fi fo cin cout a x =
      ∑ x, edgeFactor (m, t, an, c.pointIso) fi fo cin cout a x := by
  classical
  have := Fintype.ofFinite (LineCell K)
  have := Fintype.ofFinite (PointVertex K)
  have := Fintype.ofFinite (LineVertex K M N fi fo)
  have := fun z : PointVertex K => Fintype.ofFinite (PointColouring z.1.2.sphere)
  rw [c.sum_edgeFactor fi fo hc cin cout a,
    sum_edgeFactor (m, t, an, c.pointIso) fi fo
      (show IsContractedOnce (m, t, an, c.pointIso) fi fo M N from hc) cin cout a]
  refine sum_congr rfl fun Y _ => sum_congr rfl fun Y' _ =>
    congrArg _ (prod_congr rfl fun e _ => ?_)
  exact hM e _ _

end DefectTQFT.GraphChoices
