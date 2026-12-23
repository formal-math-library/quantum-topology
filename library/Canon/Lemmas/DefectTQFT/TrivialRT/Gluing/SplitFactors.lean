/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Gauge.Exponents
import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.Split

/-!
# The factors of glued choices

The indices of the glued choices on a split complex are pairs of indices on the parts, and the
factors of the state sum at the triangles, the edges of lines and the points are those of the
parts.

## Main results

* `DefectTQFT.IsSplitComplex.sum_indices`: a sum over indices as one over pairs;
* `DefectTQFT.IsSplitComplex.triangleWeightWith_eq`, `lineWeight_eq`, `endEntry_eq`,
  `pointWeight_eq`: the factors.
-/

universe u

open Finset

noncomputable section

namespace DefectTQFT

/-- A product over a type that two others cover bijectively. -/
theorem finprod_eq_mul_of_bijective {ι α β M : Type*} [CommMonoid M] [Finite α] [Finite β]
    {i : α → ι} {j : β → ι} (h : Function.Bijective (Sum.elim i j)) (F : ι → M) :
    ∏ᶠ x, F x = (∏ᶠ a, F (i a)) * ∏ᶠ b, F (j b) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [← finprod_eq_of_bijective _ h (f := fun x => F (Sum.elim i j x)) fun _ => rfl,
    finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    Fintype.prod_sum_type]
  rfl

variable {k : Type u} [Field k] {A B K : StratifiedComplex (trivialRTLabel k) 0}

namespace IsSplitComplex

open StratifiedComplex GraphChoices

variable (h : IsSplitComplex A B K) (cA : GraphChoices A) (cB : GraphChoices B)
  (a : ∀ f : Flag K, Fin f.1.label.rank) (x : ∀ i : Incidence K, Fin i.1.label.rank)

/-- Indices on the flags of the whole as such indices of the first part. -/
def flagRestrict (f : Flag A) : Fin f.1.label.rank :=
  a (h.flag f)

/-- Indices on the ends of edges of the whole as such indices of the first part. -/
def incidenceRestrict (i : Incidence A) : Fin i.1.label.rank :=
  x (h.incidence i)

/-- A sum over the indices of the whole as one over those of the parts. -/
theorem sum_indices {R : Type*} [AddCommMonoid R] [Fintype (∀ f : Flag K, Fin f.1.label.rank)]
    [Fintype (∀ f : Flag A, Fin f.1.label.rank)] [Fintype (∀ f : Flag B, Fin f.1.label.rank)]
    (F : (∀ f : Flag A, Fin f.1.label.rank) → (∀ f : Flag B, Fin f.1.label.rank) → R) :
    ∑ a, F (h.flagRestrict a) (h.symm.flagRestrict a) = ∑ a, ∑ b, F a b := by
  rw [← Fintype.sum_prod_type']
  let e : (∀ f : Flag K, Fin f.1.label.rank) ≃
      (∀ f : Flag A, Fin f.1.label.rank) × ∀ f : Flag B, Fin f.1.label.rank :=
    (Equiv.piCongrLeft (fun f : Flag K => Fin f.1.label.rank)
    (Equiv.ofBijective _ h.flag_bijective)).symm.trans (Equiv.sumPiEquivProdPi _)
  exact e.sum_comp fun p => F p.1 p.2

/-- The same for the indices on the ends of edges. -/
theorem sum_incidences {R : Type*} [AddCommMonoid R]
    [Fintype (∀ i : Incidence K, Fin i.1.label.rank)]
    [Fintype (∀ i : Incidence A, Fin i.1.label.rank)]
    [Fintype (∀ i : Incidence B, Fin i.1.label.rank)]
    (F : (∀ i : Incidence A, Fin i.1.label.rank) → (∀ i : Incidence B, Fin i.1.label.rank) → R) :
    ∑ x, F (h.incidenceRestrict x) (h.symm.incidenceRestrict x) = ∑ x, ∑ y, F x y := by
  rw [← Fintype.sum_prod_type']
  let e : (∀ i : Incidence K, Fin i.1.label.rank) ≃
      (∀ i : Incidence A, Fin i.1.label.rank) × ∀ i : Incidence B, Fin i.1.label.rank :=
    (Equiv.piCongrLeft (fun i : Incidence K => Fin i.1.label.rank)
    (Equiv.ofBijective _ h.incidence_bijective)).symm.trans (Equiv.sumPiEquivProdPi _)
  exact e.sum_comp fun p => F p.1 p.2

theorem isHead_iff (e : LineCell A) (v : ℕ) : IsHead (h.lineCell e) v ↔ IsHead e v := by
  unfold IsHead
  rw [show K.orient (h.lineCell e).cell = A.orient e.cell from
    h.sub_left.orient_eq _ e.isTop]
  rfl

/-- The weight of a triangle of the first part. -/
theorem triangleWeightWith_eq (t : SurfaceCell A) (n : ℤ) :
    triangleWeightWith a (h.surfaceCell t) n = triangleWeightWith (h.flagRestrict a) t n := by
  unfold triangleWeightWith
  dsimp only
  rw [show K.orient (h.surfaceCell t).cell = A.orient t.cell from
    h.sub_left.orient_eq _ t.isTop]
  rfl

variable {cA} {cB} {c : GraphChoices K}

/-- Choices on the whole that are those of a part on it. -/
structure Extends (c : GraphChoices K) (cA : GraphChoices A) : Prop where
  number : ∀ (e : LineCell A) (t : {t : SurfaceCell A // e.cell ⊆ t.cell}),
    (c.marking (h.lineCell e)).number ⟨h.surfaceCell t.1, t.2⟩ = (cA.marking e).number t
  turn : ∀ e : LineCell A, c.turn (h.lineCell e) = cA.turn e
  mapsTo : ∀ (z : PointVertex A) (s t : Finset ℕ),
    (c.pointIso (h.pointVertex z)).MapsTo s t ↔ (cA.pointIso z).MapsTo s t

theorem glue_extends : h.Extends (h.glue cA cB) cA :=
  ⟨h.glue_number, h.glue_turn, fun z _ _ => h.glue_mapsTo z⟩

theorem glue_extends_right : h.symm.Extends (h.glue cA cB) cB :=
  ⟨h.glue_number_right, h.glue_turn_right, fun z _ _ => h.glue_mapsTo_right z⟩

variable {h} (hc : h.Extends c cA)
include hc

theorem sheetVec_eq (e : LineCell A) (i : Fin e.label.size) :
    c.sheetVec a (h.lineCell e) i = cA.sheetVec (h.flagRestrict a) e i := by
  have hsymm : ((c.marking (h.lineCell e)).number.symm i).1 =
      h.surfaceCell ((cA.marking e).number.symm i).1 := congrArg Subtype.val
    ((c.marking (h.lineCell e)).number.symm_apply_eq.2
      ((hc.number e _).trans ((cA.marking e).number.apply_symm_apply i)).symm :
      (c.marking (h.lineCell e)).number.symm i =
        ⟨h.surfaceCell ((cA.marking e).number.symm i).1, ((cA.marking e).number.symm i).2⟩)
  unfold sheetVec
  rw [hsymm]
  rfl

/-- The weight of an edge of a line of the first part. -/
theorem lineWeight_eq (e : LineCell A) :
    c.lineWeight a x (h.lineCell e) =
      cA.lineWeight (h.flagRestrict a) (h.incidenceRestrict x) e := by
  classical
  rw [lineWeight, lineWeight]
  refine sum_congr rfl fun v _ => sum_congr rfl fun w _ =>
    if_congr (and_congr (h.isHead_iff e v) Iff.rfl) ?_ rfl
  rw [show (fun i => (h.lineCell e).label.act i (c.sheetVec a (h.lineCell e) i)) =
      fun i => e.label.act i (cA.sheetVec (h.flagRestrict a) e i) from
    funext fun i => congrArg (e.label.act i) (sheetVec_eq a hc e i)]
  rfl

/-- The entry at an end of an edge of the first part. -/
theorem endEntry_eq (e : LineCell A) (v y : ℕ) :
    c.endEntry x (h.lineCell e) v y = cA.endEntry (h.incidenceRestrict x) e v y := by
  classical
  rw [endEntry, endEntry, hc.turn]
  exact if_congr (h.isHead_iff e v) rfl rfl

/-- The contraction at a point of the first part. -/
theorem pointWeight_eq (z : PointVertex A) :
    c.pointWeight x (h.pointVertex z) = cA.pointWeight (h.incidenceRestrict x) z := by
  rw [pointWeight, pointWeight]
  refine finsum_congr fun y => ?_
  have ho : K.orient {z.1.1} = A.orient {z.1.1} :=
    h.sub_left.orient_eq _ ⟨⟨0, z.1.2⟩, z.2, by rw [card_singleton]; rfl⟩
  change z.1.2.element (K.orient {z.1.1}) y * _ = _
  rw [ho]
  refine congrArg (z.1.2.element (A.orient {z.1.1}) y * ·) (finprod_eq_of_bijective
    (fun q : {q : LineCell A × LineCell z.1.2.sphere //
        z.1.1 ∈ q.1.cell ∧ (cA.pointIso z).MapsTo (q.1.cell.erase z.1.1) q.2.cell} =>
      (⟨(h.lineCell q.1.1, q.1.2), q.2.1, (hc.mapsTo z _ _).2 q.2.2⟩ :
        {q : LineCell K × LineCell (h.pointVertex z).1.2.sphere //
          (h.pointVertex z).1.1 ∈ q.1.cell ∧ (c.pointIso (h.pointVertex z)).MapsTo
            (q.1.cell.erase (h.pointVertex z).1.1) q.2.cell}))
    ⟨fun q q' he => ?_, fun ⟨⟨e, p⟩, he, hp⟩ => ?_⟩
    fun q => (endEntry_eq x hc q.1.1 _ _).symm).symm
  · have h1 := congrArg (fun r => r.1) he
    exact Subtype.ext (Prod.ext (h.lineCell_injective (congrArg Prod.fst h1))
      (congrArg (fun r => r.2) h1))
  · obtain ⟨e₀, rfl⟩ := h.exists_lineCell e (h.mem_left e.mem_faces (singleton_subset_iff.2 he)
      (singleton_nonempty _) (h.pointVertex_notMem z.2))
    exact ⟨⟨(e₀, p), he, (hc.mapsTo z _ _).1 hp⟩, rfl⟩

omit hc

/-- The points are those of the two parts. -/
theorem pointVertex_bijective (h : IsSplitComplex A B K) :
    Function.Bijective (Sum.elim h.pointVertex h.symm.pointVertex) := by
  refine ⟨Function.Injective.sumElim
    (fun z z' he => Subtype.ext (congrArg (fun w : PointVertex K => w.1) he))
    (fun z z' he => Subtype.ext (congrArg (fun w : PointVertex K => w.1) he))
    fun z z' he => h.pointVertex_notMem z.2 ?_, fun z => ?_⟩
  · rw [show z.1.1 = z'.1.1 from congrArg (fun w : PointVertex K => w.1.1) he]
    exact mem_faces.2 (by rw [z'.2]; rfl)
  · rcases h.cover (mem_faces.2 (by rw [z.2]; rfl) : {z.1.1} ∈ K.faces) with hz | hz
    · exact ⟨.inl ⟨z.1, (h.sub_left.label_eq _ hz).symm.trans z.2⟩, rfl⟩
    · exact ⟨.inr ⟨z.1, (h.sub_right.label_eq _ hz).symm.trans z.2⟩, rfl⟩

end IsSplitComplex

end DefectTQFT

end
