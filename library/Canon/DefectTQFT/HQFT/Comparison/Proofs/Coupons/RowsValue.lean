/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.LevelTrace
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegPairing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowExcursion
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels

/-!
# The trace of a presentation in rows

The morphism of a word followed by a level of coupons, on the morphisms into the sides of a row,
has as its trace a sum over runs of the word of the open book and the weights of the coupons
between turned gaps.  Finitely many degrees, which the rim and the slits give, have to be covered.

## Main definitions

* `FieldTheoryResults.CouponRows.IsLevelCovered`: the degrees that have to be covered.

## Main results

* `FieldTheoryResults.CouponRows.exists_degrees_isLevelCovered`: they are finitely many.
* `FieldTheoryResults.CouponRows.trace_rightComp_word_coupons`: the trace.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork FieldTheoryResults.SurgeryHQFT
open DefectTQFT DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookWord rowRim)

universe u u₁ v₁ w z

noncomputable section

namespace FieldTheoryResults.CouponRows

section Degrees

variable {G : Type w} [Group G]

/-- The degrees of some slits and of their labels. -/
abbrev slitDegrees {J : Type*} (deg : J → G) (ts : List (G × J × J)) : List (G × G × G) :=
  ts.map fun t => (t.1, deg t.2.1, deg t.2.2)

/-- The degree before some cells depends on the degrees of their slits only. -/
theorem cellsDegree_eq_of_deg {J : Type*} (deg : J → G) (g : G) : ∀ ts : List (G × J × J),
    cellsDegree deg ts g = cellsDegree id (slitDegrees deg ts) g
  | [] => rfl
  | t :: ts => by simp [cellsDegree, cellsDegree_eq_of_deg deg g ts]

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {γ : Grading G C} {ι : Type} {M : ℕ}
  (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)

/-- Finitely many degrees cover the insides of some cells. -/
theorem exists_degrees_isCellsCovered (g : G) : ∀ td : List (G × G × G),
    ∃ F : Set G, F.Finite ∧ ∀ {J : Type z} (deg : J → G) (S : J → C) (ts : List (G × J × J)),
      slitDegrees deg ts = td → (∀ a ∈ F, Graded.Covers γ deg S a) →
      IsCellsCovered S γ deg ts g
  | [] => ⟨∅, Set.finite_empty, fun deg S ts h _ => by
      obtain rfl := List.map_eq_nil_iff.1 h
      exact trivial⟩
  | a :: td => by
    obtain ⟨F, hfin, h⟩ := exists_degrees_isCellsCovered g td
    let c := cellsDegree id td g * a.1⁻¹
    refine ⟨{a.1, c, c * a.2.1, a.2.2⁻¹ * a.1, cellsDegree id (a :: td) g} ∪ F,
      (Set.toFinite _).union hfin, fun deg S ts hts hF => ?_⟩
    have e := cellsDegree_eq_of_deg deg g ts
    rw [hts] at e
    obtain ⟨t, ts, rfl, rfl, hts'⟩ := List.map_eq_cons_iff.1 hts
    refine ⟨?_, h deg S ts hts' fun b hb => hF b (Or.inr hb)⟩
    rw [e, cellsDegree_eq_of_deg deg g ts, show slitDegrees deg ts = td from hts']
    exact ⟨hF _ (by simp), hF _ (by simp [c]), hF _ (by simp [c]), hF _ (by simp),
      hF _ (by simp)⟩

/-- The degrees that have to be covered at a level of coupons inside a rim: those inside the cells
above every coupon, those of the sides from the bottom to the top below the level and those of
the row above it. -/
def IsLevelCovered {J : Type*} (deg : J → G) (S : J → C) (γ : Grading G C) (hi lo : ι → J)
    (segs : List (Fin M ⊕ (G × ι))) (r : RimLabels J) : Prop :=
  SegsAdmissible deg hi lo outputs shift
      (fun c g => IsCellsCovered S γ deg (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) g)
      segs (deg r.topRight * deg r.rightSide * deg r.bottomRight) ∧
    (∀ ts', ts' <:+ dualRow hi lo (layerBottom outputs shift segs) → Graded.Covers γ deg S
      (cellsDegree deg ts' (deg r.topRight * deg r.rightSide * deg r.bottomRight))) ∧
    IsRowCovered deg r γ S (dualRow hi lo (layerTop inputs shift segs))

/-- **Finitely many degrees cover a level of coupons inside a rim**: they depend on the degrees of
the labels of the rim and of the slits only. -/
theorem exists_degrees_isLevelCovered (dh dl : ι → G) (r' : RimLabels G)
    (segs : List (Fin M ⊕ (G × ι))) :
    ∃ F : Set G, F.Finite ∧ ∀ {J : Type z} (deg : J → G) (S : J → C) (hi lo : ι → J)
      (r : RimLabels J), (∀ c, deg (hi c) = dh c) → (∀ c, deg (lo c) = dl c) →
      deg r.leftSide = r'.leftSide → deg r.bottomLeft = r'.bottomLeft →
      deg r.bottomRight = r'.bottomRight → deg r.rightSide = r'.rightSide →
      deg r.topRight = r'.topRight → (∀ g ∈ F, Graded.Covers γ deg S g) →
      IsLevelCovered inputs outputs shift deg S γ hi lo segs r := by
  classical
  set g := r'.topRight * r'.rightSide * r'.bottomRight
  let td : List (G × ι) → List (G × G × G) := fun l => dualRow dh dl l
  have htd : ∀ {J : Type z} (deg : J → G) (hi lo : ι → J), (∀ c, deg (hi c) = dh c) →
      (∀ c, deg (lo c) = dl c) → ∀ l, slitDegrees deg (dualRow hi lo l) = td l := by
    intro J deg hi lo hh hl l
    simp [slitDegrees, td, List.map_map, Function.comp_def, hh, hl]
  choose Fc hfc hc using fun c : Fin M => fun g' : G =>
    exists_degrees_isCellsCovered.{u₁, v₁, w, z} (γ := γ) g'
      (td ((inputs c).map (moveLabel (shift c))))
  -- the degrees after the coupons
  have adm : ∀ segs : List (Fin M ⊕ (G × ι)), ∃ F : Set G, F.Finite ∧
      ∀ {J : Type z} (deg : J → G) (S : J → C) (hi lo : ι → J), (∀ c, deg (hi c) = dh c) →
        (∀ c, deg (lo c) = dl c) → (∀ a ∈ F, Graded.Covers γ deg S a) →
        SegsAdmissible deg hi lo outputs shift (fun c g => IsCellsCovered S γ deg
          (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) g) segs g := by
    intro segs
    induction segs with
    | nil => exact ⟨∅, Set.finite_empty, fun _ _ _ _ _ _ _ => trivial⟩
    | cons s segs ih =>
      obtain ⟨F, hfin, h⟩ := ih
      rcases s with c | a
      · set gc := cellsDegree id (td (layerBottom outputs shift segs)) g
        refine ⟨Fc c gc ∪ F, (hfc c gc).union hfin, fun deg S hi lo hh hl hF =>
          ⟨?_, h deg S hi lo hh hl fun b hb => hF b (Or.inr hb)⟩⟩
        rw [cellsDegree_eq_of_deg, htd deg hi lo hh hl]
        exact hc c gc deg S _ (htd deg hi lo hh hl _) fun b hb => hF b (Or.inl hb)
      · exact ⟨F, hfin, fun deg S hi lo hh hl hF => h deg S hi lo hh hl hF⟩
  obtain ⟨F₁, hfin₁, h₁⟩ := adm segs
  obtain ⟨F₂, hfin₂, h₂⟩ := exists_degrees_isRowCovered.{u₁, v₁, w, z} (γ := γ) r'
    (td (layerTop inputs shift segs))
  let low := td (layerBottom outputs shift segs)
  refine ⟨F₁ ∪ F₂ ∪ {a | a ∈ low.tails.map (cellsDegree id · g)},
    (hfin₁.union hfin₂).union (List.finite_toSet _), ?_⟩
  intro J deg S hi lo r hh hl e₁ e₂ e₃ e₄ e₅ hF
  rw [IsLevelCovered, e₃, e₄, e₅]
  refine ⟨h₁ deg S hi lo hh hl fun b hb => hF b (.inl (.inl hb)), fun ts' hts' => ?_,
    h₂ deg S r _ e₁ e₂ e₃ e₄ e₅ (htd deg hi lo hh hl _) fun b hb => hF b (.inl (.inr hb))⟩
  rw [cellsDegree_eq_of_deg]
  refine hF _ (.inr (List.mem_map.2 ⟨_, (List.mem_tails _ _).2 ?_, rfl⟩))
  have := hts'.map fun t => (t.1, deg t.2.1, deg t.2.2)
  rwa [show List.map _ (dualRow hi lo (layerBottom outputs shift segs)) = low from
    htd deg hi lo hh hl _] at this

end Degrees

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  {st : J → J → J → Finset I₀}

/-- Bases of states continued by zeros are dual pairs. -/
theorem isDualPair_of_isStateBases (hst : IsStateBases S B B' tr st)
    (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0) (a b c : J) :
    IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c) := by
  obtain ⟨h, h'⟩ := hst.isDualPair a b c
  refine ⟨fun x => (Eq.trans ?_ (h x)), fun y => (Eq.trans ?_ (h' y))⟩
  · rw [Finset.sum_coe_sort (st a b c)
      fun i => tracePairing tr (S b) (S a ⊗ S c) x (B' a b c i) • B a b c i]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [(hzero a b c i hi).1]
      exact smul_zero _).symm
  · rw [Finset.sum_coe_sort (st a b c)
      fun i => tracePairing tr (S b) (S a ⊗ S c) (B a b c i) y • B' a b c i]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      rw [(hzero a b c i hi).2]
      exact smul_zero _).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [Fintype J] [DecidableEq J]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (D : ∀ j, TraceDual tr (S j) (S' j)) {ι : Type} (hi lo : ι → J) {M : ℕ}
  (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (hL : Graded.IsLabelFamily k γ deg S)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

/-- **The trace of a word followed by coupons, in rows**: a sum over the rows above the coupons
and the colourings at the end of the word of the open book of the runs times the weights of the
coupons between turned gaps. -/
theorem trace_rightComp_word_coupons (hst : IsStateBases S B B' tr st)
    (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)
    (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
    (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
      (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
    (hdim : ∀ j, tr (S j) (𝟙 (S j)) ≠ 0) (segs : List (Fin M ⊕ (G × ι))) (r : Fin 6 → J)
    (hcov : IsLevelCovered inputs outputs shift deg S γ hi lo segs (rowRim r)) {m : ℕ}
    (l : List (Fin (m - 1) × Bool))
    (hw : wordLetters deg l (dualRow hi lo (layerTop inputs shift segs)) =
      dualRow hi lo (layerBottom outputs shift segs))
    {X : Type*} (A : ℕ → Finset X) (K : ℕ → X → X → k) (read : X → RowLabels J I₀)
    (x₀ : RowSlot J I₀)
    (index : X → RowIndex J I₀ (dualRow hi lo (layerBottom outputs shift segs)).length)
    (hindex : ∀ y ∈ A (bookWord l).length,
      rowVector S S' D B B' hR hL.mem (rowRim r)
          (dualRow hi lo (layerBottom outputs shift segs)) (read y) =
        rowVector S S' D B B' hR hL.mem (rowRim r)
          (dualRow hi lo (layerBottom outputs shift segs)) ((index y).labels x₀))
    (e : RowIndex J I₀ (dualRow hi lo (layerTop inputs shift segs)).length → X)
    (he : ∀ x ∈ rowSet deg st (rowRim r) (dualRow hi lo (layerTop inputs shift segs)) x₀,
      e x ∈ A 0 ∧
        rowVector S S' D B B' hR hL.mem (rowRim r)
            (dualRow hi lo (layerTop inputs shift segs)) (read (e x)) =
          rowVector S S' D B B' hR hL.mem (rowRim r)
            (dualRow hi lo (layerTop inputs shift segs)) (x.labels x₀))
    (h : ∀ j (hj : j < (bookWord l).length), ∀ x ∈ A j,
      rowVector S S' D B B' hR hL.mem (rowRim r)
            (wordLetters deg ((bookWord l).take j) (dualRow hi lo (layerTop inputs shift segs)))
            (read x) ≫
          letterMap deg hR D hL.mem ((bookWord l)[j].1 : ℕ) (bookWord l)[j].2
              (wordLetters deg ((bookWord l).take j)
                (dualRow hi lo (layerTop inputs shift segs))) _ ▷
            (S' (r 2) ⊗ S' (r 1)) =
        ∑ y ∈ A (j + 1), K j x y •
          rowVector S S' D B B' hR hL.mem (rowRim r)
            (letterRow deg ((bookWord l)[j].1 : ℕ) (bookWord l)[j].2
              (wordLetters deg ((bookWord l).take j)
                (dualRow hi lo (layerTop inputs shift segs)))) (read y)) :
    LinearMap.trace k _ (Linear.rightComp k (S (r 0))
      ((wordMap deg hR D hL.mem l (dualRow hi lo (layerTop inputs shift segs))
          ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3)) ≫
        eqToHom (congrArg (fun q => slotsObj S S' R q ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) hw) ≫
        segsMap hi lo inputs outputs shift mc segs ((S (r 5) ⊗ S (r 4)) ⊗ S (r 3))) ▷
        (S' (r 2) ⊗ S' (r 1)))) =
      ∑ x ∈ rowSet deg st (rowRim r) (dualRow hi lo (layerTop inputs shift segs)) x₀,
        ∑ y ∈ A (bookWord l).length, stepSum A K 0 (bookWord l).length (e x) y *
          couponKernel S B B' deg (isDualPair_of_isStateBases S hst hzero) inputs outputs
            (segMatrix S S' D B B' hR hL.mem hi lo inputs outputs shift mc) segs (rowRim r)
            (index y) x := by
  have hw' := (wordLetters_bookWord deg l _).trans hw
  rw [← Category.assoc, ← wordMap_bookWord deg hR D hL.mem l _ _ hw', Category.assoc]
  exact trace_rightComp_wordMap_segsMap S S' D B B' hR (isDualPair_of_isStateBases S hst hzero)
    hi lo inputs outputs shift hL mc hinv hcyc hsep _ hzero (rowRim r) A K read hst
    (isSegMatrix_segMatrix S S' D B B' hR hL.mem hi lo inputs outputs shift mc hL hinv
      (isDualPair_of_isStateBases S hst hzero) hcyc hdim)
    segs hcov.1 hcov.2.1 hcov.2.2 (bookWord l) hw' x₀ index hindex e he h

end FieldTheoryResults.CouponRows

end
