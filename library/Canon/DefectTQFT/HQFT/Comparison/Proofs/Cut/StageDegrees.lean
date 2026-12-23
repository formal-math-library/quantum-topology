/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.StageColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.StageDegrees

/-!
# The degrees of the stages of a cut book

A triangle of a stage has a place in the cut book, and the faces next to it on its side of the seam
are that triangle.  The degrees of its sides therefore multiply round it, are kept by the flips
away from it, and are those of the tetrahedra of the flips at it.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap.stageMap`: a triangle in the cut book.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap.stageDegree`: the degree of one of its sides.

## Main results

* `Layering.IsCutMap.deg_edge_atSide`: the degrees of the tetrahedra at their faces.
* `Layering.IsCutMap.stageDegree_congr`, `stageDegree_trans`: at a common side and round a
  triangle.
* `Layering.IsCutMap.stageDegree_succ`: through kept stages.
* `Layering.IsCutMap.colourDeg_atSide`: the degrees of the labels.
-/

open Set Function Topology FieldTheoryResults.CutBook FieldTheoryResults.RimSystem
open DefectTQFT.SurgeryHQFT (PathDegree)

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-- A map of a space times the interval that collapses the intervals over the complement of an
open set is continuous along times that are continuous over the set. -/
theorem continuous_of_collapse {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace N] {F : C(Y × Icc (0 : ℝ) 1, N)} {U : Set Y} (hU : IsOpen U)
    (hF : ∀ p ∉ U, ∀ t t', F (p, t) = F (p, t')) (c : C(X, Y)) {t : X → Icc (0 : ℝ) 1}
    (ht : ContinuousOn t (c ⁻¹' U)) : Continuous fun x => F (c x, t x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hp : c x ∈ U
  · exact F.continuous.continuousAt.comp₂ c.continuous.continuousAt
      (ht.continuousAt ((hU.preimage c.continuous).mem_nhds hp))
  · intro s hs
    obtain ⟨v, hvs, hv, hyv⟩ := mem_nhds_iff.1 hs
    obtain ⟨a, b, ha, -, hpa, hb, hab⟩ := generalized_tube_lemma
      (isCompact_singleton (x := c x)) (isCompact_univ (X := Icc (0 : ℝ) 1))
      (hv.preimage F.continuous) (by
        rintro ⟨p, u⟩ ⟨rfl, -⟩
        show F (_, u) ∈ v
        rw [hF _ hp u (t x)]
        exact hyv)
    exact Filter.mem_map.2 (Filter.mem_of_superset
      (c.continuous.continuousAt (ha.mem_nhds (hpa rfl)))
      fun x' hx' => hvs (hab ⟨hx', hb (mem_univ _)⟩))

end DefectTQFT.SurgeryHQFT.OpenBook

namespace DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap

open TetraSystem

variable {Y M N : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace N] {U : Set Y}
  {μ : Y → Y} {L : Layering Y U μ} {S : Set (Fin L.size)} {f : C(Y × Icc (0 : ℝ) 1, M)}
  {g : C(Y × Icc (0 : ℝ) 1, N)} (hg : L.IsCutMap S f g) (hf : IsBookMap U μ f)

/-- **A triangle of a stage in the cut book**, at the height of the stage. -/
def stageMap (k : ℕ) (i : Fin L.size) : C(stdSimplex ℝ (Fin 3), N) :=
  ⟨L.stagePoint g k i, continuous_of_collapse hf.isOpen hg.collapse (L.tri k i) <| by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (L.height_continuousOn _ (min_le_right k L.flips)).comp
      (L.tri k i).continuous.continuousOn fun _ h => h⟩

/-- An open point of a face next to a triangle within the stages goes to the point of it. -/
theorem cellMap_atStage {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : L.AtStage k i a) {q : stdSimplex ℝ (Fin 3)} (hq : ∀ l, 0 < q l) :
    hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = L.stagePoint g k i q := by
  rw [hg.cellMap_face hf a hq]
  obtain ⟨j, l⟩ := a
  rcases ha with ⟨b, e, rfl, hkj, hK⟩ | ⟨b, e, rfl, hjk, hK⟩ <;> dsimp only at e ⊢ <;> subst e
  · rw [L.stageOf_lowerFace]
    exact (L.stagePoint_eq_of_keeps g hkj j.isLt.le (fun c h h' => hK c h h') hq).symm
  · rw [L.stageOf_upperFace]
    exact L.stagePoint_eq_of_keeps g hjk hk (fun c h h' => hK c (Fin.lt_def.2 (by omega)) h') hq

variable [T2Space N]

/-- **A face next to a triangle on its side of the seam is the triangle.** -/
theorem cellMap_atSide {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : AtSide L S k i a) (q : stdSimplex ℝ (Fin 3)) :
    hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = hg.stageMap hf k i q := by
  refine congrFun (Continuous.ext_on dense_pos_simplex
    ((hg.cellMap hf a.1).continuous.comp (stdSimplex.continuous_map _))
    (hg.stageMap hf k i).continuous fun q hq => ?_) q
  show hg.cellMap hf a.1 (stdSimplex.map a.2.succAbove q) = L.stagePoint g k i q
  rcases ha with ha | ⟨hK, hi, ha⟩ | ⟨hK, hi, ha⟩
  · exact hg.cellMap_atStage hf hk ha hq
  · rw [hg.cellMap_atStage hf (Nat.zero_le _) ha hq,
      L.stagePoint_eq_of_keeps g hk le_rfl (fun l h _ => hK l h) hq,
      (hg.stagePoint_closing hq).2 hi]
  · rw [hg.cellMap_atStage hf le_rfl ha hq, (hg.stagePoint_closing hq).2 hi,
      L.closing.apply_symm_apply,
      ← L.stagePoint_eq_of_keeps g (Nat.zero_le k) hk (fun l _ h => hK l h) hq]

variable {G : Type w'} [Group G] (ρ : PathDegree N G)

/-- **The degree of a side of a triangle of a stage in the cut book.** -/
def stageDegree (k : ℕ) (i : Fin L.size) (a b : Fin 3) : G :=
  ρ.deg ((edgeCurve a b).map (hg.stageMap hf k i).continuous)

omit [T2Space N] in
/-- **At a common side the degrees are equal.** -/
theorem stageDegree_congr {k : ℕ} {i i' : Fin L.size} {a b a' b' : Fin 3}
    (h : ∀ s, L.tri k i (edgeCurve a b s) = L.tri k i' (edgeCurve a' b' s)) :
    hg.stageDegree hf ρ k i a b = hg.stageDegree hf ρ k i' a' b' := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show g (L.tri k i _, _) = g (L.tri k i' _, _)
  rw [h s]

variable [T2Space M]

/-- An edge of a face is an edge of the triangle next to it on its side of the seam. -/
theorem deg_edge_atSide {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : AtSide L S k i a) (m l : Fin 3) :
    ρ.deg ((L.cutSystem hf hg).edge a.1 (a.2.succAbove m) (a.2.succAbove l)) =
      hg.stageDegree hf ρ k i m l := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  show hg.cellMap hf a.1 _ = hg.stageMap hf k i _
  rw [← hg.cellMap_atSide hf hk ha, map_edgeCurve]

/-- **The degrees multiply round a triangle.** -/
theorem stageDegree_trans {k : ℕ} (hk : k ≤ L.flips) (i : Fin L.size) (m l p : Fin 3) :
    hg.stageDegree hf ρ k i m p =
      hg.stageDegree hf ρ k i m l * hg.stageDegree hf ρ k i l p := by
  have ha : AtSide L S k i (sideFace L k i) := Or.inl (atStage_sideFace L k i)
  simp only [← hg.deg_edge_atSide hf ρ hk ha]
  exact ρ.deg_edge_trans _ _ _ _ _

omit [T2Space M] in
/-- **A kept triangle keeps its degrees.** -/
theorem stageDegree_succ (m : Fin L.flips) {i : Fin L.size} (h : L.Keeps m i) (a b : Fin 3) :
    hg.stageDegree hf ρ (m.1 + 1) i a b = hg.stageDegree hf ρ m i a b := by
  refine ρ.deg_eq_of_apply_eq _ _ fun s => ?_
  refine congrFun (Continuous.ext_on dense_pos_simplex (hg.stageMap hf _ i).continuous
    (hg.stageMap hf _ i).continuous fun q hq => ?_) _
  refine (L.stagePoint_eq_of_keeps g (Nat.le_succ m.1) m.isLt (fun l h₁ h₂ => ?_) hq).symm
  obtain rfl : l = m := Fin.ext (by omega)
  exact h

/-- **The lower triangles of a flip** have the degrees of its tetrahedron. -/
theorem stageDegree_lowerFace (m : Fin L.flips) (b : Bool) (p l : Fin 3) :
    hg.stageDegree hf ρ m (L.pair m b) p l = ρ.deg ((L.cutSystem hf hg).edge m
      ((lowerFace (L.order m) b).succAbove p) ((lowerFace (L.order m) b).succAbove l)) :=
  (hg.deg_edge_atSide hf ρ m.isLt.le (a := (m, lowerFace (L.order m) b))
    (by simpa [L.stageOf_lowerFace] using atSide_stageOf L S (m, lowerFace (L.order m) b)) p l).symm

/-- **The upper triangles of a flip** have the degrees of its tetrahedron. -/
theorem stageDegree_upperFace (m : Fin L.flips) (b : Bool) (p l : Fin 3) :
    hg.stageDegree hf ρ (m.1 + 1) (L.pair m b) p l = ρ.deg ((L.cutSystem hf hg).edge m
      ((upperFace (L.order m) b).succAbove p) ((upperFace (L.order m) b).succAbove l)) :=
  (hg.deg_edge_atSide hf ρ (k := m.1 + 1) m.isLt (a := (m, upperFace (L.order m) b))
    (by simpa [L.stageOf_upperFace] using atSide_stageOf L S (m, upperFace (L.order m) b)) p l).symm

/-- **The label on a side of a face has the degree of the side run backwards**, once sides at the
cut with one middle have one degree. -/
theorem colourDeg_atSide (hgl : (L.system hf).IsGlued)
    (hρ : ∀ ⦃a b : Fin L.flips × Fin 4⦄ ⦃m m' : Fin 3⦄, L.IsCut S a → L.IsCut S b →
      (L.cutSystem hf hg).sideCentre a m = (L.cutSystem hf hg).sideCentre b m' →
        hg.stageDegree hf ρ (L.stageOf a).1 (L.stageOf a).2 (m.succAbove 0) (m.succAbove 1) =
          hg.stageDegree hf ρ (L.stageOf b).1 (L.stageOf b).2 (m'.succAbove 0) (m'.succAbove 1))
    {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size} {a : Fin L.flips × Fin 4}
    (ha : AtSide L S k i a) (m : Fin 3) :
    colourDeg ρ (L.cutSystem hf hg) ((L.cutSystem hf hg).sideCentre a m) =
      hg.stageDegree hf ρ k i (m.succAbove 1) (m.succAbove 0) := by
  rw [colourDeg_sideCentre ρ (isGluedOffRim_cutSystem hf hg hgl) (fun c d n n' hc hd e => ?_) a m]
  · exact hg.deg_edge_atSide hf ρ hk ha _ _
  · rw [hg.deg_edge_atSide hf ρ (L.stageOf_le c) (atSide_stageOf L S c),
      hg.deg_edge_atSide hf ρ (L.stageOf_le d) (atSide_stageOf L S d)]
    exact hρ (cutMate_eq_none.1 hc) (cutMate_eq_none.1 hd) e

end DefectTQFT.SurgeryHQFT.OpenBook.Layering.IsCutMap

end
