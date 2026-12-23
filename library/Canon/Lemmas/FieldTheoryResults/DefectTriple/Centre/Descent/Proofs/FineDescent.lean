/-
Descent along fine arrows out of a map of little cubes.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.FineTargets
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.SourcePoint

/-!
# Descent along fine arrows out of a map of little cubes

In positive dimension a cube holds any number of disjoint boxes.  Fixing such boxes in the target,
the map of a vertex of the slice lies in the part with the anchors of its centres.  So the targets
of the fine arrows out of the vertex are cofinal in the slice: a map of little cubes is glued from
its fine factorisations, in any universe.

## Main results

* `FieldTheoryResults.DefectTriple.exists_areDisjointBoxes`
* `FieldTheoryResults.DefectTriple.isCofinal_fineDescent`

See more: Lurie, *Higher algebra*, proof of Theorem 5.5.2.13.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open HomotopicalAlgebra SSet.modelCategoryQuillen SSet.coneSlice InfinityCat
open SSet.overVertex (fullSlice)

universe u

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- In positive dimension there are any number of disjoint boxes. -/
theorem exists_areDisjointBoxes (hd : 0 < d) (N : ℕ) :
    ∃ P : Fin N → RectEmb d, AreDisjointBoxes P := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hpos : ∀ i : Fin N, (0 : ℝ) < 1 / N := fun i => by
    have : (0 : ℝ) < N := Nat.cast_pos.2 i.pos
    positivity
  have hub : ∀ i : Fin N, (2 * (i : ℝ) + 2) / N ≤ 2 := fun i => by
    rw [div_le_iff₀ (Nat.cast_pos.2 i.pos)]
    have : (i : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    linarith
  refine ⟨fun i => RectEmb.ofCoeff (fun t => if t = i₀ then 1 / N else 1)
    (fun t => if t = i₀ then -1 + (2 * (i : ℝ) + 1) / N else 0)
    (fun t => by
      split
      · exact hpos i
      · norm_num)
    (fun t => by
      have h2 := hub i
      have h3 : (0 : ℝ) ≤ 2 * (i : ℝ) / N := by positivity
      split
      · simp only [add_div] at h2 ⊢
        have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
        constructor <;> linarith
      · norm_num), fun k l hkl => ?_⟩
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [RectEmb.image_eq] at hz hz'
  have a := hz i₀ trivial
  have b := hz' i₀ trivial
  simp only [RectEmb.ofCoeff, RectEmb.scale, RectEmb.shift, if_true, Set.mem_Ioo, add_div] at a b
  have key : ∀ {u v : Fin N}, u < v →
      (2 * (u : ℝ)) / N + 2 / N ≤ (2 * (v : ℝ)) / N := fun {u v} h => by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    have : (u : ℝ) + 1 ≤ v := by exact_mod_cast (h : u.1 < v.1)
    linarith
  rcases lt_or_gt_of_ne hkl with h | h
  · have := key h
    have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    linarith [a.1, a.2, b.1, b.2]
  · have := key h
    have e : (2 : ℝ) / N = 1 / N + 1 / N := by ring
    linarith [a.1, a.2, b.1, b.2]

/-- **Descent along fine arrows.** The targets of the fine arrows out of any vertex of the slice
over a vertex are cofinal in the slice. -/
theorem isCofinal_fineDescent (hd : 0 < d) {y : (SimplicialNerve (CubeFam d)) _⦋0⦌}
    {Q : (SimplicialNerve (CubeFam d)) _⦋0⦌ → Prop} (hQ : ∀ z, Q z)
    (s : (fullSlice y Q : SSet.{0}) _⦋0⦌) :
    SSet.IsCofinal (arrowsTarget (SSet.Subcomplex.ofSimplex s)
      (SSet.arrowClass ((toPart (fullSlice y Q) le_rfl).app _ s) IsFineArrow)) := by
  obtain ⟨P, hP⟩ := exists_areDisjointBoxes hd (cubeCount y)
  let a := SSet.yonedaEquiv.symm ((toPart (fullSlice y Q) le_rfl).app (op ⦋0⦌) s)
  have ha : (toPart (fullSlice y Q) le_rfl).app (op ⦋0⦌) s = SSet.yonedaEquiv a :=
    (Equiv.apply_symm_apply _ _).symm
  let η := anchorsMap (cubeCentres (underVertex a)) hP
  obtain ⟨pv, hpv⟩ := exists_ofSimplex_le_pointPart (Q := Q) η s ha
  let p := TopCat.toSSetObj₀Equiv pv
  have hp : singVertex
      (A := TopCat.of (Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))) p = pv :=
    Equiv.symm_apply_apply _ _
  have hs : SSet.Subcomplex.ofSimplex s ≤ anchorPart hP a p := by
    show _ ≤ pointPart η _
    rwa [hp]
  have := SSet.quasicategory_fullSubcomplex (X := SimplicialNerve (CubeFam d)) Q
  have := SSet.quasicategory_arrowClass (SSet.yonedaEquiv a) (IsFineArrow (d := d) (Q := Q))
  have : Fibration η := fibration_anchorsMap _ hP
  obtain ⟨hK, hc⟩ := contractible_pointPart (Q := Q) η
    (singVertex (A := TopCat.of (Anchors (Fin (cubeCount (underVertex a))) (boxUnion P))) p)
    (isWeakEquivalence_anchorsMap _ hP)
  rw [ha]
  exact isCofinal_arrowsTarget_ofSimplex _ (H := anchorPart hP a p) hc
    (pointPart_ι_toPart η _) (SSet.arrowClass_ι_evalVertex _ _) hs (isCofinal_fineTarget hP a p hQ)

end FieldTheoryResults.DefectTriple
