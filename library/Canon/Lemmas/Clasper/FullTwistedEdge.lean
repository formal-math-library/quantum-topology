/-
The edge between two disk-leaves with a full twist in its band.
-/
import Canon.Lemmas.Clasper.HalfTwistedEdge
import Canon.Lemmas.Clasper.HomotopyWitness

/-!
# The edge with a full twist

The map `fullTwistMap` turns the plane transverse to the real axis over the point `x` of it through
twice the angle of the half-twist `Clasper.twistMap`.  It is the identity near the two disk-leaves
of the edge and maps the edge onto the same two disk-leaves joined by a band with two half-twists,
`fullTwistedEdge`.  The straight homotopy from the identity to it fixes the disk-leaves.

## Main definitions and results

* `ComplementaryLemmas.Clasper.fullTwistMap`, `ComplementaryLemmas.Clasper.fullTwistedEdge`.
* `ComplementaryLemmas.Clasper.isDeformationRel_false_periodicEdge_fullTwistedEdge`: the edge is homotopic
  to the edge with a full twist.
-/

open _root_.Clasper _root_.Clasper.TreeClasper Set
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.Clasper

/-- The full twist of space in the middle of the standard band. -/
def fullTwistMap : ℝ × ℂ → ℝ × ℂ := turnMap fun x => 2 * edgeTwistAngle x

/-- The angle of the full twist is smooth. -/
theorem contDiff_two_mul_edgeTwistAngle : ContDiff ℝ ∞ fun x => 2 * edgeTwistAngle x :=
  contDiff_const.mul contDiff_edgeTwistAngle

/-- The full twist of space is the identity where the real part is at most `47/20` or at least
`57/20`. -/
theorem fullTwistMap_of_le_or_ge {p : ℝ × ℂ} (h : p.2.re ≤ 47 / 20 ∨ 57 / 20 ≤ p.2.re) :
    fullTwistMap p = p := by
  rcases h with h | h
  · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [fullTwistMap, turnMap, edgeTwistAngle_of_le h]
  · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [fullTwistMap, turnMap, edgeTwistAngle_of_ge h]

/-- The full twist of space preserves the periodic lines. -/
theorem fullTwistMap_mem_periodicLines (p : ℝ × ℂ) :
    fullTwistMap p ∈ periodicLines ↔ p ∈ periodicLines := by
  have key : ∀ q : ℝ × ℂ, q ∈ periodicLines → q.2.re ≤ 47 / 20 ∨ 57 / 20 ≤ q.2.re := by
    rintro q ⟨n, hn⟩
    have hre : q.2.re = 26 / 5 * (n : ℝ) := by rw [hn]; norm_num [Complex.mul_re]
    rcases le_or_gt n 0 with h | h
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast h
      exact Or.inl (by linarith)
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      exact Or.inr (by linarith)
  constructor
  · intro h
    have := key _ h
    rwa [fullTwistMap_of_le_or_ge (p := p) this] at h
  · intro h
    rwa [fullTwistMap_of_le_or_ge (key _ h)]

/-- The full twist of space maps into the interior of the model space. -/
theorem fullTwistMap_mem_interior (p : ℝ × ℂ) :
    fullTwistMap p ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) := by
  rw [ModelWithCorners.interior_eq_univ]
  exact mem_univ _

/-- The edge between two disk-leaves with a full twist in its band, for the periodic lines. -/
def fullTwistedEdge : TreeClasper stdOr periodicLines where
  toGraphClasper := periodicEdge.toGraphClasper.map stdOr periodicLines fullTwistMap
    (contDiff_turnMap contDiff_two_mul_edgeTwistAngle).contMDiff (injective_turnMap _)
    (preserves_turnMap contDiff_two_mul_edgeTwistAngle) fullTwistMap_mem_interior
    fullTwistMap_mem_periodicLines
  isTree := GraphClasper.IsTree.map (contDiff_turnMap contDiff_two_mul_edgeTwistAngle).contMDiff
    (injective_turnMap _) (preserves_turnMap contDiff_two_mul_edgeTwistAngle)
    fullTwistMap_mem_interior fullTwistMap_mem_periodicLines periodicEdge.isTree
    (isEmbedding_turnMap contDiff_two_mul_edgeTwistAngle)

/-- The straight homotopy from the identity to the full twist of space is smooth in the time and the
point together. -/
theorem contMDiff_straight_fullTwistMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => (1 - q.1) • q.2 + q.1 • fullTwistMap q.2) := by
  have h : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => (1 - q.1) • q.2 + q.1 • fullTwistMap q.2 :=
    ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add (contDiff_fst.smul
      ((contDiff_turnMap contDiff_two_mul_edgeTwistAngle).comp contDiff_snd))
  have h2 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × (ℝ × ℂ) => (1 - q.1) • q.2 + q.1 • fullTwistMap q.2) := h.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h2
  exact h2

/-- The edge between two disk-leaves is homotopic to the edge with a full twist in its band, by the
straight homotopy, which fixes the disk-leaves. -/
theorem isDeformationRel_false_periodicEdge_fullTwistedEdge :
    periodicEdge.toBoxedClasper.IsDeformationRel false fullTwistedEdge.toBoxedClasper := by
  refine ⟨fun t p => (1 - t) • p + t • fullTwistMap p,
    BoxedClasper.isHomotopyRel_of_fixes_diskLeaves isSimple_periodicEdge.2
      contMDiff_straight_fullTwistMap.contMDiffOn (fun p _ => by simp) ?_ ?_ ?_⟩
  · have e : (fun p : ℝ × ℂ => (1 - (1 : ℝ)) • p + (1 : ℝ) • fullTwistMap p) = fullTwistMap := by
      funext p
      simp
    rw [e]
    exact periodicEdge.toGraphClasper.carriedOnto_map
      (contDiff_turnMap contDiff_two_mul_edgeTwistAngle).contMDiff (injective_turnMap _)
      (preserves_turnMap contDiff_two_mul_edgeTwistAngle) fullTwistMap_mem_interior
      fullTwistMap_mem_periodicLines
  · refine ⟨turnMap fun x => -(2 * edgeTwistAngle x),
      (contDiff_turnMap contDiff_two_mul_edgeTwistAngle.neg).contMDiff.contMDiffOn, fun p _ => ?_⟩
    have e : (1 - (1 : ℝ)) • p + (1 : ℝ) • fullTwistMap p = fullTwistMap p := by simp
    rw [e]
    exact turnMap_neg_turnMap _ p
  · intro t _ d p hp
    have h : fullTwistMap p = p := by
      refine fullTwistMap_of_le_or_ge ?_
      have htwo : ∀ d : Fin 2, d = 0 ∨ d = 1 := by decide
      rcases htwo d with rfl | rfl
      · exact Or.inl (by linarith [re_diskLeaf_periodicEdge.1 p hp])
      · exact Or.inr (by linarith [re_diskLeaf_periodicEdge.2 p hp])
    show (1 - t) • p + t • fullTwistMap p = p
    rw [h, ← add_smul]
    simp

end ComplementaryLemmas.Clasper

end
