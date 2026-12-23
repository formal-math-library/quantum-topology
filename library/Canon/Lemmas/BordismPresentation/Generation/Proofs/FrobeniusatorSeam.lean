/-
The middle seam of the source of the left Frobeniusator and its preimage in the junction.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.JunctionIsotopy
import Canon.Lemmas.BordismPresentation.Model.Proofs.MateHalves
import Canon.Lemmas.BordismPresentation.Model.Proofs.MiddleReal
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfInter

/-!
# The middle seam

The source of the left Frobeniusator is `1 ⊗ Δ`, rebracketed, followed by `m ⊗ 1`.  Pushed a
little into `1 ⊗ Δ`, the middle circle of the seam after it separates the first circles of the
two ends from the second ones and meets each half in a half circle.  So a map from the junction
`m ≫ Δ` which keeps the ends and the halves pulls it back to a curve which meets each half in an
arc and the real points in one point of each arc between the legs.

## Main definitions

* `BordismPresentation.Generation.middleSeam W t`: the middle circle at depth `t`.

## Main results

* `BordismPresentation.Generation.notMem_endsSet_preimage_middleSeam`: the curve is off the ends.
* `BordismPresentation.Generation.isBallPair_preimage_middleSeam`: it meets a half in an arc.
* `BordismPresentation.Generation.exists_preimage_middleSeam_real_eq`: its two real points.
* `BordismPresentation.Generation.isotopic_preimage_middleSeam`: it is isotopic to the curve of
  the junction.
-/

open scoped Manifold ContDiff
open Set Function Topology BordismB BordismB.TwoBordism BallCut
open Oriented Oriented.CobBicat
open Manifold (halfLineMk)
open BordismPresentation.Model BordismPresentation.Rigidity

noncomputable section

namespace BordismPresentation.Generation

variable (W : BordismB (circle.sum circle) circle)

/-- The first piece of the source of the left Frobeniusator. -/
abbrev splitPiece : BordismB (circle.sum circle) (circle.sum (circle.sum circle)) :=
  BordismB.sum (cylinder circle) (BordismB.reverse W)

/-- The second piece of the source of the left Frobeniusator. -/
abbrev mergePiece : BordismB (circle.sum (circle.sum circle)) (circle.sum circle) :=
  glue ((BordismBicat 1).monoidal.assocInvApp circleObj circleObj circleObj)
    (BordismB.sum W (cylinder circle))

/-- The middle circle between the two pieces, at depth `t` in the first one. -/
def middleSeam (t : ℝ) : Set (glue (splitPiece W) (mergePiece W)).carrier :=
  range fun w : circle.carrier => glueL (splitPiece W) (mergePiece W)
    (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w)))

/-- The halves of the source over a half circle. -/
abbrev sourceHalf (ι : W.carrier → ℂ) (b : Bool) :
    Set (glue (splitPiece W) (mergePiece W)).carrier :=
  glueSet (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b))
    (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
      (endSum (halfCircle b) (halfCircles b))) (sumSet (pantsHalf ι b) (segmentSet (halfCircle b))))

variable {W} {ι : W.carrier → ℂ}

/-- A whole piece lies over the whole ends. -/
theorem isRealSet_univ {M N : ClosedOrientedManifold 1} (f : BordismB M N) :
    IsRealSet (univ : Set M.carrier) (univ : Set N.carrier) f univ :=
  ⟨fun _ _ => iff_of_true trivial trivial, fun _ _ => iff_of_true trivial trivial⟩

/-- An empty set lies over empty ends. -/
theorem isRealSet_empty {M N : ClosedOrientedManifold 1} (f : BordismB M N) :
    IsRealSet (∅ : Set M.carrier) (∅ : Set N.carrier) f ∅ :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- The halves of the second piece lie over the half circles. -/
theorem isRealSet_mergeHalf (hW : IsStandardPants W ι) (b : Bool) :
    IsRealSet (endSum (halfCircle b) (halfCircles b)) (halfCircles b) (mergePiece W)
      (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
        (endSum (halfCircle b) (halfCircles b)))
        (sumSet (pantsHalf ι b) (segmentSet (halfCircle b)))) :=
  (isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
    (sumAssoc_symm_mem (A := circleObj) (halfCircle b))).glue
    ((isRealSet_pantsHalf hW b).sum (isRealSet_segmentSet _))

/-- The halves of the first piece lie over the half circles. -/
theorem isRealSet_splitHalf (hW : IsStandardPants W ι) (b : Bool) :
    IsRealSet (halfCircles b) (endSum (halfCircle b) (halfCircles b)) (splitPiece W)
      (sumSet (segmentSet (halfCircle b)) (pantsHalf ι b)) :=
  (isRealSet_segmentSet (halfCircle b)).sum (isRealSet_reverse (isRealSet_pantsHalf hW b))

/-- A point of the middle circle is in a half exactly when its point of the circle is. -/
theorem middleSeam_mem_sourceHalf_iff (hW : IsStandardPants W ι) (b : Bool) (t : ℝ)
    (w : circle.carrier) :
    glueL (splitPiece W) (mergePiece W)
      (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w))) ∈ sourceHalf W ι b ↔
      w ∈ halfCircle b :=
  (glueL_mem_glueSet (isRealSet_splitHalf hW b) (isRealSet_mergeHalf hW b) _).trans
    ((isRealSet_pantsHalf hW b).inCollar_mem _ (Sum.inl w))

/-- The middle circle is embedded in the source. -/
theorem injective_middleSeam (t : ℝ) : Injective fun w : circle.carrier =>
    glueL (splitPiece W) (mergePiece W)
      (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w))) := fun v w e => by
  have h := (BordismB.reverse W).injective_outCollar
    (Sum.inr.inj (injective_glueInl (splitPiece W) (mergePiece W) e))
  exact Sum.inl.inj (congrArg Prod.snd h)

/-- The middle circle is continuous. -/
theorem continuous_middleSeam (t : ℝ) : Continuous fun w : circle.carrier =>
    glueL (splitPiece W) (mergePiece W)
      (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w))) :=
  (isGluing_glueL_glueR (splitPiece W) (mergePiece W)).continuous_left.comp
    (continuous_inr.comp ((BordismB.continuous_outCollar (BordismB.reverse W)).comp
      (continuous_const.prodMk continuous_inl)))

/-- At positive depth the middle circle misses the ends. -/
theorem middleSeam_notMem_endsSet {t : ℝ} (ht : 0 < t)
    {x : (glue (splitPiece W) (mergePiece W)).carrier} (hx : x ∈ middleSeam W t) :
    x ∉ endsSet (glue (splitPiece W) (mergePiece W)) := by
  obtain ⟨w, rfl⟩ := hx
  intro h
  rcases (glueL_mem_endsSet_iff _).1 (Or.inl h) with ⟨y | y, hy⟩ | ⟨y | y, hy⟩
  · exact Sum.inl_ne_inr hy
  · exact (BordismB.reverse W).inCollar_ne_outCollar (halfLineMk 0, y)
      (halfLineMk t, Sum.inl w) (Sum.inr.inj hy)
  · exact Sum.inl_ne_inr hy
  · have e : Manifold.halfLineCoord (halfLineMk 0) = Manifold.halfLineCoord (halfLineMk t) :=
      congrArg (fun p => Manifold.halfLineCoord p.1)
        ((BordismB.reverse W).injective_outCollar (Sum.inr.inj hy))
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl,
      Manifold.halfLineCoord_mk_of_nonneg ht.le] at e
    exact ht.ne e

/-- The closed band between the middle circle of the seam and its copy at depth `t`. -/
def middleBand (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    Set (BordismB.reverse W).carrier :=
  (BordismB.reverse W).outCollar '' ({s | Manifold.halfLineCoord s ≤ t} ×ˢ range Sum.inl)

/-- The same band without its copy at depth `t`. -/
def openMiddleBand (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    Set (BordismB.reverse W).carrier :=
  (BordismB.reverse W).outCollar '' ({s | Manifold.halfLineCoord s < t} ×ˢ range Sum.inl)

/-- The side of the first circles. -/
def firstSide (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    Set (glue (splitPiece W) (mergePiece W)).carrier :=
  glueSet (sumSet univ (middleBand W t))
    (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
      (endSum univ (endSum univ ∅))) (sumSet univ (segmentSet ∅)))

/-- The side of the second circles. -/
def secondSide (W : BordismB (circle.sum circle) circle) (t : ℝ) :
    Set (glue (splitPiece W) (mergePiece W)).carrier :=
  glueSet (sumSet ∅ (openMiddleBand W t)ᶜ)
    (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
      (endSum ∅ (endSum ∅ univ))) (sumSet ∅ (segmentSet univ)))

/-- The companion of the rebracketing carries sets of three circles over to the same sets. -/
theorem sumAssoc_symm_mem₃ (A B C : Set circle.carrier)
    (x : (circleObj.sum (circleObj.sum circleObj)).as.carrier) :
    (Tight.sumAssoc circleObj circleObj circleObj).symm.1 x ∈ endSum (endSum A B) C ↔
      x ∈ endSum A (endSum B C) := by
  rcases x with x | x | x <;> rfl

/-- The second piece on the side of the first circles. -/
theorem isRealSet_mergeFirst : IsRealSet (endSum univ (endSum univ ∅)) (endSum univ ∅)
    (mergePiece W) (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
      (endSum univ (endSum univ ∅))) (sumSet univ (segmentSet ∅))) := by
  have e : endSum (univ : Set circle.carrier) (univ : Set circle.carrier) = univ :=
    eq_univ_of_forall fun x => by rcases x with x | x <;> trivial
  refine (isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
    (sumAssoc_symm_mem₃ univ univ ∅)).glue ?_
  rw [e]
  exact (isRealSet_univ W).sum (isRealSet_segmentSet _)

/-- The second piece on the side of the second circles. -/
theorem isRealSet_mergeSecond : IsRealSet (endSum ∅ (endSum ∅ univ)) (endSum ∅ univ)
    (mergePiece W) (glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
      (endSum ∅ (endSum ∅ univ))) (sumSet ∅ (segmentSet univ))) := by
  have e : endSum (∅ : Set circle.carrier) (∅ : Set circle.carrier) = ∅ :=
    eq_empty_of_forall_notMem fun x => by rcases x with x | x <;> exact id
  refine (isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
    (sumAssoc_symm_mem₃ ∅ ∅ univ)).glue ?_
  rw [e]
  exact (isRealSet_empty W).sum (isRealSet_segmentSet _)

/-- The seam is met by the two sets of the first piece as by those of the second. -/
theorem splitSide_outCollar_iff {t : ℝ} (ht : 0 < t)
    (y : (circle.sum (circle.sum circle)).carrier) :
    ((splitPiece W).outCollar (halfLineMk 0, y) ∈ sumSet univ (middleBand W t) ↔
        y ∈ endSum univ (endSum univ ∅)) ∧
      ((splitPiece W).outCollar (halfLineMk 0, y) ∈ sumSet ∅ (openMiddleBand W t)ᶜ ↔
        y ∈ endSum ∅ (endSum ∅ univ)) := by
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  rcases y with y | y | y
  · exact ⟨Iff.rfl, Iff.rfl⟩
  · refine ⟨iff_of_true ⟨(halfLineMk 0, Sum.inl y), ⟨h0.trans_le ht.le, y, rfl⟩, rfl⟩ trivial,
      iff_of_false ?_ id⟩
    exact fun h => h ⟨(halfLineMk 0, Sum.inl y), ⟨h0.trans_lt ht, y, rfl⟩, rfl⟩
  · refine ⟨iff_of_false ?_ id, iff_of_true ?_ trivial⟩
    · rintro ⟨_, ⟨-, z, hz⟩, e⟩
      exact Sum.inl_ne_inr (hz.trans (congrArg Prod.snd
        ((BordismB.reverse W).injective_outCollar e)))
    · rintro ⟨_, ⟨-, z, hz⟩, e⟩
      exact Sum.inl_ne_inr (hz.trans (congrArg Prod.snd
        ((BordismB.reverse W).injective_outCollar e)))

/-- The side of the first circles is made of sets matched along the seam. -/
theorem firstSide_seam {t : ℝ} (ht : 0 < t) (y : (circle.sum (circle.sum circle)).carrier) :
    (splitPiece W).outCollar (halfLineMk 0, y) ∈ sumSet univ (middleBand W t) ↔
      (mergePiece W).inCollar (halfLineMk 0, y) ∈
        glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
          (endSum univ (endSum univ ∅))) (sumSet univ (segmentSet ∅)) :=
  (splitSide_outCollar_iff ht y).1.trans (isRealSet_mergeFirst.inCollar_mem _ y).symm

/-- The side of the second circles is made of sets matched along the seam. -/
theorem secondSide_seam {t : ℝ} (ht : 0 < t) (y : (circle.sum (circle.sum circle)).carrier) :
    (splitPiece W).outCollar (halfLineMk 0, y) ∈ sumSet ∅ (openMiddleBand W t)ᶜ ↔
      (mergePiece W).inCollar (halfLineMk 0, y) ∈
        glueSet (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm
          (endSum ∅ (endSum ∅ univ))) (sumSet ∅ (segmentSet univ)) :=
  (splitSide_outCollar_iff ht y).2.trans (isRealSet_mergeSecond.inCollar_mem _ y).symm

/-- A point of the first piece is in a set of pieces as it is in the piece. -/
theorem glueL_mem_glueSet_of_seam {M N P : ClosedOrientedManifold 1} {f : BordismB M N}
    {g : BordismB N P} {A : Set f.carrier} {B : Set g.carrier}
    (hAB : ∀ y, f.outCollar (halfLineMk 0, y) ∈ A ↔ g.inCollar (halfLineMk 0, y) ∈ B)
    (p : f.carrier) : glueL f g p ∈ glueSet A B ↔ p ∈ A := by
  refine ⟨?_, fun h => Or.inl (mem_image_of_mem _ h)⟩
  rintro (⟨p', hp', e⟩ | ⟨q, hq, e⟩)
  · exact injective_glueInl f g e ▸ hp'
  · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff f g p q).1 e.symm
    exact (hAB y).2 hq

/-- A point of the second piece is in a set of pieces as it is in the piece. -/
theorem glueR_mem_glueSet_of_seam {M N P : ClosedOrientedManifold 1} {f : BordismB M N}
    {g : BordismB N P} {A : Set f.carrier} {B : Set g.carrier}
    (hAB : ∀ y, f.outCollar (halfLineMk 0, y) ∈ A ↔ g.inCollar (halfLineMk 0, y) ∈ B)
    (q : g.carrier) : glueR f g q ∈ glueSet A B ↔ q ∈ B := by
  refine ⟨?_, fun h => Or.inr (mem_image_of_mem _ h)⟩
  rintro (⟨p, hp, e⟩ | ⟨q', hq', e⟩)
  · obtain ⟨y, rfl, rfl⟩ := (glueInl_eq_glueInr_iff f g p q).1 e
    exact (hAB y).1 hp
  · exact injective_glueInr f g e ▸ hq'

/-- **The two sides of the middle circle** are closed, cover, and meet in it only. -/
theorem isClosed_sides {t : ℝ} (ht : 0 < t) :
    IsClosed (firstSide W t) ∧ IsClosed (secondSide W t) ∧
      firstSide W t ∪ secondSide W t = univ ∧
      firstSide W t ∩ secondSide W t ⊆ middleSeam W t := by
  have hband : IsClosed (middleBand W t) :=
    (((Manifold.isCompact_halfLineCoord_le t).prod (isCompact_range continuous_inl)).image
      (BordismB.continuous_outCollar (BordismB.reverse W))).isClosed
  have hopen : IsOpen (openMiddleBand W t) :=
    (BordismB.reverse W).isOpenEmbedding_outCollar.isOpenMap _
      ((isOpen_lt Manifold.continuous_halfLineCoord continuous_const).prod isOpen_range_inl)
  have hcomp : ∀ {R : Set (circle.sum (circle.sum circle)).carrier}, IsClosed R →
      IsClosed (companionSet (Tight.sumAssoc circleObj circleObj circleObj).symm R) :=
    fun hR => isClosed_segmentSet hR
  have hend : ∀ {M M' : ClosedOrientedManifold 1} {R : Set M.carrier} {R' : Set M'.carrier},
      IsClosed R → IsClosed R' → IsClosed (endSum R R') := fun hR hR' =>
    isClosed_sum_iff.2 ⟨hR, hR'⟩
  refine ⟨isClosed_glueSet (isClosed_sumSet isClosed_univ hband)
    (isClosed_glueSet (hcomp (hend isClosed_univ
      (hend isClosed_univ isClosed_empty)))
      (isClosed_sumSet isClosed_univ (isClosed_segmentSet isClosed_empty))),
    isClosed_glueSet (isClosed_sumSet isClosed_empty hopen.isClosed_compl)
      (isClosed_glueSet (hcomp (hend isClosed_empty
        (hend isClosed_empty isClosed_univ)))
        (isClosed_sumSet isClosed_empty (isClosed_segmentSet isClosed_univ))), ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases glue_cases (splitPiece W) (mergePiece W) x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rcases p with c | p
      · exact Or.inl ((glueL_mem_glueSet_of_seam (firstSide_seam ht) _).2 trivial)
      · by_cases h : p ∈ openMiddleBand W t
        · refine Or.inl ((glueL_mem_glueSet_of_seam (firstSide_seam ht) _).2 ?_)
          obtain ⟨z, ⟨hz, hz'⟩, e⟩ := h
          exact ⟨z, ⟨le_of_lt (show Manifold.halfLineCoord z.1 < t from hz), hz'⟩, e⟩
        · exact Or.inr ((glueL_mem_glueSet_of_seam (secondSide_seam ht) _).2 h)
    · rcases glue_cases _ _ q with ⟨c, rfl⟩ | ⟨z, rfl⟩
      · rcases hc : (cylinderDiffeomorph (circle.sum (circle.sum circle)) c).2 with y | y | y
        · refine Or.inl (Or.inr (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ ?_))))
          show (cylinderDiffeomorph (circle.sum (circle.sum circle)) c).2 ∈
            endSum (univ : Set circle.carrier) (endSum (univ : Set circle.carrier) ∅)
          rw [hc]
          trivial
        · refine Or.inl (Or.inr (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ ?_))))
          show (cylinderDiffeomorph (circle.sum (circle.sum circle)) c).2 ∈
            endSum (univ : Set circle.carrier) (endSum (univ : Set circle.carrier) ∅)
          rw [hc]
          trivial
        · refine Or.inr (Or.inr (mem_image_of_mem _ (Or.inl (mem_image_of_mem _ ?_))))
          show (cylinderDiffeomorph (circle.sum (circle.sum circle)) c).2 ∈
            endSum (∅ : Set circle.carrier) (endSum (∅ : Set circle.carrier) univ)
          rw [hc]
          trivial
      · rcases z with z | z
        · exact Or.inl (Or.inr (mem_image_of_mem _ (Or.inr (mem_image_of_mem _ trivial))))
        · exact Or.inr (Or.inr (mem_image_of_mem _ (Or.inr (mem_image_of_mem _ trivial))))
  · rintro x ⟨h₁, h₂⟩
    rcases glue_cases (splitPiece W) (mergePiece W) x with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have e₁ := (glueL_mem_glueSet_of_seam (firstSide_seam ht) _).1 h₁
      have e₂ := (glueL_mem_glueSet_of_seam (secondSide_seam ht) _).1 h₂
      rcases p with c | p
      · exact (e₂ : False).elim
      · obtain ⟨⟨s, y⟩, ⟨hle, w, rfl⟩, rfl⟩ := (e₁ : p ∈ middleBand W t)
        have hge : t ≤ Manifold.halfLineCoord s :=
          not_lt.1 fun hlt => e₂ ⟨(s, Sum.inl w), ⟨hlt, w, rfl⟩, rfl⟩
        refine ⟨w, congrArg (fun r => glueL (splitPiece W) (mergePiece W)
          (Sum.inr ((BordismB.reverse W).outCollar (r, Sum.inl w)))) ?_⟩
        exact Manifold.halfLine_ext
          ((Manifold.halfLineCoord_mk_of_nonneg ht.le).trans (le_antisymm hge hle))
    · have e₁ := (glueR_mem_glueSet_of_seam (firstSide_seam ht) _).1 h₁
      have e₂ := (glueR_mem_glueSet_of_seam (secondSide_seam ht) _).1 h₂
      exfalso
      have g₁ := (isRealSet_univ W).sum (isRealSet_segmentSet (∅ : Set circle.carrier))
      have g₂ := (isRealSet_empty W).sum (isRealSet_segmentSet (univ : Set circle.carrier))
      have a₁ := isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
        (sumAssoc_symm_mem₃ univ univ ∅)
      have a₂ := isRealSet_companion (Tight.sumAssoc circleObj circleObj circleObj).symm
        (sumAssoc_symm_mem₃ ∅ ∅ univ)
      have hu : endSum (univ : Set circle.carrier) (univ : Set circle.carrier) = univ :=
        eq_univ_of_forall fun x => by rcases x with x | x <;> trivial
      have he : endSum (∅ : Set circle.carrier) (∅ : Set circle.carrier) = ∅ :=
        eq_empty_of_forall_notMem fun x => by rcases x with x | x <;> exact id
      rw [hu] at a₁
      rw [he] at a₂
      rcases glue_cases _ _ q with ⟨c, rfl⟩ | ⟨z, rfl⟩
      · have c₁ := (glueL_mem_glueSet a₁ g₁ c).1 e₁
        have c₂ := (glueL_mem_glueSet a₂ g₂ c).1 e₂
        rcases hc : (cylinderDiffeomorph (circle.sum (circle.sum circle)) c).2 with y | y | y
        · exact (hc ▸ c₂ : (Sum.inl y : (circle.sum (circle.sum circle)).carrier) ∈
            endSum (∅ : Set circle.carrier) (endSum (∅ : Set circle.carrier) univ))
        · exact (hc ▸ c₂ : (Sum.inr (Sum.inl y) : (circle.sum (circle.sum circle)).carrier) ∈
            endSum (∅ : Set circle.carrier) (endSum (∅ : Set circle.carrier) univ))
        · exact (hc ▸ c₁ : (Sum.inr (Sum.inr y) : (circle.sum (circle.sum circle)).carrier) ∈
            endSum (univ : Set circle.carrier) (endSum (univ : Set circle.carrier) ∅))
      · have z₁ := (glueR_mem_glueSet a₁ g₁ z).1 e₁
        have z₂ := (glueR_mem_glueSet a₂ g₂ z).1 e₂
        rcases z with z | z
        exacts [z₂, z₁]

section Preimage

variable {h : (glue W (BordismB.reverse W)).carrier →
    (glue (splitPiece W) (mergePiece W)).carrier}
  (hc : Continuous h) (hb : Bijective h)
  (hend : ∀ z, h (endsCollar (glue W (BordismB.reverse W)) (halfLineMk 0, z)) =
    endsCollar (glue (splitPiece W) (mergePiece W)) (halfLineMk 0, z))
  (hmem : ∀ b q, h q ∈ sourceHalf W ι b ↔ q ∈ junctionHalf W ι b)
  {t : ℝ} (ht : 0 < t)

include hend ht in
/-- The preimage of the middle circle is off the ends of the junction. -/
theorem notMem_endsSet_preimage_middleSeam {q : (glue W (BordismB.reverse W)).carrier}
    (hq : q ∈ h ⁻¹' middleSeam W t) : q ∉ endsSet (glue W (BordismB.reverse W)) := by
  rw [← range_endsCollar_eq]
  rintro ⟨z, rfl⟩
  refine middleSeam_notMem_endsSet ht hq ?_
  rw [hend, ← range_endsCollar_eq]
  exact mem_range_self z

include hc hb hmem in
/-- The preimage meets a half in an arc, whose ends are on the other half. -/
theorem isBallPair_preimage_middleSeam (hW : IsStandardPants W ι) (b : Bool) :
    IsBallPair ℝ (h ⁻¹' middleSeam W t ∩ junctionHalf W ι b) (junctionHalf W ι (!b)) := by
  let H : (glue W (BordismB.reverse W)).carrier ≃ₜ
      (glue (splitPiece W) (mergePiece W)).carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hb) hc
  have hseam : IsBallPair ℝ (middleSeam W t ∩ sourceHalf W ι b) (sourceHalf W ι (!b)) := by
    let j : circle.carrier → (glue (splitPiece W) (mergePiece W)).carrier := fun w =>
      glueL (splitPiece W) (mergePiece W)
        (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w)))
    have himg : middleSeam W t ∩ sourceHalf W ι b = j '' halfCircle b := by
      ext x
      constructor
      · rintro ⟨⟨w, rfl⟩, hx⟩
        exact ⟨w, (middleSeam_mem_sourceHalf_iff hW b t w).1 hx, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨mem_range_self w, (middleSeam_mem_sourceHalf_iff hW b t w).2 hw⟩
    rw [himg]
    refine isBallPair_congr (Model.Fill.isBallPair_image_of_injOn (isBallPair_halfCircle b)
      (continuous_middleSeam t).continuousOn (injective_middleSeam t).injOn) ?_
    rintro _ ⟨w, hw, rfl⟩
    refine ((injective_middleSeam t).mem_set_image).trans ?_
    rw [middleSeam_mem_sourceHalf_iff hW (!b) t w]
    exact ⟨And.right, fun h => ⟨hw, h⟩⟩
  have himg : ∀ Z : Set (glue (splitPiece W) (mergePiece W)).carrier, H.symm '' Z = h ⁻¹' Z :=
    fun Z => congrFun H.image_symm Z
  have hY : ∀ b, h ⁻¹' sourceHalf W ι b = junctionHalf W ι b := fun b => Set.ext (hmem b)
  have := hseam.image H.symm
  rwa [himg, himg, preimage_inter, hY, hY] at this

include hc hb hend hmem ht in
/-- **The two real points of the preimage**: one on each arc between the legs. -/
theorem exists_preimage_middleSeam_real_eq (hW : IsStandardPants W ι) :
    ∃ x ∈ glueL W (BordismB.reverse W) '' legArc ι,
      ∃ y ∈ glueR W (BordismB.reverse W) '' legArc ι,
      x ∈ h ⁻¹' middleSeam W t ∧ y ∈ h ⁻¹' middleSeam W t ∧
      h ⁻¹' middleSeam W t ∩ (junctionHalf W ι true ∩ junctionHalf W ι false) = {x, y} := by
  obtain ⟨hA, hB, hcov, hAB⟩ := isClosed_sides (W := W) ht
  have hι : IsEmbedding ι := (hW.1.2.1.continuous.isClosedEmbedding hW.1.1).isEmbedding
  have hpre : IsPreconnected (legArc ι) := by
    refine hι.isInducing.isPreconnected_image.1 ?_
    have e : ι '' legArc ι = Complex.ofReal '' Icc (-1 / 6 : ℝ) (1 / 6) := by
      ext z
      constructor
      · rintro ⟨p, ⟨hi, hr⟩, rfl⟩
        exact ⟨(ι p).re, ⟨by linarith [(abs_le.1 hr).1], (abs_le.1 hr).2⟩,
          Complex.ext rfl hi.symm⟩
      · rintro ⟨a, ⟨ha, ha'⟩, rfl⟩
        have hmem : (a : ℂ) ∈ range ι := by
          rw [hW.2.1]
          refine ⟨?_, ?_, ?_⟩
          · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
            constructor <;> linarith
          · rw [show (a : ℂ) + 1 / 4 = ((a + 1 / 4 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            linarith
          · rw [show (a : ℂ) - 1 / 4 = ((a - 1 / 4 : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
            linarith
        obtain ⟨p, hp⟩ := hmem
        refine ⟨p, ⟨?_, ?_⟩, hp⟩
        · rw [hp, Complex.ofReal_im]
        · rw [hp, Complex.ofReal_re]
          exact abs_le.2 ⟨by linarith, ha'⟩
    rw [e]
    exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  -- a connected set between the two sides meets the seam
  have hmeet : ∀ C : Set (glue W (BordismB.reverse W)).carrier, IsPreconnected C →
      ∀ a ∈ C, ∀ c ∈ C, h a ∈ firstSide W t → h c ∈ secondSide W t →
      (C ∩ h ⁻¹' middleSeam W t).Nonempty := fun C hC a ha c hc' h₁ h₂ => by
    obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hC _ _ (hA.preimage hc) (hB.preimage hc)
      (fun q _ => (hcov.symm.subset (mem_univ (h q))).imp id id) ⟨a, ha, h₁⟩ ⟨c, hc', h₂⟩
    exact ⟨z, hz, hAB hz'⟩
  let one : circle.carrier := (1 : Circle)
  let mone : circle.carrier := (-1 : Circle)
  have hl : W.inCollar (halfLineMk 0, Sum.inl one) ∈ legArc ι :=
    (inl_mem_legArc_iff hW 0 _).2 rfl
  have hr : W.inCollar (halfLineMk 0, Sum.inr mone) ∈ legArc ι :=
    (inr_mem_legArc_iff hW 0 (-1 : Circle)).2 (by simp)
  obtain ⟨x, hx, hxS⟩ := hmeet (glueL W (BordismB.reverse W) '' legArc ι)
    (hpre.image _ (isGluing_glueL_glueR _ _).continuous_left.continuousOn)
    _ (mem_image_of_mem _ hl) _ (mem_image_of_mem _ hr)
    (by
      refine (congrArg (· ∈ firstSide W t) (hend (Sum.inl (Sum.inl one)))).mpr ?_
      exact (glueL_mem_glueSet_of_seam (firstSide_seam ht) _).2 trivial)
    (by
      refine (congrArg (· ∈ secondSide W t) (hend (Sum.inl (Sum.inr mone)))).mpr ?_
      refine (glueL_mem_glueSet_of_seam (secondSide_seam ht) _).2 ?_
      rintro ⟨_, -, e⟩
      exact (BordismB.reverse W).inCollar_ne_outCollar (halfLineMk 0, mone) _ e.symm)
  obtain ⟨y, hy, hyS⟩ := hmeet (glueR W (BordismB.reverse W) '' legArc ι)
    (hpre.image _ (isGluing_glueL_glueR _ _).continuous_right.continuousOn)
    _ (mem_image_of_mem _ hl) _ (mem_image_of_mem _ hr)
    (by
      refine (congrArg (· ∈ firstSide W t) (hend (Sum.inr (Sum.inl one)))).mpr ?_
      exact (glueR_mem_glueSet_of_seam (firstSide_seam ht) _).2
        ((isRealSet_mergeFirst.outCollar_mem _ (Sum.inl one)).2 trivial))
    (by
      refine (congrArg (· ∈ secondSide W t) (hend (Sum.inr (Sum.inr mone)))).mpr ?_
      exact (glueR_mem_glueSet_of_seam (secondSide_seam ht) _).2
        ((isRealSet_mergeSecond.outCollar_mem _ (Sum.inr mone)).2 trivial))
  refine ⟨x, hx, y, hy, hxS, hyS, ?_⟩
  have hreal : ∀ p ∈ legArc ι, ∀ b, p ∈ pantsHalf ι b := fun p hp b => by
    show ι p ∈ halfPlane b
    cases b <;> exact (by simp [halfPlane, hp.1])
  have hxy : x ≠ y := by
    rintro rfl
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, -, e⟩ := hy
    obtain ⟨z, hz, -⟩ := (glueInl_eq_glueInr_iff W (BordismB.reverse W) p q).1 e.symm
    exact ne_outEnd_of_mem_legArc hW hp z hz
  have hxm : ∀ b, x ∈ junctionHalf W ι b := fun b => by
    obtain ⟨p, hp, rfl⟩ := hx
    exact Or.inl (mem_image_of_mem _ (hreal p hp b))
  have hym : ∀ b, y ∈ junctionHalf W ι b := fun b => by
    obtain ⟨p, hp, rfl⟩ := hy
    exact Or.inr (mem_image_of_mem _ (hreal p hp b))
  -- a real point of the preimage is given by the real part of its point of the middle circle
  let j : circle.carrier → (glue (splitPiece W) (mergePiece W)).carrier := fun w =>
    glueL (splitPiece W) (mergePiece W)
      (Sum.inr ((BordismB.reverse W).outCollar (halfLineMk t, Sum.inl w)))
  have key : ∀ q ∈ h ⁻¹' middleSeam W t, (∀ b, q ∈ junctionHalf W ι b) →
      ∃ w : Circle, j w = h q ∧ (w : ℂ) ∈ halfPlane true ∧
        ((w : ℂ).re = 1 ∨ (w : ℂ).re = -1) := by
    rintro q ⟨w, hw⟩ hq
    have hwb : ∀ b, w ∈ halfCircle b := fun b =>
      (middleSeam_mem_sourceHalf_iff hW b t w).1
        ((congrArg (· ∈ sourceHalf W ι b) hw).mpr ((hmem b q).2 (hq b)))
    exact ⟨w, hw, hwb true, re_eq_of_im_eq_zero (le_antisymm (hwb false) (hwb true))⟩
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨hq, hqt, hqf⟩
    obtain ⟨w, hw, hwp, e⟩ := key q hq fun b => by cases b <;> assumption
    obtain ⟨w₁, hw₁, hwp₁, e₁⟩ := key x hxS hxm
    obtain ⟨w₂, hw₂, hwp₂, e₂⟩ := key y hyS hym
    have heq : ∀ {q q' : (glue W (BordismB.reverse W)).carrier} {v v' : Circle}, j v = h q →
        j v' = h q' → (v : ℂ) ∈ halfPlane true → (v' : ℂ) ∈ halfPlane true →
        (v : ℂ).re = (v' : ℂ).re → q = q' := fun e e' hv hv' hre =>
      hb.1 (e.symm.trans ((congrArg j (eq_of_re_eq hv hv' hre)).trans e'))
    have hne : (w₁ : ℂ).re ≠ (w₂ : ℂ).re := fun h' => hxy (heq hw₁ hw₂ hwp₁ hwp₂ h')
    have : (w : ℂ).re = (w₁ : ℂ).re ∨ (w : ℂ).re = (w₂ : ℂ).re := by
      rcases e with e | e <;> rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;>
        simp_all
    exact this.imp (heq hw hw₁ hwp hwp₁) (heq hw hw₂ hwp hwp₂)
  · rintro q (rfl | rfl)
    · obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨hxS, Or.inl (mem_image_of_mem _ (hreal p hp _)),
        Or.inl (mem_image_of_mem _ (hreal p hp _))⟩
    · obtain ⟨p, hp, rfl⟩ := hy
      exact ⟨hyS, Or.inr (mem_image_of_mem _ (hreal p hp _)),
        Or.inr (mem_image_of_mem _ (hreal p hp _))⟩

include hc hb hend hmem ht in
/-- **The preimage of the middle circle is the curve of the junction**, up to isotopy. -/
theorem isotopic_preimage_middleSeam (hW : IsStandardPants W ι) :
    IsotopicFixingEnds (glue W (BordismB.reverse W))
      (h ⁻¹' middleSeam W t) (junctionCurve W ι) := by
  obtain ⟨x, ⟨a, ha, rfl⟩, y, ⟨a', ha', rfl⟩, -, -, hreal⟩ :=
    exists_preimage_middleSeam_real_eq hc hb hend hmem ht hW
  refine isotopic_junctionCurve hW
    (disjoint_left.2 fun q hq => notMem_endsSet_preimage_middleSeam hend ht hq) ha ha' hreal
    fun b => isBallPair_congr (isBallPair_preimage_middleSeam hc hb hmem hW b) fun q hq => ?_
  exact ⟨fun h' => ⟨hq.1, h'⟩, And.right⟩

end Preimage

end BordismPresentation.Generation
