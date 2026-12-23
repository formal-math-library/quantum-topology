/-
Free stabilisations of nice diagrams are joined to doubled nice diagrams.
-/
import Canon.Lemmas.FloerAnalysis.BP.Assembly
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FloerAnalysis.BP.FingerQuarters
import Canon.Lemmas.FloerAnalysis.BP.Proofs.FingerDoubling
import Canon.Lemmas.FloerAnalysis.BP.SidedFinger

/-!
# Doubling a nice diagram

The free stabilisation of a nice diagram at a further point is joined by moves to the diagram of a
finger that ends at the point.  That diagram is nice and, since it is a finger model with the new
point in the half moon and the old one in the finger, it doubles the nice diagram.

## Main results

* `FloerAnalysis.BP.IsSidedFinger.isFingerMarking`: the position of the further points.
* `FloerAnalysis.BP.doublesNiceDiagrams_of_sidedFingers`: the doubling, given the sided fingers.
-/

open Set Function Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The points `± 1` in the pieces of two overlapping discs. -/
theorem one_mem_pieces :
    (1 : ℂ) ∈ fingerTip ∧ (-1 : ℂ) ∈ halfMoon ∧ (1 : ℂ) ∉ halfMoon ∧ (1 : ℂ) ∉ lensSet ∧
      (-1 : ℂ) ∉ lensSet ∧ (1 : ℂ) ∉ sphere (-(1 / 2) : ℂ) 1 := by
  simp only [halfMoon, fingerTip, lensSet, mem_inter_iff, Set.mem_sdiff, mem_ball, mem_closedBall,
    mem_sphere, Complex.dist_eq]
  norm_num

variable {D : PointedDiagram} {φ : ℂ → D.Surface} {C : Finset ℝ} {j : Fin D.k}
  {z : Finset D.Surface} {q : D.Surface}

/-- In the diagram of a sided finger to one of the further points the new point is in the half
moon, the end of the finger in the finger and the other points in no piece. -/
theorem IsSidedFinger.isFingerMarking (h : IsSidedFinger D ((z : Set D.Surface) \ {q}) φ C j)
    (hoff : ∀ r ∈ z, r ∉ circleSet D.lower ∪ circleSet D.upper) (hq : q ∈ z) (hφ : φ 1 = q) :
    h.isStraightFinger.isFingerDisc.pairData.IsFingerMarking (φ '' halfMoon) (φ '' fingerTip)
      (φ '' lensSet) z (φ (-1)) q := by
  have hd := h.isStraightFinger.isFingerDisc
  obtain ⟨htip, hhalf, h1H, h1L, hm1L, h1s⟩ := one_mem_pieces
  obtain ⟨sH, sT, sL, -⟩ := pieces_subset
  have hinj : InjOn φ (closedBall 0 2) := hd.isDisc.injOn.mono hd.subset
  have h2 : ∀ w : ℂ, ‖w‖ ≤ 2 → w ∈ closedBall (0 : ℂ) 2 := fun w hw =>
    mem_closedBall_zero_iff.2 hw
  have hmem : ∀ {G : Set ℂ}, G ⊆ closedBall (0 : ℂ) 2 → ∀ {w : ℂ}, ‖w‖ ≤ 2 →
      (φ w ∈ φ '' G ↔ w ∈ G) := fun hG _ hw => hinj.mem_image_iff hG (h2 _ hw)
  have hout : ∀ r ∈ z, r ≠ q → r ∉ φ '' closedBall (0 : ℂ) 2 := fun r hr hne hx =>
    disjoint_left.1 hd.avoids hx (Or.inr ⟨hr, hne⟩)
  refine ⟨⟨hq, 1, htip, hφ⟩, fun r hr => ?_, mem_image_of_mem φ hhalf, ?_, ?_, fun r hr => ?_⟩
  · by_cases hrq : r = q
    · rw [show r = φ 1 from hrq.trans hφ.symm, hmem sH (by simp), hmem sL (by simp)]
      exact ⟨h1H, h1L, fun h => absurd hφ h⟩
    · exact ⟨fun hx => hout r hr hrq (image_mono sH hx),
        fun hx => hout r hr hrq (image_mono sL hx),
        fun _ hx => hout r hr hrq (image_mono sT hx)⟩
  · rw [hmem sL (by simp)]
    exact hm1L
  · exact fun hx => hd.notMem_circles (Or.inl hhalf) hx
  · intro hx
    replace hx : r ∈ circleSet hd.pairData.addPair.lower ∪ circleSet hd.pairData.addPair.upper := hx
    by_cases hrq : r = q
    · rw [show r = φ 1 from hrq.trans hφ.symm] at hx
      have hold : φ 1 ∉ circleSet D.lower ∪ circleSet D.upper := hφ.symm ▸ hoff q hq
      rcases hx with hx | hx
      · rcases (hd.mem_lower_iff (h2 1 (by simp))).1 hx with h1 | h1
        · exact h1s h1
        · exact hold (Or.inl h1)
      · have h1 := (hd.mem_upper_iff (h2 1 (by simp))).1 hx
        rw [mem_sphere, Complex.dist_eq] at h1
        norm_num at h1
    · rcases hx with hx | hx
      · rw [hd.pairData.circleSet_lower] at hx
        rcases hx with hx | hx
        · exact hout r hr hrq (image_mono (ball_half_subset (by simp)).2.1
            (range_discCircle φ (-(1 / 2)) ▸ hx))
        · exact hoff r hr (Or.inl hx)
      · rw [hd.pairData.circleSet_upper] at hx
        rcases hx with hx | hx
        · exact hout r hr hrq (image_mono (ball_half_subset (by simp)).2.1
            (range_discCircle φ (1 / 2) ▸ hx))
        · exact hoff r hr (Or.inr hx)

/-- **Doubling nice diagrams.**  If every point off the circles of a nice diagram is the end of a
sided finger, the diagram of such a finger is nice and a finger model, and the discs of nice
diagrams are counted by polygons, then free stabilisations of nice diagrams are doubled. -/
theorem doublesNiceDiagrams_of_sidedFingers
    (hexists : ∀ (E : PointedDiagram), IsNiceForW E → ∀ {R : Set E.Surface}, R.Finite →
      ∀ {q : E.Surface}, q ∉ circleSet E.lower ∪ circleSet E.upper → q ∉ range E.w →
        Disjoint (R \ {q}) (circleSet E.upper) →
          ∃ φ C j, IsSidedFinger E (R \ {q}) φ C j ∧ φ 1 = q)
    (hnice : ∀ (E : PointedDiagram) {R : Set E.Surface} {φ : ℂ → E.Surface} {C : Finset ℝ}
      {j : Fin E.k} (h : IsSidedFinger E R φ C j), IsNiceForW E →
        IsNiceForW h.isStraightFinger.isFingerDisc.stabilised)
    (hmodel : ∀ (E : PointedDiagram) {R : Set E.Surface} {φ : ℂ → E.Surface} {C : Finset ℝ}
      {j : Fin E.k} (h : IsSidedFinger E R φ C j), IsNiceForW E →
        ∃ x₀ y₀, h.isStraightFinger.isFingerDisc.pairData.IsFingerModel (φ '' halfMoon)
          (φ '' fingerTip) (φ '' lensSet) j x₀ y₀ ∧
          ∀ t : E.Generator, ∀ G ∈ ({φ '' halfMoon, φ '' fingerTip} : Set (Set E.Surface)),
            IsPolygonDomain (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.lower)
              (range ∘ h.isStraightFinger.isFingerDisc.pairData.addPair.upper) 1
              (appendPoint ((t : SymmetricProductSpace E.Surface E.d), x₀))
              (appendPoint ((t : SymmetricProductSpace E.Surface E.d), y₀)) (G.indicator 1))
    (hcount : ∀ E : PointedDiagram, IsNiceForW E →
      ∀ A : AnalyticData E, A.HoldsForGenericPath (CountsAsNice E)) : DoublesNiceDiagrams := by
  classical
  intro G hrigid hd2 hjoin hn q hq ψ O g
  obtain ⟨D, z⟩ := G
  have hoff : ∀ r ∈ z, r ∉ circleSet D.lower ∪ circleSet D.upper := fun r hr =>
    notMem_circleSet_of_vanishesOnPeriodic hrigid.vanishes hr
  have hwq : q ∉ range D.w := fun hw => g.notMem (mem_closedBall_self zero_le_two)
    (Or.inl (Or.inr (g.centre.symm ▸ hw)))
  obtain ⟨φ, C, j, hsided, h1⟩ := hexists D hn z.finite_toSet (hoff q hq) hwq
    (disjoint_left.2 fun r hr hu => hoff r hr.1 (Or.inr hu))
  obtain ⟨x₀, y₀, hmod, hbigon⟩ := hmodel D hsided hn
  have hfn := hnice D hsided hn
  have hmark := hsided.isFingerMarking hoff hq h1
  have hset : ((insert (φ (-1)) z : Finset D.Surface) : Set D.Surface) =
      hsided.isStraightFinger.isFingerDisc.points := by
    rw [IsFingerDisc.points, Finset.coe_insert, h1, pair_comm, insert_union, singleton_union,
      insert_sdiff_self_of_mem (Finset.mem_coe.2 hq)]
  have hins : insert q ((z : Set D.Surface) \ {q}) = z :=
    insert_sdiff_self_of_mem (Finset.mem_coe.2 hq)
  have hR : Disjoint ((z : Set D.Surface) \ {q})
      ((⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i)) :=
    disjoint_left.2 fun r hr hc => hoff r hr.1 hc
  have hchain : ∀ {Z : Set D.Surface} (g : IsFreeDisc D Z q ψ O),
      Z = insert q ((z : Set D.Surface) \ {q}) →
      Relation.ReflTransGen MoveStep ⟨g.stabilised, newPoints ψ Z q⟩
        ⟨hsided.isStraightFinger.isFingerDisc.stabilised,
          hsided.isStraightFinger.isFingerDisc.points⟩ := by
    rintro Z g rfl
    exact hsided.isStraightFinger.reflTransGen_free hR h1 g
  refine ⟨⟨hsided.isStraightFinger.isFingerDisc.stabilised, insert (φ (-1)) z⟩, ?_,
    hd2.trans (Nat.le_succ _), hmod.classesJoin hmark hjoin, hfn,
    hmod.isDoubling hd2 hn hbigon hmark (hcount D hn) (hcount _ hfn)⟩
  rw [hset]
  exact hchain g hins.symm

end FloerAnalysis.BP

end
