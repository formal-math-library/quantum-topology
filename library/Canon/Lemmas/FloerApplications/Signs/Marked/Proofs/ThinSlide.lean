/-
Lemmas only: a thin slide joins marked diagrams by triangles, from signed maps and units.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerPair
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Slide
import Canon.Lemmas.FloerApplications.Signs.Slide.Matched
import Canon.Lemmas.FloerTheory.Invariance.Slide.Index.Loops

/-!
# Thin slides and triangles

Let the lower circles miss the arc of a slide.  For small parameters their generators with the
thin family are translates and pairs.  So when the blocked differentials square to zero on generic
paths and, near the complex structure, the pairs carry units and a signed triangle map has units
on the translates, that map is bijective in homology (Ozsváth and Szabó, Section 9.2).  Between
isotopies this joins the two sides of every handleslide by triangles.

## Main results

* `FarFloer.Signs.HasThinSlidePairs`: the units on the pairs.
* `FarFloer.Signs.HasThinSlideMaps`: the signed triangle maps.
* `FarFloer.Signs.hasFreeJumps_thinFamily`: the free jumps of the middle pair.
* `FarFloer.Signs.exists_thinSlide`: the thin slide.
* `FarFloer.Signs.areJoinedByTriangles_of_isHandleslide_of_maps`: handleslides, from the maps and
  units.
-/

open Set Function Filter Topology Finsupp HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.HS FloerAnalysis.Isotopy PointedDiagram FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section

variable {D : PointedDiagram} {K : Set D.Surface} (z : Finset D.Surface)
  (B : SlideFrame D.Surface D.d K)
  (ν η : ℝ) {a : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
  (hc : IsDiagramFamily D (thinFamily B ν η))
  (hac : CurveFamily.Crosses a (thinFamily B ν η))

/-- Units of the blocked differential near the complex structure from the copy of a first point on
the kept circle and the translate of a second to the translate of the first and the copy of the
second, where the first comes before. -/
def HasSlidePairUnits (T T' : D.Surface → D.Surface) (before : D.Surface → D.Surface → Prop) :
    Prop :=
  ∀ A : AnalyticData (withCircles ha hc hac),
    ∀ᶠ (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) in
      𝓝[{J | A.IsPath J}] complexStructurePath (d := D.d) (SymmetricProductSpace D.Surface D.d),
      HasDiskSigns A J → ∀ o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ a))
          (torus (range ∘ thinFamily (S := D.Surface) B ν η)),
        ∀ (r : Fin D.d → D.Surface) (j₀ j₁ : Fin D.d),
          (∀ j, r j ∈ range (a j) ∩ circleSet B.coreCurve) → j₀ ≠ j₁ →
          r j₀ ∈ range (B.coreCurve B.kept) → r j₁ ∈ range (B.coreCurve B.kept) →
          before (r j₀) (r j₁) →
          ∀ y y' : (withCircles ha hc hac).Generator,
            y.1 = SymmetricProductSpace.mk (update (T ∘ r) j₀ (T' (r j₀))) →
            y'.1 = SymmetricProductSpace.mk (update (T ∘ r) j₁ (T' (r j₁))) →
              IsUnit (blockedDifferential (D := withCircles ha hc hac) z o J (single y 1) y')

end

/-- **The units on the pairs of thin slides.**  On rigid diagrams, for translates and copies in
given neighbourhoods of the crossings and small parameters, one of every two pairs of points on
the kept circle comes before and carries units. -/
def HasThinSlidePairs : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideFrame D.Surface D.d (range D.w ∪ (z : Set D.Surface)))
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve),
    IsRigid (withCircles ha hcore hx) z →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    ∃ (N : D.Surface → Set D.Surface) (before : D.Surface → D.Surface → Prop),
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      (∀ u ∈ circleSet a ∩ range (B.coreCurve B.kept),
        ∀ v ∈ circleSet a ∩ range (B.coreCurve B.kept), u ≠ v → (before u v ↔ ¬ before v u)) ∧
      ∀ (Q Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (q : D.Surface → ZMod 4 → D.Surface), IsWindowData a B.coreCurve Q Kw circ lo hi ch q →
        ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T T',
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
            ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
              (hac : CurveFamily.Crosses a (thinFamily B ν η)),
              IsRigid (withCircles ha hc hac) z → HasSlidePairUnits z B ν η ha hc hac T T' before

/-- **The signed triangle maps of thin slides.**  On rigid diagrams, for translates in given
neighbourhoods of the crossings and small parameters, some generator of the circles before the
slide and the thin family has signed triangle maps near the complex structure with units on the
translates. -/
def HasThinSlideMaps : Prop :=
  ∀ (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideFrame D.Surface D.d (range D.w ∪ (z : Set D.Surface)))
    (a : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a)
    (hcore : IsDiagramFamily D B.coreCurve) (hx : CurveFamily.Crosses a B.coreCurve),
    IsRigid (withCircles ha hcore hx) z →
    Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a) →
    Disjoint (thinCorners B) (circleSet a) →
    ∃ N : D.Surface → Set D.Surface,
      (∀ p ∈ circleSet a ∩ circleSet B.coreCurve, N p ∈ 𝓝 p) ∧
      ∀ (Q Kw : Set D.Surface) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
        (ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ)
        (q : D.Surface → ZMod 4 → D.Surface), IsWindowData a B.coreCurve Q Kw circ lo hi ch q →
        ∃ ν₁ > 0, ∀ ν ∈ Ioo 0 ν₁, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ T T',
          IsThinTranslates B ν η a Kw circ lo hi N T T' →
            ∀ (hc : IsDiagramFamily D (thinFamily B ν η))
              (hac : CurveFamily.Crosses a (thinFamily B ν η)),
              IsRigid (withCircles ha hc hac) z →
                ∃ θ, θ ∈ torus (range ∘ B.coreCurve) ∧ θ ∈ torus (range ∘ thinFamily B ν η) ∧
                  HasSignedTriangleMaps z ha hcore hc hx hac θ (IsTranslateBy a T)

/-- **Free jumps of the circles before the slide and the thin family**, at every generator. -/
theorem hasFreeJumps_thinFamily {D : PointedDiagram} {z : Finset D.Surface}
    {B : SlideFrame D.Surface D.d (range D.w ∪ (z : Set D.Surface))} {ν η : ℝ}
    (P : IsThinParam B ν η) (hcore : IsDiagramFamily D B.coreCurve)
    (hthin : IsDiagramFamily D (thinFamily B ν η)) {θ : SymmetricProductSpace D.Surface D.d}
    (hθb : θ ∈ torus (range ∘ B.coreCurve)) (hθc : θ ∈ torus (range ∘ thinFamily B ν η)) :
    HasFreeJumps D z B.coreCurve (thinFamily B ν η) θ := by
  have hwindow : ∀ y ∈ range D.w ∪ (z : Set D.Surface), y ∉ B.chart '' B.window :=
    fun y hy h => disjoint_left.1 B.disjoint_avoid h hy
  have hband : ∀ l, ∀ y ∈ range D.w ∪ (z : Set D.Surface), ∀ q : ℝ × ℝ, |q.2| < 1 →
      B.shell l q ≠ y := fun l y hy q hq he => B.isBandFamily_shell.notMem l q hq (he ▸ hy)
  have hoff : ∀ y ∈ range D.w ∪ (z : Set D.Surface), ∀ l,
      y ∉ range (B.coreCurve l) ∧ y ∉ range (thinFamily B ν η l) := fun y hy l => by
    by_cases hl : l = B.slid ∨ l = B.kept
    · obtain ⟨h, h'⟩ := (range_subset_pants P).1 hl
      exact ⟨fun hm => hwindow y hy (h hm), fun hm => hwindow y hy (h' hm)⟩
    · obtain ⟨⟨h, h'⟩, -⟩ := (range_subset_pants P).2 hl
      have hno : y ∉ B.shell l '' bandStrip := by
        rintro ⟨q, hq, he⟩
        exact hband l y hy q (abs_lt.2 hq.2) he
      exact ⟨fun hm => hno (h hm), fun hm => hno (h' hm)⟩
  refine fun n => FloerTheory.Slide.exists_loop_thin P hcore hthin hθb hθc (fun y hy => ?_)
    (fun y hy => ⟨(thinDomain_eq_zero B.slid).1 (Or.inl rfl) (hwindow y hy),
      (thinDomain_eq_zero B.kept).1 (Or.inr rfl) (hwindow y hy)⟩)
    (fun l _ _ y hy q hq => hband l y hy q (hq.trans ?_)) n
  · simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
    exact ⟨fun l => (hoff y hy l).1, fun l => (hoff y hy l).2⟩
  · exact (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact P.η_lt)

variable
  (hsq : ∀ (D : PointedDiagram) (z : Finset D.Surface), IsRigid D z → HasBlockedSquareZero D z)
  (hpairs : HasThinSlidePairs) (hmaps : HasThinSlideMaps)
include hsq hpairs hmaps

/-- **A thin slide joins the diagrams by triangles.**  Circles off the arc of a slide give with
some family isotopic to the circles after it a diagram joined to the one they give with the circles
before it. -/
theorem exists_thinSlide (D : PointedDiagram) (z : Finset D.Surface)
    (B : SlideBase D (range D.w ∪ (z : Set D.Surface))) (a : Fin D.d → Circle → D.Surface)
    (ha : IsDiagramFamily D a) (hcore : IsDiagramFamily D B.coreCurve)
    (hx : CurveFamily.Crosses a B.coreCurve) (hD : IsRigid D z)
    (hR : IsRigid (withCircles ha hcore hx) z)
    (hla : IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.lower a)
    (hcorner : Disjoint (thinCorners (SlideFrame.ofBase B)) (circleSet a))
    (hU : ∃ U : Set ℂ, IsOpen U ∧ segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ U ∧
      closure U ⊆ B.window ∧ Disjoint (B.chart '' closure U) (circleSet a)) :
    ∃ (c : Fin D.d → Circle → D.Surface) (hc : IsDiagramFamily D c)
      (hac : CurveFamily.Crosses a c),
      IsSmoothCircleIsotopy (range D.w ∪ (z : Set D.Surface)) D.upper c ∧
        AreJoinedByTriangles ⟨withCircles ha hc hac, z⟩ ⟨withCircles ha hcore hx, z⟩ := by
  classical
  obtain ⟨U, -, hsegU, hclU, hUa⟩ := hU
  have hseg : segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft ⊆ B.window :=
    hsegU.trans (subset_closure.trans hclU)
  have haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft)
      (circleSet a) := hUa.mono_left (image_mono (hsegU.trans subset_closure))
  set F₀ := SlideFrame.ofBase B
  obtain ⟨N₁, before, hN₁, htotal, hunits⟩ := hpairs D z F₀ a ha hcore hx hR haA hcorner
  obtain ⟨N₂, hN₂, htriangles⟩ := hmaps D z F₀ a ha hcore hx hR haA hcorner
  have hw : (range D.w ∪ (z : Set D.Surface)).Finite := (finite_range D.w).union z.finite_toSet
  have hwoff : range D.w ∪ (z : Set D.Surface) ⊆
      (univ \ (circleSet a ∪ circleSet B.coreCurve)) \
        B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft := by
    intro p hp
    refine ⟨⟨trivial, fun hc => ?_⟩,
      fun hc => disjoint_left.1 B.disjoint_avoid (image_mono hseg hc) hp⟩
    rcases hp with ⟨i, rfl⟩ | hp
    exacts [(withCircles ha hcore hx).w_notMem i hc, hR.notMem_circleSet hp hc]
  obtain ⟨Q, Kw, circ, lo, hi, ch, q, -, -, hfar, -, -, -, -, ν₀, hν₀, hmatched⟩ :=
    exists_matchedSlide (B := F₀) (withCircles ha hcore hx).isCurveFamily_lower
      ha.isSmoothEmbedding (withCircles ha hcore hx).isCurveFamily_upper hx haA hw hwoff
      (isAdmissibleDiagram_of_isRigid hR)
      (fun p hp => inter_mem (hN₁ p hp) (hN₂ p hp)) before htotal
  obtain ⟨ν₁, hν₁, hunits⟩ := hunits Q Kw circ lo hi ch q hfar
  obtain ⟨ν₂, hν₂, htriangles⟩ := htriangles Q Kw circ lo hi ch q hfar
  obtain ⟨ν, hν⟩ := exists_between (lt_min hν₀ (lt_min hν₁ hν₂))
  obtain ⟨η, ⟨⟨P, T, T', H, E, _, pos, j₀, j₁, e, hpos, hposx, hpair, hel, her₀, her₁, hcrit⟩,
    hunit⟩, hmap⟩ :=
    (((hmatched ν ⟨hν.1, hν.2.trans_le (min_le_left _ _)⟩).and
      (hunits ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)).and
      (htriangles ν ⟨hν.1, hν.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)).exists
  have hbc : CurveFamily.Crosses B.coreCurve (thinFamily F₀ ν η) := crosses_core_thinFamily P
  have hc : IsDiagramFamily D (thinFamily F₀ ν η) :=
    (isDiagramFamily_upper D).move hw.isClosed subset_union_left
      (isSmoothCircleIsotopy_thinFamily P B.upper_slid B.range_upper)
      (fun l => ((thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩).1 l).1)
      (thinFamilyAt_spec P (s := 1) ⟨zero_le_one, le_rfl⟩).2
  have hRc : IsRigid (withCircles ha hc H.crosses) z := hD.of_isIsotopic
    ⟨Diffeomorph.refl 𝓘(ℂ) D.Surface ∞, image_id _, image_id _, hla,
      isSmoothCircleIsotopy_thinFamily P B.upper_slid B.range_upper⟩
  obtain ⟨θ, hθb, hθc, A, A', hnear⟩ :=
    hmap T T' (H.mono fun _ => inter_subset_right) hc H.crosses hRc
  refine ⟨_, hc, H.crosses, isSmoothCircleIsotopy_thinFamily P B.upper_slid B.range_upper,
    .triangles ha hcore hc hx hbc H.crosses hR hRc hθb hθc
      (hasFreeJumps_thinFamily P hcore hc hθb hθc) A A' fun Good Good' hG hG' => ?_⟩
  obtain ⟨J, J', hJ, -, ⟨hgJ, hsJ, hdJ⟩, ⟨hgJ', -, hdJ'⟩, hnJ, -, hF⟩ := hnear _ _
    (holdsForGenericPath_signs_square (hsq _ _ hRc) A hG)
    (holdsForGenericPath_signs_square (hsq _ _ hR) A' hG') _ (fun _ => True)
    (hunit T T' (H.mono fun _ => inter_subset_left) hc H.crosses hRc A)
    (Eventually.of_forall fun _ => trivial)
  obtain ⟨o'⟩ := nonempty_pointedOrientation A'
  obtain ⟨o, F, hFsupp, hcomm, hFunit⟩ := hF o'
  refine ⟨J, J', hgJ, hgJ', o, o', F, fun x x' h => ?_, hcomm, hcrit ℤ _ _ F (hdJ' o') (hdJ o)
    hcomm (fun x => ?_) (fun m => ?_) (fun x y h => ?_) fun y y' h => ?_⟩
  · obtain ⟨ψ, f, hμ, hψ, -, hfw, -⟩ := hFsupp x x' h
    exact ⟨ψ, f, hμ, hψ, hfw⟩
  · exact hFunit x _ ⟨pos (.inl x), fun k => (hpos _ k).1, hposx x, (hel x).symm⟩
  · obtain ⟨hne, h₀, h₁, hbefore⟩ := hpair m
    exact hnJ hsJ o _ _ _ (hpos _) hne h₀ h₁ hbefore _ _ (her₀ m) (her₁ m)
  · obtain ⟨ψ, f, -, -, hdom, hfw, hnn⟩ := hFsupp x y h
    exact ⟨θ, f, hdom, hθb, hfw, hnn⟩
  · obtain ⟨φ, f, hf, hfw, hnn⟩ :=
      exists_domain_of_blockedDifferential_ne_zero hRc A hJ o h
    exact ⟨φ, f, hf, hfw, fun v hv =>
      hnn v fun hv' => hv'.elim (fun h' => hv.1.2 (Or.inl h')) hv.2⟩

/-- **Handleslides join the diagrams by triangles**, from isotopies, squares that vanish and the
signed maps and units of thin slides. -/
theorem areJoinedByTriangles_of_isHandleslide_of_maps
    (hisotopy : ∀ P Q : MarkedDiagram, IsRigid P.1 P.2 → IsRigid Q.1 Q.2 →
      IsIsotopic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) →
        AreJoinedByTriangles P Q)
    (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : IsHandleslide P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreJoinedByTriangles P Q :=
  areJoinedByTriangles_of_isHandleslide hisotopy (exists_thinSlide hsq hpairs hmaps) P Q hP hQ h

end FarFloer.Signs

end
