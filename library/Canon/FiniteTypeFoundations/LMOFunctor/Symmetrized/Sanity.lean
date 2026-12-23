/-
Tests for preimages under symmetrisation followed by closing.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.Jacobi.Symmetrization.Sanity
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.LinkInvariance
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BCHLowDegree
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.VertexFree

/-!
# Tests for preimages under symmetrisation followed by closing

* On a skeleton of intervals every series has exactly one lift.
* The strut between two colours lifts the chord between two circles.
* Zero is no lift of a chord.
* Every series on every skeleton has a lift, and the series that lift it differ exactly by link
  relators at the circles; their Gaussian integrals along the circles agree.
* Closing forgets where a circle is cut: the tree that is half the bracket of two chord ends on one
  circle goes to zero.  An isolated chord on a circle is lifted by one strut, not by half of one.
* The series `χ⁻¹` of a chord on intervals is the strut of the colours of its ends, with
  coefficient `1`, also when the chord is isolated on one interval.
* A diagram with at most one end on every interval goes to the same diagram with its legs coloured
  by the intervals, with the same cyclic orders at the vertices.
* Two chords in order on one interval go to the union of two struts plus half the tree with the
  sign of STU.
* The series `χ⁻¹ Z` on intervals is that of every lift, so symmetrising it gives `Z` back.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymmetrizedSanity

open Jacobi TangleSpace TangleDiagram

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A diagram with at most one leg of every colour goes to itself. -/
theorem symmetrizeClose_of (closed : X → Bool) (D : TangleDiagram X)
    (h : ∀ x, D.numLegs x ≤ 1) :
    symmetrizeClose closed (of ℚ _ D) = of ℚ (skeletonKinds closed) D := by
  rw [symmetrizeClose, LinearMap.comp_apply,
    SymmetrizationSanity.symmetrization_of_numLegs_le_one _ _ _ D fun x _ => h x,
    closeStrands_of]

/-- On intervals there is exactly one lift, as the symmetrisation is invertible there. -/
theorem existsUnique_lift_intervals
    (Z : GradedCompletion.space (degreePart ℚ (skeletonKinds fun _ : X => false))) :
    ∃! G, IsSymmetrizedLift (fun _ : X => false) Z G := by
  let e := symmetrizationEquiv ℚ (Finset.univ : Finset X).toList (fun _ : X => SiteKind.asterisk)
    (fun _ : X => SiteKind.interval) (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) (fun _ h => nomatch h)
  have he : ∀ x, symmetrizeClose (fun _ : X => false) x = e x := fun x => by
    rw [symmetrizeClose, LinearMap.comp_apply]
    change closeStrands ℚ (fun _ : X => SiteKind.interval) (fun _ : X => SiteKind.interval)
      _ (e x) = e x
    have h : closeStrands ℚ (fun _ : X => SiteKind.interval) (fun _ : X => SiteKind.interval)
        (fun _ => Or.inl rfl) = LinearMap.id := TangleSpace.hom_ext fun D => closeStrands_of _ _ _ _ D
    exact LinearMap.congr_fun h (e x)
  have hm : ∀ d y, y ∈ degreePart ℚ (fun _ : X => SiteKind.interval) d →
      e.symm y ∈ degreePart ℚ (fun _ : X => SiteKind.asterisk) d := fun d y hy =>
    mem_degreePart_of_map_mem e.toLinearMap (fun n x hx =>
      symmetrization_mem_span (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
        (P := fun D => D.degree = n) (fun _ _ _ h _ => h) hx)
      e.injective (by simpa using hy)
  refine ⟨⟨fun d => e.symm (Z.1 d), fun d => hm d _ (Z.2 d)⟩, fun d => ?_, fun G hG => ?_⟩
  · rw [he]
    exact e.apply_symm_apply _
  · refine Subtype.ext (funext fun d => ?_)
    exact e.injective ((he _).symm.trans ((hG d).trans (e.apply_symm_apply _).symm))

/-- The strut between two colours is a lift of the chord between two circles. -/
theorem strut_lift :
    symmetrizeClose (fun _ : Fin 2 => true) (of ℚ _ (SmallDiagram.strandChord 0 1)) =
      of ℚ (skeletonKinds fun _ : Fin 2 => true) (SmallDiagram.strandChord 0 1) :=
  symmetrizeClose_of _ _ (by decide)

/-- The series with the chord between two circles in degree `1` and no other term. -/
def chordSeries : GradedCompletion.space (degreePart ℚ (skeletonKinds fun _ : Fin 2 => true)) :=
  ⟨fun d => if d = 1 then of ℚ _ (SmallDiagram.strandChord 0 1) else 0, fun d => by
    beta_reduce
    split_ifs with h
    · subst h
      have h1 := of_mem_degreePart ℚ (skeletonKinds fun _ : Fin 2 => true)
        (SmallDiagram.strandChord (0 : Fin 2) 1)
      rwa [show (SmallDiagram.strandChord (0 : Fin 2) 1).degree = 1 from rfl] at h1
    · exact Submodule.zero_mem _⟩

/-- Zero is no lift of the chord. -/
theorem not_lift_zero : ¬ IsSymmetrizedLift (fun _ : Fin 2 => true) chordSeries 0 := by
  intro h
  have h1 := (h 1).symm
  rw [show (0 : GradedCompletion.space (degreePart ℚ fun _ : Fin 2 => SiteKind.asterisk)).1 1 = 0
    from rfl, map_zero] at h1
  have h2 := congrArg (vertexFree ℚ (skeletonKinds fun _ : Fin 2 => true) 2) h1
  simp [chordSeries, vertexFree, lift_of] at h2
  exact h2 (by rfl) (by rfl)

/-- The inverse of symmetrisation on intervals is the series of any lift. -/
theorem openSeries_of_lift
    (Z : GradedCompletion.space (degreePart ℚ (skeletonKinds fun _ : X => false)))
    (G : GradedCompletion.space (degreePart ℚ (fun _ : X => SiteKind.asterisk)))
    (hG : IsSymmetrizedLift (fun _ : X => false) Z G) :
    openSeries Z = ofOpenSeries X G := by
  rw [openSeries]
  congr 1
  refine Subtype.ext (funext fun d => ?_)
  change intervalEquiv.symm (Z.1 d) = G.1 d
  rw [LinearEquiv.symm_apply_eq, ← hG d, symmetrizeClose, LinearMap.comp_apply]
  have h : closeStrands ℚ (fun _ : X => SiteKind.interval) (fun _ : X => SiteKind.interval)
      (fun _ => Or.inl rfl) = LinearMap.id := TangleSpace.hom_ext fun D => closeStrands_of _ _ _ _ D
  exact LinearMap.congr_fun h _

/-- The series with the chord between the intervals `a` and `b` in degree `1` and no other term. -/
def intervalChord (a b : X) :
    GradedCompletion.space (degreePart ℚ (skeletonKinds fun _ : X => false)) :=
  ⟨fun d => if d = 1 then of ℚ _ (SmallDiagram.strandChord a b) else 0, fun d => by
    beta_reduce
    split_ifs with h
    · subst h
      have h1 := of_mem_degreePart ℚ (skeletonKinds fun _ : X => false)
        (SmallDiagram.strandChord a b)
      rwa [show (SmallDiagram.strandChord a b).degree = 1 by
        show (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
        simp] at h1
    · exact Submodule.zero_mem _⟩

/-- **The series `χ⁻¹` of a chord is the strut of the colours of its ends**, with coefficient `1`:
of a chord between two intervals and of an isolated chord on one interval, whose two orders are
averaged and not added. -/
theorem openSeries_chord (a b : X) (d : ℕ) :
    GradedCompletion.component _ d (openSeries (intervalChord a b)) =
      if d = 1 then DiagramSpace.strut ℚ a b else 0 := by
  rw [openSeries, component_ofOpenSeries]
  change ofOpenSpace X (intervalEquiv.symm (if d = 1 then _ else 0)) = _
  split_ifs
  · have h : intervalEquiv.symm (of ℚ _ (SmallDiagram.strandChord a b)) =
        of ℚ _ (SmallDiagram.strandChord a b) := by
      rw [LinearEquiv.symm_apply_eq]
      refine (Eq.symm ?_)
      by_cases hab : a = b
      · subst hab
        exact SymmetrizationSanity.symmetrization_strandChord_self (Finset.nodup_toList _)
          (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht) a
      · exact SymmetrizationSanity.symmetrization_strandChord (Finset.nodup_toList _)
          (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
          hab
    rw [h, ofOpenSpace_of]
    have : IsEmpty (SmallDiagram.strandChord a b).V := inferInstanceAs (IsEmpty Empty)
    refine (SmallPairings.of_eq_strut _ _ (Equiv.refl (Fin 2))).trans ?_
    congr 1
    · exact TangleDiagram.site_eq_of_mem _
        (List.mem_append_left _ (by rw [if_pos rfl]; exact List.mem_singleton_self _))
    · exact TangleDiagram.site_eq_of_mem _
        (List.mem_append_right _ (by rw [if_pos rfl]; exact List.mem_singleton_self _))
  · rw [map_zero, map_zero]

/-- The series with the diagram `D` on intervals in its degree and no other term. -/
def intervalSeries (D : TangleDiagram X) :
    GradedCompletion.space (degreePart ℚ (skeletonKinds fun _ : X => false)) :=
  ⟨fun d => if d = D.degree then of ℚ _ D else 0, fun d => by
    beta_reduce
    split_ifs with h
    · exact h ▸ of_mem_degreePart ℚ _ D
    · exact Submodule.zero_mem _⟩

/-- **A diagram with at most one end on every interval goes to the same diagram**: the same
vertices with the same cyclic orders, every leg coloured by its interval, in the same degree. -/
theorem openSeries_intervalSeries (D : TangleDiagram X) (hD : ∀ x, D.numLegs x ≤ 1) (d : ℕ) :
    GradedCompletion.component _ d (openSeries (intervalSeries D)) =
      if d = D.degree then DiagramSpace.of ℚ D.graph D.site else 0 := by
  rw [openSeries, component_ofOpenSeries]
  change ofOpenSpace X (intervalEquiv.symm (if d = D.degree then _ else 0)) = _
  split_ifs
  · have h : intervalEquiv.symm (of ℚ _ D) = of ℚ _ D := by
      rw [LinearEquiv.symm_apply_eq]
      exact (SymmetrizationSanity.symmetrization_of_numLegs_le_one (Finset.nodup_toList _)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
        D fun x _ => hD x).symm
    rw [h, ofOpenSpace_of]
  · rw [map_zero, map_zero]

/-- **STU**: the chord from `0` before the chord from `1` on the interval `2` goes to the union of
the two struts plus half the tree in which their ends on `2` are joined, the first by the STU
relation: `χ⁻¹` of an ordered product is the symmetric one plus half the bracket. -/
theorem openSeries_twoChords :
    GradedCompletion.component _ (BCHLowDegree.twoChords 0 1).degree
        (openSeries (intervalSeries (BCHLowDegree.twoChords 0 1))) =
      DiagramSpace.of ℚ (BCHLowDegree.twoChords 0 1).graph (BCHLowDegree.twoChords 0 1).site +
        (2 : ℚ)⁻¹ • DiagramSpace.of ℚ
          ((BCHLowDegree.twoChords 0 1).fuse (BCHLowDegree.firstEnd 0 1)
            (BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr).graph
          ((BCHLowDegree.twoChords 0 1).fuse (BCHLowDegree.firstEnd 0 1)
            (BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr).site := by
  set D := BCHLowDegree.twoChords 0 1
  set F := D.fuse (BCHLowDegree.firstEnd 0 1) (BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr
  set D' := D.setLegs 2 [BCHLowDegree.secondEnd 0 1, BCHLowDegree.firstEnd 0 1]
  let κ : Colour 3 → SiteKind := skeletonKinds fun _ => false
  have hl := BCHLowDegree.legs_two 0 1 (by decide) (by decide)
  have hs : ∀ x : Colour 3, x ≠ 2 → D.numLegs x ≤ 1 := by decide
  have hF : ∀ x : Colour 3, F.numLegs x ≤ 1 := by decide
  have hmem : ∀ x : Colour 3, x ∈ (Finset.univ : Finset (Colour 3)).toList := fun x =>
    Finset.mem_toList.2 (Finset.mem_univ x)
  have hp : (((Finset.univ : Finset (Colour 3)).toList).map fun x =>
      ((D.numLegs x).factorial : ℚ)⁻¹).prod = (2 : ℚ)⁻¹ := by
    rw [Finset.prod_map_toList]
    simp [Fin.prod_univ_three, show D.numLegs 0 = 1 from rfl, show D.numLegs 1 = 1 from rfl,
      show D.numLegs 2 = 2 from rfl]
  have hstu : of ℚ κ F = of ℚ κ D - of ℚ κ D' := by
    have h := of_stu (k := ℚ) (κ := κ) D (s := 2) (l₁ := []) (l₂ := [])
      (p := BCHLowDegree.firstEnd 0 1) (q := BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr
      (Or.inl rfl) hl
    rw [h]
    congr 1
    refine of_iso ⟨Equiv.refl _, Equiv.refl _, Jacobi.Diagram.ext fun x => ?_, fun x => ?_⟩
    · show D.graph.pair x = _
      rcases x with ⟨v, -⟩ | l
      · rcases v with v | v <;> exact v.elim
      · rcases l with l | l <;> fin_cases l <;> rfl
    · fin_cases x <;> exact SiteKind.SameLegs.of_eq _ (by decide)
  have hD : intervalEquiv (of ℚ _ D) = (2 : ℚ)⁻¹ • (of ℚ κ D + of ℚ κ D') := by
    refine (SymmetrizationSanity.symmetrization_of (Finset.nodup_toList _)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (hmem t) ht) D).trans ?_
    rw [hp, reorderings_eq_pair D 2 _ (Finset.nodup_toList _) (hmem 2) (fun x _ => hs x) hl]
    rw [List.map_cons, List.map_singleton, List.sum_cons, List.sum_singleton]
    rfl
  have hFe : intervalEquiv (of ℚ _ F) = of ℚ κ F :=
    SymmetrizationSanity.symmetrization_of_numLegs_le_one (Finset.nodup_toList _)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (hmem t) ht) F fun x _ => hF x
  rw [openSeries, component_ofOpenSeries]
  change ofOpenSpace _ (intervalEquiv.symm ((intervalSeries D).1 D.degree)) = _
  rw [show (intervalSeries D).1 D.degree = of ℚ κ D from if_pos rfl,
    show intervalEquiv.symm (of ℚ κ D) =
      of ℚ _ D + (2 : ℚ)⁻¹ • of ℚ _ F from by
    rw [LinearEquiv.symm_apply_eq, map_add, map_smul, hD, hFe, hstu]
    module]
  rw [map_add, map_smul, ofOpenSpace_of, ofOpenSpace_of]

/-- Closing keeps the degree and is onto in every degree. -/
theorem exists_closeStrands_eq {κ κ' : X → SiteKind}
    (h : ∀ x, κ' x = κ x ∨ (κ x = SiteKind.interval ∧ κ' x = SiteKind.circle)) {d : ℕ}
    {z : TangleSpace ℚ κ'} (hz : z ∈ degreePart ℚ κ' d) :
    ∃ y ∈ degreePart ℚ κ d, closeStrands ℚ κ κ' h y = z := by
  have key : degreePart ℚ κ' d ≤ (degreePart ℚ κ d).map (closeStrands ℚ κ κ' h) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    exact ⟨of ℚ κ D, Submodule.subset_span ⟨D, hD, rfl⟩, closeStrands_of _ _ _ _ D⟩
  exact key hz

/-- **Every series on every skeleton has a lift**, with circles or without. -/
theorem exists_lift (closed : X → Bool)
    (Z : GradedCompletion.space (degreePart ℚ (skeletonKinds closed))) :
    ∃ G, IsSymmetrizedLift closed Z G := by
  choose y hy hyz using fun d => exists_closeStrands_eq
    (κ := skeletonKinds fun _ : X => false)
    (fun x => by cases h : closed x <;> simp [skeletonKinds, h]) (Z.2 d)
  refine ⟨⟨fun d => intervalEquiv.symm (y d),
    fun d => intervalEquiv_symm_mem_degreePart (hy d)⟩, fun d => ?_⟩
  change closeStrands ℚ (skeletonKinds fun _ : X => false) (skeletonKinds closed)
    (fun x => by cases h : closed x <;> simp [skeletonKinds, h])
    (intervalEquiv (intervalEquiv.symm (y d))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact hyz d

/-- **Two lifts differ exactly by link relators at the circles.** -/
theorem lift_iff_sub_mem_linkRelators {closed : X → Bool}
    {Z : GradedCompletion.space (degreePart ℚ (skeletonKinds closed))}
    {G G' : GradedCompletion.space (degreePart ℚ (fun _ : X => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift closed Z G) :
    IsSymmetrizedLift closed Z G' ↔ ∀ d, G'.1 d - G.1 d ∈
      ⨆ s ∈ Finset.univ.filter (fun x => closed x = true),
        linkRelators (k := ℚ) (fun _ : X => SiteKind.asterisk) s := by
  refine ⟨fun hG' d => ?_, fun h d => ?_⟩
  · have hle : ∀ s, allLinkRelators (k := ℚ) (fun _ : X => SiteKind.asterisk) s ≤
        linkRelators (fun _ : X => SiteKind.asterisk) s := fun s => by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨D, l, rfl⟩
      obtain ⟨t, ht⟩ := D.legs_cover l
      exact Submodule.subset_span ⟨D, t, l, Or.inl rfl, ht, rfl⟩
    refine iSup₂_mono (fun s _ => hle s) ?_
    refine ker_closeStrands_comp_symmetrization_le (k := ℚ) (Finset.univ : Finset X).toList
      (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval) (skeletonKinds closed)
      (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
      symmetrization_univ_bijective.1
      (fun x => by cases h : closed x <;> simp [skeletonKinds, h]) _
      (fun x hx => by cases h : closed x <;> simp [skeletonKinds, h] at hx ⊢)
      (fun _ _ => rfl) ?_
    change symmetrizeClose closed (G'.1 d - G.1 d) = 0
    rw [map_sub, hG' d, hG d, sub_self]
  · have hle : (⨆ s ∈ Finset.univ.filter (fun x => closed x = true),
        linkRelators (k := ℚ) (fun _ : X => SiteKind.asterisk) s) ≤
        LinearMap.ker (symmetrizeClose closed) := by
      refine iSup₂_le fun s hs R hR => ?_
      exact closeStrands_symmetrization_eq_zero_of_mem_linkRelators (Finset.nodup_toList _)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
        (fun x => by cases h : closed x <;> simp [skeletonKinds, h])
        (Finset.mem_toList.2 (Finset.mem_univ s))
        (by simp [skeletonKinds, (Finset.mem_filter.1 hs).2]) hR
    have h0 : symmetrizeClose closed (G'.1 d - G.1 d) = 0 := hle (h d)
    rw [map_sub, hG d, sub_eq_zero] at h0
    exact h0

/-- **The integral along the circles does not depend on the lift.** -/
theorem gaussianIntegralAlong_eq_of_lifts {C S : Type} [Fintype C] [DecidableEq C] [Fintype S]
    [DecidableEq S] {L : Matrix S S ℚ} (hdet : L.det ≠ 0)
    {Z : GradedCompletion.space
      (degreePart ℚ (skeletonKinds (Sum.isRight : C ⊕ S → Bool)))}
    {G G' : GradedCompletion.space (degreePart ℚ (fun _ : C ⊕ S => SiteKind.asterisk))}
    (hG : IsSymmetrizedLift Sum.isRight Z G) (hG' : IsSymmetrizedLift Sum.isRight Z G')
    (h : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G))
    (h' : IsGaussianAlong L (ofOpenSeries (C ⊕ S) G')) :
    gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G) =
      gaussianIntegralAlong L (ofOpenSeries (C ⊕ S) G') :=
  gaussianIntegralAlong_eq_of_symmetrizeClose_eq hdet h h' fun d => (hG d).trans (hG' d).symm

/-- **An isolated chord on a circle is lifted by one strut**: the orders on the interval that is
closed are averaged and not added. -/
theorem symmetrizeClose_selfChord :
    symmetrizeClose (fun _ : Fin 1 => true) (of ℚ _ (SmallDiagram.strandChord 0 0)) =
      of ℚ (skeletonKinds fun _ : Fin 1 => true) (SmallDiagram.strandChord 0 0) := by
  rw [symmetrizeClose, LinearMap.comp_apply,
    SymmetrizationSanity.symmetrization_strandChord_self, closeStrands_of]

/-- **Closing forgets where a circle is cut**: with the component `2` closed, the tree that is the
bracket of two chord ends there goes to zero, though on intervals it is not changed. -/
theorem symmetrizeClose_bracket :
    symmetrizeClose (fun x : Colour 3 => decide (x = 2)) (of ℚ _
      ((BCHLowDegree.twoChords 0 1).fuse (BCHLowDegree.firstEnd 0 1)
        (BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr)) = 0 := by
  set D := BCHLowDegree.twoChords 0 1
  set F := D.fuse (BCHLowDegree.firstEnd 0 1) (BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr
  set D' := D.setLegs 2 [BCHLowDegree.secondEnd 0 1, BCHLowDegree.firstEnd 0 1]
  let κ : Colour 3 → SiteKind := skeletonKinds fun x => decide (x = 2)
  have hκ : κ 2 = SiteKind.circle := by simp [κ, skeletonKinds]
  have hl := BCHLowDegree.legs_two 0 1 (by decide) (by decide)
  have hF : ∀ x : Colour 3, F.numLegs x ≤ 1 := by decide
  rw [symmetrizeClose_of _ _ hF]
  change of ℚ κ F = 0
  have h := of_stu (k := ℚ) (κ := κ) D (s := 2) (l₁ := []) (l₂ := [])
    (p := BCHLowDegree.firstEnd 0 1) (q := BCHLowDegree.secondEnd 0 1) Sum.inl_ne_inr
    (Or.inr hκ) hl
  rw [h, sub_eq_zero]
  refine of_iso ⟨Equiv.refl _, Equiv.refl _, Jacobi.Diagram.ext fun x => ?_, fun x => ?_⟩
  · show D.graph.pair x = _
    rcases x with ⟨v, -⟩ | l
    · rcases v with v | v <;> exact v.elim
    · rcases l with l | l <;> fin_cases l <;> rfl
  · fin_cases x
    · exact SiteKind.SameLegs.of_eq _ (by decide)
    · exact SiteKind.SameLegs.of_eq _ (by decide)
    · show (κ 2).SameLegs _ _
      rw [hκ]
      refine ⟨1, ?_⟩
      decide

end SymmetrizedSanity

end FiniteTypeFoundations

end
