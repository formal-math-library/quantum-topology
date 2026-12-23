/-
States of diagrams drawn in the square.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.DiscComposition
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Reroute
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SquareChart
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeGenus

/-!
# States drawn in the square

A diagram placed at the frontier of a frame of the torus, with axes inside the square, is recorded
by the axes in the plane alone.  Plane isotopies supported in the square carry states to states,
and so do reroutes of one axis off the others of its side.

## Main definitions

* `FloerAnalysis.Link.IsDrawing`: axes of both sides in the square.
* `FloerAnalysis.Link.ReachesDrawing`: moves lead to a placed diagram with the given axes.

## Main results

* `FloerAnalysis.Link.ReachesDrawing.push`: states follow isotopies of the square.
* `FloerAnalysis.Link.ReachesDrawing.reroute_lower`,
  `FloerAnalysis.Link.ReachesDrawing.reroute_upper`: reroutes.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open Canon

noncomputable section

namespace FloerAnalysis.Link

open MOV
open HeegaardFloer (AngleTorus)
open FloerAnalysis.Grid (torusDiagram horizontal vertical)

section Discs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A disc into the image of another is read in it as a disc of the plane. -/
theorem isDisc_pullback {c ψ : ℂ → S} {V O : Set ℂ} (hc : BP.IsDisc c V) (hψ : BP.IsDisc ψ O) :
    BP.IsDisc (invFunOn c V ∘ ψ) (O ∩ ψ ⁻¹' (c '' V)) := by
  have hU : IsOpen (O ∩ ψ ⁻¹' (c '' V)) :=
    hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen (hc.isOpen_image hc.isOpen le_rfl)
  set G : ℂ → ℂ := invFunOn c V ∘ ψ
  have hGeq : ∀ z ∈ O ∩ ψ ⁻¹' (c '' V), c (G z) = ψ z := fun z hz => invFunOn_eq hz.2
  have hG : ∀ z ∈ O ∩ ψ ⁻¹' (c '' V), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G z := fun z hz => by
    obtain ⟨y, hy, hyz⟩ := hz.2
    have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (invFunOn c V) (ψ z) := hyz ▸
      (Manifold.isLocalDiffeomorphAt_invFunOn hc.isOpen hc.injOn hy
        (hc.isLocalDiffeomorphAt hy)).contMDiffAt
    exact h.comp z (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hz.1))
  refine ⟨hU, fun z hz => (hG z hz).contMDiffWithinAt,
    fun a ha b hb h => hψ.injOn ha.1 hb.1 (by rw [← hGeq a ha, ← hGeq b hb, h]), fun z hz => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z := (hG z hz).mdifferentiableAt (by simp)
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (G z)
  let B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z : ℂ →L[ℝ] ℂ) = A.comp B := by
    have h1 : c ∘ G =ᶠ[𝓝 z] ψ := by
      filter_upwards [hU.mem_nhds hz] with y hy using hGeq y hy
    exact h1.mfderiv_eq.symm.trans
      (mfderiv_comp z (hc.mdifferentiableAt (invFunOn_mem hz.2)) hd)
  have h3 : 0 < A.det * B.det := by
    rw [← BP.det_comp, ← e]
    exact hψ.det_pos z hz.1
  exact pos_of_mul_pos_right h3 (hc.det_pos _ (invFunOn_mem hz.2)).le

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Axes read in the plane stay axes. -/
theorem isAxes_comp {k : ℕ} {c : ℂ → S} {V : Set ℂ} (hc : BP.IsDisc c V) {x y : Fin k → ℂ}
    {α : Fin k → ℂ → ℂ} (hα : IsAxes x y ∅ α) (hV : ∀ i, α i '' axisSeg ⊆ V) {A : Set S}
    (hA : ∀ i, Disjoint (c '' (α i '' axisSeg)) A) :
    IsAxes (c ∘ x) (c ∘ y) A fun i => c ∘ α i :=
  ⟨fun i => let ⟨_, hO, hs⟩ := hα.isDisc i
    ⟨_, isDisc_comp hc hO, fun z hz => ⟨hs hz, hV i ⟨z, hz, rfl⟩⟩⟩,
    fun i => congrArg c (hα.left i), fun i => congrArg c (hα.right i), fun i j hij => by
      simp only [image_comp]
      exact (hα.disjoint hij).image hc.injOn (hV i) (hV j),
    fun i => by simpa only [image_comp] using hA i⟩

end Discs

/-- The axes of both sides of `k` pairs inside the square: the lower axis `α i` ends at the
basepoint of the pair `i`, the upper axis `β i` runs from it to the further point of `π i`. -/
structure IsDrawing {k : ℕ} (π : Equiv.Perm (Fin k)) (α β : Fin k → ℂ → ℂ) : Prop where
  lower : IsAxes (fun i => α i (-1)) (fun i => α i 1) ∅ α
  upper : IsAxes (fun i => α i 1) (fun i => α (π i) (-1)) ∅ β
  lower_subset : ∀ i, α i '' axisSeg ⊆ unitSquare
  upper_subset : ∀ i, β i '' axisSeg ⊆ unitSquare

/-- The first vertical circle is a system of the torus. -/
theorem isSystem_vertical : IsSystem ∅ (vertical 1) where
  isSmoothEmbedding j := Grid.isSmoothEmbedding_of_velocity
    (Grid.isCurveFamily_vertical.injective j) (HeegaardFloer.AngleTorus.contMDiff_snd _)
    (Grid.isCurveFamily_vertical.velocity_ne_zero j)
  disjoint := Grid.pairwise_disjoint_vertical
  disjoint_avoid _ := disjoint_empty _
  isPreconnected_compl := by
    have h : (⋃ i, range (vertical 1 i))ᶜ =
        (FloerAnalysis.Grid.gridAngle 1 '' Ioo 0 1) ×ˢ (univ : Set Circle) := by
      ext p
      simp only [mem_compl_iff, mem_iUnion, Grid.mem_range_vertical, not_exists]
      constructor
      · intro h
        obtain ⟨y, hy, hyp⟩ := Grid.exists_gridAngle_eq one_ne_zero p.1
        rw [Nat.cast_one] at hy
        refine ⟨⟨y, ⟨hy.1.lt_of_ne' fun e => h 0 ?_, hy.2⟩, hyp⟩, trivial⟩
        rw [← hyp, e]; simp
      · rintro ⟨⟨y, hy, hyp⟩, -⟩ i
        rw [← hyp]
        exact Grid.gridAngle_ne_of_mem_Ioo (i := i) (k := i) (by simpa using hy)
    rw [h]
    exact (isPreconnected_Ioo.image _ Grid.continuous_gridAngle.continuousOn).prod
      isPreconnected_univ

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ}

/-- The torus diagrams are placed at the low side of `N` by `ι`. -/
def IsTorusFrame (N : SplittingNode M) (ι : AngleTorus → M.carrier) : Prop :=
  ∀ (n : ℕ) (G : _root_.Grid.Diagram n) (hn : n ≠ 0),
    IsPlaced (torusDiagram G hn) ∅ N.middle.lowSide ι

variable {N : SplittingNode M} {ι : AngleTorus → M.carrier}

/-- The square on a surface placed at the frame. -/
def drawingChart {S : Type} [Nonempty S] (e : S → M.carrier) (ι : AngleTorus → M.carrier) (z : ℂ) :
    S :=
  invFun e (ι (squareChart z))

/-- A surface placed at the frame is the torus, and the square is a disc on it. -/
theorem IsTorusFrame.exists_identification (hι : IsTorusFrame N ι) {D : PointedDiagram}
    {K : Set M.carrier} {e : D.Surface → M.carrier} (h : IsPlaced D K N.middle.lowSide e) :
    ∃ φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus,
      (∀ x, ι (φ x) = e x) ∧ drawingChart e ι = φ.symm ∘ squareChart ∧
      BP.IsDisc (drawingChart e ι) unitSquare ∧ D.genus = 1 := by
  have G : _root_.Grid.Diagram 2 :=
    ⟨Equiv.refl _, Equiv.swap 0 1, fun i => by fin_cases i <;> decide⟩
  obtain ⟨φ, hφ, hd⟩ := exists_squareDisc h (hι 2 G two_ne_zero)
  have hc : drawingChart e ι = φ.symm ∘ squareChart := funext fun z => by
    have e1 : ι (squareChart z) = e (φ.symm (squareChart z)) := by
      rw [← hφ, φ.apply_symm_apply]
    show invFun e (ι (squareChart z)) = φ.symm (squareChart z)
    rw [e1, leftInverse_invFun h.isEmbedding.injective]
  exact ⟨φ, hφ, hc, hc ▸ hd, (D.isOfType.of_homeomorph φ.toHomeomorph).genus_unique
    Grid.isOfType_angleTorus⟩

/-- Moves lead from `s` to a diagram placed at the frame for a link isotopic to `L`, with the
components `comp` and the axes `α`, `β`. -/
def ReachesDrawing (s : OnComponents r) (L : Knot.Link (𝓡 3) M.carrier r) (N : SplittingNode M)
    (ι : AngleTorus → M.carrier) (comp : Fin k → Fin r) (π : Equiv.Perm (Fin k))
    (α β : Fin k → ℂ → ℂ) : Prop :=
  IsDrawing π α β ∧ ∃ (P : LinkPointed k) (L' : Knot.Link (𝓡 3) M.carrier r)
    (e : P.D.Surface → M.carrier), LeadsTo s ⟨k, P, comp⟩ ∧ L.IsotopicB L' ∧
      P.IsPlacedFor L' comp N.middle.lowSide e ∧
      IsAxes P.z P.w (⋃ j, range (P.D.lower j)) (fun i => drawingChart e ι ∘ α i) ∧
      IsAxes P.w (P.z ∘ π) (⋃ j, range (P.D.upper j)) fun i => drawingChart e ι ∘ β i

variable {s : OnComponents r} {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r}
  {π : Equiv.Perm (Fin k)} {α β : Fin k → ℂ → ℂ}

/-- **A state follows an isotopy of the square.** -/
theorem ReachesDrawing.push (hι : IsTorusFrame N ι) (h : ReachesDrawing s L N ι comp π α β)
    {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily unitSquare Θ) :
    ReachesDrawing s L N ι comp π (fun i => Θ 1 ∘ α i) fun i => Θ 1 ∘ β i := by
  obtain ⟨hD, P, L', e, hs, hL, hP, hξ, hη⟩ := h
  obtain ⟨φ, hφ, hc, hd, -⟩ := hι.exists_identification hP.toIsPlaced
  obtain ⟨g, Φ, -, hgc, -, hΦ, hΦ0, hΦU, hΦe⟩ := exists_ambientIsotopy hP.isSide hP.isEmbedding
    hP.contMDiff hP.injective_mfderiv hP.range_eq hd hΘ
  have hP' : P.IsPlacedFor (L'.mapDiffeo (Φ 1)) comp N.middle.lowSide (Φ 1 ∘ e) := by
    have := hP.mapDiffeo (Φ 1) (isOrientationPreserving_of_family hΦ hΦ0)
    rwa [hΦU] at this
  obtain ⟨φ', hφ', hc', hd', -⟩ := hι.exists_identification hP'.toIsPlaced
  have hnew : ∀ z ∈ unitSquare, drawingChart (Φ 1 ∘ e) ι (Θ 1 z) = drawingChart e ι z :=
    fun z hz => hP'.isEmbedding.injective (by
      show Φ 1 (e (drawingChart (Φ 1 ∘ e) ι (Θ 1 z))) = Φ 1 (e (drawingChart e ι z))
      rw [hc', hc, ← comp_apply (f := Φ 1) (g := e), ← hφ' _, comp_apply, φ'.apply_symm_apply,
        hΦe, ← hφ (g _), ← hc, hgc z hz, hc, comp_apply, φ.apply_symm_apply])
  refine ⟨⟨?_, ?_, ?_, ?_⟩, P, _, _, hs,
    hL.trans (isotopicB_mapDiffeo_of_family L' hΦ hΦ0), hP', ?_, ?_⟩
  rotate_left 2
  · exact fun i => by
      rw [image_comp]
      exact (image_mono (hD.lower_subset i)).trans (hΘ.mapsTo 1).image_subset
  · exact fun i => by
      rw [image_comp]
      exact (image_mono (hD.upper_subset i)).trans (hΘ.mapsTo 1).image_subset
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨O, hO, hs⟩ := hD.lower.isDisc i
      exact ⟨_, isDisc_comp hd' (isDisc_comp_family hΘ 1 hO), fun z hz =>
        ⟨hs hz, hΘ.mapsTo 1 (hD.lower_subset i ⟨z, hz, rfl⟩)⟩⟩
    · exact (hnew _ (hD.lower_subset i ⟨-1, ⟨-1, by norm_num, by simp⟩, rfl⟩)).trans (hξ.left i)
    · exact (hnew _ (hD.lower_subset i ⟨1, ⟨1, by norm_num, by simp⟩, rfl⟩)).trans (hξ.right i)
    all_goals
      have heq : ∀ m, (drawingChart (Φ 1 ∘ e) ι ∘ (Θ 1 ∘ α m)) '' axisSeg =
          (drawingChart e ι ∘ α m) '' axisSeg := fun m =>
        image_congr fun z hz => hnew _ (hD.lower_subset m ⟨z, hz, rfl⟩)
    · simp only [heq]; exact hξ.disjoint hij
    · simp only [heq]; exact hξ.avoids i
  · refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · obtain ⟨O, hO, hs⟩ := hD.upper.isDisc i
      exact ⟨_, isDisc_comp hd' (isDisc_comp_family hΘ 1 hO), fun z hz =>
        ⟨hs hz, hΘ.mapsTo 1 (hD.upper_subset i ⟨z, hz, rfl⟩)⟩⟩
    · exact (hnew _ (hD.upper_subset i ⟨-1, ⟨-1, by norm_num, by simp⟩, rfl⟩)).trans (hη.left i)
    · exact (hnew _ (hD.upper_subset i ⟨1, ⟨1, by norm_num, by simp⟩, rfl⟩)).trans (hη.right i)
    all_goals
      have heq : ∀ m, (drawingChart (Φ 1 ∘ e) ι ∘ (Θ 1 ∘ β m)) '' axisSeg =
          (drawingChart e ι ∘ β m) '' axisSeg := fun m =>
        image_congr fun z hz => hnew _ (hD.upper_subset m ⟨z, hz, rfl⟩)
    · simp only [heq]; exact hη.disjoint hij
    · simp only [heq]; exact hη.avoids i
  · refine ⟨fun i => let ⟨O, hO, hs⟩ := hD.lower.isDisc i
      ⟨O, isDisc_comp_family hΘ 1 hO, hs⟩, fun _ => rfl, fun _ => rfl, fun i j hij => ?_,
      fun _ => disjoint_empty _⟩
    simp only [image_comp]
    exact (disjoint_image_iff (hΘ.bijective 1).1).2 (hD.lower.disjoint hij)
  · refine ⟨fun i => let ⟨O, hO, hs⟩ := hD.upper.isDisc i
      ⟨O, isDisc_comp_family hΘ 1 hO, hs⟩, fun i => congrArg (Θ 1) (hD.upper.left i),
      fun i => congrArg (Θ 1) (hD.upper.right i), fun i j hij => ?_, fun _ => disjoint_empty _⟩
    simp only [image_comp]
    exact (disjoint_image_iff (hΘ.bijective 1).1).2 (hD.upper.disjoint hij)

/-- The first horizontal and the first vertical circle on a surface placed at the frame. -/
theorem IsTorusFrame.exists_meridians (hι : IsTorusFrame N ι) {D : PointedDiagram}
    {K : Set M.carrier} {e : D.Surface → M.carrier} (h : IsPlaced D K N.middle.lowSide e) :
    ∃ a b : Fin D.genus → Circle → D.Surface, IsSystem ∅ a ∧ IsSystem ∅ b ∧
      (∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure N.middle.lowSide ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e (a j u)) ∧
      (∀ j, ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ N.middle.lowSideᶜ ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = e (b j u)) ∧
      (∀ γ : ℂ → ℂ, γ '' axisSeg ⊆ unitSquare →
        Disjoint ((drawingChart e ι ∘ γ) '' axisSeg) (⋃ j, range (a j)) ∧
        Disjoint ((drawingChart e ι ∘ γ) '' axisSeg) (⋃ j, range (b j))) ∧
      HeegaardFloer.CurveFamily.Crosses a b ∧ ∀ j₀,
        e '' ((⋃ j, range (a j)) ∪ range (b j₀)) =
          ι '' (range (horizontal 1 0) ∪ range (vertical 1 0)) ∧
        e '' ((⋃ j, range (b j)) ∪ range (a j₀)) =
          ι '' (range (horizontal 1 0) ∪ range (vertical 1 0)) ∧
        IsPreconnected ((⋃ j, range (a j)) ∪ range (b j₀))ᶜ ∧
        IsPreconnected ((⋃ j, range (b j)) ∪ range (a j₀))ᶜ := by
  obtain ⟨φ, hφ, hc, -, hg⟩ := hι.exists_identification h
  have hcast : ∀ j : Fin D.genus, Fin.cast hg j = 0 := fun j => Subsingleton.elim _ _
  have hframe := hι 2 ⟨Equiv.refl _, Equiv.swap 0 1, fun i => by fin_cases i <;> decide⟩ two_ne_zero
  have hsys : ∀ {γ : Fin 1 → Circle → AngleTorus}, IsSystem ∅ γ →
      IsSystem ∅ fun j : Fin D.genus => φ.symm ∘ γ (Fin.cast hg j) := fun {γ} hγ => by
    refine ⟨fun j => ?_, fun j j' hne => absurd (Fin.ext (by
        have := j.isLt; have := j'.isLt; omega)) hne, fun j => disjoint_empty _, ?_⟩
    · exact (hγ.isSmoothEmbedding _).diffeomorph_comp φ.symm
    · have hU : (⋃ j, range (φ.symm ∘ γ (Fin.cast hg j)))ᶜ = φ.symm '' (⋃ i, range (γ i))ᶜ := by
        rw [image_compl_eq (f := ⇑φ.symm) φ.symm.bijective, image_iUnion]
        simp only [← range_comp]
        exact congrArg compl ((finCongr hg).surjective.iUnion_comp fun i => range (φ.symm ∘ γ i))
      rw [hU]
      exact hγ.isPreconnected_compl.image _ φ.symm.continuous.continuousOn
  refine ⟨fun j => φ.symm ∘ horizontal 1 (Fin.cast hg j),
    fun j => φ.symm ∘ vertical 1 (Fin.cast hg j), hsys isSystem_horizontal,
    hsys isSystem_vertical, fun j => ?_, fun j => ?_, fun γ hγ => ⟨?_, ?_⟩,
    MOV.crosses_comp φ.symm (fun j => (isSystem_horizontal.isSmoothEmbedding _).contMDiff)
      (fun j => (isSystem_vertical.isSmoothEmbedding _).contMDiff)
      (fun i j u v huv => Grid.crosses_horizontal_vertical _ _ u v huv), fun j₀ => ?_⟩
  · obtain ⟨F, hF, hFe⟩ := hframe.lower_null (0 : Fin 2)
    refine ⟨F, hF.trans sdiff_subset, fun z u hzu => (hFe z u hzu).trans ?_⟩
    simp only [comp_apply, hcast]
    rw [← hφ, φ.apply_symm_apply]
    simp [Grid.horizontal, Grid.gridAngle, Grid.torusDiagram]
  · obtain ⟨F, hF, hFe⟩ := hframe.upper_null (0 : Fin 2)
    refine ⟨F, hF.trans sdiff_subset, fun z u hzu => (hFe z u hzu).trans ?_⟩
    simp only [comp_apply, hcast]
    rw [← hφ, φ.apply_symm_apply]
    simp [Grid.vertical, Grid.gridAngle, Grid.torusDiagram]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    rw [hc] at hu
    simp only [hcast] at hu
    exact squareChart_notMem_horizontal (hγ ⟨z, hz, rfl⟩) ⟨u, φ.symm.injective hu⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hm
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hm
    rw [hc] at hu
    simp only [hcast] at hu
    exact squareChart_notMem_vertical (hγ ⟨z, hz, rfl⟩) ⟨u, φ.symm.injective hu⟩
  have : Nonempty (Fin D.genus) := ⟨j₀⟩
  have hU : ∀ γ : Fin 1 → Circle → AngleTorus,
      (⋃ j, range (φ.symm ∘ γ (Fin.cast hg j))) = φ.symm '' range (γ 0) := fun γ => by
    simp only [hcast, iUnion_const, range_comp]
  have hsq : squareChart '' unitSquare = (range (horizontal 1 0) ∪ range (vertical 1 0))ᶜ := by
    refine Subset.antisymm ?_ squareChart_surjOn
    rintro _ ⟨z, hz, rfl⟩ (hm | hm)
    exacts [squareChart_notMem_horizontal hz hm, squareChart_notMem_vertical hz hm]
  have he : ∀ T, e '' (φ.symm '' T) = ι '' T := fun T => by
    rw [image_image]
    exact image_congr fun q _ => by rw [← hφ, φ.apply_symm_apply]
  have hcon : IsPreconnected (φ.symm '' (range (horizontal 1 0) ∪ range (vertical 1 0)))ᶜ := by
    rw [← image_compl_eq (f := ⇑φ.symm) φ.symm.bijective, ← hsq, image_image]
    exact convex_unitSquare.isPreconnected.image _
      (φ.symm.continuous.comp_continuousOn isDisc_squareChart.contMDiffOn.continuousOn)
  have h1 : (⋃ j, range (φ.symm ∘ horizontal 1 (Fin.cast hg j))) ∪
      range (φ.symm ∘ vertical 1 (Fin.cast hg j₀)) =
        φ.symm '' (range (horizontal 1 0) ∪ range (vertical 1 0)) := by
    rw [hU, hcast, range_comp, image_union]
  have h2 : (⋃ j, range (φ.symm ∘ vertical 1 (Fin.cast hg j))) ∪
      range (φ.symm ∘ horizontal 1 (Fin.cast hg j₀)) =
        φ.symm '' (range (horizontal 1 0) ∪ range (vertical 1 0)) := by
    rw [hU, hcast, range_comp, image_union, union_comm]
  exact ⟨h1 ▸ he _, h2 ▸ he _, h1 ▸ hcon, h2 ▸ hcon⟩

/-- One axis replaced by a path off the others. -/
theorem isAxes_update {x y : Fin k → ℂ} {α : Fin k → ℂ → ℂ} (hα : IsAxes x y ∅ α) {i : Fin k}
    {ζ : ℂ → ℂ} (hζd : ∃ O, BP.IsDisc ζ O ∧ axisSeg ⊆ O) (hl : ζ (-1) = α i (-1))
    (hr : ζ 1 = α i 1) (hoff : ∀ j ≠ i, Disjoint (ζ '' axisSeg) (α j '' axisSeg)) :
    IsAxes x y ∅ (update α i ζ) :=
  ⟨fun m => by
    rcases eq_or_ne m i with rfl | hm
    · simpa using hζd
    · simpa [hm] using hα.isDisc m,
  fun m => by
    rcases eq_or_ne m i with rfl | hm
    · simpa [hl] using hα.left m
    · simpa [hm] using hα.left m,
  fun m => by
    rcases eq_or_ne m i with rfl | hm
    · simpa [hr] using hα.right m
    · simpa [hm] using hα.right m,
  fun m m' hne => by
    rcases eq_or_ne m i with rfl | hm
    · simpa [hne.symm] using hoff m' hne.symm
    · rcases eq_or_ne m' i with rfl | hm'
      · simpa [hm] using (hoff m hm).symm
      · simpa [hm, hm'] using hα.disjoint hne, fun _ => disjoint_empty _⟩

/-- A replaced axis stays in the square. -/
theorem image_update_subset {α : Fin k → ℂ → ℂ} (hα : ∀ m, α m '' axisSeg ⊆ unitSquare) {i : Fin k}
    {ζ : ℂ → ℂ} (hζ : ζ '' axisSeg ⊆ unitSquare) (m : Fin k) :
    update α i ζ m '' axisSeg ⊆ unitSquare := by
  rcases eq_or_ne m i with rfl | hm
  · simpa using hζ
  · simpa [hm] using hα m

/-- **A lower axis is rerouted** to any path off the others. -/
theorem ReachesDrawing.reroute_lower (hι : IsTorusFrame N ι)
    (h : ReachesDrawing s L N ι comp π α β) {i : Fin k} {ζ : ℂ → ℂ}
    (hζd : ∃ O, BP.IsDisc ζ O ∧ axisSeg ⊆ O) (hl : ζ (-1) = α i (-1)) (hr : ζ 1 = α i 1)
    (hζS : ζ '' axisSeg ⊆ unitSquare)
    (hoff : ∀ j ≠ i, Disjoint (ζ '' axisSeg) (α j '' axisSeg)) :
    ReachesDrawing s L N ι comp π (update α i ζ) β := by
  obtain ⟨hD, P, L', e, hs, hL, hP, hξ, hη⟩ := h
  obtain ⟨-, -, -, hd, -⟩ := hι.exists_identification hP.toIsPlaced
  obtain ⟨G, G', hG, -, hnull, -, hoffG, -, -⟩ := hι.exists_meridians hP.toIsPlaced
  have hsub := image_update_subset hD.lower_subset (i := i) hζS
  have hax := isAxes_update hD.lower hζd hl hr hoff
  have hupd : (fun m => drawingChart e ι ∘ update α i ζ m) =
      update (fun m => drawingChart e ι ∘ α m) i (drawingChart e ι ∘ ζ) := funext fun m => by
    rcases eq_or_ne m i with rfl | hm <;> simp [*]
  have hζ : IsAxes P.z P.w (⋃ j, range (G j)) fun m => drawingChart e ι ∘ update α i ζ m := by
    rw [← funext hξ.left, ← funext hξ.right]
    exact isAxes_comp hd hax hsub fun m => by
      simpa only [image_comp] using (hoffG _ (hsub m)).1
  obtain ⟨a, ha, hx, hsteps, hpl, -, hζ'⟩ := hP.exists_reroute_lower hG hnull
    (ξ := fun m => drawingChart e ι ∘ α m)
    ⟨hξ.isDisc, hξ.left, hξ.right, hξ.disjoint,
      fun m => disjoint_union_right.2 ⟨hξ.avoids m, (hoffG _ (hD.lower_subset m)).1⟩⟩
    (hupd ▸ hζ)
  have hl' : (fun m => update α i ζ m (-1)) = fun m => α m (-1) := funext hax.left
  have hr' : (fun m => update α i ζ m 1) = fun m => α m 1 := funext hax.right
  have hup : IsAxes (fun m => update α i ζ m 1) (fun m => update α i ζ (π m) (-1)) ∅ β := by
    rw [hr', show (fun m => update α i ζ (π m) (-1)) = fun m => α (π m) (-1) from
      funext fun m => hax.left (π m)]
    exact hD.upper
  exact ⟨⟨by rw [hl', hr']; exact hax, hup, hsub, hD.upper_subset⟩,
    P.withFamilies ha (INV.isPointedFamily_upper P.D) hx, L', e, hs.trans hsteps, hL, hpl,
    hupd ▸ hζ', hη⟩

/-- **An upper axis is rerouted** to any path off the others. -/
theorem ReachesDrawing.reroute_upper (hι : IsTorusFrame N ι)
    (h : ReachesDrawing s L N ι comp π α β) {i : Fin k} {ζ : ℂ → ℂ}
    (hζd : ∃ O, BP.IsDisc ζ O ∧ axisSeg ⊆ O) (hl : ζ (-1) = β i (-1)) (hr : ζ 1 = β i 1)
    (hζS : ζ '' axisSeg ⊆ unitSquare)
    (hoff : ∀ j ≠ i, Disjoint (ζ '' axisSeg) (β j '' axisSeg)) :
    ReachesDrawing s L N ι comp π α (update β i ζ) := by
  obtain ⟨hD, P, L', e, hs, hL, hP, hξ, hη⟩ := h
  obtain ⟨-, -, -, hd, -⟩ := hι.exists_identification hP.toIsPlaced
  obtain ⟨G', G, -, hG, -, hnull, hoffG, -, -⟩ := hι.exists_meridians hP.toIsPlaced
  have hsub := image_update_subset hD.upper_subset (i := i) hζS
  have hax := isAxes_update hD.upper hζd hl hr hoff
  have hupd : (fun m => drawingChart e ι ∘ update β i ζ m) =
      update (fun m => drawingChart e ι ∘ β m) i (drawingChart e ι ∘ ζ) := funext fun m => by
    rcases eq_or_ne m i with rfl | hm <;> simp [*]
  have hζ : IsAxes P.w (P.z ∘ π) (⋃ j, range (G j))
      fun m => drawingChart e ι ∘ update β i ζ m := by
    have h := isAxes_comp hd hax hsub (A := ⋃ j, range (G j)) fun m => by
      simpa only [image_comp] using (hoffG _ (hsub m)).2
    have e1 : P.w = drawingChart e ι ∘ fun m => α m 1 := (funext hξ.right).symm
    have e2 : P.z ∘ π = drawingChart e ι ∘ fun m => α (π m) (-1) :=
      funext fun m => (hξ.left (π m)).symm
    rw [e1, e2]
    exact h
  obtain ⟨b, hb, hx, hsteps, hpl, -, hζ'⟩ := hP.exists_reroute_upper hG hnull
    (η := fun m => drawingChart e ι ∘ β m)
    ⟨hη.isDisc, hη.left, hη.right, hη.disjoint,
      fun m => disjoint_union_right.2 ⟨hη.avoids m, (hoffG _ (hD.upper_subset m)).2⟩⟩
    (hupd ▸ hζ)
  exact ⟨⟨hD.lower, hax, hD.lower_subset, hsub⟩,
    P.withFamilies (INV.isPointedFamily_lower P.D) hb hx, L', e, hs.trans hsteps, hL, hpl, hξ,
    hupd ▸ hζ'⟩

end FloerAnalysis.Link

end
