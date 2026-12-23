import Canon.Bridge.Proofs.BarNatan.CircleValue
import Canon.Bridge.Proofs.BarNatan.Reading
import Canon.Bridge.Proofs.BarNatan.StepValue

/-!
# Every reading of a birth or a death has the value

Pieces of a cobordism pulled back along relabellings are pieces of the same kind, so the map of
every reading of a birth or of a death is the value of a cobordism that realizes it.

## Main results

* `Canon.LinkCobordism.IsPlanarIsotopyPiece.pullback_source`, `.pullback_target`,
  `IsCirclePiece.pullback`;
* `Knot.IsBirthStep.isStepValue`, `Knot.IsDeathStep.isStepValue`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold

namespace Canon.LinkCobordism

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D D' E E' : LinkDiagram}

/-- An isotopy of the plane from a pulled back drawing. -/
theorem IsPlanarIsotopyPiece.pullback_source {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) (R : E.Relabelling D)
    (N : E.Relabelling D') (hc : ∀ c, N.crossing c = M.crossing (R.crossing c))
    (hk : ∀ k, N.circle k = M.circle (R.circle k)) :
    T.IsPlanarIsotopyPiece a b (V.pullback R) V' N := by
  obtain ⟨γ, W, hW, hcirc⟩ := h
  refine ⟨γ, fun τ => (W τ).pullback R, fun c => ?_, fun k => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hW (R.crossing c)
    exact ⟨h₁, h₂, h₃.trans (congrArg V'.crossingPoint (hc c).symm)⟩
  · obtain ⟨h₁, h₂⟩ := hcirc (R.circle k)
    exact ⟨h₁, (congrArg (fun j => ((V'.freeCircle j).1 : Fin L'.numComponents)) (hk k)).trans h₂⟩

/-- An isotopy of the plane to a pulled back drawing. -/
theorem IsPlanarIsotopyPiece.pullback_target {V : D.Drawing L} {V' : D'.Drawing L'}
    {M : D.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) (R : E'.Relabelling D')
    (N : D.Relabelling E') (hc : ∀ c, R.crossing (N.crossing c) = M.crossing c)
    (hk : ∀ k, R.circle (N.circle k) = M.circle k) :
    T.IsPlanarIsotopyPiece a b V (V'.pullback R) N := by
  obtain ⟨γ, W, hW, hcirc⟩ := h
  refine ⟨γ, W, fun c => ?_, fun k => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hW c
    exact ⟨h₁, h₂, h₃.trans (congrArg V'.crossingPoint (hc c).symm)⟩
  · obtain ⟨h₁, h₂⟩ := hcirc k
    exact ⟨h₁, (congrArg (fun j => ((V'.freeCircle j).1 : Fin L'.numComponents)) (hk k)).trans h₂⟩

/-- A circle between pulled back drawings. -/
theorem IsCirclePiece.pullback {V : D.Drawing L} {V' : D.addCircle.Drawing L'}
    (h : T.IsCirclePiece a b V V') (R : E.Relabelling D)
    (R' : E.addCircle.Relabelling D.addCircle) (hc : ∀ c : Fin E.numCrossings,
      (R'.crossing c : Fin D.numCrossings) = R.crossing c)
    (hk : ∀ k : Fin E.numFreeCircles, R'.circle (k.castSucc : Fin (E.numFreeCircles + 1)) =
      ((R.circle k).castSucc : Fin (D.numFreeCircles + 1))) :
    T.IsCirclePiece a b (V.pullback R) (V'.pullback R') := by
  obtain ⟨hs, centre, radius, hh, hsh, ⟨hout, -, -, hcirc, himg⟩, hlast⟩ := h
  have hl : R'.circle (Fin.last E.numFreeCircles : Fin (E.numFreeCircles + 1)) =
      (Fin.last D.numFreeCircles : Fin (D.numFreeCircles + 1)) := by
    obtain ⟨j, hj⟩ | hj := (R'.circle (Fin.last E.numFreeCircles : Fin (E.numFreeCircles + 1)) :
      Fin (D.numFreeCircles + 1)).eq_castSucc_or_eq_last
    · have := hk (R.circle.symm j)
      rw [Equiv.apply_symm_apply, ← hj] at this
      exact absurd (R'.circle.injective this) (Fin.castSucc_lt_last _).ne
    · exact hj
  refine ⟨hs, centre, radius, hh, hsh, ⟨fun c _ => ?_, fun c hx => absurd hx (by simp),
    fun c hx => absurd hx (by simp), fun k => ?_, himg⟩, fun s => ?_⟩
  · obtain ⟨-, h₂, h₃⟩ := hout (R.crossing c) (by simp)
    exact ⟨Finset.notMem_empty _, h₂, (congrArg V'.crossingPoint (hc c)).trans h₃⟩
  · obtain ⟨p, p', hp, hp', hU, he⟩ := hcirc (R.circle k)
    refine ⟨p, p', hp, ?_, hU, he⟩
    exact hp'.trans (congrArg (fun j => ((V'.freeCircle j).1 : Fin L'.numComponents)) (hk k).symm)
  · show L'.shadow (V'.freeCircle (R'.circle (Fin.last E.numFreeCircles :
      Fin (E.numFreeCircles + 1)))).1 s ∈ _
    rw [hl]
    exact hlast s

end Canon.LinkCobordism

namespace Knot

open Canon Canon.BarNatan Canon.LinkHomology Knot.MovieStep

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The map of every reading of a birth is the value. -/
theorem IsBirthStep.isStepValue (hk : s.kind = .birth) (h : IsBirthStep F G E s)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    IsStepValue μ F G E := by
  obtain ⟨T, b, L, W, M, hT, hb0, hb1, hL, hw₁, hw₂, hcp, hlp⟩ := h.exists_movie
  obtain ⟨hdart, hloop, -, -⟩ := h.relations (fun k => M.crossing k) hcp
    (fun k => M.circle (k.castSucc : Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1))) hlp
  obtain ⟨E₀, E₁, pre, step, post⟩ := μ
  cases step with
  | birth =>
    obtain ⟨-, hd, hl, -, -⟩ := hμ
    set R := LinkDiagram.Relabelling.between (identityRelabelling (X.1.toLinkDiagram X.2)) pre
    set R' := LinkDiagram.Relabelling.betweenSources M post
    have hcr : ∀ c : Fin E₀.numCrossings, M.crossing (R.crossing c) = post.crossing c := fun c => by
      obtain ⟨c, rfl⟩ := pre.crossing.surjective c
      have e := ((hdart (c, 0) (post.crossing (pre.crossing c), 0)).1 ((hd _ _).2
        ⟨(DressedStep.stepRel_crossing_iff _ _ _).2 ⟨_, rfl, rfl⟩, rfl⟩)).1
      exact (congrArg M.crossing (pre.crossing.symm_apply_apply c)).trans e.symm
    have hkr : ∀ k : Fin E₀.numFreeCircles, M.circle ((R.circle k).castSucc :
        Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)) =
        post.circle (k.castSucc : Fin (E₀.numFreeCircles + 1)) := fun k => by
      obtain ⟨k, rfl⟩ := pre.circle.surjective k
      have e := (hloop k (post.circle
        ((pre.circle k).castSucc : Fin (E₀.numFreeCircles + 1)))).1 ((hl _ _).2
          ((DressedStep.stepRel_circle_iff _ _ _).2 ⟨_, rfl, rfl⟩))
      exact (congrArg (fun j => M.circle ((j).castSucc :
        Fin ((X.1.toLinkDiagram X.2).numFreeCircles + 1)))
        (pre.circle.symm_apply_apply k)).trans e.symm
    have hw₁' : (Canon.LinkHomology.MovieStep.birth E₀).IsSweptOut T 0 b
        (F.toDrawing.pullback R) (W.pullback R') :=
      ⟨hw₁.1, hw₁.2.pullback R R'
        (fun c => M.crossing.injective
          ((LinkDiagram.Relabelling.crossing_betweenSources M post c).trans (hcr c).symm))
        (fun k => M.circle.injective
          ((LinkDiagram.Relabelling.circle_betweenSources M post _).trans (hkr k).symm))⟩
    have hw₂' : (Canon.LinkHomology.MovieStep.relabel post).IsSweptOut T b 1 (W.pullback R')
        G.toDrawing :=
      hw₂.pullback_source R' post
        (fun c => (LinkDiagram.Relabelling.crossing_betweenSources M post c).symm)
        (fun k => (LinkDiagram.Relabelling.circle_betweenSources M post k).symm)
    have h₀ : F.toDrawing.IsMatched (F.toDrawing.pullback R) pre.crossing pre.circle := by
      refine ⟨fun c i => ?_, fun k => ?_⟩
      · show F.toDrawing.strand (pre.crossing.symm (pre.crossing c), i) = _
        rw [Equiv.symm_apply_apply]
      · show ((F.toDrawing.freeCircle (pre.circle.symm (pre.circle k))).1 :
          Fin F.link.toPeriodOne.numComponents) = _
        rw [Equiv.symm_apply_apply]
    obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
      (F.toDrawing.pullback R).isPlanar_ofLinkDiagram pre
    obtain ⟨χ, hχ⟩ := (Canon.LinkHomology.MovieStep.birth E₀).exists_isFormalStepMap ℤ
      (F.toDrawing.pullback R).isPlanar_ofLinkDiagram (W.pullback R').isPlanar_ofLinkDiagram
    obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ (W.pullback R').isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram post
    obtain ⟨ι, hι⟩ := exists_isFormalStepMap_relabel ℤ G.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram (identityRelabelling (Y.1.toLinkDiagram Y.2))
    refine ⟨(toKobUpToSign ℤ).map (φ ≫ χ ≫ ψ),
      ⟨windingColour ⟨_, _, F.toDrawing.pullback R⟩, windingColour ⟨L, _, W.pullback R'⟩,
        windingColour_of_isMatched pre h₀,
        hw₁'.compat_windingColour hb0 (Set.Icc_subset_Icc_right hb1.le) T.slice_zero hL,
        hw₂'.compat_windingColour hb1 (Set.Icc_subset_Icc_left hb0.le) hL T.slice_one⟩,
      ⟨_, _, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, ?_⟩
    have hv : E.toSlab.IsFormalValue (F.toDrawing.pullback R) G.toDrawing
        ((toKobUpToSign ℤ).map (χ ≫ ψ)) := by
      refine ⟨T, ((Canon.LinkHomology.Movie.nil (F.toDrawing.pullback R)).cons _ hb0 hL hw₁').cons
        _ hb1 T.slice_one hw₂', χ ≫ ψ, hT, ?_, rfl⟩
      refine (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨(W.pullback R').isPlanar_ofLinkDiagram, χ, ψ, ?_, hψ, rfl⟩
      exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨(F.toDrawing.pullback R).isPlanar_ofLinkDiagram, 𝟙 _, χ, by rw [Movie.IsFormalMovieMap],
          hχ, (Category.id_comp χ).symm⟩
    have := Knot.LinkCobordism.isFormalValue_changeDrawings hv pre h₀
      (identityRelabelling _) ⟨fun _ _ => rfl, fun _ => rfl⟩ hφ hι
    rw [eq_id_of_isFormalStepMap_relabel _ rfl rfl hι, CategoryTheory.Functor.map_id,
      Category.comp_id, ← Functor.map_comp] at this
    exact this
  | _ => exact absurd (hμ.1.trans hk) (by simp [Canon.LinkHomology.MovieStep.codeKind])

/-- The map of every reading of a death is the value. -/
theorem IsDeathStep.isStepValue (hk : s.kind = .death) (h : IsDeathStep F G E s)
    {μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2)} (hμ : μ.Underlies s) :
    IsStepValue μ F G E := by
  obtain ⟨T, a, L, W, M, hT, ha0, ha1, hL, hw₁, hw₂, hcp, hlp⟩ := h.exists_movie
  obtain ⟨hdart, hloop, -, -⟩ := h.reverse.relations (fun k => M.crossing.symm k)
    (fun k => by
      have := hcp (M.crossing.symm k)
      exact this.symm.trans
        (congrArg G.toDrawing.crossingPoint (M.crossing.apply_symm_apply k)))
    (fun k => M.circle.symm (k.castSucc : Fin ((Y.1.toLinkDiagram Y.2).numFreeCircles + 1))) hlp
  obtain ⟨E₀, E₁, pre, step, post⟩ := μ
  cases step with
  | death =>
    obtain ⟨-, hd, hl, -, -⟩ := hμ
    set R' := LinkDiagram.Relabelling.between M pre
    have hcr : ∀ c : Fin E₁.numCrossings,
        M.crossing.symm (post.crossing c) = pre.crossing.symm c := fun c => by
      have e := ((hdart (post.crossing c, 0) (pre.crossing.symm c, 0)).1 ((hd _ _).2
        ⟨(DressedStep.stepRel_crossing_iff _ _ _).2
          ⟨c, (pre.crossing.apply_symm_apply c).symm, rfl⟩, rfl⟩)).1
      exact e.symm
    have hkr : ∀ k : Fin E₁.numFreeCircles,
        M.circle.symm ((post.circle k).castSucc :
          Fin ((Y.1.toLinkDiagram Y.2).numFreeCircles + 1)) =
        pre.circle.symm (k.castSucc : Fin (E₁.numFreeCircles + 1)) := fun k => by
      have e := (hloop (post.circle k) (pre.circle.symm (k.castSucc :
        Fin (E₁.numFreeCircles + 1)))).1 ((hl _ _).2 ((DressedStep.stepRel_circle_iff _ _ _).2
          ⟨k, pre.circle.apply_symm_apply _, rfl⟩))
      exact e.symm
    have hw₁' : (Canon.LinkHomology.MovieStep.relabel pre).IsSweptOut T 0 a F.toDrawing
        (W.pullback R') :=
      hw₁.pullback_target R' pre (fun c => LinkDiagram.Relabelling.crossing_between M pre c)
        (fun k => LinkDiagram.Relabelling.circle_between M pre k)
    have hw₂' : (Canon.LinkHomology.MovieStep.death E₁).IsSweptOut T a 1 (W.pullback R')
        (G.toDrawing.pullback post) :=
      ⟨hw₂.1, hw₂.2.pullback post R'
        (fun c => (congrArg M.crossing (hcr c).symm).trans (M.crossing.apply_symm_apply _))
        (fun k => (congrArg M.circle (hkr k).symm).trans (M.circle.apply_symm_apply _))⟩
    have h₁ : (G.toDrawing.pullback post).IsMatched G.toDrawing post.crossing post.circle :=
      ⟨fun _ _ => rfl, fun _ => rfl⟩
    obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
      (W.pullback R').isPlanar_ofLinkDiagram pre
    obtain ⟨χ, hχ⟩ := (Canon.LinkHomology.MovieStep.death E₁).exists_isFormalStepMap ℤ
      (W.pullback R').isPlanar_ofLinkDiagram (G.toDrawing.pullback post).isPlanar_ofLinkDiagram
    obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ
      (G.toDrawing.pullback post).isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram post
    obtain ⟨ι, hι⟩ := exists_isFormalStepMap_relabel ℤ F.toDrawing.isPlanar_ofLinkDiagram
      F.toDrawing.isPlanar_ofLinkDiagram (identityRelabelling (X.1.toLinkDiagram X.2))
    refine ⟨(toKobUpToSign ℤ).map (φ ≫ χ ≫ ψ),
      ⟨windingColour ⟨L, _, W.pullback R'⟩, windingColour ⟨_, _, G.toDrawing.pullback post⟩,
        hw₁'.compat_windingColour ha0 (Set.Icc_subset_Icc_right ha1.le) T.slice_zero hL,
        hw₂'.compat_windingColour ha1 (Set.Icc_subset_Icc_left ha0.le) hL T.slice_one,
        windingColour_of_isMatched post h₁⟩,
      ⟨_, _, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, ?_⟩
    have hv : E.toSlab.IsFormalValue F.toDrawing (G.toDrawing.pullback post)
        ((toKobUpToSign ℤ).map (φ ≫ χ)) := by
      refine ⟨T, ((Canon.LinkHomology.Movie.nil F.toDrawing).cons _ ha0 hL hw₁').cons
        _ ha1 T.slice_one hw₂', φ ≫ χ, hT, ?_, rfl⟩
      refine (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨(W.pullback R').isPlanar_ofLinkDiagram, φ, χ, ?_, hχ, rfl⟩
      exact (Movie.isFormalMovieMap_cons_iff ℤ _ _ _ _ _ _ _ _).2
        ⟨F.toDrawing.isPlanar_ofLinkDiagram, 𝟙 _, φ, by rw [Movie.IsFormalMovieMap],
          hφ, (Category.id_comp φ).symm⟩
    have := Knot.LinkCobordism.isFormalValue_changeDrawings hv (identityRelabelling _)
      ⟨fun _ _ => rfl, fun _ => rfl⟩ post h₁ hι hψ
    rw [eq_id_of_isFormalStepMap_relabel _ rfl rfl hι, CategoryTheory.Functor.map_id,
      Category.id_comp, ← Functor.map_comp, Category.assoc] at this
    exact this
  | _ => exact absurd (hμ.1.trans hk) (by simp [Canon.LinkHomology.MovieStep.codeKind])

end Knot

end
