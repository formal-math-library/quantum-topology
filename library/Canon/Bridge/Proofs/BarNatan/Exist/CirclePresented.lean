/-
Elementary cobordisms of births and deaths are presented by movies of records of frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.BornRecord
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.BarNatan.Exist.RelabelledFrame
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# Births, deaths and movies of records

A birth between frames is a relabelling to the record with an empty hole, the birth of a circle in
the hole and a relabelling back; a death is the same read backwards.  So the elementary cobordisms
of both are presented by movies of records.

## Main results

* `BarNatan.IsPresentedByRecords.of_isBirthStep`,
  `BarNatan.IsPresentedByRecords.of_isDeathStep`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace BarNatan

namespace OrientedTangleDiagram

open TangleDiagram (relabel)

/-- A record is the record with no circle in a hole, up to a relabelling. -/
private theorem isRelabelling_holeRecord_zero (R : OrientedTangleDiagram []) (r₀ : Fin R.regions) :
    (R.holeRecord r₀ 0 Fin.elim0).IsRelabelling R
      ((R.holeCrossing r₀ 0 Fin.elim0).symm.trans (Equiv.refl _)) (fun _ => 0)
      ((R.holeLoop r₀ 0 Fin.elim0).symm.trans (Equiv.sumEmpty _ (Fin 0))) := by
  have hid : ∀ x : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0,
      relabel (Equiv.refl _) (fun _ => 0) x = x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p : Fin 4 => (Sum.inr ⟨c, p⟩ :
        ArcEnd (Fin R.numCrossings) (fun _ => 4) 0)) (add_zero p)
  exact R.isRelabelling_holeRecord r₀ 0 Fin.elim0 (Equiv.refl _) (fun _ => 0)
    (Equiv.sumEmpty _ (Fin 0)) (fun x => by rw [hid, hid])
    (fun c => (Bool.xor_false (R.oddOver c)).symm) (fun x => by rw [hid]) id Fin.elim0
    (fun x => by rw [hid]; rfl) rfl (fun l => (congrFun Sym2.map_id (R.sides l)).symm)
    (fun _ => rfl) (fun c => c.elim0) fun c => c.elim0

variable {R U : OrientedTangleDiagram []} {r₀ : Fin R.regions} {b : Bool}
  {e : Fin R.numCrossings ≃ Fin U.numCrossings} {r : Fin R.numCrossings → Fin 4}
  {π : Fin R.arcs.loops ⊕ Fin 1 ≃ Fin U.arcs.loops}

/-- If a step between frames of a record and of a relabelling of it with a circle in a hole
relates what the relabelling does, then between the two moved frames the step of the hole keeps
what they have in common. -/
private theorem tracksStatic_hole
    (h : (R.holeRecord r₀ 1 fun _ => b).IsRelabelling U
      ((R.holeCrossing r₀ 1 fun _ => b).symm.trans e)
      (fun c => r ((R.holeCrossing r₀ 1 fun _ => b).symm c))
      ((R.holeLoop r₀ 1 fun _ => b).symm.trans π))
    {F : Knot.Frame R.toCode} {G : Knot.Frame U.toCode} {s : Knot.MovieStep R.toCode U.toCode}
    (ht : Knot.TracksStatic F G s)
    (hd : ∀ d d', s.dart d d' ↔ d' = dartOf (relabel e r (Sum.inr ⟨d.1, d.2⟩)))
    (hl : ∀ l l', s.loop l l' ↔ π (Sum.inl l) = l') (hld : ∀ l d', ¬ s.loopDart l d')
    (hdl : ∀ d l', ¬ s.dartLoop d l')
    (σ : Knot.MovieStep (R.holeRecord r₀ 0 Fin.elim0).toCode
      (R.holeRecord r₀ 1 fun _ => b).toCode)
    (hσd : ∀ x y : Fin R.numCrossings × ZMod 4,
      σ.dart (R.holeCrossing r₀ 0 Fin.elim0 x.1, x.2)
        (R.holeCrossing r₀ 1 (fun _ => b) y.1, y.2) ↔ y = x)
    (hσl : ∀ z z', σ.loop (R.holeLoop r₀ 0 Fin.elim0 z) (R.holeLoop r₀ 1 (fun _ => b) z') ↔
      ∃ l, z = Sum.inl l ∧ z' = Sum.inl l)
    (hσld : ∀ l d', ¬ σ.loopDart l d') (hσdl : ∀ d l', ¬ σ.dartLoop d l') :
    Knot.TracksStatic ((isRelabelling_holeRecord_zero R r₀).symm.frame F) (h.symm.frame G) σ := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  set h₀ := isRelabelling_holeRecord_zero R r₀
  set F₀ := h₀.symm.frame F
  set G₁ := h.symm.frame G
  -- the darts
  have hF : ∀ d, F₀.dartPoint d = F.dartPoint (h₀.mapDart d) ∧
      F₀.dartDir d = F.dartDir (h₀.mapDart d) ∧ F₀.strand d = F.strand (h₀.mapDart d) := fun d => by
    conv => enter [1, 1, 2]; rw [← h₀.mapDart_symm d]
    conv => enter [2, 1, 1, 2]; rw [← h₀.mapDart_symm d]
    conv => enter [2, 2, 1, 2]; rw [← h₀.mapDart_symm d]
    exact ⟨h₀.symm.frame_dartPoint F _, h₀.symm.frame_dartDir F _, h₀.symm.frame_strand F _⟩
  have hG : ∀ d, G₁.dartPoint d = G.dartPoint (h.mapDart d) ∧
      G₁.dartDir d = G.dartDir (h.mapDart d) ∧ G₁.strand d = G.strand (h.mapDart d) := fun d => by
    conv => enter [1, 1, 2]; rw [← h.mapDart_symm d]
    conv => enter [2, 1, 1, 2]; rw [← h.mapDart_symm d]
    conv => enter [2, 2, 1, 2]; rw [← h.mapDart_symm d]
    exact ⟨h.symm.frame_dartPoint G _, h.symm.frame_dartDir G _, h.symm.frame_strand G _⟩
  -- the free curves
  have hFl : ∀ l, (F₀.loop (R.holeLoop r₀ 0 Fin.elim0 (Sum.inl l))).1 = (F.loop l).1 :=
    h₀.symm.frame_loop F
  have hGl : ∀ z, (G₁.loop (R.holeLoop r₀ 1 (fun _ => b) z)).1 = (G.loop (π z)).1 := fun z => by
    have h' := h.symm.frame_loop G (π z)
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at h'
    exact h'
  refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · obtain ⟨c, p⟩ := d
    obtain ⟨c', p'⟩ := d'
    obtain ⟨c, rfl⟩ := (R.holeCrossing r₀ 0 Fin.elim0).surjective c
    obtain ⟨c', rfl⟩ := (R.holeCrossing r₀ 1 fun _ => b).surjective c'
    refine (hσd (c, p) (c', p')).trans ?_
    rw [(hF _).1, (hF _).2.1, (hG _).1, (hG _).2.1, ← h1, hd]
    have hm₀ : h₀.mapDart (R.holeCrossing r₀ 0 Fin.elim0 c, p) = (c, p) :=
      Prod.ext ((R.holeCrossing r₀ 0 Fin.elim0).symm_apply_apply c) (add_zero _)
    let rz : Fin R.numCrossings → ZMod 4 := r
    have hm : h.mapDart (R.holeCrossing r₀ 1 (fun _ => b) c', p') =
        (e c', p' + rz c') := by
      refine Prod.ext (congrArg e ((R.holeCrossing r₀ 1 fun _ => b).symm_apply_apply c')) ?_
      exact congrArg (fun k : Fin R.numCrossings => p' + rz k)
        ((R.holeCrossing r₀ 1 fun _ => b).symm_apply_apply c')
    rw [hm₀, hm]
    show _ ↔ (e c', p' + rz c') = ((e c, p + rz c) : U.toCode.1.Dart)
    refine ⟨fun he => congrArg (fun z : Fin R.numCrossings × ZMod 4 => (e z.1, z.2 + rz z.1)) he,
      fun he => ?_⟩
    · obtain ⟨hec, hp⟩ := Prod.ext_iff.1 he
      obtain rfl := e.injective hec
      exact Prod.ext rfl (add_right_cancel hp)
  · obtain ⟨z, rfl⟩ := (R.holeLoop r₀ 0 Fin.elim0).surjective j
    obtain ⟨z', rfl⟩ := (R.holeLoop r₀ 1 fun _ => b).surjective j'
    rcases z with l | c
    swap
    · exact c.elim0
    rw [hσl, hFl, hGl]
    refine Iff.trans ⟨?_, fun hz => ⟨l, rfl, ?_⟩⟩ (h2 l (π z'))
    · rintro ⟨l', hl', rfl⟩
      obtain rfl := Sum.inl_injective hl'
      exact (hl _ _).2 rfl
    · exact (π.injective ((hl _ _).1 hz)).symm
  · obtain ⟨z, rfl⟩ := (R.holeLoop r₀ 0 Fin.elim0).surjective j
    rcases z with l | c
    swap
    · exact c.elim0
    rw [hFl, (hG _).2.2]
    exact iff_of_false (hσld _ _) fun hn => hld _ _ ((h3 _ _).2 hn)
  · obtain ⟨z', rfl⟩ := (R.holeLoop r₀ 1 fun _ => b).surjective j'
    rw [hGl, (hF _).2.2]
    exact iff_of_false (hσdl _ _) fun hn => hdl _ _ ((h4 _ _).2 hn)

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {E : Knot.LinkCobordism F.link G.link}

/-- **A birth is a movie of records.** -/
theorem exists_movie_of_isBirthStep {s : Knot.MovieStep X.toCode Y.toCode}
    (hs : Knot.IsBirthStep F G E s) :
    ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (X.frameOfFrame F) J (Y.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ m.IsDeathFree := by
  obtain ⟨e, r, π, r₀, b, h, hd, hl, hld, hdl⟩ := exists_hole_of_isBirthStep hs
  obtain ⟨c, rad, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, ht⟩ := hs
  let R := X.ofFrame F
  let h₀ := isRelabelling_holeRecord_zero R r₀
  let F₀ := h₀.symm.frame (X.frameOfFrame F)
  let G₁ := h.symm.frame (Y.frameOfFrame G)
  have hbirth : (R.holeBirth r₀ b).toKnot.IsRealizedBy F₀ G₁ E :=
    ⟨c, rad, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, tracksStatic_hole (F := X.frameOfFrame F)
      (G := Y.frameOfFrame G) h ht hd hl hld hdl (R.holeBirth r₀ b).toKnot
      (fun x y => R.actDart_hole r₀ 0 Fin.elim0 1 (fun _ => b) x y)
      (fun z z' => R.actLoop_hole r₀ 0 Fin.elim0 1 (fun _ => b) z z')
      (fun n y => R.not_loopOnStrand_hole r₀ 0 Fin.elim0 1 (fun _ => b) _ n y)
      fun y n => R.not_loopOnStrand_hole r₀ 1 (fun _ => b) 0 Fin.elim0 _ n y⟩
  have hlast : (MovieStep.relabel _ _ _ h).toKnot.IsRealizedBy G₁ (Y.frameOfFrame G)
      (Knot.LinkCobordism.cylinder G.link) := by
    refine h.isRealizedBy_cylinder (fun d => ?_) (fun d => ?_) fun l => ?_
    · conv_rhs => rw [← h.mapDart_symm d]
      exact (h.symm.frame_comp _ _).symm
    · conv_rhs => rw [← h.mapDart_symm d]
      exact (h.symm.frame_par _ _).symm
    · conv_rhs => rw [← Equiv.symm_apply_apply ((R.holeLoop r₀ 1 fun _ => b).symm.trans π) l]
      exact (h.symm.frame_loop (Y.frameOfFrame G) _).symm
  refine ⟨@Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _
      (@Quiver.Path.cons _ movieQuiver _ _ _ (Movie.nil R) (MovieStep.relabel _ _ _ h₀.symm))
      (R.holeBirth r₀ b)) (MovieStep.relabel _ _ _ h),
    [⟨_, F₀⟩, ⟨_, G₁⟩], ?_⟩
  refine ⟨?_, (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
    ⟨[⟨_, F₀⟩], G₁, rfl, h.symm.isPlaneRecord_frame (Y.isPlaneRecord_ofFrame G),
      (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
        ⟨[], F₀, rfl, h₀.symm.isPlaneRecord_frame (X.isPlaneRecord_ofFrame F),
          (Movie.hasPlaneFrames_single _).2 rfl⟩⟩,
      ⟨⟨trivial, fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩
  refine (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[⟨_, F₀⟩], G₁, (Knot.LinkCobordism.cylinder F.link).stack E,
      Knot.LinkCobordism.cylinder G.link, rfl, ?_,
      Knot.MovieStep.isShownBy_of_isRealizedBy hlast,
      (Knot.LinkCobordism.isotopic_cylinder_stack E).comp
        (Knot.LinkCobordism.isotopic_stack_cylinder _)⟩
  exact (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[], F₀, Knot.LinkCobordism.cylinder F.link, E, rfl,
      (Knot.Movie.represents_single _ _ _ _ _).2 ⟨rfl, Knot.MovieStep.isShownBy_of_isRealizedBy
        (h₀.symm.isRealizedBy_frame (X.frameOfFrame F))⟩,
      Knot.MovieStep.isShownBy_of_isRealizedBy hbirth,
          (Knot.LinkCobordism.isotopic_cylinder_stack _).comp
        (Knot.LinkCobordism.isotopic_cylinder_stack _).symm⟩

/-- **A death is a movie of records.** -/
theorem exists_movie_of_isDeathStep {s : Knot.MovieStep X.toCode Y.toCode}
    (hs : Knot.IsDeathStep F G E s) :
    ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (X.frameOfFrame F) J (Y.frameOfFrame G) E ∧
        m.HasPlaneFrames J := by
  obtain ⟨e, r, π, r₀, b, h, hd, hl, hld, hdl⟩ := exists_hole_of_isBirthStep hs.reverse
  obtain ⟨c, rad, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, ht⟩ := hs
  let R := Y.ofFrame G
  let h₀ := isRelabelling_holeRecord_zero R r₀
  let G₀ := h₀.symm.frame (Y.frameOfFrame G)
  let F₁ := h.symm.frame (X.frameOfFrame F)
  have htr := tracksStatic_hole (F := Y.frameOfFrame G) (G := X.frameOfFrame F) h
    ht.reverse hd hl hld hdl (R.holeDeath r₀ b).toKnot.reverse
    (fun x y => (R.actDart_hole r₀ 1 (fun _ => b) 0 Fin.elim0 y x).trans eq_comm)
    (fun z z' => (R.actLoop_hole r₀ 1 (fun _ => b) 0 Fin.elim0 z' z).trans
      (exists_congr fun _ => and_comm))
    (fun n y => R.not_loopOnStrand_hole r₀ 0 Fin.elim0 1 (fun _ => b) _ n y)
    (fun y n => R.not_loopOnStrand_hole r₀ 1 (fun _ => b) 0 Fin.elim0 _ n y)
  have hdeath : (R.holeDeath r₀ b).toKnot.IsRealizedBy F₁ G₀ E := by
    refine ⟨c, rad, a, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, ?_⟩
    rw [← Knot.MovieStep.reverse_reverse (R.holeDeath r₀ b).toKnot]
    exact htr.reverse
  refine ⟨@Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _
      (@Quiver.Path.cons _ movieQuiver _ _ _ (Movie.nil _) (MovieStep.relabel _ _ _ h.symm))
      (R.holeDeath r₀ b)) (MovieStep.relabel _ _ _ h₀),
    [⟨_, F₁⟩, ⟨_, G₀⟩], ?_⟩
  have hlast : (MovieStep.relabel _ _ _ h₀).toKnot.IsRealizedBy G₀ (Y.frameOfFrame G)
      (Knot.LinkCobordism.cylinder G.link) := by
    refine h₀.isRealizedBy_cylinder (fun d => ?_) (fun d => ?_) fun l => ?_
    · conv_rhs => rw [← h₀.mapDart_symm d]
      exact (h₀.symm.frame_comp _ _).symm
    · conv_rhs => rw [← h₀.mapDart_symm d]
      exact (h₀.symm.frame_par _ _).symm
    · conv_rhs => rw [← Equiv.symm_apply_apply
        ((R.holeLoop r₀ 0 Fin.elim0).symm.trans (Equiv.sumEmpty _ (Fin 0))) l]
      exact (h₀.symm.frame_loop (Y.frameOfFrame G) _).symm
  refine ⟨?_, (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
    ⟨[⟨_, F₁⟩], G₀, rfl, h₀.symm.isPlaneRecord_frame (Y.isPlaneRecord_ofFrame G),
      (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
        ⟨[], F₁, rfl, h.symm.isPlaneRecord_frame (X.isPlaneRecord_ofFrame F),
          (Movie.hasPlaneFrames_single _).2 rfl⟩⟩⟩
  refine (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[⟨_, F₁⟩], G₀, (Knot.LinkCobordism.cylinder F.link).stack E,
      Knot.LinkCobordism.cylinder G.link, rfl, ?_,
      Knot.MovieStep.isShownBy_of_isRealizedBy hlast,
      (Knot.LinkCobordism.isotopic_cylinder_stack E).comp
        (Knot.LinkCobordism.isotopic_stack_cylinder _)⟩
  exact (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[], F₁, Knot.LinkCobordism.cylinder F.link, E, rfl,
      (Knot.Movie.represents_single _ _ _ _ _).2 ⟨rfl, Knot.MovieStep.isShownBy_of_isRealizedBy
        (h.symm.isRealizedBy_frame (X.frameOfFrame F))⟩,
      Knot.MovieStep.isShownBy_of_isRealizedBy hdeath,
          (Knot.LinkCobordism.isotopic_cylinder_stack _).comp
        (Knot.LinkCobordism.isotopic_cylinder_stack _).symm⟩

end OrientedTangleDiagram

namespace IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {deaths : Prop}

/-- An elementary cobordism is presented, if between frames of records the steps of one kind are
movies of records. -/
theorem of_kind {k : Knot.MoveKind} {s : Knot.MovieStep X Y} (hk : s.kind = k)
    (h : s.IsRealizedBy F G E)
    (hmovie : ∀ (T U : OrientedTangleDiagram []) (F₁ : Knot.Frame T.toCode)
      (G₁ : Knot.Frame U.toCode) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep T.toCode U.toCode), t.kind = k → t.IsRealizedBy F₁ G₁ S →
      ∃ (m : Movie (T.ofFrame F₁) (U.ofFrame G₁))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        Knot.Movie.Represents m.toKnot (T.frameOfFrame F₁) J (U.frameOfFrame G₁) S ∧
          m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree)) :
    IsPresentedByRecords F G E deaths := by
  intro T U hT hU
  have key : ∀ {A B : Σ P : Diagram.PD, P.Orientation} (a : T.toCode = A) (b : U.toCode = B)
      (F₁ : Knot.Frame A) (G₁ : Knot.Frame B) (S : Knot.LinkCobordism F₁.link G₁.link)
      (t : Knot.MovieStep A B), t.kind = k → t.IsRealizedBy F₁ G₁ S →
      ∃ (m : Movie (T.ofFrame (a ▸ F₁)) (U.ofFrame (b ▸ G₁)))
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
        Knot.Movie.Represents (@Quiver.Path.cast _ Knot.movieQuiver _ _ _ _ a b m.toKnot)
          F₁ J G₁ S ∧
          m.HasPlaneFrames J ∧ (deaths ∨ m.IsDeathFree) := by
    intro A B a b F₁ G₁ S t ht hr
    subst a b
    exact hmovie T U F₁ G₁ S t ht hr
  subst hk
  refine key hT hU (normFrame F) (normFrame G) E s rfl ?_
  obtain ⟨q, rel⟩ := s
  cases q <;> exact h

/-- An elementary cobordism of a birth is presented. -/
theorem of_isBirthStep {s : Knot.MovieStep X Y} (hk : s.kind = .birth)
    (h : Knot.IsBirthStep F G E s) : IsPresentedByRecords F G E deaths := by
  refine of_kind hk (by unfold Knot.MovieStep.IsRealizedBy; rw [hk]; exact h)
    fun T U F₁ G₁ S t ht hr => ?_
  unfold Knot.MovieStep.IsRealizedBy at hr
  rw [ht] at hr
  obtain ⟨m, J, hm, hp, hd⟩ := OrientedTangleDiagram.exists_movie_of_isBirthStep hr
  exact ⟨m, J, hm, hp, Or.inr hd⟩

/-- An elementary cobordism of a death is presented. -/
theorem of_isDeathStep {s : Knot.MovieStep X Y} (hk : s.kind = .death) (hdeath : deaths)
    (h : Knot.IsDeathStep F G E s) : IsPresentedByRecords F G E deaths := by
  refine of_kind hk (by unfold Knot.MovieStep.IsRealizedBy; rw [hk]; exact h)
    fun T U F₁ G₁ S t ht hr => ?_
  unfold Knot.MovieStep.IsRealizedBy at hr
  rw [ht] at hr
  obtain ⟨m, J, hm, hp⟩ := OrientedTangleDiagram.exists_movie_of_isDeathStep hr
  exact ⟨m, J, hm, hp, Or.inl hdeath⟩

end IsPresentedByRecords

end BarNatan

end
