/-
Elementary cobordisms of saddles are presented by movies of records of frames.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.CirclePresented
import Canon.Bridge.Proofs.BarNatan.Exist.SaddleWindow
import Canon.Lemmas.BarNatan.SaddleCutRecord
import Canon.Lemmas.BarNatan.WindowFits
import Canon.Lemmas.Diagram.Raw.Drawing.SameDarts

/-!
# Saddles and movies of records

A saddle between frames has a window, and the records of the two frames are, up to relabellings,
the two records of the cut along it.  The step between these keeps what the frames have in
common, so the elementary cobordism is presented by a movie of records.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_movie_of_isSaddleStep`.
* `BarNatan.IsPresentedByRecords.of_isSaddleStep`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

namespace BarNatan

namespace WindowCut

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  (W : F.complexDrawing.Window G.complexDrawing)

/-- The range of a curve of a frame, in the complex plane. -/
theorem range_diagram {Z : OrientedTangleDiagram []} (H : Knot.Frame Z.toCode) (j : Fin H.n) :
    Diagram.planeToComplex '' range (H.diagram j) = range (H.complexDrawing.curve j) := by
  rw [← range_comp]
  exact congrArg range (funext fun u => (H.complexDrawing_curve j u).symm)

/-- A dart of the second frame is the dart at a dart of the first exactly when it has its point
and ray. -/
theorem eq_iff_sameRay (x y : X.toCode.1.toRaw.Dart) :
    y = x ↔ F.dartPoint x = G.dartPoint (dartB W y) ∧
      SameRay ℝ (F.dartDir x) (G.dartDir (dartB W y)) := by
  constructor
  · rintro rfl
    obtain ⟨r, hr, he⟩ := W.dir_dart y.1 y.2
    refine ⟨Diagram.planeToComplex_injective ?_, ?_⟩
    · exact (F.planeToComplex_dartPoint y).trans
        ((W.point_dart y.1 y.2).symm.trans (G.planeToComplex_dartPoint (dartB W y)).symm)
    · have hv : G.dartDir (dartB W y) = r • F.dartDir y := Diagram.planeToComplex_injective <|
        ((G.planeToComplex_dartDir (dartB W y)).trans he).trans
          ((congrArg (fun v : ℂ => (r : ℂ) * v) (F.planeToComplex_dartDir y).symm).trans
            (Complex.real_smul.symm.trans (map_smul Diagram.planeToComplex r _).symm))
      rw [hv]
      exact SameRay.sameRay_pos_smul_right _ hr
  · rintro ⟨hp, hray⟩
    have hpt : G.complexDrawing.point (dartB W y) = G.complexDrawing.point (dartB W x) :=
      (G.planeToComplex_dartPoint (dartB W y)).symm.trans
        ((congrArg Diagram.planeToComplex hp).symm.trans
          ((F.planeToComplex_dartPoint x).trans (W.point_dart x.1 x.2).symm))
    have hne : ∀ {Z : OrientedTangleDiagram []} (H : Knot.Frame Z.toCode)
        (d : Z.toCode.1.toRaw.Dart), H.dartDir d ≠ 0 := fun H d h0 => by
      exact H.complexDrawing.dir_ne_zero d ((H.planeToComplex_dartDir d).symm.trans
        ((congrArg Diagram.planeToComplex h0).trans (map_zero _)))
    obtain ⟨r₁, hr₁, he₁⟩ := hray.exists_pos_left (hne F x) (hne G _)
    obtain ⟨r₂, hr₂, he₂⟩ := W.dir_dart x.1 x.2
    have h1 : G.complexDrawing.dir (dartB W y) = (r₁ : ℂ) * F.complexDrawing.dir x :=
      ((G.planeToComplex_dartDir (dartB W y)).symm.trans
        (congrArg Diagram.planeToComplex he₁).symm).trans
        (((map_smul Diagram.planeToComplex r₁ _).trans Complex.real_smul).trans
          (congrArg (fun v : ℂ => (r₁ : ℂ) * v) (F.planeToComplex_dartDir x)))
    refine (dartB W).injective
      (G.complexDrawing.eq_of_point_eq hpt (div_pos hr₁ hr₂) (h1.trans ?_))
    show _ = ((r₁ / r₂ : ℝ) : ℂ) * G.complexDrawing.dir (W.crossing x.1, x.2 + W.turn x.1)
    rw [he₂, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr₂.ne']

variable {W} {hA : (cut W).Fits involutive_first ![0, 1, 0, 2] (X.ofFrame F)}
  {hB : (cut W).Fits involutive_second ![0, 1, 2, 1] (Y.ofFrame G)}
  (hAl : ∀ l, hA.loop (Sum.inl l) = ((avoidEquiv W).symm l).1)
  (hAc : ∀ (c : (cut W).Through involutive_first) (q : Fin 4),
    Quotient.mk _ (Sum.inl q) = c.1 → F.partData.free (hA.loop (Sum.inr c)) = W.first.comp q)
  (hBl : ∀ l, hB.loop (Sum.inl l) = partner W ((avoidEquiv W).symm l))
  (hBc : ∀ (c : (cut W).Through involutive_second) (q : Fin 4),
    Quotient.mk _ (Sum.inl q) = c.1 → G.partData.free (hB.loop (Sum.inr c)) = W.second.comp q)

/-- A closed curve through the window has an end on it. -/
theorem exists_end {τ : Fin 4 → Fin 4} {hτ : Function.Involutive τ}
    (c : (cut W).Through hτ) : ∃ q, Quotient.mk _ (Sum.inl q) = c.1 := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep c.1
  rcases x with q | d
  exacts [⟨q, hx⟩, absurd rfl (c.2 _ hx)]

/-- The directions at the first three ends. -/
theorem out_pair : W.out 1 = !W.out 0 ∧ W.out 2 = W.out 0 := by
  have h1 := start_inl W 1
  have h2 := start_inl W 2
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- A free curve of the first frame with an end on it meets the window. -/
theorem exists_mem_of_comp_first {q : Fin 4} {j : Fin X.arcs.loops}
    (hq : W.first.comp q = F.partData.free j) :
    ∃ t, F.complexDrawing.curve (F.partData.free j) t ∈ W.set :=
  ⟨W.first.par q, by
    rw [← hq, W.first.point]
    exact W.isCompact.isClosed.frontier_subset (W.port_mem q)⟩

include hAl hAc hBl hBc in
/-- **Free curves of the two frames with one range are closed arcs outside the window.** -/
theorem range_loop_iff (z : Fin (cut W).loops ⊕ (cut W).Through involutive_first)
    (z' : Fin (cut W).loops ⊕ (cut W).Through involutive_second) :
    (∃ l, z = Sum.inl l ∧ z' = Sum.inl l) ↔
      range (F.complexDrawing.curve (F.partData.free (hA.loop z))) =
        range (G.complexDrawing.curve (G.partData.free (hB.loop z'))) := by
  constructor
  · rintro ⟨l, rfl, rfl⟩
    rw [hAl, hBl]
    exact (range_partner W _).symm
  intro he
  rcases z with l | c <;> rcases z' with l' | c'
  · rw [hAl, hBl, range_partner] at he
    refine ⟨l, rfl, congrArg Sum.inl ((avoidEquiv W).symm.injective (Subtype.ext ?_)).symm⟩
    exact free_eq_of_range_eq F.partData he
  · obtain ⟨q, hq⟩ := exists_end c'
    obtain ⟨t, ht⟩ : W.port q ∈ range (F.complexDrawing.curve (F.partData.free
        (hA.loop (Sum.inl l)))) := he ▸ ⟨W.second.par q, by rw [hBc c' q hq, W.second.point]⟩
    rw [hAl] at ht
    exact absurd (ht.symm ▸ W.isCompact.isClosed.frontier_subset (W.port_mem q))
      (((avoidEquiv W).symm l).2 t)
  · obtain ⟨q, hq⟩ := exists_end c
    obtain ⟨t, ht⟩ := exists_mem_of_comp_first (W := W) (hAc c q hq).symm
    rw [hBl, range_partner] at he
    obtain ⟨u, hu⟩ := he.subset (mem_range_self t)
    exact absurd (hu.symm ▸ ht) (((avoidEquiv W).symm l').2 u)
  · obtain ⟨q, hq⟩ := exists_end c
    exact absurd he.symm (range_ne_of_port F.partData G.partData W.first (dartA X) W.second
      (dartB W) (isNextA W) (isNextB W) W.isCompact.isClosed W.port_mem W.port_injective
      involutive_first involutive_second rfl rfl out_pair (hAc c q hq).symm)

/-- A free curve meets no arc between darts of its drawing. -/
theorem inter_arc_eq_empty {Z : OrientedTangleDiagram []} (H : Knot.Frame Z.toCode)
    (j : Fin Z.arcs.loops) (d : Z.toCode.1.toRaw.Dart) :
    ¬ (range (H.complexDrawing.curve (H.partData.free j)) ∩ (fun θ => H.complexDrawing.curve
      (H.complexDrawing.comp d) (H.complexDrawing.par d + Z.toCode.2.toRaw.sgn d * θ)) ''
        Icc 0 (H.complexDrawing.len d)).Nonempty := by
  rintro ⟨x, ⟨t, ht⟩, θ, -, hθ⟩
  exact H.partData.comp_ne_free d j
    (H.partData.isSimple_free j t _ _ (hθ.trans ht.symm)).1

include hAl hAc in
/-- **A free curve of the first frame that meets an arc of the second** runs through the window,
to an end on the curve of the arc. -/
theorem inter_first_iff (z : Fin (cut W).loops ⊕ (cut W).Through involutive_first)
    (d : X.toCode.1.toRaw.Dart) :
    (∃ k q, z = Sum.inr k ∧ Quotient.mk _ (Sum.inl q) = k.1 ∧
        (curveSetoid (cut W).next_involutive (windowSeam_involutive involutive_second)).r
          (Sum.inl q) (Sum.inr d)) ↔
      (range (F.complexDrawing.curve (F.partData.free (hA.loop z))) ∩
        (fun θ => G.complexDrawing.curve (G.complexDrawing.comp (dartB W d))
          (G.complexDrawing.par (dartB W d) + Y.toCode.2.toRaw.sgn (dartB W d) * θ)) ''
          Icc 0 (G.complexDrawing.len (dartB W d))).Nonempty := by
  rcases z with l | k
  · refine iff_of_false (fun ⟨_, _, h, _⟩ => Sum.inl_ne_inr h) ?_
    rw [hAl, ← range_partner W]
    exact inter_arc_eq_empty G _ _
  refine Iff.trans ?_ (inter_image_nonempty_iff (dist := distA W) F.partData W.first (dartA X)
    W.second (dartB W) (isNextB W) W.isCompact.isClosed W.port_mem W.port_injective
    involutive_second (fun d => W.out_dart d.1 d.2) (fun d => W.point_dart d.1 d.2)
    (fun z θ hθ => by
      obtain ⟨θ₀, hθ₀, he, -⟩ := (exists_next W z).choose_spec.choose_spec.choose_spec.2.2.1 θ hθ
      exact ⟨θ₀, hθ₀, he⟩)
    (by decide) _ d).symm
  constructor
  · rintro ⟨k', q, hk, hq, hr⟩
    obtain rfl := Sum.inr_injective hk
    exact ⟨q, (hAc k q hq).symm, hr⟩
  · rintro ⟨q, hq, hr⟩
    obtain ⟨q₀, hq₀⟩ := exists_end k
    refine ⟨k, q, rfl, Eq.trans (Quotient.sound ?_) hq₀, hr⟩
    exact rel_of_free W.first (dartA X) (isNextA W) W.isCompact.isClosed W.port_mem
      W.port_injective involutive_first F.partData hq (hAc k q₀ hq₀).symm

include hBl hBc in
/-- **An arc of the first frame that meets a free curve of the second** is on the curve of an end
of that free curve. -/
theorem inter_second_iff (z : Fin (cut W).loops ⊕ (cut W).Through involutive_second)
    (d : X.toCode.1.toRaw.Dart) :
    (∃ k q, z = Sum.inr k ∧ Quotient.mk _ (Sum.inl q) = k.1 ∧
        (curveSetoid (cut W).next_involutive (windowSeam_involutive involutive_first)).r
          (Sum.inl q) (Sum.inr d)) ↔
      (range (G.complexDrawing.curve (G.partData.free (hB.loop z))) ∩
        (fun θ => F.complexDrawing.curve (F.complexDrawing.comp d)
          (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ)) ''
          Icc 0 (F.complexDrawing.len d)).Nonempty := by
  rcases z with l | k
  · refine iff_of_false (fun ⟨_, _, h, _⟩ => Sum.inl_ne_inr h) ?_
    rw [hBl, range_partner W]
    exact inter_arc_eq_empty F _ _
  refine Iff.trans ?_ (inter_image_nonempty_iff (dist := distB W) G.partData W.second (dartB W)
    W.first (dartA X) (isNextA W) W.isCompact.isClosed W.port_mem W.port_injective
    involutive_first (fun d => (W.out_dart d.1 d.2).symm) (fun d => (W.point_dart d.1 d.2).symm)
    (fun z θ hθ => (exists_next W z).choose_spec.choose_spec.choose_spec.2.2.2 θ hθ)
    (by decide) _ d).symm
  constructor
  · rintro ⟨k', q, hk, hq, hr⟩
    obtain rfl := Sum.inr_injective hk
    exact ⟨q, (hBc k q hq).symm, hr⟩
  · rintro ⟨q, hq, hr⟩
    obtain ⟨q₀, hq₀⟩ := exists_end k
    refine ⟨k, q, rfl, Eq.trans (Quotient.sound ?_) hq₀, hr⟩
    exact rel_of_free W.second (dartB W) (isNextB W) W.isCompact.isClosed W.port_mem
      W.port_injective involutive_second G.partData hq (hBc k q₀ hq₀).symm

end WindowCut

namespace OrientedTangleDiagram

open WindowCut

variable {X Y : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X.toCode Y.toCode}

/-- **A saddle is a movie of records.** -/
theorem exists_movie_of_isSaddleStep (hs : Knot.IsSaddleStep F G E s) :
    ∃ (m : Movie (X.ofFrame F) (Y.ofFrame G))
      (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (X.frameOfFrame F) J (Y.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ m.IsDeathFree := by
  obtain ⟨W, hover⟩ := exists_window_of_isSaddleStep hs
  obtain ⟨fA, hAx, hAt, hAl, hAc⟩ := exists_fits_first W
  obtain ⟨fB, hBx, hBt, hBl, hBc⟩ := exists_fits_second W hover
  let C := cut W
  have hA := SaddleCut.Fits.isRelabelling C _ (SaddleCut.isWindowTangle_flat C.enters) fA
  have hB := SaddleCut.Fits.isRelabelling C _ (SaddleCut.isWindowTangle_turnback C.enters) fB
  let F₁ := hA.symm.frame (X.frameOfFrame F)
  let G₁ := hB.symm.frame (Y.frameOfFrame G)
  have hmA : ∀ x : Fin X.numCrossings × ZMod 4, hA.mapDart (C.flatCrossing x.1, x.2) = x :=
    fun x => by
      refine Prod.ext ((congrArg fA.crossing (C.flatCrossing.symm_apply_apply x.1)).trans
        (congrFun (congrArg DFunLike.coe hAx) _)) ?_
      show x.2 + hA.turn (C.flatCrossing x.1) = x.2
      rw [show hA.turn (C.flatCrossing x.1) = 0 from
        (congrArg fA.turn (C.flatCrossing.symm_apply_apply x.1)).trans (congrFun hAt _), add_zero]
  have hmB : ∀ x : Fin X.numCrossings × ZMod 4,
      hB.mapDart (C.turnCrossing x.1, x.2) = dartB W x := fun x => by
    refine Prod.ext ((congrArg fB.crossing (C.turnCrossing.symm_apply_apply x.1)).trans (hBx _)) ?_
    show x.2 + hB.turn (C.turnCrossing x.1) = x.2 + W.turn x.1
    rw [show hB.turn (C.turnCrossing x.1) = W.turn x.1 from
      (congrArg fB.turn (C.turnCrossing.symm_apply_apply x.1)).trans (hBt _)]
  have hF : ∀ d, F₁.dartPoint d = F.dartPoint (hA.mapDart d) ∧
      F₁.dartDir d = F.dartDir (hA.mapDart d) ∧ F₁.strand d = F.strand (hA.mapDart d) := fun d => by
    conv => enter [1, 1, 2]; rw [← hA.mapDart_symm d]
    conv => enter [2, 1, 1, 2]; rw [← hA.mapDart_symm d]
    conv => enter [2, 2, 1, 2]; rw [← hA.mapDart_symm d]
    exact ⟨hA.symm.frame_dartPoint _ _, hA.symm.frame_dartDir _ _, hA.symm.frame_strand _ _⟩
  have hG : ∀ d, G₁.dartPoint d = G.dartPoint (hB.mapDart d) ∧
      G₁.dartDir d = G.dartDir (hB.mapDart d) ∧ G₁.strand d = G.strand (hB.mapDart d) := fun d => by
    conv => enter [1, 1, 2]; rw [← hB.mapDart_symm d]
    conv => enter [2, 1, 1, 2]; rw [← hB.mapDart_symm d]
    conv => enter [2, 2, 1, 2]; rw [← hB.mapDart_symm d]
    exact ⟨hB.symm.frame_dartPoint _ _, hB.symm.frame_dartDir _ _, hB.symm.frame_strand _ _⟩
  have hFl : ∀ z, Diagram.planeToComplex '' range (F₁.diagram (F₁.loop (C.flatLoop z))) =
      range (F.complexDrawing.curve (F.partData.free (fA.loop z))) := fun z => by
    have h' := hA.symm.frame_loop (X.frameOfFrame F) (fA.loop z)
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at h'
    exact (congrArg (fun j => Diagram.planeToComplex '' range (F.diagram j)) h').trans
      (range_diagram F _)
  have hGl : ∀ z, Diagram.planeToComplex '' range (G₁.diagram (G₁.loop (C.turnLoop z))) =
      range (G.complexDrawing.curve (G.partData.free (fB.loop z))) := fun z => by
    have h' := hB.symm.frame_loop (Y.frameOfFrame G) (fB.loop z)
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at h'
    exact (congrArg (fun j => Diagram.planeToComplex '' range (G.diagram j)) h').trans
      (range_diagram G _)
  have hptc : Injective Diagram.planeToComplex := Diagram.planeToComplex_injective
  have htrack : Knot.TracksStatic F₁ G₁ C.step.toKnot := by
    refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
    · obtain ⟨c, p⟩ := d
      obtain ⟨c', p'⟩ := d'
      obtain ⟨c, rfl⟩ := C.flatCrossing.surjective c
      obtain ⟨c', rfl⟩ := C.turnCrossing.surjective c'
      refine (C.step_dart (c, p) (c', p')).trans ?_
      rw [(hF _).1, (hF _).2.1, (hG _).1, (hG _).2.1, hmA (c, p), hmB (c', p')]
      exact eq_iff_sameRay W (c, p) (c', p')
    · obtain ⟨z, rfl⟩ := C.flatLoop.surjective j
      obtain ⟨z', rfl⟩ := C.turnLoop.surjective j'
      refine (C.step_loop z z').trans ((range_loop_iff hAl hAc hBl hBc z z').trans ?_)
      rw [← hFl, ← hGl]
      exact hptc.image_injective.eq_iff
    · obtain ⟨z, rfl⟩ := C.flatLoop.surjective j
      obtain ⟨c', p'⟩ := d'
      obtain ⟨c', rfl⟩ := C.turnCrossing.surjective c'
      refine (C.step_loopDart z (c', p')).trans ((inter_first_iff hAl hAc z (c', p')).trans ?_)
      rw [(hG _).2.2, hmB (c', p'), ← hFl]
      refine Iff.trans (Iff.of_eq (congrArg Set.Nonempty ?_))
        (image_nonempty (f := Diagram.planeToComplex))
      exact ((image_inter hptc).trans
        (congrArg₂ (fun s t : Set ℂ => s ∩ t) rfl (G.image_strand (dartB W (c', p'))))).symm
    · obtain ⟨c, p⟩ := d
      obtain ⟨c, rfl⟩ := C.flatCrossing.surjective c
      obtain ⟨z', rfl⟩ := C.turnLoop.surjective j'
      refine (C.step_dartLoop (c, p) z').trans ((inter_second_iff hBl hBc z' (c, p)).trans ?_)
      rw [(hF _).2.2, hmA (c, p), ← hGl]
      refine Iff.trans (Iff.of_eq (congrArg Set.Nonempty ?_))
        (image_nonempty (f := Diagram.planeToComplex))
      exact ((image_inter hptc).trans
        ((congrArg₂ (fun s t : Set ℂ => s ∩ t) (F.image_strand (c, p)) rfl).trans
          (inter_comm _ _))).symm
  have hsaddle : C.step.toKnot.IsRealizedBy F₁ G₁ E := by
    obtain ⟨a, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hγ, -⟩ := hs
    exact ⟨a, h, τ, γ, hτ0, hτ1, hout, hin, hlt, hγ, htrack⟩
  have hlast : (MovieStep.relabel _ _ _ hB).toKnot.IsRealizedBy G₁ (Y.frameOfFrame G)
      (Knot.LinkCobordism.cylinder G.link) := by
    refine hB.isRealizedBy_cylinder (fun d => ?_) (fun d => ?_) fun l => ?_
    · conv_rhs => rw [← hB.mapDart_symm d]
      exact (hB.symm.frame_comp _ _).symm
    · conv_rhs => rw [← hB.mapDart_symm d]
      exact (hB.symm.frame_par _ _).symm
    · conv_rhs => rw [← Equiv.symm_apply_apply (C.turnLoop.symm.trans fB.loop) l]
      exact (hB.symm.frame_loop (Y.frameOfFrame G) _).symm
  refine ⟨@Quiver.Path.cons _ movieQuiver _ _ _ (@Quiver.Path.cons _ movieQuiver _ _ _
      (@Quiver.Path.cons _ movieQuiver _ _ _ (Movie.nil _) (MovieStep.relabel _ _ _ hA.symm))
      C.step) (MovieStep.relabel _ _ _ hB),
    [⟨_, F₁⟩, ⟨_, G₁⟩], ?_⟩
  refine ⟨?_, (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
    ⟨[⟨_, F₁⟩], G₁, rfl, hB.symm.isPlaneRecord_frame (Y.isPlaneRecord_ofFrame G),
      (Movie.hasPlaneFrames_snoc_snoc _ _ _).2
        ⟨[], F₁, rfl, hA.symm.isPlaneRecord_frame (X.isPlaneRecord_ofFrame F),
          (Movie.hasPlaneFrames_single _).2 rfl⟩⟩,
      ⟨⟨trivial, fun h => nomatch h⟩, fun h => nomatch h⟩, fun h => nomatch h⟩
  refine (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[⟨_, F₁⟩], G₁, (Knot.LinkCobordism.cylinder F.link).stack E,
      Knot.LinkCobordism.cylinder G.link, rfl, ?_,
      Knot.MovieStep.isShownBy_of_isRealizedBy hlast,
      (Knot.LinkCobordism.isotopic_cylinder_stack E).comp
        (Knot.LinkCobordism.isotopic_stack_cylinder _)⟩
  exact (Knot.Movie.represents_snoc_snoc _ _ _ _ _ _ _).2
    ⟨[], F₁, Knot.LinkCobordism.cylinder F.link, E, rfl,
      (Knot.Movie.represents_single _ _ _ _ _).2 ⟨rfl, Knot.MovieStep.isShownBy_of_isRealizedBy
        (hA.symm.isRealizedBy_frame (X.frameOfFrame F))⟩,
      Knot.MovieStep.isShownBy_of_isRealizedBy hsaddle,
      (Knot.LinkCobordism.isotopic_cylinder_stack _).comp
        (Knot.LinkCobordism.isotopic_cylinder_stack _).symm⟩

end OrientedTangleDiagram

namespace IsPresentedByRecords

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {deaths : Prop}

/-- An elementary cobordism of a saddle is presented. -/
theorem of_isSaddleStep {s : Knot.MovieStep X Y} (hk : s.kind = .saddle)
    (h : Knot.IsSaddleStep F G E s) : IsPresentedByRecords F G E deaths := by
  refine of_kind hk (by unfold Knot.MovieStep.IsRealizedBy; rw [hk]; exact h)
    fun T U F₁ G₁ S t ht hr => ?_
  unfold Knot.MovieStep.IsRealizedBy at hr
  rw [ht] at hr
  obtain ⟨m, J, hm, hp, hd⟩ := OrientedTangleDiagram.exists_movie_of_isSaddleStep hr
  exact ⟨m, J, hm, hp, Or.inr hd⟩

end IsPresentedByRecords

end BarNatan

end
