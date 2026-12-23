/-
Elementary cobordisms of first moves between frames are movies of records.
-/
import Canon.Bridge.Proofs.BarNatan.Exist.KinkFrames
import Canon.Bridge.Proofs.BarNatan.Exist.MovedStep
import Canon.Bridge.Proofs.BarNatan.Exist.Presented
import Canon.Bridge.Proofs.Knot.Movie.RestOutside
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# First moves and movies of records

A Reidemeister step between frames of records that changes the number of crossings by one adds or
removes a kink, so it is presented by a movie of records: a relabelling to the composite with a
strand or a curl in a disk crossed by one strand, the first move in that disk, and a relabelling.

## Main results

* `BarNatan.OrientedTangleDiagram.exists_movie_of_kink`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Diagram

namespace BarNatan.OrientedTangleDiagram

variable (R : OrientedTangleDiagram []) {a : Bool}
  (D : OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings a) []) (b : Bool)

/-- A curl is put on the strand in the extra disk. -/
def curlAdd : MovieStep (R.lineRecord D) (R.curlRecord D b) :=
  .act D (.r1Inv b a) R.holePieces _ _ (R.isRegionGluing_lineRegion D) _ _
    (R.isRegionGluing_curlRegion D b)

/-- The curl in the extra disk is taken out. -/
def curlRemove : MovieStep (R.curlRecord D b) (R.lineRecord D) :=
  .act D (.r1 b a) R.holePieces _ _ (R.isRegionGluing_curlRegion D b) _ _
    (R.isRegionGluing_lineRegion D)

variable {T U : OrientedTangleDiagram []} {F : Knot.Frame T.toCode} {G : Knot.Frame U.toCode}
  {E : Knot.LinkCobordism F.link G.link}
  {s : Knot.MovieStep T.toCode U.toCode}

/-- Projections of one link, renumbered, have the same overcrossings. -/
private theorem isOver_iff_of_renumber {n m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    {D : PlaneDiagram n} {D' : PlaneDiagram m} (hD : D.IsProjectionOf L)
    (hD' : D'.IsProjectionOf L') (e : Fin n ≃ Fin m) (h : ∀ i t, L i t = L' (e i) t) (i : Fin n)
    (t : ℝ) : D.IsOver i t ↔ D'.IsOver (e i) t := by
  have hpt : ∀ i t, D i t = D' (e i) t := fun i t => by rw [hD.1, hD'.1, h]
  constructor <;> intro ho
  · obtain ⟨j, u, he, hne⟩ := D.isOver_crossing ho
    refine (hD'.2 (e i) (e j) t u (by rw [← hpt, ← hpt]; exact he)
      fun hs => hne ⟨e.injective hs.1, hs.2⟩).2 ?_
    rw [← h, ← h]
    exact (hD.2 i j t u he hne).1 ho
  · obtain ⟨j, u, he, hne⟩ := D'.isOver_crossing ho
    have h1 := (hD'.2 (e i) j t u he hne).1 ho
    rw [← e.apply_symm_apply j, ← h, ← h] at h1
    refine (hD.2 i (e.symm j) t u ?_ fun hs => hne ?_).2 h1
    · rw [hpt, hpt, e.apply_symm_apply]; exact he
    · exact ⟨by rw [hs.1, e.apply_symm_apply], hs.2⟩

/-- **A first move is a movie of records**: a Reidemeister step that changes the number of
crossings by one. -/
theorem exists_movie_of_kink (hs : Knot.IsReidemeisterStep F G E s)
    (hn : U.numCrossings = T.numCrossings + 1 ∨ T.numCrossings = U.numCrossings + 1) :
    ∃ (m : Movie (T.ofFrame F) (U.ofFrame G))
      (J : List (Σ Z : Σ P : PD, P.Orientation, Knot.Frame Z)),
      Knot.Movie.Represents m.toKnot (T.frameOfFrame F) J (U.frameOfFrame G) E ∧
        m.HasPlaneFrames J ∧ m.IsDeathFree := by
  obtain ⟨Φ, e, D, c, rad, t₀, htr, hD, h0, h1, hreg, hfix, hmove, -⟩ := hs
  have hDG : ∀ i t, D i t = G.diagram (e i) t := fun i t => by
    rw [hD.1, G.isProjectionOf.1, htr.2.2.1]
  have hDo : ∀ i t, D.IsOver i t ↔ G.diagram.IsOver (e i) t :=
    isOver_iff_of_renumber hD G.isProjectionOf e htr.2.2.1
  have hcr : D.crossings = G.diagram.crossings := PlaneDiagram.crossings_eq_of_equiv e hDG
  have hX : T.numCrossings = F.diagram.crossingNumber := F.isMarking.numCrossings_eq
  have hY : U.numCrossings = D.crossingNumber := by
    rw [PlaneDiagram.crossingNumber, hcr]
    exact G.isMarking.numCrossings_eq
  have hK : IsClosed (Metric.closedBall c rad) := Metric.isClosed_closedBall
  rcases hmove with ⟨i₀, a₀, b₀, u₀, v₀, hk | hk⟩ |
    ⟨i, j, a, b, a', b', p, q, hk | hk⟩ |
    ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hk⟩
  rotate_left 2
  · have := hk.crossingNumber_eq; omega
  · have := hk.crossingNumber_eq; omega
  · have := hk.crossingNumber_eq; omega
  · -- a kink is added
    obtain ⟨a, b, C, er, r, πA, π, h₁, h₂, hkeep, hloops, hstrand⟩ :=
      exists_curlCut F G (Equiv.refl _) e (fun _ _ => rfl) (fun _ _ => Iff.rfl) hDG hDo hk
    refine Exists.imp (fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2 fun h => nomatch h⟩)
      (exists_movie_of_three h₁ h₂ ((T.ofFrame F).curlAdd C b) ?_)
    show Knot.IsReidemeisterStep (h₁.symm.frame (T.frameOfFrame F))
      (h₂.symm.frame (U.frameOfFrame G)) E ((T.ofFrame F).curlAdd C b).toKnot
    refine ⟨Φ, e, D, c, rad, t₀, htr, hD, h0, h1, hreg, hfix,
      .inl ⟨i₀, a₀, b₀, u₀, v₀, .inl hk⟩, fun d d' => ?_, fun l l' => ?_, fun l d' => ?_,
      fun d l' => ?_⟩
    · obtain ⟨cc, p⟩ := d
      obtain ⟨cc', q⟩ := d'
      obtain ⟨j, rfl⟩ := ((T.ofFrame F).lineCrossing C).surjective cc
      obtain ⟨i, rfl⟩ := ((T.ofFrame F).curlCrossing C b).surjective cc'
      refine ((T.ofFrame F).actDart_line_curl C b j p i q).trans ?_
      rw [← h₁.mapDart_symm ((T.ofFrame F).lineCrossing C j, p),
        ← h₂.mapDart_symm ((T.ofFrame F).curlCrossing C b i, q)]
      refine Iff.trans ?_ (h₁.symm.carriesDart_frame_iff h₂.symm Φ e _ _).symm
      have hm₁ : h₁.mapDart ((T.ofFrame F).lineCrossing C j, p) = (j, p) :=
        Prod.ext (((T.ofFrame F).lineCrossing C).symm_apply_apply j) (add_zero _)
      have hm₂ : h₂.mapDart ((T.ofFrame F).curlCrossing C b i, q) = (er i, q + r i) :=
        Prod.ext (congrArg er (((T.ofFrame F).curlCrossing C b).symm_apply_apply i))
          (congrArg (fun z => q + r z) (((T.ofFrame F).curlCrossing C b).symm_apply_apply i))
      rw [hm₁, hm₂]
      have hd : F.dartPoint (X := T.toCode) (j, p) ∉ Metric.closedBall c rad := fun hx =>
        hk.notMem_crossings_of_mem_closedBall hx (F.isMarking.mem_crossings _)
      refine Iff.trans ?_ (htr.carriesDart_iff_of_notMem hfix hd hK _).symm
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨(hkeep j q).1, (hkeep j q).2.1, (hkeep j q).2.2⟩
      · intro h
        obtain ⟨w, -, huniq⟩ := htr.existsUnique_dart_of_notMem hfix hd
        have he : ((er i, q + r i) : U.toCode.1.Dart) = (er j.succ, p + r j.succ) :=
          (huniq _ h).trans
            (huniq _ ⟨(hkeep j p).1, (hkeep j p).2.1, (hkeep j p).2.2⟩).symm
        obtain rfl : i = j.succ := er.injective (congrArg Prod.fst he)
        exact ⟨rfl, add_right_cancel (congrArg Prod.snd he)⟩
    · obtain ⟨z, rfl⟩ := ((T.ofFrame F).lineLoop C).surjective l
      obtain ⟨l', rfl⟩ := ((T.ofFrame F).curlLoop C b).surjective l'
      refine ((T.ofFrame F).actLoop_line_curl C b z l').trans ?_
      show _ ↔ (G.loop (π (((T.ofFrame F).curlLoop C b).symm
          ((T.ofFrame F).curlLoop C b l'))) : Fin G.n) =
        e (F.loop (πA (((T.ofFrame F).lineLoop C).symm ((T.ofFrame F).lineLoop C z))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hloops]
      refine ⟨fun hz => by rw [hz]; rfl, fun hz => ?_⟩
      exact (πA.injective (F.loop.injective (Subtype.ext (e.injective hz)))).symm
    · obtain ⟨z, rfl⟩ := ((T.ofFrame F).lineLoop C).surjective l
      obtain ⟨cc', q⟩ := d'
      obtain ⟨i, rfl⟩ := ((T.ofFrame F).curlCrossing C b).surjective cc'
      refine (hstrand z i q).trans ?_
      have hm₂ : h₂.mapDart ((T.ofFrame F).curlCrossing C b i, q) = (er i, q + r i) :=
        Prod.ext (congrArg er (((T.ofFrame F).curlCrossing C b).symm_apply_apply i))
          (congrArg (fun z => q + r z) (((T.ofFrame F).curlCrossing C b).symm_apply_apply i))
      rw [← h₂.mapDart_symm ((T.ofFrame F).curlCrossing C b i, q), h₂.symm.frame_comp, hm₂]
      show _ ↔ G.comp (er i, q + r i) =
        e (F.loop (πA (((T.ofFrame F).lineLoop C).symm ((T.ofFrame F).lineLoop C z))))
      rw [Equiv.symm_apply_apply]
      rfl
    · refine iff_of_false ((T.ofFrame F).not_loopOnStrand_curl C b true l' d) fun h => ?_
      obtain ⟨l, rfl⟩ := ((T.ofFrame F).curlLoop C b).surjective l'
      change (G.loop (π (((T.ofFrame F).curlLoop C b).symm
          ((T.ofFrame F).curlLoop C b l))) : Fin G.n) = _ at h
      rw [Equiv.symm_apply_apply, hloops] at h
      exact (F.loop _).2 _ ((e.injective h).symm ▸ F.isMarking.mem_crossings _)
  · -- a kink is removed
    obtain ⟨a, b, C, er, r, πA, π, h₁, h₂, hkeep, hloops, hstrand⟩ :=
      exists_curlCut G F e (Equiv.refl _) hDG hDo (fun _ _ => rfl) (fun _ _ => Iff.rfl) hk
    refine Exists.imp (fun _ => Exists.imp fun _ h => ⟨h.1, h.2.1, h.2.2 fun h => nomatch h⟩)
      (exists_movie_of_three h₂ h₁ ((U.ofFrame G).curlRemove C b) ?_)
    show Knot.IsReidemeisterStep (h₂.symm.frame (T.frameOfFrame F))
      (h₁.symm.frame (U.frameOfFrame G)) E ((U.ofFrame G).curlRemove C b).toKnot
    refine ⟨Φ, e, D, c, rad, t₀, htr, hD, h0, h1, hreg, hfix,
      .inl ⟨i₀, a₀, b₀, u₀, v₀, .inr hk⟩, fun d d' => ?_, fun l l' => ?_, fun l d' => ?_,
      fun d l' => ?_⟩
    · obtain ⟨cc, q⟩ := d
      obtain ⟨cc', p⟩ := d'
      obtain ⟨j, rfl⟩ := ((U.ofFrame G).lineCrossing C).surjective cc'
      obtain ⟨i, rfl⟩ := ((U.ofFrame G).curlCrossing C b).surjective cc
      refine ((U.ofFrame G).actDart_curl_line C b j p i q).trans ?_
      rw [← h₂.mapDart_symm ((U.ofFrame G).curlCrossing C b i, q),
        ← h₁.mapDart_symm ((U.ofFrame G).lineCrossing C j, p)]
      refine Iff.trans ?_ (h₂.symm.carriesDart_frame_iff h₁.symm Φ e _ _).symm
      have hm₁ : h₁.mapDart ((U.ofFrame G).lineCrossing C j, p) = (j, p) :=
        Prod.ext (((U.ofFrame G).lineCrossing C).symm_apply_apply j) (add_zero _)
      have hm₂ : h₂.mapDart ((U.ofFrame G).curlCrossing C b i, q) = (er i, q + r i) :=
        Prod.ext (congrArg er (((U.ofFrame G).curlCrossing C b).symm_apply_apply i))
          (congrArg (fun z => q + r z) (((U.ofFrame G).curlCrossing C b).symm_apply_apply i))
      rw [hm₁, hm₂]
      have hd' : ∀ z : U.toCode.1.Dart, G.dartPoint z ∉ Metric.closedBall c rad := fun z hx =>
        hk.notMem_crossings_of_mem_closedBall hx (hcr ▸ G.isMarking.mem_crossings z)
      constructor
      · rintro ⟨rfl, rfl⟩
        have hpt : F.dartPoint (X := T.toCode) (er j.succ, q + r j.succ) =
            G.dartPoint (X := U.toCode) (j, q) := (hkeep j q).1
        exact (htr.carriesDart_iff_of_notMem hfix (hpt ▸ hd' _) hK _).2
          ⟨hpt.symm, (hkeep j q).2.1.symm, (hkeep j q).2.2.symm⟩
      · intro hc
        have hpt := htr.dartPoint_eq_of_carriesDart hfix hK hc (.inr (hd' (j, p)))
        have hcross : er i = er j.succ := F.isMarking.fst_eq_of_apply_eq
          (d := ((er i, q + r i) : T.toCode.1.Dart)) (e := (er j.succ, p + r j.succ))
          (hpt.symm.trans (hkeep j p).1.symm)
        obtain rfl : i = j.succ := er.injective hcross
        refine ⟨rfl, ?_⟩
        have hd : F.dartPoint (X := T.toCode) (er j.succ, q + r j.succ) ∉
            Metric.closedBall c rad := hpt ▸ hd' _
        obtain ⟨w, -, huniq⟩ := htr.existsUnique_dart_of_notMem hfix hd
        have he : ((j, p) : U.toCode.1.Dart) = (j, q) :=
          (huniq _ ((htr.carriesDart_iff_of_notMem hfix hd hK _).1 hc)).trans
            (huniq _ ⟨(hkeep j q).1.symm, (hkeep j q).2.1.symm, (hkeep j q).2.2.symm⟩).symm
        exact (congrArg Prod.snd he).symm
    · obtain ⟨z, rfl⟩ := ((U.ofFrame G).lineLoop C).surjective l'
      obtain ⟨m, rfl⟩ := ((U.ofFrame G).curlLoop C b).surjective l
      refine ((U.ofFrame G).actLoop_curl_line C b z m).trans ?_
      show _ ↔ (G.loop (πA (((U.ofFrame G).lineLoop C).symm ((U.ofFrame G).lineLoop C z)))).1 =
        e (F.loop (π (((U.ofFrame G).curlLoop C b).symm ((U.ofFrame G).curlLoop C b m))))
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hloops]
      show _ ↔ _ = e (e.symm _)
      rw [Equiv.apply_symm_apply]
      exact ⟨fun hz => by rw [hz], fun hz =>
        πA.injective (G.loop.injective (Subtype.ext hz))⟩
    · refine iff_of_false ((U.ofFrame G).not_loopOnStrand_curl C b true l d') fun h => ?_
      obtain ⟨m, rfl⟩ := ((U.ofFrame G).curlLoop C b).surjective l
      change _ = e (F.loop (π (((U.ofFrame G).curlLoop C b).symm
          ((U.ofFrame G).curlLoop C b m))) : Fin F.n) at h
      rw [Equiv.symm_apply_apply, hloops] at h
      have h' := h.trans (e.apply_symm_apply _)
      exact (G.loop _).2 _ (h' ▸ G.isMarking.mem_crossings _)
    · obtain ⟨z, rfl⟩ := ((U.ofFrame G).lineLoop C).surjective l'
      obtain ⟨cc, q⟩ := d
      obtain ⟨i, rfl⟩ := ((U.ofFrame G).curlCrossing C b).surjective cc
      refine (hstrand z i q).trans ?_
      have hm₂ : h₂.mapDart ((U.ofFrame G).curlCrossing C b i, q) = (er i, q + r i) :=
        Prod.ext (congrArg er (((U.ofFrame G).curlCrossing C b).symm_apply_apply i))
          (congrArg (fun z => q + r z) (((U.ofFrame G).curlCrossing C b).symm_apply_apply i))
      rw [← h₂.mapDart_symm ((U.ofFrame G).curlCrossing C b i, q), h₂.symm.frame_comp, hm₂]
      show F.comp (er i, q + r i) = e.symm (G.loop (πA z)).1 ↔
        (G.loop (πA (((U.ofFrame G).lineLoop C).symm ((U.ofFrame G).lineLoop C z)))).1 =
          e (F.comp (er i, q + r i))
      rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply, eq_comm]

end BarNatan.OrientedTangleDiagram

end
