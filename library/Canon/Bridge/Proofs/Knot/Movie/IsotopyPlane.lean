/-
The isotopy of the plane under an isotopy step between frames.
-/
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.Marking
import Canon.Lemmas.Diagram.TrackedIsotopy

/-!
# The isotopy of the plane under an isotopy step

An isotopy step between two frames carries the diagram of the first to that of the second by an
orientation preserving map of the plane, component to component and dart to dart, a slot to the
same slot of the image crossing.

## Main results

* `Knot.IsIsotopyStep.exists_planeMap`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Diagram

namespace Knot

namespace Frame

variable {X : Σ P : PD, P.Orientation} (F : Frame X)

/-- A dart and the next one are at different parameters of the diagram. -/
theorem not_sameParam_par_rot (d : X.1.Dart) :
    ¬ SameParam (F.comp d) (F.comp (X.1.rot d)) (F.par d) (F.par (X.1.rot d)) := by
  obtain ⟨A, -, -, hc, hp⟩ := F.isMarking.toRaw.exists_complexDrawing
  have h := A.not_sameParam_rot d
  rw [hc, hp] at h
  exact h

/-- Only a dart and the next one lie over the point of their crossing. -/
theorem sameParam_or_of_diagram_eq (d : X.1.Dart) {i : Fin F.n} {s : ℝ}
    (h : F.diagram (F.comp d) (F.par d) = F.diagram i s) :
    SameParam (F.comp d) i (F.par d) s ∨
      SameParam (F.comp (X.1.rot d)) i (F.par (X.1.rot d)) s := by
  obtain ⟨A, hA, -, hc, hp⟩ := F.isMarking.toRaw.exists_complexDrawing
  have h' := A.sameParam_of_curve_eq d i s (by
    rw [hA, hA, hc, hp]
    exact congrArg _ h.symm)
  rw [hc, hp] at h'
  exact h'.imp SameParam.symm SameParam.symm

/-- The dart that is over is the higher of a dart and the next one, in the parameters of the
diagram. -/
theorem height_par_lt_iff (d : X.1.Dart) :
    F.link (F.comp (X.1.rot d)) (F.par (X.1.rot d)) 2 < F.link (F.comp d) (F.par d) 2 ↔
      X.1.isOver d = true := by
  rw [← F.height_dartParam_lt_iff d]
  simp [dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')]

/-- The dart that is under is the lower of a dart and the next one. -/
theorem height_lt_par_rot_iff (d : X.1.Dart) :
    F.link (F.comp d) (F.par d) 2 < F.link (F.comp (X.1.rot d)) (F.par (X.1.rot d)) 2 ↔
      X.1.isOver d = false := by
  rw [Bool.eq_false_iff, ne_eq, ← F.height_par_lt_iff, not_lt]
  refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun he => F.not_sameParam_par_rot d ?_⟩
  refine F.link.injective (eq_of_vertProj_eq_of_height_eq ?_ he)
  rw [← F.isProjectionOf.1, ← F.isProjectionOf.1]
  exact coordPairL_injective
    ((F.crossingPoint_toDrawing d).symm.trans (F.crossingPoint_toDrawing (X.1.rot d)))

end Frame

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}

/-- **An isotopy step is carried by a map of the plane.** -/
theorem IsIsotopyStep.exists_planeMap {s : MovieStep X Y} (hs : IsIsotopyStep F G E s) :
    ∃ (M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2)) (e : Fin F.n ≃ Fin G.n)
      (ψ : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2))
      (φ : Fin F.n → ℝ → ℝ),
      (∀ x, 0 < planeDet (fderiv ℝ ψ x (EuclideanSpace.single 0 1))
        (fderiv ℝ ψ x (EuclideanSpace.single 1 1))) ∧
      (∀ i, IsCircleReparam (φ i)) ∧
      (∀ i t, ψ (F.diagram i t) = G.diagram (e i) (φ i t)) ∧
      (∀ x, G.comp (Y.1.slotDart Y.2 (Prod.map M.crossing id x)) =
          e (F.comp (X.1.slotDart X.2 x)) ∧
        SameParam (G.comp (Y.1.slotDart Y.2 (Prod.map M.crossing id x)))
          (e (F.comp (X.1.slotDart X.2 x)))
          (G.par (Y.1.slotDart Y.2 (Prod.map M.crossing id x)))
          (φ (F.comp (X.1.slotDart X.2 x)) (F.par (X.1.slotDart X.2 x)))) ∧
      (∀ j, (G.loop (M.circle j) : Fin G.n) = e (F.loop j)) ∧
      (∀ x x', s.dart (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 x') ↔
        x' = Prod.map M.crossing id x) ∧
      (∀ j j', s.loop j j' ↔ M.circle j = j') ∧ (∀ j d', ¬ s.loopDart j d') ∧
        ∀ d j', ¬ s.dartLoop d j' := by
  obtain ⟨Φ, e, htr, hgen, hdart, hloop, hloopDart, hdartLoop⟩ := hs
  obtain ⟨W, hWc, hW₀, hWf⟩ := htr.exists_drawingPath hgen
  obtain ⟨V', hV', hV''⟩ := htr.exists_drawing_final (W 1)
  obtain ⟨M, hMs, hMf⟩ := V'.exists_isMatched G.toDrawing
  have hM : ∀ c, G.toDrawing.crossingPoint (M.crossing c) = (W 1).crossingPoint c := fun c => by
    rw [← hV' c]
    exact congrArg (fun q => G.link.toPeriodOne.shadow q.1 q.2) (hMs c true)
  have hloop' : ∀ j : Fin X.1.loops, (G.loop (M.circle j) : Fin G.n) = e (F.loop j) := fun j =>
    (hMf j).trans ((hV'' j).trans (congrArg e (hWf 1 j)))
  -- the diagrams along the family and their crossings
  let D : ℝ → PlaneDiagram F.n := fun τ =>
    (hgen (projIcc (0 : ℝ) 1 zero_le_one τ) (projIcc (0 : ℝ) 1 zero_le_one τ).2).choose
  have hD : ∀ τ ∈ Icc (0 : ℝ) 1, (D τ).IsProjectionOf (Φ τ) := fun τ hτ => by
    have h := (hgen (projIcc (0 : ℝ) 1 zero_le_one τ)
      (projIcc (0 : ℝ) 1 zero_le_one τ).2).choose_spec
    have hproj : ((projIcc (0 : ℝ) 1 zero_le_one τ : Icc (0 : ℝ) 1) : ℝ) = τ := by
      rw [projIcc_of_mem zero_le_one hτ]
    change (D τ).IsProjectionOf _ at h
    rwa [hproj] at h
  have hD₀ : ∀ i t, D 0 i t = F.diagram i t := fun i t => by
    rw [(hD 0 (left_mem_Icc.2 zero_le_one)).1, F.isProjectionOf.1, htr.2.1]
  have hD₁ : ∀ i t, D 1 i t = G.diagram (e i) t := fun i t => by
    rw [(hD 1 (right_mem_Icc.2 zero_le_one)).1, G.isProjectionOf.1, htr.2.2.1]
  let q : ℝ → Fin X.1.numCrossings → EuclideanSpace ℝ (Fin 2) := fun τ c =>
    !₂[((W τ).crossingPoint c).1, ((W τ).crossingPoint c).2]
  have hqc : ∀ τ c, coordPairL (q τ c) = (W τ).crossingPoint c := fun τ c => by
    simp only [q, coordPairL_apply]
    exact Prod.ext rfl rfl
  obtain ⟨φ, hφ, hiso, hover⟩ := exists_trackedIsotopy_of_family Φ htr.1 zero_le_one D hD q
    (fun c => by
      refine Continuous.continuousOn ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
      fin_cases k
      · exact continuous_fst.comp (hWc c)
      · exact continuous_snd.comp (hWc c))
    (fun τ _ c c' h => (W τ).crossingPoint_injective (by rw [← hqc, ← hqc, h]))
    (fun τ hτ i j s t hst hne => by
      rw [(hD τ hτ).1, (hD τ hτ).1] at hst
      obtain ⟨c, hc⟩ := IsTrace.exists_crossingPoint_eq (W := W) hτ hst hne
      refine ⟨c, coordPairL_injective ?_⟩
      refine (hqc τ c).trans (hc.trans ?_)
      rw [(hD τ hτ).1]
      simp [vertProj])
    (fun τ hτ c => by
      have hproj : ((projIcc (0 : ℝ) 1 zero_le_one τ : Icc (0 : ℝ) 1) : ℝ) = τ := by
        rw [projIcc_of_mem zero_le_one hτ]
      suffices key : ∀ σ : ℝ, σ = τ → ∀ V : (X.1.toLinkDiagram X.2).Drawing (Φ σ).toPeriodOne,
          ∃ i j s t, D τ i s = D τ j t ∧ ¬ SameParam i j s t ∧
            V.crossingPoint c = coordPairL (D τ i s) by
        obtain ⟨i, j, s, t, h1, h2, h3⟩ := key _ hproj (W τ)
        exact ⟨i, j, s, t, h1, h2, coordPairL_injective ((hqc τ c).trans h3)⟩
      rintro σ rfl V
      have hs : ∀ b, (Φ σ).toPeriodOne.shadow (V.strand (c, b)).1 (V.strand (c, b)).2 =
          coordPairL (D σ (V.strand (c, b)).1 (2 * π * (V.strand (c, b)).2)) := fun b =>
        shadow_toPeriodOne (hD σ hτ) _ _
      refine ⟨_, _, 2 * π * (V.strand (c, true)).2, 2 * π * (V.strand (c, false)).2,
        coordPairL_injective ((hs true).symm.trans ((V.meets c).trans (hs false))), fun h => ?_,
        hs true⟩
      obtain ⟨hi, k, hk⟩ := sameParam_two_pi_mul_iff_add.1 h
      exact Bool.false_ne_true (congrArg Prod.snd (V.isCrossingList.eq_of_sameParam (c, true)
        (c, false) ⟨hi, -k, by push_cast; linarith⟩)).symm)
  obtain ⟨-, -, Ψ, hΨ, hΨ0, hΨ1⟩ := hiso
  let φ' : Fin F.n → ℝ → ℝ := fun i => invFun (φ i)
  have hψD : ∀ i t, Ψ 1 (F.diagram i t) = G.diagram (e i) (φ' i t) := fun i t => by
    have h : Ψ 1 (D 0 i (φ i (φ' i t))) = D 1 i (φ' i t) := congrFun hΨ1 (.inl (i, φ' i t))
    rwa [hD₁, (hφ i).apply_invFun, hD₀] at h
  have hψc : ∀ c, coordPairL (Ψ 1 (q 0 c)) = G.toDrawing.crossingPoint (M.crossing c) := fun c => by
    rw [show Ψ 1 (q 0 c) = q 1 c from congrFun hΨ1 (.inr c)]
    exact (hqc 1 c).trans (hM c).symm
  have hz : ∀ {i j : Fin F.n} {s t : ℝ}, F.diagram i s = F.diagram j t → ¬ SameParam i j s t →
      (F.link j t 2 < F.link i s 2 ↔
        G.link (e j) (φ' j t) 2 < G.link (e i) (φ' i s) 2) := fun {i j s t} hst hne => by
    have hne' : ¬ SameParam i j (φ' i s) (φ' j t) :=
      fun h => hne ((sameParam_reparam_iff fun k => (hφ k).invFun).1 h)
    have hst' : D 1 i (φ' i s) = D 1 j (φ' j t) := by
      rw [hD₁, hD₁, ← hψD, ← hψD, hst]
    have h0 := (hD 0 (left_mem_Icc.2 zero_le_one)).2 i j s t (by rw [hD₀, hD₀, hst]) hne
    have h1 := (hD 1 (right_mem_Icc.2 zero_le_one)).2 i j _ _ hst' hne'
    rw [htr.2.1] at h0
    rw [htr.2.2.1, htr.2.2.1, hover, (hφ i).apply_invFun] at h1
    exact h0.symm.trans h1
  refine ⟨M, e, Ψ 1, φ', planeDet_fderiv_isotopy_pos Ψ hΨ hΨ0 1, fun i => (hφ i).invFun, hψD,
    fun x => ?_, hloop', fun x x' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · have hc := htr.carriesDart_slot hgen hWc hW₀ hM x
    have hov := htr.isOver_eq_of_carriesDart hc
    obtain ⟨h₁, h₂, -⟩ := hc
    set d := X.1.slotDart X.2 x with hd
    set d' := Y.1.slotDart Y.2 (Prod.map M.crossing id x) with hd'
    refine ⟨h₁, ?_⟩
    have hFd : F.diagram (F.comp d) (F.par d) = q 0 x.1 := coordPairL_injective (by
      exact ((hqc 0 x.1).trans ((hW₀ x.1).trans (F.crossingPoint_toDrawing d))).symm)
    have hFrot : F.diagram (F.comp d) (F.par d) =
        F.diagram (F.comp (X.1.rot d)) (F.par (X.1.rot d)) := coordPairL_injective
      ((F.crossingPoint_toDrawing d).symm.trans (F.crossingPoint_toDrawing (X.1.rot d)))
    have hGd : G.diagram (G.comp d') (G.par d') =
        G.diagram (e (F.comp d)) (φ' (F.comp d) (F.par d)) := coordPairL_injective (by
      rw [← hψD, hFd]
      exact ((hψc x.1).trans (G.crossingPoint_toDrawing d')).symm)
    have hGrot : G.diagram (G.comp d') (G.par d') =
        G.diagram (G.comp (Y.1.rot d')) (G.par (Y.1.rot d')) := coordPairL_injective
      ((G.crossingPoint_toDrawing d').symm.trans (G.crossingPoint_toDrawing (Y.1.rot d')))
    have hnF := F.not_sameParam_par_rot d
    have hnG := G.not_sameParam_par_rot d'
    have hn' : ¬ SameParam (e (F.comp d)) (e (F.comp (X.1.rot d)))
        (φ' (F.comp d) (F.par d)) (φ' (F.comp (X.1.rot d)) (F.par (X.1.rot d))) := fun h =>
      hnF ((sameParam_reparam_iff fun k => (hφ k).invFun).1 ⟨e.injective h.1, h.2⟩)
    rcases G.sameParam_or_of_diagram_eq d' hGd with h | h
    · exact h
    exfalso
    have h' : SameParam (G.comp d') (e (F.comp (X.1.rot d))) (G.par d')
        (φ' (F.comp (X.1.rot d)) (F.par (X.1.rot d))) := by
      rcases G.sameParam_or_of_diagram_eq d'
        (hGd.trans ((hψD _ _).symm.trans ((congrArg _ hFrot).trans (hψD _ _)))) with h' | h'
      · exact h'
      · exact absurd (h.symm.trans h') hn'
    have key := hz hFrot hnF
    have hp : ∀ {i j : Fin G.n} {a b : ℝ}, SameParam i j a b → G.link j b = G.link i a := by
      rintro i j a b ⟨rfl, k, hk⟩
      exact (G.link.apply_eq_of_angle_eq i (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2
        ⟨k, by linear_combination hk⟩)).symm
    rw [hp h', hp h, F.height_par_lt_iff,
      G.height_lt_par_rot_iff, hov] at key
    cases ho : X.1.isOver d <;> simp [ho] at key
  · rw [hdart]
    exact ⟨fun hc => htr.eq_slot_of_carriesDart hWc hW₀ hM hc,
      fun hx => hx ▸ htr.carriesDart_slot hgen hWc hW₀ hM x⟩
  · rw [hloop, ← hloop']
    exact ⟨fun he => (G.loop.injective (Subtype.ext he)).symm, fun he => by rw [he]⟩
  · rw [hloopDart, ← hloop']
    intro he
    exact (G.toDrawing.freeCircle (M.circle j)).2 (d'.1, Y.1.isOver d') ((G.strand_fst d').trans he)
  · rw [hdartLoop]
    intro he
    exact (F.toDrawing.freeCircle _).2 (d.1, X.1.isOver d)
      ((F.strand_fst d).trans (e.injective
        (he.symm.trans ((congrArg (fun j => (G.loop j : Fin G.n))
          (M.circle.apply_symm_apply j').symm).trans (hloop' _)))))

end Knot
