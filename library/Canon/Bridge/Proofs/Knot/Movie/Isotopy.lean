import Canon.Bridge.Proofs.Knot.Movie.DrawnCrossings
import Canon.Bridge.Proofs.Knot.Movie.Family
import Canon.Bridge.Proofs.Knot.Movie.MeetingPath
import Canon.Other.Proofs.Lemmas.Knot.Drawing.Reparam

/-!
# An isotopy step is a relabelling along an isotopy of the plane

An isotopy step between two frames gives a relabelling of the translated codes, along which the
trace in the slab changes the drawings by an isotopy of the plane only.  The four relations of the
step are those of the relabelling: a slot goes to the same slot of the image crossing, a free loop
to the image free circle, and nothing else is related.

## Main results

* `Knot.IsIsotopyStep.exists_relabelling`.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Diagram

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link}
      {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
      {e : Fin F.n ≃ Fin G.n}

/-- Parameters that are equal as angles give the same point of a component. -/
theorem Link.apply_eq_of_angle_eq {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) {a b : ℝ}
    (h : (a : Real.Angle) = b) : L i a = L i b := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
  rw [show a = b + (k : ℝ) * (2 * π) by linarith]
  exact (L.periodic i).int_mul k b

/-- The vertical projections of two points agree exactly when their first two coordinates do. -/
theorem vertProj_eq_iff {x y : EuclideanSpace ℝ (Fin 3)} : vertProj x = vertProj y ↔ (x 0, x 1) =
    (y 0, y 1) := by
  constructor
  · intro h
    refine Prod.ext ?_ ?_
    · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    · simpa [vertProj] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  · intro h
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 h
    ext k
    fin_cases k <;> simp_all [vertProj]

/-- A slot is decided by its side and its direction. -/
theorem slot_eq_of_out_of_isOver {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}
    {x : Fin P.numCrossings × Fin 4} {x' : Fin P'.numCrossings × Fin 4}
    (hpos : P'.isPositiveAt o' x'.1 = P.isPositiveAt o x.1)
    (hout : o'.out (P'.slotDart o' x') = o.out (P.slotDart o x))
    (hover : P'.isOver (P'.slotDart o' x') = P.isOver (P.slotDart o x)) : x'.2 = x.2 := by
  rw [PD.out_slotDart, PD.out_slotDart, hpos] at hout
  rw [PD.isOver_slotDart, PD.isOver_slotDart] at hover
  have key : ∀ (u w : Fin 4) (p : Bool),
      ![false, p, true, !p] u = ![false, p, true, !p] w →
      decide (u = 1 ∨ u = 3) = decide (w = 1 ∨ w = 3) → u = w := by decide
  exact key _ _ _ hout hover

namespace IsTrace

variable (h : IsTrace F G E Φ e)
include h

/-- A family of links with diagrams gives a moving link in general position. -/
theorem isGeneric_curveFamily
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) (τ : ℝ)
    (hτ : τ ∈ Icc (0 : ℝ) 1) : (h.curveFamily.link hτ).IsGeneric := by
  rw [h.link_curveFamily hτ]
  exact exists_isProjectionOf_iff_isGeneric.1 (hgen τ hτ)

/-- Along a family of links with diagrams the drawing of the first frame moves continuously. -/
theorem exists_drawingPath
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t)) :
    ∃ W : ∀ τ : ℝ,
      (X.1.toLinkDiagram X.2).Drawing (Φ (projIcc (0 : ℝ) 1 zero_le_one τ)).toPeriodOne,
      (∀ c, Continuous fun τ => (W τ).crossingPoint c) ∧
      (∀ c, (W 0).crossingPoint c = F.toDrawing.crossingPoint c) ∧
      ∀ τ k, ((W τ).freeCircle k).1 = (F.toDrawing.freeCircle k).1 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨V₀, hV₀, hV₀'⟩ := Canon.LinkDiagram.Drawing.exists_of_eq
    (M := h.curveFamily.link h₀) ((h.link_curveFamily h₀).trans (by rw [h.2.1])) F.toDrawing
  obtain ⟨W, hW₀, hWc, hWf⟩ := Canon.CurveFamily.exists_drawing_path (F := h.curveFamily)
    zero_le_one subset_rfl (h.isGeneric_curveFamily hgen) V₀
  choose W' hW' hW'' using fun x : Icc (0 : ℝ) 1 =>
    Canon.LinkDiagram.Drawing.exists_of_eq (h.link_curveFamily x.2).symm (W x)
  refine ⟨fun τ => W' (projIcc 0 1 zero_le_one τ), fun c => ?_, fun c => ?_, fun τ k => ?_⟩
  · simp only [hW']
    exact (hWc c).comp continuous_projIcc
  · rw [hW', projIcc_left]
    exact (hW₀ c).trans (hV₀ c)
  · exact Fin.ext ((hW'' _ k).trans ((congrArg Fin.val (hWf _ k)).trans (hV₀' k)))

/-- A drawing of the last link of the family is one of the link of the last frame, the free
circles renumbered by the bijection of the components. -/
theorem exists_drawing_final {D : Canon.LinkDiagram}
    (V : D.Drawing (Φ (projIcc (0 : ℝ) 1 zero_le_one 1)).toPeriodOne) :
    ∃ V' : D.Drawing G.link.toPeriodOne, (∀ c, V'.crossingPoint c = V.crossingPoint c) ∧
      ∀ k, ((V'.freeCircle k).1 : Fin G.n) = e (V.freeCircle k).1 := by
  have H : ∀ (i : Fin (Φ (projIcc (0 : ℝ) 1 zero_le_one 1)).toPeriodOne.numComponents) (t : ℝ),
      G.link.toPeriodOne.curve (e i) (Canon.CircleReparam.id.toFun t) =
        (Φ (projIcc (0 : ℝ) 1 zero_le_one 1)).toPeriodOne.curve i t := fun i t => by
    rw [projIcc_right]
    exact (h.2.2.1 i (2 * π * t)).symm
  let e' : Fin (Φ (projIcc (0 : ℝ) 1 zero_le_one 1)).toPeriodOne.numComponents ≃
      Fin G.link.toPeriodOne.numComponents := e
  exact ⟨V.reparam (e := e') (h := fun _ => Canon.CircleReparam.id) H,
    Canon.LinkDiagram.Drawing.crossingPoint_reparam V (e := e') H, fun k => rfl⟩

variable {W : ∀ τ : ℝ,
  (X.1.toLinkDiagram X.2).Drawing (Φ (projIcc (0 : ℝ) 1 zero_le_one τ)).toPeriodOne}
  {M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2)}

omit h in
/-- The crossings of the moving drawing are its double points. -/
theorem exists_crossingPoint_eq {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {i j : Fin F.n} {s t : ℝ}
    (hst : vertProj (Φ τ i s) = vertProj (Φ τ j t)) (hne : ¬ SameParam i j s t) :
    ∃ c, (W τ).crossingPoint c = (Φ τ i s 0, Φ τ i s 1) := by
  have hproj : ((projIcc (0 : ℝ) 1 zero_le_one τ : Icc (0 : ℝ) 1) : ℝ) = τ := by
    rw [projIcc_of_mem zero_le_one hτ]
  have hval : ∀ a, 2 * π * (a / (2 * π)) = a := fun a => mul_div_cancel₀ a (by positivity)
  have hsh : ∀ (k : Fin F.n) (a : ℝ),
      (Φ (projIcc (0 : ℝ) 1 zero_le_one τ)).toPeriodOne.shadow k (a / (2 * π)) =
        (Φ τ k a 0, Φ τ k a 1) := fun k a => by
    rw [hproj]
    simp [Canon.Link.shadow, hval]
  obtain ⟨c, hc⟩ := (W τ).exists_crossingPoint_of_meet (a := (i, s / (2 * π)))
    (b := (j, t / (2 * π)))
    (fun ⟨hij, k, hk⟩ => hne ⟨hij, -k, by
      have := congrArg (fun a => 2 * π * a) hk
      simp only [mul_add, hval] at this
      push_cast
      linarith⟩)
    (by rw [hsh, hsh]; exact vertProj_eq_iff.1 hst)
  exact ⟨c, hc.trans (hsh i s)⟩

omit h in
/-- A continuously moving point among the crossings of the moving drawing stays at one
crossing. -/
theorem eq_crossingPoint (hWc : ∀ c, Continuous fun τ => (W τ).crossingPoint c)
    {q : ℝ → ℝ × ℝ} (hq : ContinuousOn q (Icc 0 1))
    (hmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ c, (W τ).crossingPoint c = q τ) {c₀ : Fin X.1.numCrossings}
    (h₀ : (W 0).crossingPoint c₀ = q 0) : (W 1).crossingPoint c₀ = q 1 := by
  choose c hc using fun x : Icc (0 : ℝ) 1 => hmem x.1 x.2
  have hconst : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => by
    have hev : ∀ᶠ x : Icc (0 : ℝ) 1 in nhds x₀, ∀ c', c' ≠ c x₀ →
        (W x.1).crossingPoint c' ≠ q x.1 := by
      refine Filter.eventually_all.2 fun c' => ?_
      by_cases hc' : c' = c x₀
      · exact Filter.Eventually.of_forall fun x h => absurd hc' h
      · refine (((((hWc c').comp continuous_subtype_val).continuousAt (x := x₀)).sub
          (hq.domRestrict.continuousAt)).eventually_ne (sub_ne_zero.2 fun he => hc' ?_)).mono
          fun x hx _ => sub_ne_zero.1 hx
        exact (W x₀.1).crossingPoint_injective (he.trans (hc x₀).symm)
    exact hev.mono fun x hx => not_not.1 fun hne => hx (c x) hne (hc x)
  have h0 : c ⟨0, le_rfl, zero_le_one⟩ = c₀ :=
    (W 0).crossingPoint_injective ((hc ⟨0, le_rfl, zero_le_one⟩).trans h₀.symm)
  have h1 := hconst.apply_eq_of_preconnectedSpace ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
  rw [← h0, ← h1]
  exact hc ⟨1, zero_le_one, le_rfl⟩

/-- The family carries every slot to the same slot of the image crossing. -/
theorem carriesDart_slot
    (hgen : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram F.n, D.IsProjectionOf (Φ t))
    (hWc : ∀ c, Continuous fun τ => (W τ).crossingPoint c)
    (hW₀ : ∀ c, (W 0).crossingPoint c = F.toDrawing.crossingPoint c)
    (hM : ∀ c, G.toDrawing.crossingPoint (M.crossing c) = (W 1).crossingPoint c)
    (x : Fin X.1.numCrossings × Fin 4) :
    CarriesDart F G Φ e (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 (Prod.map M.crossing id x)) := by
  set d := X.1.slotDart X.2 x with hd
  set d' := Y.1.slotDart Y.2 (Prod.map M.crossing id x) with hd'
  have hover : Y.1.isOver d' = X.1.isOver d := by
    rw [hd, hd', PD.isOver_slotDart, PD.isOver_slotDart]; rfl
  have hout : Y.2.out d' = X.2.out d := by
    rw [hd, hd', PD.out_slotDart, PD.out_slotDart]
    show ![false, Y.1.isPositiveAt Y.2 (M.crossing x.1), true,
      !Y.1.isPositiveAt Y.2 (M.crossing x.1)] x.2 = _
    rw [show Y.1.isPositiveAt Y.2 (M.crossing x.1) = X.1.isPositiveAt X.2 x.1 from
      M.isPositive_eq x.1]
  -- the higher and the lower of the dart and the next one
  set up : X.1.Dart := if X.1.isOver d then d else X.1.rot d with hup
  set dn : X.1.Dart := if X.1.isOver d then X.1.rot d else d with hdn
  set up' : Y.1.Dart := if X.1.isOver d then d' else Y.1.rot d' with hup'
  set dn' : Y.1.Dart := if X.1.isOver d then Y.1.rot d' else d' with hdn'
  have hshadow : ∀ (τ : ℝ) (i : Fin F.n) (t : ℝ),
      h.curveFamily.plane i (τ, t) = (Φ τ).toPeriodOne.shadow i t := fun _ _ _ => rfl
  have hF : ∀ z : X.1.Dart, z.1 = x.1 →
      h.curveFamily.plane (F.dartParam z).1 (0, (F.dartParam z).2) = (W 0).crossingPoint x.1 := by
    intro z hz
    rw [hshadow, h.2.1, F.shadow_dartParam, ← F.crossingPoint_toDrawing, hz]
    exact (hW₀ x.1).symm
  have hlt₀ : h.curveFamily.height (F.dartParam dn).1 (0, (F.dartParam dn).2) <
      h.curveFamily.height (F.dartParam up).1 (0, (F.dartParam up).2) := by
    show (Φ 0).toPeriodOne.curve _ _ 2 < (Φ 0).toPeriodOne.curve _ _ 2
    rw [h.2.1]
    by_cases ho : X.1.isOver d = true
    · simp only [hup, hdn, ho, if_true]
      exact (F.height_dartParam_lt_iff d).2 ho
    · simp only [hup, hdn, ho, Bool.false_eq_true, if_false]
      refine lt_of_le_of_ne (not_lt.1 (mt (F.height_dartParam_lt_iff d).1 ho))
        (Canon.Link.height_ne ?_ (F.not_sameParam_dartParam d))
      rw [F.shadow_dartParam, F.shadow_dartParam, ← F.crossingPoint_toDrawing,
        ← F.crossingPoint_toDrawing]
      rfl
  have hup₁ : up.1 = x.1 := by rw [hup]; split_ifs <;> rfl
  have hdn₁ : dn.1 = x.1 := by rw [hdn]; split_ifs <;> rfl
  obtain ⟨S, T, hS, hT, hS₀, hT₀, hST⟩ := h.curveFamily.exists_meetingPath
    (h.isGeneric_curveFamily hgen) (p := fun τ => (W τ).crossingPoint x.1)
    (hWc x.1).continuousOn (fun τ hτ => by
      have hproj : ((projIcc (0 : ℝ) 1 zero_le_one τ : Icc (0 : ℝ) 1) : ℝ) = τ := by
        rw [projIcc_of_mem zero_le_one hτ]
      have key : ∀ σ : ℝ, σ = τ → ∀ V : (X.1.toLinkDiagram X.2).Drawing (Φ σ).toPeriodOne,
          ∃ a b, h.curveFamily.IsMeeting τ a b ∧
            h.curveFamily.plane a.1 (τ, a.2) = V.crossingPoint x.1 := by
        rintro σ rfl V
        exact ⟨V.strand (x.1, true), V.strand (x.1, false),
          ⟨V.meets x.1, fun hs => Bool.false_ne_true (congrArg Prod.snd
            (V.isCrossingList.eq_of_sameParam _ _ hs)).symm⟩, rfl⟩
      exact key _ hproj (W τ))
    (hF up hup₁) (hF dn hdn₁) hlt₀
  -- at the end they are the parameters of the image dart and of the next one
  obtain ⟨hend₁, hend₂, hend₃⟩ := hST 1 (right_mem_Icc.2 zero_le_one)
  have hfin : ∀ (i : Fin F.n) t, G.link.toPeriodOne.curve (e i) t = (Φ 1).toPeriodOne.curve i t :=
    fun i t => (h.2.2.1 i (2 * π * t)).symm
  have hfsh : ∀ (i : Fin F.n) t, G.link.toPeriodOne.shadow (e i) t =
      (Φ 1).toPeriodOne.shadow i t := fun i t => by simp only [Canon.Link.shadow, hfin]
  obtain ⟨hU, hL⟩ := G.toDrawing.sameParam_strand (c := M.crossing x.1)
    (a := (e (F.dartParam up).1, S 1)) (b := (e (F.dartParam dn).1, T 1))
    ((hfsh _ _).trans (hend₁.trans (hM x.1).symm)) ((hfsh _ _).trans (hend₂.trans (hM x.1).symm))
    (by simp only [hfin]; exact hend₃)
  have hG : ∀ (z : Y.1.Dart), z.1 = M.crossing x.1 → ∀ b, Y.1.isOver z = b → ∀ q,
      Canon.SameParam (G.toDrawing.strand (M.crossing x.1, b)) q →
        Canon.SameParam (G.dartParam z) q := fun z hz b hb q hq =>
    (G.sameParam_dartParam z).symm.trans (by rw [hz, hb]; exact hq)
  have hov' : Y.1.isOver (Y.1.rot d') = !X.1.isOver d := by rw [Frame.isOver_rot_eq, hover]
  obtain ⟨hU', hL'⟩ : Canon.SameParam (G.dartParam up') (e (F.dartParam up).1, S 1) ∧
      Canon.SameParam (G.dartParam dn') (e (F.dartParam dn).1, T 1) := by
    refine ⟨hG _ (by rw [hup']; split_ifs <;> rfl) true ?_ _ hU,
      hG _ (by rw [hdn']; split_ifs <;> rfl) false ?_ _ hL⟩
    · rw [hup']; cases ho : X.1.isOver d <;> simp [hov', hover, ho]
    · rw [hdn']; cases ho : X.1.isOver d <;> simp [hov', hover, ho]
  have hpath : ∀ τ ∈ Icc (0 : ℝ) 1,
      vertProj (Φ τ (F.comp up) (2 * π * S τ)) = vertProj (Φ τ (F.comp dn) (2 * π * T τ)) ∧
        ¬ SameParam (F.comp up) (F.comp dn) (2 * π * S τ) (2 * π * T τ) := fun τ hτ => by
    obtain ⟨h₁, h₂, h₃⟩ := hST τ hτ
    refine ⟨vertProj_eq_iff.2 (h₁.trans h₂.symm), fun hs => ?_⟩
    exact h₃.ne (h.curveFamily.height_eq_of_sameParam
      (p := ((F.dartParam up).1, S τ)) (q := ((F.dartParam dn).1, T τ))
      (by obtain ⟨hi, k, hk⟩ := sameParam_two_pi_mul_iff_add.1 hs
          exact ⟨hi, -k, by push_cast; linarith⟩) τ)
  have h2π : ∀ z, 2 * π * (F.dartParam z).2 = F.par z := fun z =>
    mul_div_cancel₀ _ (by positivity)
  obtain ⟨hcU, haU⟩ := G.comp_eq_and_angle_eq hU'
  obtain ⟨hcL, haL⟩ := G.comp_eq_and_angle_eq hL'
  cases ho : X.1.isOver d
  · have e₁ : up = X.1.rot d := by rw [hup, ho]; rfl
    have e₂ : dn = d := by rw [hdn, ho]; rfl
    have e₁' : up' = Y.1.rot d' := by rw [hup', ho]; rfl
    have e₂' : dn' = d' := by rw [hdn', ho]; rfl
    rw [e₁, e₁'] at hcU
    rw [e₂, e₂'] at hcL
    rw [e₁'] at haU
    rw [e₂'] at haL
    refine ⟨hcL, hcU, hout, fun τ => 2 * π * T τ, fun τ => 2 * π * S τ,
      (continuous_const.mul hT).continuousOn, (continuous_const.mul hS).continuousOn, ?_, ?_,
      haL, haU, fun τ hτ => ?_⟩
    · simp only [hT₀, h2π, e₂]
    · simp only [hS₀, h2π, e₁]
    · obtain ⟨h₁, h₂⟩ := hpath τ hτ
      rw [e₁, e₂] at h₁ h₂
      exact ⟨h₁.symm, fun hs => h₂ hs.symm⟩
  · have e₁ : up = d := by rw [hup, ho]; rfl
    have e₂ : dn = X.1.rot d := by rw [hdn, ho]; rfl
    have e₁' : up' = d' := by rw [hup', ho]; rfl
    have e₂' : dn' = Y.1.rot d' := by rw [hdn', ho]; rfl
    rw [e₁, e₁'] at hcU
    rw [e₂, e₂'] at hcL
    rw [e₁'] at haU
    rw [e₂'] at haL
    refine ⟨hcU, hcL, hout, fun τ => 2 * π * S τ, fun τ => 2 * π * T τ,
      (continuous_const.mul hS).continuousOn, (continuous_const.mul hT).continuousOn, ?_, ?_,
      haU, haL, fun τ hτ => ?_⟩
    · simp only [hS₀, h2π, e₁]
    · simp only [hT₀, h2π, e₂]
    · obtain ⟨h₁, h₂⟩ := hpath τ hτ
      rw [e₁, e₂] at h₁ h₂
      exact ⟨h₁, h₂⟩

/-- A family keeps a dart that it carries over or under. -/
theorem isOver_eq_of_carriesDart {d : X.1.Dart} {d' : Y.1.Dart}
    (hc : CarriesDart F G Φ e d d') : Y.1.isOver d' = X.1.isOver d := by
  obtain ⟨hc₁, hc₂, -, u, v, hu, hv, hu₀, hv₀, hu₁, hv₁, huv⟩ := hc
  have hcont : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc 0 1) → ∀ (i : Fin F.n) (k : Fin 3),
      ContinuousOn (fun τ => Φ τ i (w τ) k) (Icc 0 1) := fun w hw i k =>
    ((contDiff_euclidean.1 (h.1 i) k).continuous.comp_continuousOn
      (continuousOn_id.prodMk hw))
  have hend : ∀ {i : Fin F.n} {k : Fin G.n} {a b : ℝ}, k = e i → (a : Real.Angle) = b →
      Φ 1 i a = G.link k b := fun {i k a b} hk hab => by
    rw [h.2.2.1, hk]; exact G.link.apply_eq_of_angle_eq _ hab
  set H : ℝ → ℝ := fun τ => Φ τ (F.comp d) (u τ) 2 - Φ τ (F.comp (X.1.rot d)) (v τ) 2 with hH
  have hHc : ContinuousOn H (Icc 0 1) := (hcont u hu _ 2).sub (hcont v hv _ 2)
  have hH₀ : ∀ τ ∈ Icc (0 : ℝ) 1, H τ ≠ 0 := fun τ hτ he => by
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 (vertProj_eq_iff.1 (huv τ hτ).1)
    have hp : Φ τ (F.comp d) (u τ) = Φ τ (F.comp (X.1.rot d)) (v τ) := by
      ext k
      fin_cases k
      exacts [h₀, h₁, sub_eq_zero.1 he]
    exact (huv τ hτ).2 ((Φ τ).injective hp)
  have hsign : 0 < H 0 ↔ 0 < H 1 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ uIcc (H 0) (H 1) := by
      rcases lt_or_ge 0 (H 0) with h0 | h0
      · exact mem_uIcc.2 (.inr ⟨not_lt.1 fun h1 => hne ⟨fun _ => h1, fun _ => h0⟩, h0.le⟩)
      · refine mem_uIcc.2 (.inl ⟨h0, ?_⟩)
        by_contra h1
        exact hne ⟨fun hc => absurd hc (not_lt.2 h0), fun hc => absurd hc.le h1⟩
    obtain ⟨τ, hτ, hτ₀⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le (zero_le_one' ℝ)]) hmem
    rw [uIcc_of_le (zero_le_one' ℝ)] at hτ
    exact hH₀ τ hτ hτ₀
  have hF : 0 < H 0 ↔ X.1.isOver d = true := by
    rw [← F.height_dartParam_lt_iff d, hH, sub_pos]
    simp [Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne'), hu₀, hv₀, h.2.1]
  have hG : 0 < H 1 ↔ Y.1.isOver d' = true := by
    rw [← G.height_dartParam_lt_iff d', hH, sub_pos, hend hc₁ hu₁, hend hc₂ hv₁]
    simp [Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')]
  exact Bool.eq_iff_iff.2 (hG.symm.trans (hsign.symm.trans hF))

/-- The family carries a slot to no other dart. -/
theorem eq_slot_of_carriesDart
    (hWc : ∀ c, Continuous fun τ => (W τ).crossingPoint c)
    (hW₀ : ∀ c, (W 0).crossingPoint c = F.toDrawing.crossingPoint c)
    (hM : ∀ c, G.toDrawing.crossingPoint (M.crossing c) = (W 1).crossingPoint c)
    {x : Fin X.1.numCrossings × Fin 4} {x' : Fin Y.1.numCrossings × Fin 4}
    (hc : CarriesDart F G Φ e (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 x')) :
    x' = Prod.map M.crossing id x := by
  set d := X.1.slotDart X.2 x with hd
  set d' := Y.1.slotDart Y.2 x' with hd'
  obtain ⟨hc₁, hc₂, hout, u, v, hu, hv, hu₀, hv₀, hu₁, hv₁, huv⟩ := hc
  have hcont : ∀ (w : ℝ → ℝ), ContinuousOn w (Icc 0 1) → ∀ (i : Fin F.n) (k : Fin 3),
      ContinuousOn (fun τ => Φ τ i (w τ) k) (Icc 0 1) := fun w hw i k =>
    ((contDiff_euclidean.1 (h.1 i) k).continuous.comp_continuousOn
      (continuousOn_id.prodMk hw))
  have hend : ∀ {i : Fin F.n} {k : Fin G.n} {a b : ℝ}, k = e i → (a : Real.Angle) = b →
      Φ 1 i a = G.link k b := fun {i k a b} hk hab => by
    rw [h.2.2.1, hk]; exact G.link.apply_eq_of_angle_eq _ hab
  -- the point of the dart moves along one crossing
  have hmove := eq_crossingPoint hWc
    (q := fun τ => (Φ τ (F.comp d) (u τ) 0, Φ τ (F.comp d) (u τ) 1))
    ((hcont u hu _ 0).prodMk (hcont u hu _ 1))
    (fun τ hτ => exists_crossingPoint_eq hτ (huv τ hτ).1 (huv τ hτ).2) (c₀ := x.1) (by
      show _ = (Φ 0 (F.comp d) (u 0) 0, Φ 0 (F.comp d) (u 0) 1)
      refine (hW₀ x.1).trans ((F.crossingPoint_toDrawing d).trans ?_)
      rw [← F.shadow_dartParam, hu₀, h.2.1]
      simp [Canon.Link.shadow, Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')])
  have hcross : x'.1 = M.crossing x.1 := G.toDrawing.crossingPoint_injective (by
    refine (G.crossingPoint_toDrawing d').trans (Eq.trans ?_ (hmove.symm.trans (hM x.1).symm))
    rw [hend hc₁ hu₁, ← G.shadow_dartParam]
    simp [Canon.Link.shadow, Frame.dartParam, mul_div_cancel₀ _ (two_pi_pos.ne')])
  refine Prod.ext hcross (slot_eq_of_out_of_isOver (o := X.2) (o' := Y.2) ?_ hout ?_)
  · rw [hcross]
    exact M.isPositive_eq x.1
  · exact h.isOver_eq_of_carriesDart ⟨hc₁, hc₂, hout, u, v, hu, hv, hu₀, hv₀, hu₁, hv₁, huv⟩

end IsTrace

/-- An isotopy step gives a relabelling of the translated codes along which the trace in the slab
changes the drawings by an isotopy of the plane only, and its relations are those of the
relabelling. -/
theorem IsIsotopyStep.exists_relabelling {s : MovieStep X Y} (hs : IsIsotopyStep F G E s) :
    ∃ M : (X.1.toLinkDiagram X.2).Relabelling (Y.1.toLinkDiagram Y.2),
      E.toSlab.IsPlanarIsotopyPiece 0 1 F.toDrawing G.toDrawing M ∧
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
  refine ⟨M, ⟨htr.sweep, W, fun c => ⟨(hWc c).continuousOn, hW₀ c, (hM c).symm⟩,
    fun k => ⟨fun τ _ => hWf τ k, hloop' k⟩⟩, fun x x' => ?_, fun j j' => ?_,
    fun j d' => ?_, fun d j' => ?_⟩
  · rw [hdart]
    exact ⟨fun hc => htr.eq_slot_of_carriesDart hWc hW₀ hM hc,
      fun hx => hx ▸ htr.carriesDart_slot hgen hWc hW₀ hM x⟩
  · rw [hloop, ← hloop']
    exact ⟨fun he => (G.loop.injective (Subtype.ext he)).symm, fun he => by rw [he]⟩
  · rw [hloopDart, ← hloop']
    intro he
    exact (G.toDrawing.freeCircle (M.circle j)).2 (d'.1, Y.1.isOver d')
      ((G.strand_fst d').trans he)
  · rw [hdartLoop]
    intro he
    obtain ⟨j, rfl⟩ := M.circle.surjective j'
    exact (F.toDrawing.freeCircle j).2 (d.1, X.1.isOver d)
      ((F.strand_fst d).trans (e.injective ((hloop' j).symm.trans he)).symm)

end Knot
