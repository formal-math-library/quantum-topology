/-
The piece at the bottom of the loop of a cap, with the chart of its field.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkPiece
import Canon.Lemmas.DefectTQFT.FRS.Existence.FreeStarts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Chart
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Drawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.FieldPart

/-!
# The piece of the bulk insertion of a cap

At the bottom of the loop of a cap lies the piece of the bulk insertion of the cap.  The chart of
its field is that of the window at the insertion and from the height `4 / 5` on upright over the
left half of the loop, so its two short ribbons are lifted to columns over the insertion.

## Main definitions

* `DefectTQFT.FRS.CapPiece.fieldMap`: the coordinates of the field.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_piece_field`: the piece.
-/

open CategoryTheory Set Metric Real RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar)
open BulkPiece (toPlane toPlane_apply openBox openBox_subset stub)

/-- The progress from the insertion to the place of the field, at the rate `a`. -/
def fieldShift (a y : ℝ) : ℝ :=
  smoothTransition (a * y)

/-- The coordinates of the field: at the origin those of the window, from the height `4 / 5` on
upright over the left half of the loop.  They move to the left first, past the pair, and up after
that. -/
def fieldMap (q : ℝ × ℝ) : Plane :=
  !₂[q.1 / 2 - 5 / 2 * fieldShift 8 q.2, q.2 + 2 * fieldShift (5 / 4) q.2]

/-- The same coordinates on the plane. -/
def fieldPlane (z : Plane) : Plane :=
  fieldMap (z 0, z 1)

theorem fieldPlane_toPlane (q : ℝ × ℝ) : fieldPlane (toPlane q) = fieldMap q := by
  simp [fieldPlane, toPlane_apply]

theorem fieldMap_of_le (x : ℝ) {y : ℝ} (hy : 4 / 5 ≤ y) :
    fieldMap (x, y) = !₂[x / 2 - 5 / 2, y + 2] := by
  simp [fieldMap, fieldShift,
    smoothTransition.one_of_one_le (show 1 ≤ 8 * y by linarith),
    smoothTransition.one_of_one_le (show 1 ≤ 5 / 4 * y by linarith)]

theorem fieldPlane_zero : fieldPlane 0 = 0 := by
  ext k
  fin_cases k <;> simp [fieldPlane, fieldMap, fieldShift,
    smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]

theorem contDiff_fieldShift (a : ℝ) : ContDiff ℝ ∞ (fieldShift a) :=
  smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem contDiff_fieldPlane : ContDiff ℝ ∞ fieldPlane := by
  have h0 : ContDiff ℝ ∞ fun z : Plane => z 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun z : Plane => z 1 := by fun_prop
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · exact (h0.div_const 2).sub (contDiff_const.mul ((contDiff_fieldShift _).comp h1))
  · exact h1.add (contDiff_const.mul ((contDiff_fieldShift _).comp h1))

theorem fieldPlane_mem {z : Plane} (hz : z ∈ BulkPiece.box) :
    fieldPlane z ∈ box ∧ (z ∈ openBox → fieldPlane z 1 < 17 / 4) := by
  have g := smoothTransition.nonneg (8 * z 1)
  have g' := smoothTransition.le_one (8 * z 1)
  have h := smoothTransition.nonneg (5 / 4 * z 1)
  have h' := smoothTransition.le_one (5 / 4 * z 1)
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ho => ?_⟩
  iterate 4 (simp [fieldPlane, fieldMap, fieldShift] ; linarith)
  obtain ⟨-, -, b1'⟩ := ho
  simp [fieldPlane, fieldMap, fieldShift]
  linarith

theorem fieldShift_add_strictMono : StrictMono fun y : ℝ => y + 2 * fieldShift (5 / 4) y :=
  strictMono_id.add_monotone fun a b h =>
    mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) two_pos.le

theorem injective_fieldPlane : Function.Injective fieldPlane := by
  intro z z' e
  have e0 := congrArg (fun w : Plane => w 0) e
  have e1 := congrArg (fun w : Plane => w 1) e
  have h1 : z 1 = z' 1 := fieldShift_add_strictMono.injective
    (by simpa [fieldPlane, fieldMap] using e1)
  simp [fieldPlane, fieldMap, h1] at e0
  ext k
  fin_cases k
  exacts [e0, h1]

theorem area_fderiv_fieldPlane (z : Plane) {u v : Plane} (h : 0 < area u v) :
    0 < area (fderiv ℝ fieldPlane z u) (fderiv ℝ fieldPlane z v) := by
  set a := deriv (fieldShift 8) (z 1)
  set b := deriv (fieldShift (5 / 4)) (z 1)
  have hb0 : 0 ≤ b := Monotone.deriv_nonneg fun a b hab =>
    smoothTransition.monotone (mul_le_mul_of_nonneg_left hab (by norm_num))
  set p0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set p1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp1 : HasFDerivAt (fun w : Plane => w 1) p1 z := p1.hasFDerivAt
  have hs : ∀ r, HasFDerivAt (fun w : Plane => fieldShift r (w 1))
      (deriv (fieldShift r) (z 1) • p1) z := fun r =>
    ((contDiff_fieldShift r).differentiable (by simp) (z 1)).hasDerivAt.comp_hasFDerivAt
      (f := fun w : Plane => w 1) z hp1
  have hd : HasFDerivAt (fun w : Plane => (1 / 2 * w 0 - 5 / 2 * fieldShift 8 (w 1)) •
      (!₂[1, 0] : Plane) + (w 1 + 2 * fieldShift (5 / 4) (w 1)) • !₂[0, 1])
      (((1 / 2 : ℝ) • p0 - (5 / 2 : ℝ) • a • p1).smulRight (!₂[1, 0] : Plane) +
        (p1 + (2 : ℝ) • b • p1).smulRight (!₂[0, 1] : Plane)) z :=
    (((p0.hasFDerivAt.const_mul (1 / 2)).sub ((hs 8).const_mul (5 / 2))).smul_const _).add
      ((hp1.add ((hs (5 / 4)).const_mul 2)).smul_const _)
  have e : fieldPlane = fun w : Plane => (1 / 2 * w 0 - 5 / 2 * fieldShift 8 (w 1)) •
      (!₂[1, 0] : Plane) + (w 1 + 2 * fieldShift (5 / 4) (w 1)) • !₂[0, 1] := funext fun w => by
    ext k
    fin_cases k <;> simp [fieldPlane, fieldMap]
    ring
  rw [e, hd.fderiv]
  simp only [area] at h ⊢
  simp [p0, p1]
  nlinarith [mul_nonneg hb0 h.le]

theorem injective_fderiv_fieldPlane (z : Plane) : Function.Injective (fderiv ℝ fieldPlane z) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu0 => ?_
  by_contra hne
  have hv : 0 < area u !₂[-u 1, u 0] := by
    have : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hne (by ext k; fin_cases k <;> simp [hh.1, hh.2])
    simp only [area]
    simp
    rcases this with h | h <;> nlinarith [mul_self_pos.2 h, mul_self_nonneg (u 0),
      mul_self_nonneg (u 1)]
  have := area_fderiv_fieldPlane z hv
  rw [hu0] at this
  simp [area] at this

/-- The short ribbons in the coordinates of the field. -/
theorem fieldPlane_stub (slot : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fieldPlane (stub slot s) = fieldStub slot s := by
  rw [fieldPlane, show (stub slot s 0, stub slot s 1) =
    (slot * (9 / 10 + s / 10), 9 / 10 + s / 10) from rfl, fieldMap_of_le _ (by linarith [hs.1]),
    fieldStub]
  ext k
  fin_cases k <;> simp
  ring

section Chart

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {Ψ : Plane → X}

/-- The window through the coordinates of the field. -/
theorem isDrawingMap_fieldPlane (hD : IsDrawingMap Ψ box) :
    IsDrawingMap (Ψ ∘ fieldPlane) BulkPiece.box ∧
      ∀ z ∈ BulkPiece.box, ∀ u : Plane, drawDeriv (Ψ ∘ fieldPlane) BulkPiece.box z u =
        drawDeriv Ψ box (fieldPlane z) (fderiv ℝ fieldPlane z u) := by
  have hu : UniqueDiffOn ℝ BulkPiece.box :=
    uniqueDiffOn_convex BulkPiece.convex_box BulkPiece.nonempty_interior_box
  have hd : ∀ z ∈ BulkPiece.box, mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) (Ψ ∘ fieldPlane)
      BulkPiece.box z = (drawDeriv Ψ box (fieldPlane z)).comp (fderiv ℝ fieldPlane z) :=
    fun z hz => ((hD.hasMFDerivWithinAt (fieldPlane_mem hz).1).comp z
      (contDiff_fieldPlane.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      fun w hw => (fieldPlane_mem hw).1).mfderivWithin (hu z hz).uniqueMDiffWithinAt
  refine ⟨⟨BulkPiece.convex_box, BulkPiece.nonempty_interior_box,
    hD.smooth.comp contDiff_fieldPlane.contMDiff.contMDiffOn fun w hw => (fieldPlane_mem hw).1,
    hD.injOn.comp injective_fieldPlane.injOn fun w hw => (fieldPlane_mem hw).1,
    fun z hz => ?_⟩, fun z hz u => by
      unfold drawDeriv
      rw [hd z hz]
      rfl⟩
  rw [hd z hz]
  refine (hD.injective_drawDeriv (fieldPlane_mem hz).1).comp ?_
  exact injective_fderiv_fieldPlane z

end Chart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}
  {Ψ : Plane → Y.carrier} {G : Set Y.carrier}
  {e : OpenPartialHomeomorph Y.carrier (EuclideanHalfSpace 2)}

omit [RightRigidCategory C] in
/-- **The coupons at the bottom may be added.** -/
theorem fills_fieldSquare (c : BoundaryCollar Y.carrier)
    (hΨ : ∀ z ∈ box, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) (hinj : InjOn Ψ box)
    (hpush : ∀ z ∈ box, c.push (Ψ z) = Ψ z) (hG : ∀ z ∈ box, Ψ z ∈ G ↔ z ∈ net) (field : Bool) :
    Net.Fills G (c.push ⁻¹'
      ((Ψ ∘ affineSquare (fieldCorner field) (fieldBase field) (fieldSide field)) ''
        unitSquare)) := by
  set a := affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) with ha
  have hmaps : MapsTo a unitSquare box := fun q hq => by
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hq
    rw [ha, fieldSquare_apply]
    cases field <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
  have hpre : c.push ⁻¹' ((Ψ ∘ a) '' unitSquare) = (Ψ ∘ a) '' unitSquare := by
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨q, hq, he⟩
      exact ⟨q, hq, c.injective_push ((hpush _ (hmaps hq)).trans he)⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hpush _ (hmaps hq)).symm⟩
  have harea : area (fieldBase field) (fieldSide field) ≠ 0 := by
    cases field <;> norm_num [area, fieldBase, fieldSide]
  rw [hpre]
  refine Net.fills_square
    ((isDrawingMap_window isOpen_box convex_box nonempty_box hΨ hinj).smooth.continuousOn.comp
      (contDiff_affineSquare _ _ _).continuous.continuousOn hmaps)
    (fun q hq q' hq' h => affineSquare_injective harea (hinj (hmaps hq) (hmaps hq') h)) ?_ ?_ ?_
  · rw [image_comp]
    refine isOpen_image_window hΨ ?_ ?_
    · set b : ℝ := if field then 1 else 921 / 1250 with hb
      have hb0 : 0 < b := by cases field <;> simp [hb]
      have he : a '' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = (fun z : Plane =>
          ((z 0 - fieldCorner field 0) / 2, (z 1 - fieldCorner field 1) / b)) ⁻¹'
            (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
        have hl : ∀ q : ℝ × ℝ, ((a q 0 - fieldCorner field 0) / 2,
            (a q 1 - fieldCorner field 1) / b) = q := fun q => by
          rw [ha, fieldSquare_apply]
          cases field <;> simp [fieldCorner, hb]
        ext z
        refine ⟨?_, fun hz => ⟨_, hz, ?_⟩⟩
        · rintro ⟨q, hq, rfl⟩
          rwa [mem_preimage, hl q]
        · rw [ha, fieldSquare_apply]
          ext k
          cases field <;> fin_cases k <;> simp [fieldCorner, hb] <;> ring
      rw [he]
      exact (isOpen_Ioo.prod isOpen_Ioo).preimage (by fun_prop)
    · exact (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)).trans
        hmaps.image_subset
  · refine Set.Finite.subset (((finite_singleton (slotTime false 0 0)).insert linkEnd |>.insert
      linkStart |>.insert (slotTime false 0 1)).image (Ψ ∘ loop)) ?_
    rintro _ ⟨hy, q, hq, rfl⟩
    have hq' : q ∈ unitSquare := Net.closedBall_squareCentre ▸ sphere_subset_closedBall hq
    obtain ⟨t, -, he, hedge⟩ := exists_time_of_mem_square field hq'
      ((hG _ (hmaps hq')).1 hy)
    refine ⟨t, ?_, congrArg Ψ he⟩
    have hq01 : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1 := by
      by_contra hne
      push Not at hne
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq'
      have hb : q ∈ ball Net.squareCentre (1 / 2) := Net.ball_squareCentre ▸
        ⟨⟨h1.lt_of_ne' hne.1, h2.lt_of_ne hne.2.1⟩, h3.lt_of_ne' hne.2.2.1,
          h4.lt_of_ne hne.2.2.2⟩
      exact (ne_of_lt (mem_ball.1 hb)) (mem_sphere.1 hq)
    have := hedge hq01
    cases field <;> simp [edgeTimes] at this <;> rcases this with rfl | rfl <;> simp
  · obtain ⟨t, ht, hedge⟩ : ∃ t, loop t ∈ a '' unitSquare ∧ loop t 1 = a (0, 1) 1 := by
      cases field
      · refine ⟨slotTime false 0 1, loop_mem_square false ⟨?_, le_rfl⟩, ?_⟩
        · linarith [field_times.2.2.1, field_times.2.2.2.1]
        · rw [loop_slotTime_one false, ha, fieldSquare_apply]
          norm_num [slotHeight]
      · refine ⟨slotTime false 0 0, loop_mem_square true ⟨le_rfl, field_times.1.le⟩, ?_⟩
        rw [loop_slotTime_one false, ha, fieldSquare_apply]
        norm_num [slotHeight]
    obtain ⟨q, hq, he⟩ := ht
    refine ⟨Ψ (loop t), (hG _ (loop_mem_box t)).2 (loop_mem_net t), q, ?_, congrArg Ψ he⟩
    have h1 : q.2 = 1 := by
      rw [← he, ha, fieldSquare_apply, fieldSquare_apply] at hedge
      cases field <;> simp at hedge <;> linarith
    obtain ⟨⟨h0, h0'⟩, -⟩ := hq
    rw [mem_sphere, Prod.dist_eq, Net.squareCentre, Real.dist_eq, Real.dist_eq, h1]
    norm_num
    rw [abs_le]
    constructor <;> linarith

/-- **The piece of the bulk insertion of a cap**, with the chart of its field. -/
theorem exists_piece_field (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ Y.carrier)
    (hsrc : e.source = Ψ '' box) (hcoord : ∀ z ∈ box, e.extend (𝓡∂ 2) (Ψ z) = toDisc z)
    (c : BoundaryCollar Y.carrier) (D : Double Y) (p : Y.Bulk)
    (hΨ : ∀ z ∈ box, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z) (hinj : InjOn Ψ box)
    (hpos : ∀ z ∈ box, ∀ u v : Plane, 0 < area u v →
      IsPositivePair Y.orientation (Ψ z) (drawDeriv Ψ box z u) (drawDeriv Ψ box z v))
    (h0 : Ψ 0 = Y.bulkPt p)
    (hgerm : ∃ a > (0 : ℝ), (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) Ψ 0 (EuclideanSpace.single 1 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (Y.bulkVec p : EuclideanSpace ℝ (Fin 2)))
    (hint : MapsTo Ψ box ((𝓡∂ 2).interior Y.carrier))
    (hpush : ∀ z ∈ box, c.push (Ψ z) = Ψ z) (hG : ∀ z ∈ box, Ψ z ∈ G ↔ z ∈ net) :
    ∃ P : Piece c G (Ψ '' {z | z ∈ box ∧ z 1 < 17 / 4}) {p} (Ψ (place 0))
        (disc false he hsrc hcoord 0) (fun j : Fin (size false 0) => rayAngle false 0 j),
      P.a = (fun j : Fin (size false 0) => slotRadius false 0 j) ∧ (∀ j, P.out j = true) ∧
      (∀ d, ∃ field : Bool, P.part.kind d = (if field then .bulkField p else .pair p) ∧
        ∀ q ∈ unitSquare, P.part.plaque d q =
          Ψ (affineSquare (fieldCorner field) (fieldBase field) (fieldSide field) q)) ∧
      IsFieldChart p (Ψ ∘ fieldMap) (toPlane ⁻¹' openBox) ∧
      (Ψ ∘ fieldMap) '' (toPlane ⁻¹' openBox) ⊆ Ψ '' {z | z ∈ box ∧ z 1 < 17 / 4} ∧
      P.part.HasColumns D p (Ψ ∘ fieldMap) (toPlane ⁻¹' openBox) ∧
      (∀ above r₀, P.part.IsVertical p above r₀ → EqOn (P.part.core r₀)
        (fun s => Ψ (fieldMap ((if above then 1 else 3) * (9 / 10 + s / 10), 9 / 10 + s / 10)))
        (Icc 0 1)) ∧
      ∀ r₀, (∀ p' above, ¬ P.part.IsVertical p' above r₀) →
        EqOn (P.part.core r₀) (fun s => Ψ (loop (linkTime s))) (Icc 0 1) := by
  set W := disc false he hsrc hcoord 0 with hW
  set θ : Fin 2 → ℝ → ℝ := fun j => rayAngle false 0 j
  have hD := isDrawingMap_window isOpen_box convex_box nonempty_box hΨ hinj
  have hstar : Net.IsStar G W θ := isStar_disc false he hsrc hcoord hinj hG 0
  have hdeep : ∀ z ∈ box, 1 < c.depth (Ψ z) := fun z hz => hpush z hz ▸ c.one_lt_depth_push (by
    rw [← ModelWithCorners.compl_interior]
    exact not_not.2 (hint hz))
  have hnE : ∀ j : ℕ, ¬ IsExit false 0 j := fun j h => by simp [IsExit] at h
  have hray : ∀ (j : Fin 2), ∀ ρ ∈ Icc 0 (discRadius false 0),
      W.rayCurve θ j ρ = Ψ (windowRay false 0 j ρ) := fun j ρ hρ =>
    rayCurve_disc false he hsrc hcoord 0 j hρ
  have hslotray : ∀ j : Fin 2, W.rayCurve θ j (slotRadius false 0 j) =
      Ψ (loop (slotTime false 0 j)) := fun j => by
    rw [hray j _ (Ioo_subset_Icc_self (slotRadius_mem false 0 j)),
      windowRay_eq_loop false (hnE j)
          (abs_le_four false (Ioo_subset_Icc_self (slotRadius_mem false 0 j))),
      rayTime_slotRadius false (hnE j)]
  have hnb : ∀ j : Fin 2, W.rayCurve θ j (slotRadius false 0 j) ∉
      (𝓡∂ 2).boundary Y.carrier := fun j => by
    rw [hslotray, ← ModelWithCorners.compl_interior]
    exact not_not.2 (hint (loop_mem_box _))
  have hcp : Ψ (place 0) ∉ (𝓡∂ 2).boundary Y.carrier := by
    rw [← ModelWithCorners.compl_interior]
    exact not_not.2 (hint (by rw [← loop_vertexAngle]; exact loop_mem_box _))
  set L₀ := fieldPart (A := A) (X := Y) p with hL₀
  have hint' : ∀ d, ∀ q ∈ unitSquare, Ψ (L₀.square d q) ∈ (𝓡∂ 2).interior Y.carrier :=
    fun d q hq => hint (L₀.square_mem d hq)
  set part := L₀.toLocalPart hD (fun z hz u v huv => hpos z hz u v (by simpa using huv)) hint'
    with hpart
  have himage : part.image = Ψ '' L₀.image := L₀.image_toLocalPart hD _ hint'
  have hvert : ∀ p' above r₀, part.IsVertical p' above r₀ →
      r₀ = (if above then (0 : Fin 3) else 2) ∧ p' = p := by
    rintro p' above r₀ ⟨d, hd, hl⟩
    cases d
    · simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd
    · refine ⟨BulkPiece.bottom_plainLegs hl, ?_⟩
      simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd
      exact hd.symm
  have hnleg : ∀ b r₀, ¬ part.IsLeg b r₀ := by
    rintro b r₀ ⟨d, hd, -⟩
    cases d <;> simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd
  have hlow : ∀ z ∈ L₀.image, z 1 < 17 / 4 := by
    rintro z (hz | hz)
    · obtain ⟨d, q, hq, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨-, h2, h3⟩ := hq
      cases d
      · show affineSquare (fieldCorner false) (fieldBase false) (fieldSide false) q 1 < _
        rw [fieldSquare_apply]
        simp
        linarith
      · show affineSquare (fieldCorner true) (fieldBase true) (fieldSide true) q 1 < _
        rw [fieldSquare_apply]
        simp
        linarith
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hz
      show fieldCore r s 1 < _
      fin_cases r
      · simp [fieldCore, fieldStub]; linarith [hs.2]
      · simp [fieldCore, loop_one_apply]; linarith [(height_link hs).1.2]
      · simp [fieldCore, fieldStub]; linarith [hs.2]
  have harc : ∀ t ∈ Icc (slotTime false 0 0) (slotTime false 0 1), Ψ (loop t) = Ψ (place 0) ∨
      ∃ j : Fin 2, ∃ ρ ∈ Ioc 0 (slotRadius false 0 j), Ψ (loop t) = W.rayCurve θ j ρ := by
    intro t ht
    by_cases htv : t = vertexAngle 0
    · exact Or.inl (by rw [htv, loop_vertexAngle])
    obtain ⟨j, hjd⟩ : ∃ j : Fin 2,
        raySign j * (t - vertexAngle 0) ∈ Ioc 0 (slotWidth false 0 j) := by
      rcases lt_or_gt_of_ne htv with h | h
      · refine ⟨0, ?_, ?_⟩ <;> simp [raySign, slotWidth] <;> linarith [ht.1]
      · refine ⟨1, ?_, ?_⟩ <;> simp [raySign, slotWidth] <;> linarith [ht.2]
    obtain ⟨ρ, hρ, he', hρ0, -, hρa, -⟩ := exists_windowRay_eq false (hnE j)
      (d := raySign j * (t - vertexAngle 0)) ⟨hjd.1.le, hjd.2.trans (slotWidth_mem false 0 j).2.le⟩
    refine Or.inr ⟨j, ρ, ⟨hρ0 hjd.1, hρa hjd.2⟩, ?_⟩
    rw [hray j ρ hρ, he', ← mul_assoc, raySign_mul_self, one_mul, add_sub_cancel]
  obtain ⟨hDf, hdf⟩ := isDrawingMap_fieldPlane hD
  have hcomp : (Ψ ∘ fieldPlane) ∘ toPlane = Ψ ∘ fieldMap :=
    funext fun q => congrArg Ψ (fieldPlane_toPlane q)
  have hposf : ∀ z ∈ BulkPiece.box, ∀ u v : Plane, 0 < area u v →
      IsPositivePair Y.orientation ((Ψ ∘ fieldPlane) z)
        (drawDeriv (Ψ ∘ fieldPlane) BulkPiece.box z u)
        (drawDeriv (Ψ ∘ fieldPlane) BulkPiece.box z v) := fun z hz u v huv => by
    rw [hdf z hz, hdf z hz]
    exact hpos _ (fieldPlane_mem hz).1 _ _ (area_fderiv_fieldPlane z huv)
  obtain ⟨hO, -, hΦs, hdΦ⟩ := pairMap_props hDf
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ toPlane ⁻¹' openBox :=
    BulkPiece.Icc_subset_preimage ⟨⟨le_rfl, by norm_num⟩, le_rfl, by norm_num⟩
  have hΦ0 : ((Ψ ∘ fieldPlane) ∘ toPlane) (0, 0) = Y.bulkPt p := by
    have : toPlane ((0, 0) : ℝ × ℝ) = 0 := by
      rw [toPlane_apply]; ext i; fin_cases i <;> simp
    simp only [Function.comp_apply, this, fieldPlane_zero, h0]
  obtain ⟨a, ha, hgerm⟩ := hgerm
  have hup : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ((Ψ ∘ fieldPlane) ∘ toPlane) (0, 0) (0, 1) :
      EuclideanSpace ℝ (Fin 2)) = a • (Y.bulkVec p : EuclideanSpace ℝ (Fin 2)) := by
    refine (hdΦ _ h00 _).trans ?_
    have hz : toPlane ((0, 0) : ℝ × ℝ) = 0 := by
      rw [toPlane_apply]; ext i; fin_cases i <;> simp
    rw [hz, hdf 0 (by rw [← hz]; exact openBox_subset h00), fieldPlane_zero]
    have hvec : fderiv ℝ fieldPlane 0 (toPlane (0, 1)) = EuclideanSpace.single 1 1 := by
      have h : HasDerivAt (fun y : ℝ => fieldPlane (y • toPlane (0, 1)))
          (fderiv ℝ fieldPlane 0 (toPlane (0, 1))) 0 := by
        have hl : HasDerivAt (fun y : ℝ => y • toPlane (0, 1)) (toPlane (0, 1)) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).smul_const _).congr_deriv (one_smul _ _)
        exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (contDiff_fieldPlane.differentiable (by simp) 0).hasFDerivAt hl (by simp)
      have hs : ∀ r, HasDerivAt (fieldShift r) 0 0 := fun r => by
        have h1 : HasDerivAt smoothTransition 0 (r * 0) := by
          rw [mul_zero]
          refine ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
            (0 : ℝ)).hasDerivAt.congr_deriv ?_
          have hcl : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by rw [closure_Iio]; exact self_mem_Iic
          refine closure_minimal (fun u hu => ?_) (isClosed_eq
            ((smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)) continuous_const) hcl
          exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq <|
            (eventually_lt_nhds hu).mono fun v hv => smoothTransition.zero_of_nonpos hv.le).deriv
        exact (h1.comp (0 : ℝ) ((hasDerivAt_id' (0 : ℝ)).const_mul r)).congr_deriv (zero_mul _)
      have h' : HasDerivAt (fun y : ℝ => (-(5 / 2) * fieldShift 8 y) • (!₂[1, 0] : Plane) +
          (y + 2 * fieldShift (5 / 4) y) • !₂[0, 1])
          ((-(5 / 2) * 0 : ℝ) • !₂[1, 0] + (1 + 2 * 0 : ℝ) • !₂[0, 1]) 0 :=
        (((hs 8).const_mul (-(5 / 2))).smul_const (!₂[1, 0] : Plane)).add
          (((hasDerivAt_id' (0 : ℝ)).add ((hs (5 / 4)).const_mul 2)).smul_const (!₂[0, 1] : Plane))
      rw [(h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).unique h']
      · ext i; fin_cases i <;> simp
      · ext i
        fin_cases i <;> simp [fieldPlane, fieldMap, toPlane_apply]
    rw [hvec]
    refine Eq.trans ?_ hgerm
    rw [drawDeriv, mfderivWithin_of_isOpen isOpen_box (by norm_num [box] : (0 : Plane) ∈ box)]
    rfl
  have hnbd : ∀ z ∈ BulkPiece.box, (Ψ ∘ fieldPlane) z ∉ (𝓡∂ 2).boundary Y.carrier := fun z hz => by
    rw [← ModelWithCorners.compl_interior]
    exact not_not.2 (hint (fieldPlane_mem hz).1)
  let P : Piece c G (Ψ '' {z | z ∈ box ∧ z 1 < 17 / 4}) {p} (Ψ (place 0)) W θ :=
  { a := fun j => slotRadius false 0 j
    pt := fun j => Ψ (loop (slotTime false 0 j))
    vec := fun j => drawDeriv Ψ box (loop (slotTime false 0 j))
        (raySign j • loopVel (slotTime false 0 j))
    out := fun _ => true
    col := fun _ => A
    part := part
    a_mem := fun j => slotRadius_mem false 0 j
    pt_eq := fun j => by rw [hslotray, hpush _ (loop_mem_box _)]
    vec_eq := fun j => by
      obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_windowRay false (hnE j) (ρ := slotRadius false 0 j)
        ⟨by linarith [(slotRadius_mem false 0 j).1],
          by linarith [(slotRadius_mem false 0 j).2, (discRadius_mem false 0).2]⟩
      refine ⟨t, ht, ?_⟩
      have hev : ∀ᶠ ρ in 𝓝 (slotRadius false 0 j),
          (c.push ∘ W.rayCurve θ j) ρ = Ψ (windowRay false 0 j ρ) := by
        filter_upwards [Icc_mem_nhds (slotRadius_mem false 0 j).1 (slotRadius_mem false 0 j).2]
            with ρ hρ
        rw [Function.comp_apply, hray j ρ hρ, windowRay_eq_loop false (hnE j)
            (abs_le_four false hρ),
          hpush _ (loop_mem_box _)]
      have hsm : ContDiffOn ℝ ∞ (windowRay false 0 j) (Icc 0 (discRadius false 0)) :=
        contDiff_fromDisc.comp_contDiffOn
          (Net.contDiffOn_polar (contDiffOn_rayAngle false 0 j) _)
      have hpt : windowRay false 0 j (slotRadius false 0 j) = loop (slotTime false 0 j) := by
        rw [windowRay_eq_loop false (hnE j)
            (abs_le_four false (Ioo_subset_Icc_self (slotRadius_mem false 0 j))),
          rayTime_slotRadius false (hnE j)]
      refine (hD.mfderivWithin_eq_of_eventually (slotRadius_mem false 0 j) hsm
        (isOpen_box.mem_nhds (hpt ▸ loop_mem_box _)) hev).trans ?_
      rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (discRadius_mem false 0).1 _
        (Ioo_subset_Icc_self (slotRadius_mem false 0 j))), hpt, rayTime_slotRadius false (hnE j),
            mul_smul,
        map_smul]
    col_interior := fun _ _ => rfl
    col_boundary := fun j y hy => absurd (hy ▸ y.2.1) (hnb j)
    out_boundary := fun j hb => absurd hb (hnb j)
    image_subset := by
      rw [himage]
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inl ⟨Ψ z, ⟨z, ⟨L₀.image_subset hz, hlow z hz⟩, rfl⟩, hpush z (L₀.image_subset hz)⟩
    meet := by
      intro y hy hyi
      rw [himage] at hyi
      obtain ⟨z, hz, e⟩ := hyi
      have hzb := L₀.image_subset hz
      obtain rfl : Ψ z = y := c.injective_push ((hpush z hzb).trans e)
      obtain ⟨t, ht, rfl⟩ := exists_time_of_mem_fieldPart p hz ((hG z hzb).1 hy)
      exact harc t ht
    covered := fun j ρ hρ => by
      have hρW : ρ ∈ Icc 0 (discRadius false 0) :=
          ⟨hρ.1, hρ.2.trans (slotRadius_mem false 0 j).2.le⟩
      rw [hray j ρ hρW, windowRay_eq_loop false (hnE j) (abs_le_four false hρW), hpush _
          (loop_mem_box _)]
      obtain ⟨hw0, hw1⟩ : 2 * arcsin (ρ / 4) ∈ Icc 0 (slotWidth false 0 j) := by
        rcases hρ.2.lt_or_eq with h | h
        · exact Ico_subset_Icc_self (two_arcsin_lt_slotWidth false (hnE j) ⟨hρ.1, h⟩)
        · rw [h, two_arcsin_slotRadius false (hnE j)]
          exact ⟨(slotWidth_mem false 0 j).1.le, le_rfl⟩
      have ht : rayTime 0 j ρ ∈ Icc (slotTime false 0 0) (slotTime false 0 1) := by
        obtain ⟨-, -, -, h4, -, -⟩ := field_times
        have h3 : slotTime false 0 0 < vertexAngle 0 := by
          have := field_times
          simp [vertexAngle]
          linarith
        fin_cases j <;> simp [rayTime, raySign, slotWidth, vertexAngle] at hw1 h3 h4 ⊢ <;>
          constructor <;> linarith
      rcases loop_mem_fieldPart (A := A) (X := Y) p ht with ⟨d, q, hq, e⟩ | ⟨t, ht', e⟩
      · exact Or.inl ⟨d, q, hq, congrArg Ψ e⟩
      · refine Or.inr ⟨(1 : Fin 3), fun p' above h => ?_, t, ht', congrArg Ψ e⟩
        have : (1 : Fin 3) = if above then 0 else 2 := (hvert p' above _ h).1
        revert this
        cases above <;> decide
    shapes := fun d => by
      cases d <;>
        simp [part, L₀, fieldPart, BulkPiece.plainLegs, PlanePart.toLocalPart, CouponKind.bottom,
          CouponKind.top]
    top_slot := fun d i j hi => by
      rcases BulkPiece.slot_plainLegs hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        refine ⟨iff_of_true ?_ (hnb j), fun b => ?_⟩ <;>
        simp [part, L₀, fieldPart, PlanePart.toLocalPart, CouponKind.RunsToEdge]
    top_inner := fun d i r₀ hi => by
      obtain ⟨rfl, rfl, rfl⟩ := BulkPiece.inner_plainLegs hi
      exact ⟨p, rfl, rfl, true, rfl, rfl⟩
    bottom_slot := fun j hj => absurd hj (by simp)
    line_bottom := fun d hd => by
      cases d <;> simp [part, L₀, fieldPart, PlanePart.toLocalPart, CouponKind.IsOnLine] at hd
    free := fun r₀ e => by
      refine (BulkPiece.free_plainLegs r₀ e).trans
        (and_congr_right fun _ => ⟨fun h => Or.inl ?_, ?_⟩)
      · fin_cases r₀
        · exact ⟨p, true, true, rfl, rfl⟩
        · exact absurd rfl h
        · exact ⟨p, false, true, rfl, rfl⟩
      · rintro (⟨p', above, h⟩ | ⟨b, h⟩)
        · obtain ⟨rfl, -⟩ := hvert p' above r₀ h
          cases above <;> decide
        · exact absurd h (hnleg b r₀)
    inner := fun r₀ => by
      by_cases h : ∃ p' above, part.IsVertical p' above r₀
      · exact Or.inl ⟨h, fun t ht => hdeep _ (L₀.core_mem r₀ ht)⟩
      · refine Or.inr (Or.inr ⟨fun p' above hv => h ⟨p', above, hv⟩, fun b => hnleg b r₀,
          fun t ht => ⟨⟨Ψ (L₀.core r₀ t), ?_, hpush _ (L₀.core_mem r₀ ht)⟩,
            hdeep _ (L₀.core_mem r₀ ht)⟩⟩)
        have hr1 : r₀ = (1 : Fin 3) := by
          fin_cases r₀
          · exact absurd ⟨p, true, true, rfl, rfl⟩ h
          · rfl
          · exact absurd ⟨p, false, true, rfl, rfl⟩ h
        subst hr1
        exact (hG _ (L₀.core_mem _ ht)).2 (loop_mem_net _)
    crosses := fun d hd => by
      cases d <;> simp [part, L₀, fieldPart, PlanePart.toLocalPart, CouponKind.IsOnLine] at hd
    deeper := fun d _ q hq => hdeep _ (L₀.square_mem d hq)
    collar := fun b hb => absurd (hb ▸ Y.bdryPt_boundary b) hcp
    bulk_at := fun b d hd => by
      cases d <;> simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd <;> simp [hd]
    bulkField := fun b hb => ⟨true, by rw [mem_singleton_iff.1 hb]; rfl, fun d hd => by
      cases d
      · simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd
      · rfl⟩
    pair := fun b hb => ⟨false, by rw [mem_singleton_iff.1 hb]; rfl, fun d hd => by
      cases d
      · rfl
      · simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd⟩
    boundaryField_at := fun b d hd => by
      cases d <;> simp [part, L₀, fieldPart, PlanePart.toLocalPart] at hd
    boundaryField := fun b hb => absurd (hb ▸ Y.bdryPt_boundary b) hcp
    fills := fun d => fills_fieldSquare c hΨ hinj hpush hG d }
  refine ⟨P, rfl, fun _ => rfl, fun d => ⟨d, rfl, fun q _ => rfl⟩,
    ?_, ?_, ⟨fun d hd q hq => ?_, fun above r₀ hv => ?_⟩, fun above r₀ hv s hs => ?_,
    fun r₀ hn s hs => ?_⟩
  · rw [← hcomp]
    refine ⟨hO, BulkPiece.Icc_subset_preimage, fun q hq q' hq' e => BulkPiece.toPlane_injective
      (hDf.injOn (openBox_subset hq) (openBox_subset hq') e), hΦs,
      fun q hq => hint (fieldPlane_mem (openBox_subset hq)).1, fun q hq => ?_, hΦ0, a, ha, hup⟩
    rw [hdΦ q hq (1, 0), hdΦ q hq (0, 1)]
    exact hposf _ (openBox_subset hq) _ _ (by simp [area, toPlane_apply])
  · rw [← hcomp]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨fieldPlane (toPlane q), ⟨(fieldPlane_mem (openBox_subset hq)).1,
      (fieldPlane_mem (openBox_subset hq)).2 hq⟩, rfl⟩
  · cases d
    · simp [P, part, L₀, fieldPart, PlanePart.toLocalPart] at hd
    · show Ψ (affineSquare (fieldCorner true) (fieldBase true) (fieldSide true) q) = Ψ (fieldMap _)
      rw [fieldSquare_apply, fieldMap_of_le _ (by linarith [hq.2.1]), if_pos rfl]
      congr 1
      ext i
      fin_cases i <;> simp <;> ring
  · obtain ⟨rfl, -⟩ := hvert p above r₀ hv
    obtain ⟨f, ν, h1, h2, h3, h4, h5, h6, ⟨t, ht, h7⟩, h8, h9, h10⟩ :=
      exists_lift_stub D hDf hnbd p hΦ0 ha hup hposf above
    have heq : EqOn ((Ψ ∘ fieldPlane) ∘ stub (if above then 1 else 3))
        (fun s => Ψ (fieldCore (if above then 0 else 2) s)) (Icc 0 1) := fun s hs => by
      show Ψ (fieldPlane (stub _ s)) = Ψ (fieldCore (if above then (0 : Fin 3) else 2) s)
      rw [fieldPlane_stub _ hs]
      cases above <;> rfl
    rw [hcomp] at h3 h9
    refine ⟨f, ν, h1, h2, h3, h4, h5, ?_, ⟨t, ht, ?_⟩, h8, h9, h10⟩
    · rw [h6]
      exact Prod.ext (heq (right_mem_Icc.2 zero_le_one)) rfl
    · rw [h7]
      congr 1
      unfold curveVelocity
      rw [mfderivWithin_congr (f := fun s => (Ψ (fieldCore (if above then 0 else 2) s), (0 : ℝ)))
        (f₁ := fun s => (((Ψ ∘ fieldPlane) ∘ stub (if above then 1 else 3)) s, (0 : ℝ)))
        (fun s hs => Prod.ext (heq hs) rfl) (Prod.ext (heq (right_mem_Icc.2 zero_le_one)) rfl)]
      rfl
  · obtain ⟨rfl, -⟩ := hvert p above r₀ hv
    show Ψ (fieldCore (if above then (0 : Fin 3) else 2) s) = Ψ (fieldMap _)
    rw [fieldMap_of_le _ (show (4 / 5 : ℝ) ≤ 9 / 10 + s / 10 by linarith [hs.1])]
    congr 1
    cases above <;> ext i <;> fin_cases i <;> simp [fieldCore, fieldStub] <;> ring
  · show Ψ (fieldCore r₀ s) = _
    fin_cases r₀
    · exact absurd ⟨true, rfl, rfl⟩ (hn p true)
    · rfl
    · exact absurd ⟨true, rfl, rfl⟩ (hn p false)

end DefectTQFT.FRS.CapPiece

end
