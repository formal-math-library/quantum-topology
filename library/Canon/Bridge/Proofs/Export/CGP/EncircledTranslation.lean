import Canon.Bridge.Proofs.Export.CGP.EncircledBox
import Canon.Bridge.Proofs.Export.CGP.EncircledLoop
import Canon.Bridge.Proofs.Export.CGP.SpaceBand

/-!
# A circle round a straight bundle of space

The union of a straight bundle of space with the flat circle framed radially is isotopic to a
graph that shows the encircling tangle in the model cube and the bundle in the model chart outside.

## Main results

* `Export.EncircledTranslation.exists_isEncirclingPicture`
* `Export.EncircledTranslation.isStraightBundle_of_isEncirclingPicture`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function RibbonGraphB Real
open scoped Manifold ContDiff

noncomputable section

namespace Export.EncircledTranslation

open Skein (quarterTurn quarterTurn_apply quarterTurn_symm_apply)

open Canon (bundleCylinder TangleEnd)
open Canon.Skein (modelBox closedBox lanePlace widthMap)
open Canon.Skein.Encircled (side)
open RibbonSkein.OtherBridge
open RibbonSkein.EmbeddedRibbonGraph (Isotopic)
open RibbonDiagramB.OtherBridge (nest)
open SpacePictures SpaceAxes EncircledLoop EncircledBox

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {R : InManifold V o₃} {s : List (V × Bool)}

/-- A quarter turn about a coordinate axis is an isotopy of every ribbon graph. -/
theorem isotopic_turn (T : InManifold V o₃) (e : Space ≃L[ℝ] Space)
    (he : 0 < (e : Space →L[ℝ] Space).det) (i j : Fin 3) (hij : i ≠ j)
    (hp : ∀ p, e p = p + ((-p i - p j) • EuclideanSpace.single i (1 : ℝ) +
      (p i - p j) • EuclideanSpace.single j (1 : ℝ))) :
    Isotopic T (T.mapDiffeomorph e.toDiffeomorph (preserves_linear e he)) := by
  obtain ⟨G, hG⟩ := exists_graph_isPictureOf (o := o₃) T
  exact isotopic_of_isIsotopic (isIsotopic_map_turn e i j hij hp) hG (isPictureOf_map hG e he)

/-- The first half of the isotopy: the bundle with the circle turned into the axes of bundles. -/
theorem exists_turned_union (o : Bool) (U : V)
    {L : Knot.FramedLink Space 1}
    (hcurve : ∀ t, L.toFun 0 t = !₂[cos t, (if o then (1 : ℝ) else -1) * sin t, 0])
    (hframing : ∀ t, L.framing 0 t = L.toFun 0 t) {RC : InManifold V o₃}
    (hRC : IsUnionWithLink R L (fun _ => U) RC) :
    (RC.mapDiffeomorph quarterTurn.symm.toDiffeomorph (preserves_linear _ det_pos.2.1)).coupons =
        (R.mapDiffeomorph quarterTurn.symm.toDiffeomorph (preserves_linear _ det_pos.2.1)).coupons ∧
      (RC.mapDiffeomorph quarterTurn.symm.toDiffeomorph (preserves_linear _ det_pos.2.1)).strands =
        (R.mapDiffeomorph quarterTurn.symm.toDiffeomorph
          (preserves_linear _ det_pos.2.1)).strands ∪ circleStrands o U := by
  refine ⟨congrArg (image _) hRC.2.1, ?_⟩
  show _ '' RC.strands = _ '' R.strands ∪ _
  rw [hRC.2.2, image_union]
  congr 1
  have hd : ∀ (x v : Space),
      (mfderiv (𝓡 3) (𝓡 3) (⇑quarterTurn.symm.toDiffeomorph) x v : Space) = quarterTurn.symm v :=
    fun x v => by
      rw [show (⇑quarterTurn.symm.toDiffeomorph : Space → Space) = ⇑quarterTurn.symm from rfl,
        mfderiv_linear]
      rfl
  have hfun : L.toFun 0 = fun t => !₂[cos t, side o * sin t, 0] := funext fun t => by
    rw [hcurve]
    cases o <;> simp [side]
  have hderiv : ∀ t, deriv (L.toFun 0) t = !₂[-sin t, side o * cos t, 0] := fun t => by
    rw [hfun]
    exact (Canon.Skein.Encircled.hasDerivAt_coords (hasDerivAt_cos t)
      ((hasDerivAt_sin t).const_mul (side o)) (hasDerivAt_const t (0 : ℝ))).deriv
  have hturn : ∀ t, quarterTurn.symm (!₂[cos t, side o * sin t, 0] : Space) =
        !₂[cos (t - side o * (π / 2)), side o * sin (t - side o * (π / 2)), 0] ∧
      quarterTurn.symm (!₂[-sin t, side o * cos t, 0] : Space) =
        !₂[-sin (t - side o * (π / 2)), side o * cos (t - side o * (π / 2)), 0] := fun t => by
    constructor <;> ext i <;> fin_cases i <;>
      cases o <;>
        simp [quarterTurn_symm_apply, side, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
          Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨i, t, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨t - side o * (π / 2), x, hx, y, hy, w, sigma_tangent_ext ?_ (Prod.ext ?_
      (Prod.ext ?_ rfl))⟩
    · show quarterTurn.symm (L.toFun 0 t) = _
      rw [hfun]
      exact (hturn t).1
    · refine (hd _ (x • deriv (L.toFun 0) t)).trans ?_
      rw [map_smul, hderiv, (hturn t).2]
    · refine (hd _ (y • L.framing 0 t + w • deriv (L.toFun 0) t)).trans ?_
      rw [map_add, map_smul, map_smul, hderiv, hframing, hfun, (hturn t).1, (hturn t).2]
  · rintro _ ⟨φ, x, hx, y, hy, w, rfl⟩
    have hφ : φ + side o * (π / 2) - side o * (π / 2) = φ := add_sub_cancel_right _ _
    obtain ⟨h1, h2⟩ := hturn (φ + side o * (π / 2))
    rw [hφ] at h1 h2
    refine ⟨_, ⟨0, φ + side o * (π / 2), x, hx, y, hy, w, rfl⟩, sigma_tangent_ext ?_
      (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · show quarterTurn.symm (L.toFun 0 (φ + side o * (π / 2))) = _
      rw [hfun]
      exact h1
    · refine (hd _ (x • deriv (L.toFun 0) (φ + side o * (π / 2)))).trans ?_
      rw [map_smul, hderiv, h2]
    · refine (hd _ (y • L.framing 0 (φ + side o * (π / 2)) +
        w • deriv (L.toFun 0) (φ + side o * (π / 2)))).trans ?_
      rw [map_add, map_smul, map_smul, hderiv, hframing, hfun, h1, h2]

omit [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] in
/-- The nested row is the one the notion names. -/
theorem nest_eq_foldr (s : List (V × Bool)) : nest s =
    s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [List.foldr_cons, ← ih]; rfl

/-- A straight bundle in the cylinder of radius `2` is one in the box that the chart takes onto
the model cube. -/
lemma isStraightBundle_box
    (hR : IsStraightBundle R s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2) :
    IsStraightBundle R s (Icc (-(4 / 3)) (4 / 3) ×ˢ Icc (-(4 / 3)) (4 / 3)) 1 (-(3 / 2))
      (3 / 2) := by
  have hD : ∀ x y : ℝ, (x, y) ∈ Icc (-(4 / 3) : ℝ) (4 / 3) ×ˢ Icc (-(4 / 3) : ℝ) (4 / 3) →
      x ^ 2 + y ^ 2 ≤ 2 ^ 2 := fun x y ⟨hx, hy⟩ => by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hI : ∀ t : ℝ, t ∈ Icc (-(3 / 2) : ℝ) (3 / 2) → t ∈ Icc (-2 : ℝ) 2 :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨fun z hz hd ht => hR.1 z hz (hD _ _ hd) (hI _ ht), fun j t ht => hR.2.1 j t (hI t ht),
    fun w hw q hq => hR.2.2 w hw q ⟨hD _ _ hq.1, hI _ hq.2⟩⟩

variable [BraidedCategory V] [Canon.RibbonCategory V]

/-- **The circle round the bundle.** -/
theorem exists_isEncirclingPicture (o : Bool) (U : V)
    (hR : IsStraightBundle R s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2)
    {L : Knot.FramedLink Space 1}
    (hcurve : ∀ t, L.toFun 0 t = !₂[cos t, (if o then (1 : ℝ) else -1) * sin t, 0])
    (hframing : ∀ t, L.framing 0 t = L.toFun 0 t) {RC : InManifold V o₃}
    (hRC : IsUnionWithLink R L (fun _ => U) RC) :
    ∃ S, Isotopic RC S ∧ IsEncirclingPicture o U s R S := by
  obtain ⟨dq, dq', dt, dc, dm⟩ := det_pos
  obtain ⟨hBc, hBs⟩ := exists_turned_union o U hcurve hframing hRC
  set A := R.mapDiffeomorph quarterTurn.symm.toDiffeomorph (preserves_linear _ dq') with hA
  set B := RC.mapDiffeomorph quarterTurn.symm.toDiffeomorph (preserves_linear _ dq')
  have hd : ∀ (x v : Space),
      (mfderiv (𝓡 3) (𝓡 3) (⇑quarterTurn.symm.toDiffeomorph) x v : Space) = quarterTurn.symm v :=
    fun x v => by
      rw [show (⇑quarterTurn.symm.toDiffeomorph : Space → Space) = ⇑quarterTurn.symm from rfl,
        mfderiv_linear]
      rfl
  have hc : ∀ w ∈ A.coupons, ∀ q, w.1 q ∉ bundleCylinder 2 := by
    rintro _ ⟨w, hw, rfl⟩ q ⟨h1, h2⟩
    refine hR.2.2 w hw q ⟨?_, ?_⟩
    · simpa [quarterTurn_symm_apply, add_comm] using h1
    · simpa [quarterTurn_symm_apply, abs_le] using h2
  have hst : ∀ z ∈ A.strands, z.1 ∈ bundleCylinder 2 → ∃ j : Fin s.length,
      z.1 0 = lanePlace s.length j ∧ z.1 1 = 0 ∧ z.2.2.2 = (s.get j).1 ∧
      (∃ v : ℝ, 0 < v ∧ (z.2.1 : Space) =
        (bif (s.get j).2 then v else -v) • EuclideanSpace.single 2 1) ∧
      WithLp.ofLp (z.2.2.1 : Space) 0 = 0 ∧ WithLp.ofLp (z.2.2.1 : Space) 1 < 0 := by
    rintro _ ⟨⟨p, τ, n, X⟩, hz, rfl⟩ ⟨h1, h2⟩
    obtain ⟨j, e0, e1, hcol, ⟨x, hx, hτ⟩, y, hy, w, hn⟩ := hR.1 _ hz
      (by simpa [quarterTurn_symm_apply, add_comm] using h1)
      (by simpa [quarterTurn_symm_apply, abs_le] using h2)
    change p 0 = 0 at e0
    change p 1 = bundleLane 1 s.length j at e1
    refine ⟨j, ?_, ?_, hcol, ⟨x, hx, ?_⟩, ?_, ?_⟩
    · show quarterTurn.symm p 0 = _
      simp [quarterTurn_symm_apply, e1, bundleLane, lanePlace]
    · show quarterTurn.symm p 1 = 0
      simp [quarterTurn_symm_apply, e0]
    · refine (hd p τ).trans ((congrArg quarterTurn.symm hτ).trans ?_)
      have key : ∀ a : ℝ, quarterTurn.symm (a • EuclideanSpace.single 2 1 : Space) =
          (a • EuclideanSpace.single 2 1 : Space) := fun a => by
        ext i
        fin_cases i <;> simp [quarterTurn_symm_apply]
      refine (key _).trans (congrArg (fun a : ℝ => (a • EuclideanSpace.single 2 1 : Space)) ?_)
      cases (s.get j).2 <;> simp [outward]
    all_goals
      have key : quarterTurn.symm (y • EuclideanSpace.single 0 1 +
          w • EuclideanSpace.single 2 1 : Space) = !₂[0, -y, w] := by
        ext i
        fin_cases i <;> simp [quarterTurn_symm_apply]
      have hn' := (hd p n).trans ((congrArg quarterTurn.symm hn).trans key)
    · exact (congrArg (fun v : Space => v 0) hn').trans (by simp)
    · exact (congrArg (fun v : Space => v 1) hn').trans_lt (by simpa using hy)
  obtain ⟨T, hTA, hTb, hTu⟩ := SpaceBand.exists_graph_bundle A s hc hst fun j t ht => by
    obtain ⟨z, hz, hz1⟩ := hR.2.1 j t ht
    refine ⟨_, mem_image_of_mem _ hz, ?_⟩
    show quarterTurn.symm z.1 = _
    rw [hz1]
    ext i
    fin_cases i <;> simp [quarterTurn_symm_apply, bundleLane, lanePlace]
  obtain ⟨hdis, G, hG, hGiso⟩ := exists_isPictureOf_circle o U hTb hTA hBc hBs
  obtain ⟨S, P, f, E, E', hiso, hP, hout, hf, hf0, hf1, hdef, hE', hin⟩ :=
    exists_boxed_picture o U hTb hTu hdis hTA fun z hz hm => by
      obtain ⟨j, -, -, -, ⟨v, hv, hτ⟩, h0, h1⟩ := hst z hz hm
      exact ⟨⟨_, by cases (s.get j).2 <;> simp [hv.ne'], hτ⟩, h0, h1⟩
  set P₁ := P.mapDiffeomorph tiltTurn.toDiffeomorph (preserves_linear _ dt)
  set P₂ := P₁.mapDiffeomorph quarterTurn.toDiffeomorph (preserves_linear _ dq)
  have hC : ∀ x : Space, quarterTurn.symm x ∈ tiltTurn.symm ⁻¹' closedBox ↔
      x ∈ ({p | ∀ i, |p i| ≤ 1} : Set Space) := fun x => by
    have e : tiltTurn.symm (quarterTurn.symm x) = !₂[x 1, x 2, x 0] := by
      rw [ContinuousLinearEquiv.symm_apply_eq]
      ext i
      fin_cases i <;> simp [quarterTurn_symm_apply, tiltTurn_apply]
    show tiltTurn.symm (quarterTurn.symm x) ∈ closedBox ↔ _
    rw [e]
    refine ⟨fun h i => ?_, fun h i => ?_⟩
    · fin_cases i
      exacts [by simpa using h 2, by simpa using h 0, by simpa using h 1]
    · fin_cases i
      exacts [by simpa using h 1, by simpa using h 2, by simpa using h 0]
  refine ⟨P₂, ?_, isStraightBundle_box hR, ⟨R.mapDiffeomorph modelScaling.toDiffeomorph (preserves_linear _ dm),
    ⟨rfl, rfl⟩, ?_⟩, fun y => f (2 * y - 1), nest s, E, E', nest_eq_foldr s, ?_, fun y => ?_, ?_,
    ?_, hdef, hE', ?_⟩
  · refine Relation.EqvGen.trans _ _ _ (isotopic_turn RC _ dq' 1 0 (by decide) fun p => ?_)
      (Relation.EqvGen.trans _ _ _ (isotopic_of_isIsotopic (Relation.EqvGen.trans _ _ _ hGiso hiso)
        hG hP) (Relation.EqvGen.trans _ _ _ (isotopic_turn P _ dt 1 2 (by decide) fun p => ?_)
          (isotopic_turn P₁ _ dq 0 1 (by decide) fun p => ?_))) <;>
      ext i <;> fin_cases i <;>
      simp [quarterTurn_symm_apply, quarterTurn_apply, tiltTurn_apply] <;> ring
  · have hK : ∀ x : Space, quarterTurn.symm x ∈ tiltTurn.symm ⁻¹' modelBoxᶜ ↔
        x ∈ (openModelCubeᶜ : Set Space) := fun x => by
      have e : tiltTurn.symm (quarterTurn.symm x) = !₂[x 1, x 2, x 0] := by
        rw [ContinuousLinearEquiv.symm_apply_eq]
        ext i
        fin_cases i <;> simp [quarterTurn_symm_apply, tiltTurn_apply]
      show tiltTurn.symm (quarterTurn.symm x) ∉ modelBox ↔ _
      rw [e]
      refine not_congr ⟨fun h i => ?_, fun h i => ?_⟩
      · fin_cases i
        exacts [by simpa using h 2, by simpa using h 0, by simpa using h 1]
      · fin_cases i
        exacts [by simpa using h 1, by simpa using h 2, by simpa using h 0]
    rw [show (openModelCubeᶜ : Set Space) =
      quarterTurn.symm ⁻¹' (tiltTurn.symm ⁻¹' modelBoxᶜ) from Set.ext fun x => (hK x).symm,
      part_mapDiffeomorph _ _ dq, part_mapDiffeomorph _ _ dt, hout, ← part_mapDiffeomorph _ _ dt,
      ← part_mapDiffeomorph _ _ dq]
    refine congrArg (fun T : InManifold V o₃ => ManifoldFigure.part T.figure _) ?_
    have d₁ := det_trans_pos dq' dc
    rw [hA, mapDiffeomorph_trans R _ _ _ dq' dc d₁ fun _ => rfl,
      mapDiffeomorph_trans R _ _ _ d₁ dt (det_trans_pos d₁ dt) fun _ => rfl,
      mapDiffeomorph_trans R _ _ _ (det_trans_pos d₁ dt) dq dm quarterTurn_tiltTurn_chartTurn]
  · exact hf.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · have h : HasDerivAt (fun y => f (2 * y - 1)) (deriv f (2 * y - 1) * 2) y :=
      (hf.contDiff.differentiable (by simp) _).hasDerivAt.comp y
        (((hasDerivAt_id y).const_mul 2).sub_const 1 |>.congr_deriv (mul_one 2))
    rw [h.deriv]
    exact mul_pos (hf.deriv_pos _) two_pos
  · simpa using hf0
  · norm_num [hf1]
  · rw [show ({p | ∀ i, |p i| ≤ 1} : Set Space) =
      quarterTurn.symm ⁻¹' (tiltTurn.symm ⁻¹' closedBox) from Set.ext fun x => (hC x).symm,
      part_mapDiffeomorph _ _ dq, part_mapDiffeomorph _ _ dt, hin]
    have hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ (widthMap f) := Canon.Skein.contMDiff_widthMap hf.contDiff
    have hψ : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (widthMap f ∘ slabChart (-1) 1) z :=
      fun z => (hφ.mdifferentiable (by simp) _).comp z
        (mdifferentiableAt_iff_differentiableAt.2 (contDiff_slabChart.differentiable (by simp) z))
    have hlin : ∀ (e : Space ≃L[ℝ] Space) z, MDifferentiableAt (𝓡 3) (𝓡 3) (⇑e) z := fun e z =>
      e.toDiffeomorph.mdifferentiable (by simp) z
    rw [← Figure.image_comp (I := 𝓡 3) (I' := 𝓡 3) _ (⇑tiltTurn) E.figure (fun z _ => hψ z.1)
        fun z _ => hlin _ _,
      ← Figure.image_comp (I := 𝓡 3) (I' := 𝓡 3) _ (⇑quarterTurn) E.figure
        (fun z _ => (hlin _ _).comp z.1 (hψ z.1)) fun z _ => hlin _ _]
    refine congrArg (fun φ => Figure.image (𝓡 3) φ E.figure) (funext fun p => ?_)
    ext i
    fin_cases i <;>
      simp [quarterTurn_apply, tiltTurn_apply, widthMap, slabChart, cubeToModel]; ring

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- **Rows outside the cube.** A graph that shows the encircling picture of a straight bundle has
straight rows below and above the cube. -/
theorem isStraightBundle_of_isEncirclingPicture {o : Bool} {U : V} {S : InManifold V o₃}
    (hR : IsStraightBundle R s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2)
    (h : IsEncirclingPicture o U s R S) {a b : ℝ} (ha : -(4 / 3) ≤ a) (hb : b ≤ 4 / 3)
    (hab : b ≤ -1 ∨ 1 ≤ a) :
    IsStraightBundle S s (Icc (-1) 1 ×ˢ Icc (-1) 1) (3 / 4) a b := by
  obtain ⟨-, ⟨R', hR', hpart⟩, -⟩ := h
  have hout : ∀ x : Space, x 2 ∈ Icc a b → x ∈ (openModelCubeᶜ : Set Space) :=
    fun x hx hm => by
      have := abs_lt.1 (hm 2)
      rcases hab with hab | hab <;> linarith [hx.1, hx.2]
  have hback : ∀ p : Space, (modelChart p 0, modelChart p 1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
      modelChart p 2 ∈ Icc a b →
      (p 0, p 1) ∈ {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 ≤ 2 ^ 2} ∧ p 2 ∈ Icc (-2 : ℝ) 2 :=
    fun p h1 h2 => by
    simp [modelChart] at h1 h2
    exact ⟨by show p 0 ^ 2 + p 1 ^ 2 ≤ 2 ^ 2; nlinarith, by constructor <;> linarith⟩
  have hd : ∀ x v : Space, (mfderiv (𝓡 3) (𝓡 3) modelChart x v : Space) = modelScaling v :=
    fun x v => by
      rw [show modelChart = ⇑modelScaling from rfl, mfderiv_linear]
      rfl
  refine ⟨fun z hz hD hI => ?_, fun j t ht => ?_, fun w hw q hq => ?_⟩
  · obtain ⟨hz', -⟩ := (congrArg Prod.fst hpart).subset ⟨hz, hout _ hI⟩
    obtain ⟨⟨p, τ, n, X⟩, hp, rfl⟩ := hR'.1.subset hz'
    obtain ⟨h1, h2⟩ := hback p hD hI
    obtain ⟨j, e0, e1, hcol, ⟨x, hx, hτ⟩, y, hy, w, hn⟩ := hR.1 _ hp h1 h2
    change p 0 = 0 at e0
    change p 1 = bundleLane 1 s.length j at e1
    refine ⟨j, ?_, ?_, hcol, ⟨2 / 3 * x, by positivity, ?_⟩, 3 / 4 * y, by positivity,
      2 / 3 * w, ?_⟩
    · show modelChart p 0 = 0
      simp [modelChart, e0]
    · show modelChart p 1 = _
      simp [modelChart, e1, bundleLane]
    · refine (hd p τ).trans ((congrArg modelScaling hτ).trans ?_)
      show modelChart _ = _
      ext i
      fin_cases i <;> simp [modelChart]
      ring
    · have key :
          modelChart (y • EuclideanSpace.single 0 1 + w • EuclideanSpace.single 2 1 : Space) =
          ((3 / 4 * y) • EuclideanSpace.single 0 1 +
            (2 / 3 * w) • EuclideanSpace.single 2 1 : Space) := by
        ext i
        fin_cases i <;> simp [modelChart]
      exact (hd p n).trans ((congrArg modelScaling hn).trans key)
  · obtain ⟨z, hz, hz1⟩ := hR.2.1 j (3 / 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp : modelChart z.1 = !₂[0, bundleLane (3 / 4) s.length j, t] := by
      rw [hz1]
      ext i
      fin_cases i <;> simp [modelChart, bundleLane]
      ring
    obtain ⟨hz', -⟩ := (congrArg Prod.fst hpart).symm.subset
      ⟨hR'.1.symm.subset (mem_image_of_mem _ hz), hout _ (by
        show modelChart z.1 2 ∈ Icc a b
        rw [hp]
        simpa using ht)⟩
    exact ⟨_, hz', hp⟩
  · obtain ⟨hw', -⟩ := (congrArg Prod.snd hpart).subset ⟨hw, w.1 q, ⟨q, rfl⟩, hout _ hq.2⟩
    obtain ⟨w₀, hw₀, rfl⟩ := hR'.2.subset hw'
    exact hR.2.2 w₀ hw₀ q (hback (w₀.1 q) hq.1 hq.2)

end Export.EncircledTranslation

end
