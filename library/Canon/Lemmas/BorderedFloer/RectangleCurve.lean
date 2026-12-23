/-
The rectangle with two chords at different heights on the standard diagram of the solid torus.
-/
import Canon.Lemmas.BorderedFloer.ConformalRectangle
import Canon.Lemmas.BorderedFloer.EmbeddedDomain
import Canon.Lemmas.BorderedFloer.SolidTorusCrossing
import Canon.Lemmas.BorderedFloer.TriangleCurve

/-!
# The rectangle with two chords

On the standard diagram of the solid torus the lower half of the square is a domain from the one
generator to itself with the chords from the second to the third point and, higher, from the
first to the second.  It is the image of the closed disc under the conformal map to the rectangle,
so for the complex structure of the torus it is a curve.

## Main definitions

* `BorderedFloer.RectangleCurve.rectangleMap`: the map of the disc.
* `BorderedFloer.RectangleCurve.chordSets`: the chords.

## Main results

* `BorderedFloer.RectangleCurve.isCurve_rectangle`: the curve.
* `BorderedFloer.RectangleCurve.embeddedIndex_rectangle`: its embedded index is one.
-/

noncomputable section

open Set Filter HeegaardFloer HeegaardFloer.AngleTorus
open scoped Manifold ContDiff Topology Real

namespace BorderedFloer.RectangleCurve

open AnalyticDiagramTest Canon.Models Canon.Models.CayleyDisc ConformalRectangle
open TriangleCurve (vertex val_vertex exp_eq_exp_iff mem_punctures strip_side norm_eq_one_of_edge
  strip_vertex)
open TrivialStrip (bottom top strip coord)
open SolidTorusCrossing (gen point)

/-! ### The map -/

/-- The conformal map of the disc onto the rectangle. -/
def lift : ℂ → ℂ := exists_conformal.choose

/-- The point of the circle that goes to the corner `0`. -/
def second : ℂ := exists_conformal.choose_spec.choose

theorem lift_spec : ContinuousOn lift (Metric.closedBall 0 1) ∧ InjOn lift {z | ‖z‖ ≤ 1} ∧
    DifferentiableOn ℂ lift (Metric.ball 0 1) ∧
    lift '' Metric.ball 0 1 = openRect ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → lift z ∈ closedRect) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.im ≤ 0 → (lift z).im = -π) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.im →
      (lift z).re = 2 * π ∨ (lift z).im = 0 ∨ (lift z).re = 0) ∧
    lift 1 = 2 * π - π * Complex.I ∧ lift (-1) = -(π * Complex.I) ∧ lift Complex.I = 2 * π ∧
    lift second = 0 ∧ ‖second‖ = 1 ∧ second.re < 0 ∧ 0 < second.im ∧
    (∀ U ∈ 𝓝 Complex.I, (∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ Complex.I ∧ (lift z).re = 2 * π) ∧
      ∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ Complex.I ∧ (lift z).im = 0) ∧
    ∀ U ∈ 𝓝 second, (∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ second ∧ (lift z).im = 0) ∧
      ∃ z ∈ U, ‖z‖ = 1 ∧ z ≠ second ∧ (lift z).re = 0 :=
  exists_conformal.choose_spec.choose_spec

theorem lift_mem {z : ℂ} (hz : ‖z‖ ≤ 1) : lift z ∈ closedRect := lift_spec.2.2.2.2.1 z hz

theorem lift_I : lift Complex.I = 2 * π := lift_spec.2.2.2.2.2.2.2.2.2.1

theorem lift_second : lift second = 0 := lift_spec.2.2.2.2.2.2.2.2.2.2.1

theorem second_spec : ‖second‖ = 1 ∧ second.re < 0 ∧ 0 < second.im :=
  ⟨lift_spec.2.2.2.2.2.2.2.2.2.2.2.1, lift_spec.2.2.2.2.2.2.2.2.2.2.2.2.1,
    lift_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem continuous_lift_val : Continuous fun q : CayleyDisc.Surface => lift (val q) :=
  lift_spec.1.comp_continuous continuous_val fun q => mem_closedBall_zero_iff.2 (norm_val_le q)

/-- The map of the disc to the torus. -/
def rectangleMap (q : CayleyDisc.Surface) : solidTorus.Surface := proj (lift (val q))

theorem continuous_rectangleMap : Continuous rectangleMap :=
  continuous_proj.comp continuous_lift_val

/-- The second puncture at east infinity. -/
def secondVertex : CayleyDisc.Surface :=
  ⟨second, mem_closedBall_zero_iff.2 second_spec.1.le⟩

theorem val_secondVertex : val secondVertex = second := rfl

theorem vertex_ne_secondVertex : vertex ≠ secondVertex := fun h => by
  have h' := congrArg (fun q => (val q).re) h
  simp only [val_vertex, val_secondVertex, Complex.I_re] at h'
  exact second_spec.2.1.ne h'.symm

/-- A turn of the first angle does not move a point of the torus. -/
theorem proj_sub_two_pi (w : ℂ) : proj (w - 2 * π) = proj w := by
  refine Prod.ext ?_ ?_
  · show Circle.exp (w - 2 * π).re = Circle.exp w.re
    rw [show (w - 2 * π).re = w.re - 2 * π by simp, Circle.periodic_exp.sub_eq]
  · show Circle.exp (w - 2 * π).im = Circle.exp w.im
    simp

/-- Exactly the two marked points go to the puncture. -/
theorem rectangleMap_eq_puncture_iff (q : CayleyDisc.Surface) :
    rectangleMap q = solidTorus.puncture ↔
      q ∈ ({vertex, secondVertex} : Set CayleyDisc.Surface) := by
  have hπ := Real.pi_pos
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := lift_mem (norm_val_le q)
  constructor
  · intro h
    have h1 : Circle.exp (lift (val q)).re = 1 := congrArg Prod.fst h
    have h2 : Circle.exp (lift (val q)).im = 1 := congrArg Prod.snd h
    have him : (lift (val q)).im = 0 :=
      (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (h2.trans Circle.exp_zero.symm)
    rcases le_total (lift (val q)).re π with hr | hr
    · have hre : (lift (val q)).re = 0 :=
        (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (h1.trans Circle.exp_zero.symm)
      exact Or.inr (val_injective (lift_spec.2.1 (norm_val_le q) (norm_val_le _)
        ((Complex.ext hre him : lift (val q) = 0).trans lift_second.symm)))
    · have hre : (lift (val q)).re = 2 * π :=
        (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1
          (h1.trans Circle.exp_two_pi.symm)
      exact Or.inl (val_injective (lift_spec.2.1 (norm_val_le q) (norm_val_le _)
        ((Complex.ext (by simp [hre]) (by simp [him]) : lift (val q) = 2 * π).trans lift_I.symm)))
  · rintro (rfl | rfl)
    · show proj (lift Complex.I) = AngleTorus.mk 1 1
      rw [lift_I, ← proj_sub_two_pi, sub_self]
      simp [proj]
    · show proj (lift second) = AngleTorus.mk 1 1
      rw [lift_second]
      simp [proj]

/-- The points of the curves: those with an angle on one of the three circles. -/
theorem mem_alphaSet_iff (q : solidTorus.Surface) :
    (q ∈ solidTorus.alphaSet ↔ q.1 = 1 ∨ q.2 = 1) ∧
      (q ∈ solidTorus.betaSet ↔ q.2 = Circle.exp π) := by
  refine ⟨⟨?_, fun h => ?_⟩, fun h => ?_, fun h => mem_iUnion.2 ⟨(0 : Fin 1), ?_⟩⟩
  · rintro ((h | h) | h)
    · exact Or.inl (congrArg Prod.fst h)
    · obtain ⟨i, -⟩ := mem_iUnion.1 h
      exact i.elim0
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      fin_cases i
      · exact Or.inr ((Set.ext_iff.1 (range_horizontal 1) _).1 hi)
      · exact Or.inl ((Set.ext_iff.1 (range_vertical 1) _).1 hi)
  · rcases h with h | h
    · exact Or.inr (mem_iUnion.2 ⟨(1 : Fin 2), (Set.ext_iff.1 (range_vertical 1) _).2 h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 2), (Set.ext_iff.1 (range_horizontal 1) _).2 h⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (Set.ext_iff.1 (range_horizontal _) _).1 hj
  · exact (Set.ext_iff.1 (range_horizontal _) _).2 h

/-- The lower half circle goes to `β`, the upper one to the arcs. -/
theorem rectangleMap_boundary {q : CayleyDisc.Surface} (hq : ‖val q‖ = 1) :
    (0 ≤ (val q).im → rectangleMap q ∈ solidTorus.alphaSet) ∧
      ((val q).im ≤ 0 → rectangleMap q ∈ range (solidTorus.beta ⟨0, Nat.one_pos⟩)) := by
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · refine ((mem_alphaSet_iff _).1).2 ?_
    rcases lift_spec.2.2.2.2.2.2.1 _ hq hy with h | h | h
    · exact Or.inl (by show Circle.exp _ = 1; rw [h, Circle.exp_two_pi])
    · exact Or.inr (by show Circle.exp _ = 1; rw [h, Circle.exp_zero])
    · exact Or.inl (by show Circle.exp _ = 1; rw [h, Circle.exp_zero])
  · refine (Set.ext_iff.1 (range_horizontal (Circle.exp π)) _).2 ?_
    show Circle.exp _ = Circle.exp π
    rw [lift_spec.2.2.2.2.2.1 _ hq hy, show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]

/-! ### The regions -/

/-- The upper half of the square. -/
def upperRect : Set ℂ := Ioo 0 (2 * π) ×ℂ Ioo 0 π

theorem pieces_spec {T : Set ℂ} (hT : T = openRect ∨ T = upperRect) :
    IsOpen T ∧ Convex ℝ T ∧ InjOn proj T ∧
      proj '' T ⊆ (solidTorus.alphaSet ∪ solidTorus.betaSet)ᶜ := by
  have hπ := Real.pi_pos
  obtain ⟨a, b, rfl, hab⟩ : ∃ a b, T = Ioo 0 (2 * π) ×ℂ Ioo a b ∧
      ((a = -π ∧ b = 0) ∨ (a = 0 ∧ b = π)) := by
    rcases hT with rfl | rfl
    · exact ⟨_, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hd : -π ≤ a ∧ b ≤ π ∧ b - a ≤ π := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨isOpen_Ioo.reProdIm isOpen_Ioo, ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm), fun p hp p' hp' h => ?_, ?_⟩
  · obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hp
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ := hp'
    exact Complex.ext ((exp_eq_exp_iff (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)).1
        (congrArg Prod.fst h))
      ((exp_eq_exp_iff (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.snd h))
  · rintro _ ⟨w, ⟨⟨u1, u2⟩, u3, u4⟩, rfl⟩ h
    have h1 : Circle.exp w.re ≠ 1 := fun e => by
      rcases le_total w.re π with hr | hr
      · have := (exp_eq_exp_iff (b := 0) (abs_lt.2 ⟨by linarith, by linarith⟩)).1
          (e.trans Circle.exp_zero.symm)
        linarith
      · have := (exp_eq_exp_iff (b := 2 * π) (abs_lt.2 ⟨by linarith, by linarith⟩)).1
          (e.trans Circle.exp_two_pi.symm)
        linarith
    have h2 : Circle.exp w.im ≠ 1 := fun e => by
      have := (exp_eq_exp_iff (b := 0) (abs_lt.2 ⟨by linarith, by linarith⟩)).1
        (e.trans Circle.exp_zero.symm)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    have h3 : Circle.exp w.im ≠ Circle.exp π := fun e => by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := (exp_eq_exp_iff (a := w.im + 2 * π) (abs_lt.2 ⟨by linarith, by linarith⟩)).1
          ((Circle.periodic_exp _).trans e)
        linarith
      · have := (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 e
        linarith
    rcases h with h | h
    · exact ((mem_alphaSet_iff _).1.1 h).elim h1 h2
    · exact h3 ((mem_alphaSet_iff _).2.1 h)

/-- The two halves do not meet. -/
theorem disjoint_pieces : Disjoint (proj '' openRect) (proj '' upperRect) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨z, ⟨-, u3, u4⟩, rfl⟩ ⟨w, ⟨-, v3, v4⟩, e⟩
  have := (exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.snd e)
  linarith

/-- Every point off the curves is in one of the halves. -/
theorem exists_piece {q : solidTorus.Surface}
    (hq : q ∉ solidTorus.alphaSet ∪ solidTorus.betaSet) :
    q ∈ proj '' openRect ∪ proj '' upperRect := by
  have rep : ∀ u : Circle, u ≠ 1 → ∃ x ∈ Ioo (0 : ℝ) (2 * π), u = Circle.exp x := fun u hu => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    have e : Circle.exp x = Circle.exp (toIcoMod Real.two_pi_pos 0 x) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Circle.periodic_exp.sub_int_mul_eq]
    have hm : toIcoMod Real.two_pi_pos 0 x ∈ Ico (0 : ℝ) (2 * π) := by
      simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 x
    exact ⟨_, ⟨hm.1.lt_of_ne' fun h => hu (by rw [e, h, Circle.exp_zero]), hm.2⟩, e⟩
  have hnot : q.1 ≠ 1 ∧ q.2 ≠ 1 ∧ q.2 ≠ Circle.exp π :=
    ⟨fun h => hq (Or.inl ((mem_alphaSet_iff q).1.2 (Or.inl h))),
      fun h => hq (Or.inl ((mem_alphaSet_iff q).1.2 (Or.inr h))),
      fun h => hq (Or.inr ((mem_alphaSet_iff q).2.2 h))⟩
  obtain ⟨x, hx, hx'⟩ := rep q.1 hnot.1
  obtain ⟨y, hy, hy'⟩ := rep q.2 hnot.2.1
  have hne : y ≠ π := fun h => hnot.2.2 (hy'.trans (by rw [h]))
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr ⟨⟨x, y⟩, ⟨hx, hy.1, h⟩, Prod.ext hx'.symm hy'.symm⟩
  · exact Or.inl ⟨⟨x, y - 2 * π⟩, ⟨hx, by simp only; linarith, by simp only; linarith [hy.2]⟩,
      Prod.ext hx'.symm ((Circle.periodic_exp.sub_eq y).trans hy'.symm)⟩

/-- The region of a point of either half is that half. -/
theorem connectedComponentIn_piece {T : Set ℂ} (hT : T = openRect ∨ T = upperRect)
    {x : solidTorus.Surface} (hx : x ∈ proj '' T) :
    connectedComponentIn (solidTorus.alphaSet ∪ solidTorus.betaSet)ᶜ x = proj '' T := by
  have hsub := (pieces_spec hT).2.2.2
  refine Subset.antisymm ?_ (((pieces_spec hT).2.1.isPreconnected.image _
    continuous_proj.continuousOn).subset_connectedComponentIn hx hsub)
  have hmem := mem_connectedComponentIn (hsub hx)
  rcases isPreconnected_connectedComponentIn.subset_or_subset
    (isOpenMap_proj _ (pieces_spec (Or.inl rfl)).1) (isOpenMap_proj _ (pieces_spec (Or.inr rfl)).1)
    disjoint_pieces ((connectedComponentIn_subset _ x).trans fun q hq => exists_piece hq)
    with h | h <;> rcases hT with rfl | rfl
  · exact h
  · exact absurd hx (Set.disjoint_left.1 disjoint_pieces (h hmem))
  · exact absurd (h hmem) (Set.disjoint_left.1 disjoint_pieces hx)
  · exact h

/-- The direction of the basepoint is in the upper half. -/
theorem baseRay_subset : solidTorus.baseRay ⊆ proj '' upperRect := by
  rintro _ ⟨t, ht, rfl⟩
  have hπ := Real.pi_gt_three
  refine ⟨rotation.symm (t : ℂ), ?_, ?_⟩
  · have hw : rotation.symm (t : ℂ) = ⟨t * (√2 / 2), t * (√2 / 2)⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, neg_neg]
      apply Complex.ext <;>
        simp [-Complex.ofReal_div, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
        ring
    have hs : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
    have h1 : 0 < t * (√2 / 2) := mul_pos ht.1 (div_pos (Real.sqrt_pos.2 two_pos) two_pos)
    have h2 : t * (√2 / 2) < 1 := by nlinarith [ht.1, ht.2]
    rw [hw]
    exact ⟨⟨h1, by simp only; linarith⟩, h1, by simp only; linarith⟩
  · change proj _ = AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _)
    rw [one_mul, one_mul]
    rfl

/-- Inner points go into the lower half. -/
theorem rectangleMap_interior {q : CayleyDisc.Surface} (hq : ‖val q‖ < 1) :
    rectangleMap q ∈ proj '' openRect :=
  mem_image_of_mem _ (lift_spec.2.2.2.1.le (mem_image_of_mem lift (mem_ball_zero_iff.2 hq)))

/-! ### The curve -/

/-- The chords at the two heights. -/
abbrev chordSets : List (Finset (Fin (4 * 1) × Fin (4 * 1))) :=
  [{((1 : Fin 4), (2 : Fin 4))}, {((0 : Fin 4), (1 : Fin 4))}]

/-- The complex structure of the torus, as a path of almost complex structures. -/
def structureFamily : solidTorus.StructureFamily :=
  fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ)

/-- At the top of the circle the chord is from the second point to the third. -/
theorem hasChord_vertex :
    solidTorus.HasChord rectangleMap vertex ((1 : Fin 4), (2 : Fin 4)) := by
  obtain ⟨U, hU, θ, hθ, h⟩ := EmbeddedDomain.exists_cornerAngle
    (g := fun q => Complex.I * (lift (val q) - 2 * π))
    (continuous_const.mul (continuous_lift_val.sub continuous_const)) (π / 2)
    (u := rectangleMap) (fun r => by
      rw [show Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by
        push_cast; exact Complex.exp_pi_div_two_mul_I,
        inv_mul_cancel_left₀ Complex.I_ne_zero, proj_sub_two_pi]
      rfl) (p := vertex) (by simp [val_vertex, lift_I])
    (fun r hr he => hr (val_injective (lift_spec.2.1 (norm_val_le r) (norm_val_le _) (by
      rw [val_vertex, lift_I]
      exact sub_eq_zero.1 ((mul_eq_zero.1 he).resolve_left Complex.I_ne_zero)))))
    (fun r => by
      obtain ⟨⟨-, h2⟩, -, h4⟩ := lift_mem (norm_val_le r)
      simp
      exact ⟨h4, h2⟩)
  have ha1 : solidTorus.angle (1 : Fin 4) = -(π / 4) - π / 2 := by
    show -(3 * π / 4) = _
    ring
  have ha2 : solidTorus.angle (2 : Fin 4) = -(3 * π / 4) - π / 2 := by
    show -(5 * π / 4) = _
    ring
  refine ⟨by decide, U, hU, θ, hθ, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · rw [ha1, ha2]
    exact (h r hr).1
  obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).1 (inter_mem hU' hU)
  obtain ⟨⟨z, hzV, hz1, hzne, hz⟩, ⟨w, hwV, hw1, hwne, hw⟩⟩ :=
    lift_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 V hV
  rcases ha with rfl | rfl
  · let r : CayleyDisc.Surface := ⟨z, mem_closedBall_zero_iff.2 hz1.le⟩
    have hr : r ≠ vertex := fun e => hzne ((congrArg val e).trans val_vertex)
    have hm : r ∈ U' ∩ U := hsub hzV
    exact ⟨r, ⟨⟨hm, (mem_boundary_iff _).2 hz1⟩, hr⟩, ((h r ⟨hm.2, hr⟩).2.1 (by
      show (Complex.I * (lift z - 2 * π)).im = 0
      simp [hz])).trans ha1.symm⟩
  · let r : CayleyDisc.Surface := ⟨w, mem_closedBall_zero_iff.2 hw1.le⟩
    have hr : r ≠ vertex := fun e => hwne ((congrArg val e).trans val_vertex)
    have hm : r ∈ U' ∩ U := hsub hwV
    exact ⟨r, ⟨⟨hm, (mem_boundary_iff _).2 hw1⟩, hr⟩, ((h r ⟨hm.2, hr⟩).2.2 (by
      show (Complex.I * (lift w - 2 * π)).re = 0
      simp [hw])).trans ha2.symm⟩

/-- At the second puncture the chord is from the first point to the second. -/
theorem hasChord_secondVertex :
    solidTorus.HasChord rectangleMap secondVertex ((0 : Fin 4), (1 : Fin 4)) := by
  obtain ⟨U, hU, θ, hθ, h⟩ := EmbeddedDomain.exists_cornerAngle continuous_lift_val 0
    (u := rectangleMap) (fun r => by simp [rectangleMap]) (p := secondVertex) lift_second
    (fun r hr he => hr (val_injective (lift_spec.2.1 (norm_val_le r) (norm_val_le _)
      (he.trans lift_second.symm))))
    (fun r => ⟨(lift_mem (norm_val_le r)).1.1, (lift_mem (norm_val_le r)).2.2⟩)
  have ha0 : solidTorus.angle (0 : Fin 4) = -(π / 4) - 0 := (sub_zero _).symm
  have ha1 : solidTorus.angle (1 : Fin 4) = -(3 * π / 4) - 0 := (sub_zero _).symm
  refine ⟨by decide, U, hU, θ, hθ, fun r hr => ?_, fun U' hU' a ha => ?_⟩
  · rw [ha0, ha1]
    exact (h r hr).1
  obtain ⟨V, hV, hsub⟩ := (mem_nhds_subtype _ _ _).1 (inter_mem hU' hU)
  obtain ⟨⟨z, hzV, hz1, hzne, hz⟩, ⟨w, hwV, hw1, hwne, hw⟩⟩ :=
    lift_spec.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 V hV
  rcases ha with rfl | rfl
  · let r : CayleyDisc.Surface := ⟨z, mem_closedBall_zero_iff.2 hz1.le⟩
    have hr : r ≠ secondVertex := fun e => hzne (congrArg val e)
    have hm : r ∈ U' ∩ U := hsub hzV
    exact ⟨r, ⟨⟨hm, (mem_boundary_iff _).2 hz1⟩, hr⟩, ((h r ⟨hm.2, hr⟩).2.1 hz).trans ha0.symm⟩
  · let r : CayleyDisc.Surface := ⟨w, mem_closedBall_zero_iff.2 hw1.le⟩
    have hr : r ≠ secondVertex := fun e => hwne (congrArg val e)
    have hm : r ∈ U' ∩ U := hsub hwV
    exact ⟨r, ⟨⟨hm, (mem_boundary_iff _).2 hw1⟩, hr⟩, ((h r ⟨hm.2, hr⟩).2.2 hw).trans ha1.symm⟩

/-- The second puncture is over the right edge at a positive height. -/
theorem strip_secondVertex :
    (strip 1 secondVertex).re = 1 ∧ 0 < (strip 1 secondVertex).im := by
  obtain ⟨hn, hx, hy⟩ := second_spec
  have hp : secondVertex ∉ bottom ∪ top := fun h => by
    rcases mem_punctures.1 h with h | h <;> rw [val_secondVertex] at h <;> simp [h] at hy
  refine ⟨(TrivialStrip.strip_boundary 1 ((mem_boundary_iff secondVertex).2 hn)).resolve_right
    fun h0 =>
    hy.not_ge ((strip_side (q := secondVertex) hn hp).2 h0), ?_⟩
  show 0 < -1 * Real.log ‖cayley true second‖ / π
  have hs : second.re ^ 2 + second.im ^ 2 = 1 := by
    have := Complex.sq_norm second
    rw [Complex.normSq_apply, hn] at this
    linarith
  have hd : 0 < ‖(1 : ℂ) - second‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 fun h => by simp [← h] at hy)
  have hu : 0 < ‖(1 : ℂ) + second‖ :=
    norm_pos_iff.2 fun h => by
      have := congrArg Complex.im h
      simp at this
      linarith
  have hlt : ‖(1 : ℂ) + second‖ < ‖(1 : ℂ) - second‖ := by
    rw [← sq_lt_sq₀ hu.le hd.le, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    nlinarith
  have hlog : Real.log ‖cayley true second‖ < 0 := by
    refine Real.log_neg ?_ ?_ <;> simp [cayley, centre]
    · exact div_pos hu hd
    · rwa [div_lt_one hd]
  exact div_pos (by linarith) Real.pi_pos

theorem rectangleMap_poles :
    rectangleMap (pole true) = point ∧ rectangleMap (pole false) = point := by
  have h1 := lift_spec.2.2.2.2.2.2.2.1
  have h2 := lift_spec.2.2.2.2.2.2.2.2.1
  have e : Circle.exp (-π) = Circle.exp π := by
    rw [show -π = π - 2 * π by ring, Circle.periodic_exp.sub_eq]
  constructor
  · show proj (lift (centre true)) = AngleTorus.mk 1 (Circle.exp π)
    simp [centre, h1, proj, e]
  · show proj (lift (centre false)) = AngleTorus.mk 1 (Circle.exp π)
    simp [centre, h2, proj, e]

/-- **The rectangle is a curve with two chords.** -/
theorem isCurve_rectangle :
    solidTorus.IsEmbeddedCurve structureFamily gen gen chordSets bottom top {vertex, secondVertex}
      rectangleMap (strip 1) where
  source := ⟨inferInstance, inferInstance⟩
  punctures := by
    have hns : ∀ {q}, q ∈ ({vertex, secondVertex} : Set CayleyDisc.Surface) → q ∉ bottom ∪ top := by
      rintro q (rfl | rfl) h <;> rcases mem_punctures.1 h with h | h
      · rw [val_vertex] at h; simpa using congrArg Complex.im h
      · rw [val_vertex] at h; simpa using congrArg Complex.im h
      · have := second_spec; rw [val_secondVertex] at h; simp [h] at this
      · have := second_spec; rw [val_secondVertex] at h; simp [h] at this
    refine ⟨by simp [bottom, top], ?_, ?_, Set.disjoint_right.2 fun q hq => hns hq⟩
    · rintro q ((rfl | rfl) | (rfl | rfl))
      · exact (mem_boundary_iff _).2 (norm_centre _)
      · exact (mem_boundary_iff _).2 (norm_centre _)
      · exact (mem_boundary_iff _).2 TriangleCurve.norm_vertex
      · exact (mem_boundary_iff _).2 second_spec.1
    · rw [bottom, top, Set.disjoint_singleton]
      intro h
      have := congrArg val h
      norm_num [val_pole, centre] at this
  continuous := ⟨continuous_rectangleMap, TrivialStrip.continuousOn_strip 1⟩
  holomorphic := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨h1, h2⟩ := EmbeddedDomain.holomorphic_proj_comp lift_spec.2.2.1 b
    exact ⟨h1.mono fun z hz => hz.1,
      fun z hz => (TrivialStrip.holomorphic_strip_one b hz.1).1.differentiableWithinAt,
      fun z hz => ⟨h2 z hz.1, Or.inr (TrivialStrip.holomorphic_strip_one b hz.1).2⟩⟩
  strip q _ := TrivialStrip.strip_re_mem 1 q
  boundary q hq := by
    have hb := (mem_boundary_iff q).1 hq.1
    have hp : q ∉ bottom ∪ top := fun h => hq.2 (Or.inl h)
    obtain ⟨h1, h2⟩ := strip_side hb hp
    obtain ⟨ha, hβ⟩ := rectangleMap_boundary hb
    refine (TrivialStrip.strip_boundary 1 hq.1).imp (fun h => ⟨h, ha (h1 h)⟩) fun h => ⟨h, ?_⟩
    exact mem_iUnion.2 ⟨_, hβ (h2 h)⟩
  eq_puncture_iff q := rectangleMap_eq_puncture_iff q
  tendsto := TrivialStrip.tendsto_strip one_pos
  asymptotic := by
    refine ⟨⟨by simp [bottom], ?_⟩, by simp [top], ?_⟩
    · simp [bottom, gen, rectangleMap_poles.1]
    · simp [top, gen, rectangleMap_poles.2]
  branchedCover := by
    refine ⟨fun q => ⟨pole true, ?_, rfl⟩, ∅, finite_empty,
      fun w hw _ => TrivialStrip.ncard_fibre one_ne_zero (Ioo_subset_Icc_self hw)⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  monotone t := by
    refine ⟨fun j => ?_, fun i => i.elim0, fun i => fun a ha b hb => ?_⟩
    · obtain ⟨q, ⟨h1, h2⟩, hu⟩ := TrivialStrip.existsUnique_strip one_ne_zero
        (show ((t : ℂ) * Complex.I).re ∈ Icc (0 : ℝ) 1 by simp)
      have he : (strip 1 q).re = 0 := by rw [h2]; simp
      have hn := norm_eq_one_of_edge h1 (Or.inr he)
      refine ⟨q, ⟨h1, h2, ?_⟩, fun r hr => hu r ⟨hr.1, hr.2.1⟩⟩
      obtain rfl : j = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) _ _
      exact (rectangleMap_boundary hn).2 ((strip_side hn h1).2 he)
    · exact TrivialStrip.injOn_strip one_ne_zero (fun h => ha.1 (Or.inl h))
        (fun h => hb.1 (Or.inl h)) (ha.2.1.trans hb.2.1.symm)
  avoids q h := by
    obtain ⟨a, ha, hc⟩ := mem_iUnion₂.1 h
    have hoff := connectedComponentIn_subset _ _ hc
    rcases (norm_val_le q).lt_or_eq with hq | hq
    · exact Set.disjoint_left.1 disjoint_pieces (rectangleMap_interior hq)
        ((connectedComponentIn_piece (Or.inr rfl) (baseRay_subset ha)).subset hc)
    · refine hoff ?_
      rcases le_total 0 (val q).im with hy | hy
      · exact Or.inl ((rectangleMap_boundary hq).1 hy)
      · exact Or.inr (mem_iUnion.2 ⟨_, (rectangleMap_boundary hq).2 hy⟩)
  embedded a ha b hb h := TrivialStrip.injOn_strip one_ne_zero (fun h => ha (Or.inl h))
    (fun h => hb (Or.inl h)) (congrArg Prod.snd h)
  nonempty_chords := by simp [chordSets]
  chords := by
    classical
    let i0 : Fin chordSets.length := ⟨0, Nat.two_pos⟩
    let i1 : Fin chordSets.length := ⟨1, Nat.one_lt_two⟩
    have hi : ∀ i : Fin chordSets.length, i = i0 ∨ i = i1 := fun i => by
      have := i.2
      simp only [chordSets, List.length_cons, List.length_nil] at this
      rcases (show (i : ℕ) = 0 ∨ (i : ℕ) = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    let t : Fin chordSets.length → ℝ := fun i => if i = i0 then 0 else (strip 1 secondVertex).im
    let lab : ({vertex, secondVertex} : Set CayleyDisc.Surface) →
        Fin chordSets.length × (Fin (4 * 1) × Fin (4 * 1)) :=
      fun q => if q.1 = vertex then (i0, ((1 : Fin 4), (2 : Fin 4)))
        else (i1, ((0 : Fin 4), (1 : Fin 4)))
    have h10 : i1 ≠ i0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
    have hne := vertex_ne_secondVertex.symm
    refine ⟨t, lab, fun i j hij => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · simp [t, h10, strip_secondVertex.2]
      · exact absurd (Fin.lt_def.1 hij) (by simp [i0, i1])
      · exact absurd hij (lt_irrefl _)
    · rintro ⟨q, rfl | rfl⟩ -
      · simp [lab, i0, chordSets]
      · simp [lab, hne, i1, chordSets]
    · rintro ⟨q, rfl | rfl⟩ - ⟨r, rfl | rfl⟩ - h
      · rfl
      · simp [lab, hne, h10.symm] at h
      · simp [lab, hne, h10] at h
      · rfl
    · rintro ⟨i, c⟩ hl
      rcases hi i with rfl | rfl
      · obtain rfl : c = ((1 : Fin 4), (2 : Fin 4)) := Finset.mem_singleton.1 hl
        exact ⟨⟨vertex, Or.inl rfl⟩, trivial, by simp [lab]⟩
      · obtain rfl : c = ((0 : Fin 4), (1 : Fin 4)) := Finset.mem_singleton.1 hl
        exact ⟨⟨secondVertex, Or.inr rfl⟩, trivial, by simp [lab, hne]⟩
    · rintro ⟨q, rfl | rfl⟩
      · simp only [lab, if_true]
        exact ⟨by simp [t, strip_vertex], hasChord_vertex⟩
      · simp only [lab, if_neg hne]
        refine ⟨Complex.ext ?_ ?_, hasChord_secondVertex⟩
        · simp [strip_secondVertex.1]
        · simp [t, h10]

/-! ### The class and its index -/

open Classical in
/-- The multiplicities of the lower half. -/
def multiplicity (a : solidTorus.Surface) : ℤ :=
  if a ∈ proj '' openRect then 1 else 0

/-- The multiplicities are those of the domain of the rectangle. -/
theorem isDomain_rectangle : solidTorus.IsDomain rectangleMap multiplicity := by
  classical
  refine ⟨fun a ha b hb => ?_, ∅, countable_empty, fun a ha => ?_⟩
  · rcases exists_piece ha with h | h
    · rw [connectedComponentIn_piece (Or.inl rfl) h] at hb
      exact (if_pos hb).trans (if_pos h).symm
    · rw [connectedComponentIn_piece (Or.inr rfl) h] at hb
      exact (if_neg (Set.disjoint_right.1 disjoint_pieces hb)).trans
        (if_neg (Set.disjoint_right.1 disjoint_pieces h)).symm
  · rw [union_empty] at ha
    have hint : ∀ r, rectangleMap r = a → ‖val r‖ < 1 := fun r hr => by
      refine (norm_val_le r).lt_of_ne fun h => ?_
      rcases le_total 0 (val r).im with hy | hy
      · exact ha (Or.inl (hr ▸ (rectangleMap_boundary h).1 hy))
      · exact ha (Or.inr (hr ▸ mem_iUnion.2 ⟨_, (rectangleMap_boundary h).2 hy⟩))
    by_cases hA : a ∈ proj '' openRect
    · obtain ⟨w, hw, rfl⟩ := hA
      obtain ⟨z, hz, rfl⟩ := lift_spec.2.2.2.1.ge hw
      have hz' := mem_ball_zero_iff.1 hz
      refine Eq.trans (if_pos ⟨_, hw, rfl⟩) ?_
      refine (Nat.cast_eq_one.2 (ncard_eq_one.2
        ⟨(⟨z, mem_closedBall_zero_iff.2 hz'.le⟩ : CayleyDisc.Surface), ?_⟩)).symm
      exact eq_singleton_iff_unique_mem.2 ⟨rfl, fun r hr => val_injective (lift_spec.2.1
        (norm_val_le r) hz'.le ((pieces_spec (Or.inl rfl)).2.2.1
          (lift_spec.2.2.2.1.le (mem_image_of_mem lift (mem_ball_zero_iff.2 (hint r hr))))
          hw hr))⟩
    · rw [multiplicity, if_neg hA, show rectangleMap ⁻¹' {a} = ∅ from
        eq_empty_of_forall_notMem fun r hr => ?_, ncard_empty, Nat.cast_zero]
      exact hA (hr ▸ rectangleMap_interior (hint r hr))

/-- Near the puncture the lower half is where the second angle is negative. -/
theorem multiplicity_near {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    multiplicity (proj ⟨x, y⟩) = if y < 0 then 1 else 0 := by
  classical
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  obtain ⟨h3, h4⟩ := abs_lt.1 hy
  obtain ⟨x', hx', e⟩ : ∃ x' ∈ Ioo 0 (2 * π), proj (⟨x, y⟩ : ℂ) = proj ⟨x', y⟩ := by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact ⟨x + 2 * π, ⟨by linarith, by linarith⟩, Prod.ext (Circle.periodic_exp x).symm rfl⟩
    · exact ⟨x, ⟨h, by linarith⟩, rfl⟩
  rw [e]
  rcases lt_or_gt_of_ne hy0 with h | h
  · rw [if_pos h]
    exact if_pos ⟨_, ⟨hx', by simp only; linarith, h⟩, rfl⟩
  · rw [if_neg h.not_gt]
    exact if_neg (Set.disjoint_right.1 disjoint_pieces ⟨_, ⟨hx', h, by simp only; linarith⟩, rfl⟩)

/-- Two of the four quarters at the crossing are in the lower half. -/
theorem exists_quarters : ∃ q : ZMod 4 → solidTorus.Surface,
    (∀ j, q j ∈ cornerSet SolidTorusCrossing.chart j) ∧ ∑ j, multiplicity (q j) = 2 := by
  classical
  have hπ := Real.pi_gt_three
  let w : ZMod 4 → ℂ :=
    ![⟨1 / 4, 1 / 4⟩, ⟨-(1 / 4), 1 / 4⟩, ⟨-(1 / 4), -(1 / 4)⟩, ⟨1 / 4, -(1 / 4)⟩]
  have hwn : ∀ j, ‖w j‖ < 1 := fun j => by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    fin_cases j <;> norm_num [w]
  refine ⟨fun j => proj ⟨(w j).im, π + (w j).re⟩, fun j => ⟨w j, ⟨hwn j,
    by fin_cases j <;> simp [w, ZMod.val, pow_succ],
    by fin_cases j <;> simp [w, ZMod.val, pow_succ]⟩, ?_⟩, ?_⟩
  · show Subtype.val (SolidTorusCrossing.chart.symm (w j)) = _
    rw [SolidTorusCrossing.chart_symm_apply, ← Circle.exp_add]
    rfl
  have hval : ∀ a b : ℝ, a ∈ Ioo (-1 : ℝ) 1 → b ∈ Ioo (-1 : ℝ) 1 → a ≠ 0 → b ≠ 0 →
      multiplicity (proj ⟨a, π + b⟩) = if 0 < b then 1 else 0 := by
    intro a b ha hb ha0 hb0
    obtain ⟨a', ha', e⟩ : ∃ a' ∈ Ioo 0 (2 * π), proj (⟨a, π + b⟩ : ℂ) = proj ⟨a', π + b⟩ := by
      rcases lt_or_gt_of_ne ha0 with h | h
      · exact ⟨a + 2 * π, ⟨by linarith [ha.1], by linarith⟩,
          Prod.ext (Circle.periodic_exp a).symm rfl⟩
      · exact ⟨a, ⟨h, by linarith [ha.2]⟩, rfl⟩
    rw [e]
    rcases lt_or_gt_of_ne hb0 with h | h
    · rw [if_neg h.not_gt]
      exact if_neg (Set.disjoint_right.1 disjoint_pieces
        ⟨_, ⟨ha', by simp only; linarith [hb.1], by simp only; linarith⟩, rfl⟩)
    · rw [if_pos h, show proj (⟨a', π + b⟩ : ℂ) = proj ⟨a', π + b - 2 * π⟩ from
        Prod.ext rfl (Circle.periodic_exp.sub_eq _).symm]
      exact if_pos ⟨_, ⟨ha', by simp only; linarith, by simp only; linarith [hb.2]⟩, rfl⟩
  change (∑ j : Fin 4, _) = _
  rw [Fin.sum_univ_four]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (hval (1 / 4) (1 / 4) ?_ ?_ ?_ ?_) (hval (1 / 4) (-(1 / 4)) ?_ ?_ ?_ ?_))
    (hval (-(1 / 4)) (-(1 / 4)) ?_ ?_ ?_ ?_)) (hval (-(1 / 4)) (1 / 4) ?_ ?_ ?_ ?_)).trans ?_
  all_goals norm_num

/-- The point measure at the crossing is a half. -/
theorem pointMeasureAt_point :
    FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => solidTorus.alphaSet)
      (fun _ : Fin 1 => solidTorus.betaSet) multiplicity point = 1 / 2 := by
  obtain ⟨q, hq, hsum⟩ := exists_quarters
  rw [EmbeddedDomain.pointMeasureAt_eq solidTorus isDomain_rectangle.1
    SolidTorusCrossing.isCrossingChart hq, hsum]
  norm_num

/-- The lower half has two corners at the crossing. -/
theorem cornerCount_rectangle :
    FloerAnalysis.cornerCount (fun _ : Fin 1 => solidTorus.alphaSet)
      (fun _ : Fin 1 => solidTorus.betaSet) (proj '' openRect) = 2 := by
  classical
  refine (EmbeddedDomain.cornerCount_eq solidTorus {point} 2 (fun a hA hB => ?_)
    (fun a ha => ?_)).trans (by simp)
  · refine Finset.mem_singleton.2 ?_
    have h2 := (mem_alphaSet_iff a).2.1 hB
    refine Prod.ext (((mem_alphaSet_iff a).1.1 hA).resolve_right fun h => ?_) h2
    exact exp_pi_ne_one (h2.symm.trans h)
  · obtain rfl := Finset.mem_singleton.1 ha
    obtain ⟨q, hq, hsum⟩ := exists_quarters
    have h := EmbeddedDomain.isCrossing_of_chart solidTorus SolidTorusCrossing.isCrossingChart
    refine ⟨h, ?_⟩
    have hs := (EmbeddedDomain.sum_quadrantPoint solidTorus isDomain_rectangle.1
      SolidTorusCrossing.isCrossingChart hq h).trans hsum
    simp only [multiplicity, Finset.sum_boole] at hs
    exact_mod_cast hs

/-- Of the five sectors at the puncture the second and the third are in the lower half. -/
theorem multiplicity_sectorPoint (j : Fin (4 * 1 + 1)) :
    multiplicity (solidTorus.sectorPoint j) = if (j : ℕ) = 1 ∨ (j : ℕ) = 2 then 1 else 0 := by
  have hπ := Real.pi_pos
  have key : ∀ φ ψ : ℝ,
      Complex.exp ((φ + π / 4 : ℝ) * Complex.I) = Complex.exp ((ψ : ℂ) * Complex.I) →
      Real.cos ψ ≠ 0 → Real.sin ψ ≠ 0 →
      multiplicity (solidTorus.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        if Real.sin ψ < 0 then 1 else 0 := by
    intro φ ψ h hc hs
    have hw : rotation.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        ⟨Real.cos ψ / 2, Real.sin ψ / 2⟩ := by
      change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
      rw [← Complex.exp_neg, mul_left_comm, ← Complex.exp_add,
        show -((((-(π / 4) : ℝ)) : ℂ) * Complex.I) + (φ : ℂ) * Complex.I =
          ((φ + π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, h]
      apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
    have hp : solidTorus.endChart.symm ((1 / 2 : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        proj ⟨Real.cos ψ / 2, Real.sin ψ / 2⟩ := by
      rw [← hw]
      change AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _) = _
      rw [one_mul, one_mul]
      rfl
    rw [hp, multiplicity_near ?_ ?_ (by simpa using hc) (by simpa using hs)]
    · simp only [div_lt_iff₀ (zero_lt_two' ℝ), zero_mul]
    · rw [abs_div, abs_two]; linarith [Real.abs_cos_le_one ψ]
    · rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one ψ]
  have hper : ∀ ψ : ℝ, Complex.exp (((ψ - 2 * π : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((ψ : ℂ) * Complex.I) := fun ψ => by
    rw [← Circle.coe_exp, Circle.periodic_exp.sub_eq, Circle.coe_exp]
  have cpos : ∀ {ψ : ℝ}, -(π / 2) < ψ → ψ < π / 2 → 0 < Real.cos ψ := fun h h' =>
    Real.cos_pos_of_mem_Ioo ⟨h, h'⟩
  have hc3 : Real.cos (3 * π / 4) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
  have spos : ∀ {ψ : ℝ}, 0 < ψ → ψ < π → 0 < Real.sin ψ := fun h h' =>
    Real.sin_pos_of_pos_of_lt_pi h h'
  unfold AnalyticBorderedDiagram.sectorPoint
  obtain ⟨j, hj⟩ := j
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rw [key _ (π / 8) (by congr 2; norm_num [solidTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne' (spos (by linarith) (by linarith)).ne']
    rw [if_neg (spos (by linarith : 0 < π / 8) (by linarith)).not_gt, if_neg (by norm_num)]
  · rw [key _ (-(π / 4)) (by congr 2; norm_num [solidTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne'
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne]
    rw [if_pos (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)), if_pos (Or.inl rfl)]
  · rw [key _ (-(3 * π / 4)) (by congr 2; norm_num [solidTorus, directions]; ring)
      (by rw [Real.cos_neg]; exact hc3.ne)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne]
    rw [if_pos (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)), if_pos (Or.inr rfl)]
  · rw [key _ (3 * π / 4)
      (by rw [← hper (3 * π / 4)]; congr 2; norm_num [solidTorus, directions]; ring)
      hc3.ne (spos (by linarith) (by linarith)).ne']
    simp [(spos (by linarith : 0 < 3 * π / 4) (by linarith)).not_gt]
  · rw [key _ (3 * π / 8)
      (by rw [← hper (3 * π / 8)]; congr 2; norm_num [solidTorus, directions]; ring)
      (cpos (by linarith) (by linarith)).ne' (spos (by linarith) (by linarith)).ne']
    simp [(spos (by linarith : 0 < 3 * π / 8) (by linarith)).not_gt]

/-- The Euler measure of the lower half is minus a half. -/
theorem eulerMeasure_rectangle : solidTorus.eulerMeasure multiplicity = -1 / 2 := by
  classical
  have hπ := Real.pi_pos
  have hU : (⟨π, -π / 2⟩ : ℂ) ∈ openRect :=
    ⟨⟨hπ, by simp only; linarith⟩, by simp only; linarith, by simp only; linarith⟩
  have hoff : FloerAnalysis.offCurves (fun _ : Fin 1 => solidTorus.alphaSet)
      (fun _ : Fin 1 => solidTorus.betaSet) = (solidTorus.alphaSet ∪ solidTorus.betaSet)ᶜ := by
    rw [FloerAnalysis.offCurves, (EmbeddedDomain.curveUnion_curves solidTorus).1,
      (EmbeddedDomain.curveUnion_curves solidTorus).2]
  rw [EmbeddedDomain.eulerMeasure_region solidTorus (n := multiplicity) (T := proj '' openRect)
    ⟨proj ⟨π, -π / 2⟩, by rw [hoff]; exact (pieces_spec (Or.inl rfl)).2.2.2 ⟨_, hU, rfl⟩,
      by rw [hoff]; exact connectedComponentIn_piece (Or.inl rfl) ⟨_, hU, rfl⟩⟩ fun _ _ => rfl]
  erw [EmbeddedDomain.eulerCharacteristic_proj (pieces_spec (Or.inl rfl)).1
    (pieces_spec (Or.inl rfl)).2.1 ⟨_, hU⟩ (pieces_spec (Or.inl rfl)).2.2.1, cornerCount_rectangle]
  rw [Fin.sum_univ_four]
  simp only [multiplicity_sectorPoint]
  norm_num

/-- **The rectangle has embedded index one.** -/
theorem embeddedIndex_rectangle :
    solidTorus.embeddedIndex gen gen multiplicity chordSets = 1 := by
  have h : ∑ᶠ a ∈ gen.1, FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => solidTorus.alphaSet)
      (fun _ : Fin 1 => solidTorus.betaSet) multiplicity a = 1 / 2 :=
    finsum_mem_singleton.trans pointMeasureAt_point
  rw [AnalyticBorderedDiagram.embeddedIndex, eulerMeasure_rectangle, h,
    show twiceIotaSequence chordSets = -3 by decide]
  norm_num

end BorderedFloer.RectangleCurve
