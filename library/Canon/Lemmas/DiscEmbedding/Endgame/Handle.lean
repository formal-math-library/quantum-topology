import Canon.Lemmas.DiscEmbedding.Endgame.LevelTori
import Canon.Lemmas.DiscEmbedding.Endgame.Inversion
import Canon.Lemmas.DecompositionSpace.BingWhitehead.SolidTorus
import Canon.Lemmas.DecompositionSpace.DiscWithTorus
import Canon.Lemmas.DecompositionSpace.BallToBall.Relation
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The design and the holes of the standard handle

Levels of solid tori sit in `ℂ × ℂ` as the radii between `1/4` and `3/4` of the second
coordinate. From nested tori at the levels we get the holes of the handle: one for each torus of
each word, a central one, and the outside of the big handle `‖a‖ < 2`, `‖b‖ < 1`. Seen from a
point of the collar, in the closed unit ball, they are disjoint, form a null family and shrink in
null families.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

/-- The level `(y, s)` in `ℂ × ℂ`. -/
noncomputable def polar (p : SolidTorus ℂ × unitInterval) : ℂ × ℂ :=
  ((p.1.1 : ℂ), (1 / 4 + (p.2 : ℝ) / 2) • (AddCircle.toCircle p.1.2 : ℂ))

theorem norm_polar_snd (p : SolidTorus ℂ × unitInterval) :
    ‖(polar p).2‖ = 1 / 4 + (p.2 : ℝ) / 2 := by
  rw [polar, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [p.2.2.1])]

theorem norm_polar_fst_le (p : SolidTorus ℂ × unitInterval) : ‖(polar p).1‖ ≤ 1 :=
  BingWhitehead.norm_fst_le p.1

theorem continuous_polar : Continuous polar :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).div_const 2)).smul
      (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_snd.comp continuous_fst))))

theorem injective_polar : Injective polar := by
  intro p q h
  have hs : (p.2 : ℝ) = q.2 := by
    linarith [norm_polar_snd p, norm_polar_snd q, congrArg (fun z : ℂ × ℂ => ‖z.2‖) h]
  have h2 := congrArg Prod.snd h
  simp only [polar, hs] at h2
  refine Prod.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h :)) ?_) (Subtype.ext hs)
  exact AddCircle.injective_toCircle one_ne_zero
    (Subtype.ext ((smul_right_inj (by linarith [q.2.2.1])).1 h2))

open scoped Classical in
/-- The circle coordinate of a nonzero complex number. -/
noncomputable def angleOf (b : ℂ) : UnitAddCircle :=
  if h : b = 0 then 0
  else (AddCircle.homeomorphCircle one_ne_zero).symm
    ⟨‖b‖⁻¹ • b, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h)⟩

theorem toCircle_angleOf {b : ℂ} (h : b ≠ 0) :
    (AddCircle.toCircle (angleOf b) : ℂ) = ‖b‖⁻¹ • b := by
  rw [angleOf, dif_neg h, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg Subtype.val (Homeomorph.apply_symm_apply _ _)

theorem continuousOn_angleOf : ContinuousOn angleOf {0}ᶜ := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : Continuous fun b : ({0}ᶜ : Set ℂ) => (AddCircle.homeomorphCircle one_ne_zero).symm
      ⟨‖(b : ℂ)‖⁻¹ • (b : ℂ), mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) b.2)⟩ :=
    (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (((continuous_subtype_val.norm).inv₀ fun b => norm_ne_zero_iff.2 b.2).smul
        continuous_subtype_val |>.subtype_mk _)
  exact this.congr fun b => (show angleOf (b : ℂ) = _ from dif_neg b.2).symm

open scoped Classical in
/-- The first coordinate pushed into the closed disc. -/
noncomputable def intoDisc (a : ℂ) : closedBall (0 : ℂ) 1 :=
  if h : ‖a‖ ≤ 1 then ⟨a, mem_closedBall_zero_iff.2 h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩

/-- The levels strictly between the ends, off the boundary of the solid torus, as an open partial
homeomorphism into `ℂ × ℂ`. -/
noncomputable def polarPartial :
    OpenPartialHomeomorph (SolidTorus ℂ × unitInterval) (ℂ × ℂ) where
  toFun := polar
  invFun q := ((intoDisc q.1, angleOf q.2), projIcc 0 1 zero_le_one (2 * (‖q.2‖ - 1 / 4)))
  source := {p | p.1 ∈ torusInterior ℂ ∧ (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1}
  target := {q | ‖q.1‖ < 1 ∧ ‖q.2‖ ∈ Ioo (1 / 4 : ℝ) (3 / 4)}
  map_source' p hp := ⟨hp.1, by
    rw [norm_polar_snd]
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  map_target' q hq := by
    refine ⟨?_, ?_⟩
    · show ‖(intoDisc q.1 : ℂ)‖ < 1
      rw [intoDisc, dif_pos hq.1.le]
      exact hq.1
    · have hm : 2 * (‖q.2‖ - 1 / 4) ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      show (projIcc 0 1 zero_le_one (2 * (‖q.2‖ - 1 / 4)) : ℝ) ∈ Ioo (0 : ℝ) 1
      rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hm)]
      exact hm
  left_inv' p hp := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show intoDisc (polar p).1 = p.1.1
      rw [intoDisc, dif_pos (norm_polar_fst_le p)]
      rfl
    · refine AddCircle.injective_toCircle one_ne_zero (Subtype.ext ?_)
      have hne : (polar p).2 ≠ 0 := fun h => by
        have := norm_polar_snd p
        rw [h, norm_zero] at this
        linarith [p.2.2.1]
      show (AddCircle.toCircle (angleOf (polar p).2) : ℂ) = _
      rw [toCircle_angleOf hne, norm_polar_snd, polar, inv_smul_smul₀ (by linarith [p.2.2.1])]
    · show projIcc 0 1 zero_le_one (2 * (‖(polar p).2‖ - 1 / 4)) = p.2
      rw [norm_polar_snd, show 2 * (1 / 4 + (p.2 : ℝ) / 2 - 1 / 4) = (p.2 : ℝ) by ring,
        projIcc_val]
  right_inv' q hq := by
    have hne : q.2 ≠ 0 := fun h => by
      have := hq.2.1
      rw [h, norm_zero] at this
      linarith
    have hm : 2 * (‖q.2‖ - 1 / 4) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
    refine Prod.ext ?_ ?_
    · show (intoDisc q.1 : ℂ) = q.1
      rw [intoDisc, dif_pos hq.1.le]
    · show (1 / 4 + (projIcc 0 1 zero_le_one (2 * (‖q.2‖ - 1 / 4)) : ℝ) / 2) •
        (AddCircle.toCircle (angleOf q.2) : ℂ) = q.2
      rw [projIcc_of_mem zero_le_one hm, toCircle_angleOf hne,
        show 1 / 4 + 2 * (‖q.2‖ - 1 / 4) / 2 = ‖q.2‖ by ring,
        smul_inv_smul₀ (norm_ne_zero_iff.2 hne)]
  open_source := (BingWhitehead.isOpen_torusInterior.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))
  open_target := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_Ioo.preimage continuous_snd.norm)
  continuousOn_toFun := continuous_polar.continuousOn
  continuousOn_invFun := by
    refine (ContinuousOn.prodMk ?_ ?_).prodMk
      (continuous_projIcc.comp (by fun_prop)).continuousOn
    · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_fst.congr ?_)
      intro q hq
      simp [intoDisc, dif_pos (show ‖q.1‖ < 1 from hq.1).le]
    · refine continuousOn_angleOf.comp continuousOn_snd fun q hq h => ?_
      have := hq.2.1
      rw [show q.2 = 0 from h, norm_zero] at this
      linarith

/-- The interior of the big handle. -/
def bigHandle : Set (ℂ × ℂ) := ball 0 2 ×ˢ ball 0 1

/-- The point of the collar from which the handle is looked at. -/
noncomputable def eye : ℂ × ℂ := (3 / 2, 0)

theorem norm_eye_fst : ‖(eye).1‖ = 3 / 2 := by norm_num [eye]

variable (T : LevelTori ℂ (SolidTorus ℂ))

/-- The holes of the handle: `none` is the outside, `some none` the central one. -/
abbrev HoleIndex : Type := Option (Option (Σ w, T.Index w))

/-- The holes of the handle in `ℂ × ℂ`. -/
def worldHole : HoleIndex T → Set (ℂ × ℂ)
  | none => (bigHandle)ᶜ
  | some none => closedBall 0 (1 / 2) ×ˢ closedBall 0 (1 / 4)
  | some (some k) => polar '' T.levelHole k

/-- The design of the handle: the big closed handle less the open central hole and the open tori
at their open middle thirds. -/
def handleDesign : Set (ℂ × ℂ) :=
  (closedBall 0 2 ×ˢ closedBall 0 1) \ ((ball 0 (1 / 2) ×ˢ ball 0 (1 / 4)) ∪ polar '' T.designᶜ)

variable {T} (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ)
include hroot

theorem levelHole_subset_source (k : Σ w, T.Index w) : T.levelHole k ⊆ polarPartial.source :=
  fun _ hp => ⟨(T.exists_root hp).elim fun j h => hroot j h, T.snd_mem_Ioo hp⟩

theorem compl_design_subset_source : T.designᶜ ⊆ polarPartial.source := fun p hp => by
  obtain ⟨k, hk⟩ := T.exists_levelHole hp
  exact levelHole_subset_source hroot k hk

/-- The bounded holes lie in the open inner handle, away from the eye. -/
theorem norm_lt_of_mem_worldHole {k : Option (Σ w, T.Index w)} {x : ℂ × ℂ}
    (hx : x ∈ worldHole T (some k)) : ‖x.1‖ < 1 ∧ ‖x.2‖ < 3 / 4 := by
  rcases k with _ | k
  · obtain ⟨h1, h2⟩ := hx
    exact ⟨(mem_closedBall_zero_iff.1 h1).trans_lt (by norm_num),
      (mem_closedBall_zero_iff.1 h2).trans_lt (by norm_num)⟩
  · obtain ⟨p, hp, rfl⟩ := hx
    have h := polarPartial.map_source (levelHole_subset_source hroot k hp)
    exact ⟨h.1, h.2.2⟩

omit hroot in
theorem isCompact_worldHole (k : Option (Σ w, T.Index w)) :
    IsCompact (worldHole T (some k)) := by
  rcases k with _ | k
  · exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  · exact (T.isCompact_levelHole k).image continuous_polar

omit hroot in
theorem isClosed_worldHole : ∀ k : HoleIndex T, IsClosed (worldHole T k)
  | none => (isOpen_ball.prod isOpen_ball).isClosed_compl
  | some k => (isCompact_worldHole k).isClosed

/-- The holes of the handle are pairwise disjoint. -/
theorem pairwise_disjoint_worldHole :
    Pairwise fun k l => Disjoint (worldHole T k) (worldHole T l) := by
  have hout : ∀ k, Disjoint (worldHole T none) (worldHole T (some k)) := fun k =>
    disjoint_left.2 fun x hx hx' => hx ⟨mem_ball_zero_iff.2
      ((norm_lt_of_mem_worldHole hroot hx').1.trans (by norm_num)), mem_ball_zero_iff.2
      ((norm_lt_of_mem_worldHole hroot hx').2.trans (by norm_num))⟩
  have hcen : ∀ k, Disjoint (worldHole T (some none)) (worldHole T (some (some k))) :=
    fun k => disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp, rfl⟩ := hx'
      have h : (1 / 4 : ℝ) < ‖(polar p).2‖ :=
        (polarPartial.map_source (levelHole_subset_source hroot k hp)).2.1
      linarith [mem_closedBall_zero_iff.1 hx.2]
  rintro (_ | _ | k) (_ | _ | l) h
  · exact absurd rfl h
  · exact hout _
  · exact hout _
  · exact (hout _).symm
  · exact absurd rfl h
  · exact hcen l
  · exact (hout _).symm
  · exact (hcen k).symm
  · exact (disjoint_image_iff injective_polar).2
      (T.pairwise_disjoint_levelHole fun he => h (congrArg (some ∘ some) he))

omit hroot in
/-- The holes cover what is not design. -/
theorem exists_worldHole {x : ℂ × ℂ} (hx : x ∉ handleDesign T) : ∃ k, x ∈ worldHole T k := by
  by_cases hH : x ∈ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 1
  · have h : x ∈ (ball 0 (1 / 2) ×ˢ ball 0 (1 / 4)) ∪ polar '' T.designᶜ :=
      by_contra fun h => hx ⟨hH, h⟩
    rcases h with h | ⟨p, hp, rfl⟩
    · exact ⟨some none, ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩
    · obtain ⟨k, hk⟩ := T.exists_levelHole hp
      exact ⟨some (some k), p, hk, rfl⟩
  · exact ⟨none, fun h => hH ⟨ball_subset_closedBall h.1, ball_subset_closedBall h.2⟩⟩

theorem isClosed_handleDesign : IsClosed (handleDesign T) :=
  (isClosed_closedBall.prod isClosed_closedBall).sdiff ((isOpen_ball.prod isOpen_ball).union
    (polarPartial.isOpen_image_of_subset_source T.isClosed_design.isOpen_compl
      (compl_design_subset_source hroot)))

/-- A point of the big closed handle that is not in the open inner handle, or lies in the inner
collar near the attaching circle, is in the design. -/
theorem mem_handleDesign {x : ℂ × ℂ} (h1 : ‖x.1‖ ≤ 2) (h2 : ‖x.2‖ ≤ 1)
    (h : 1 ≤ ‖x.1‖ ∨ 3 / 4 ≤ ‖x.2‖ ∨ (1 / 2 ≤ ‖x.1‖ ∧ ‖x.2‖ ≤ 1 / 4)) :
    x ∈ handleDesign T := by
  refine ⟨⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, ?_⟩
  rintro (⟨ha, hb⟩ | ⟨p, hp, rfl⟩)
  · rw [mem_ball_zero_iff] at ha hb
    rcases h with h | h | h <;> linarith
  · have h' : ‖(polar p).1‖ < 1 ∧ ‖(polar p).2‖ ∈ Ioo (1 / 4 : ℝ) (3 / 4) :=
      polarPartial.map_source (compl_design_subset_source hroot hp)
    rcases h with h | h | h <;> linarith [h'.1, h'.2.1, h'.2.2]

omit hroot in
/-- The bounded holes form a null family. -/
theorem finite_big_worldHole {δ : ℝ} (hδ : 0 < δ) :
    {k : Option (Σ w, T.Index w) | δ ≤ diam (worldHole T (some k))}.Finite := by
  obtain ⟨η, hη, hη'⟩ := DecompositionSpace.BallToBall.exists_diam_image_lt isCompact_univ
    continuous_polar.continuousOn hδ
  refine (((T.finite_big_levelHole hη).image some).union (finite_singleton none)).subset ?_
  rintro (_ | k) hk
  · exact Or.inr rfl
  · refine Or.inl ⟨k, show η ≤ diam (T.levelHole k) from not_lt.1 fun hlt => ?_, rfl⟩
    exact absurd hk (not_le.2 (hη' _ (subset_univ _) hlt))

omit hroot in
/-- The closure of the union of all holes avoids the inner collar, and the levels off the closure
of their holes. -/
theorem closure_worldHole_subset : closure (⋃ k, worldHole T k) ⊆ (bigHandle)ᶜ ∪
    (closedBall 0 (1 / 2) ×ˢ closedBall 0 (1 / 4)) ∪ polar '' closure (⋃ k, T.levelHole k) := by
  refine closure_minimal (iUnion_subset fun k => ?_)
    (((isClosed_worldHole (T := T) none).union
      (isClosed_closedBall.prod isClosed_closedBall)).union
      (isClosed_closure.isCompact.image continuous_polar).isClosed)
  rcases k with _ | _ | k
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  · exact (image_mono ((subset_iUnion _ k).trans subset_closure)).trans subset_union_right

/-- Each hole has a point, away from the ball about the eye, that is a limit of points which are
no limits of holes. -/
theorem edge_worldHole (k : HoleIndex T) :
    ∃ x ∈ worldHole T k, 1 / 4 < ‖x - eye‖ ∧ x ∈ closure (closure (⋃ l, worldHole T l))ᶜ := by
  have hfar : ∀ x : ℂ × ℂ, ‖x.1‖ < 5 / 4 → 1 / 4 < ‖x - eye‖ := fun x hx => by
    refine lt_of_lt_of_le ?_ (norm_fst_le _)
    rw [Prod.fst_sub, norm_sub_rev]
    linarith [norm_sub_norm_le eye.1 x.1, norm_eye_fst]
  have hfree : ∀ x : ℂ × ℂ, ‖x.1‖ < 2 → ‖x.2‖ < 1 → (1 / 2 < ‖x.1‖ ∨ 1 / 4 < ‖x.2‖) →
      x ∉ polar '' closure (⋃ k, T.levelHole k) → x ∈ (closure (⋃ l, worldHole T l))ᶜ := by
    intro x h1 h2 h3 h4 hc
    rcases closure_worldHole_subset hc with (h | h) | h
    · exact h ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 h2⟩
    · rcases h3 with h3 | h3 <;>
        linarith [mem_closedBall_zero_iff.1 h.1, mem_closedBall_zero_iff.1 h.2]
    · exact h4 h
  have hlow : ∀ x : ℂ × ℂ, x.2 = 0 → x ∉ polar '' closure (⋃ k, T.levelHole k) := by
    rintro _ h ⟨p, -, rfl⟩
    have := norm_polar_snd p
    rw [h, norm_zero] at this
    linarith [p.2.2.1]
  have hreal : ∀ t : ℝ, 0 ≤ t → ‖((t : ℂ), (0 : ℂ)).1‖ = t := fun t ht => by
    rw [Complex.norm_real, Real.norm_of_nonneg ht]
  have hline : Continuous fun t : ℝ => ((t : ℂ), (0 : ℂ)) :=
    Complex.continuous_ofReal.prodMk continuous_const
  rcases k with _ | _ | k
  · refine ⟨((2 : ℝ), 0), fun h => ?_, ?_, mem_closure_of_tendsto (b := 𝓝[<] (2 : ℝ))
      ((hline.tendsto 2).mono_left nhdsWithin_le_nhds) ?_⟩
    · linarith [hreal 2 zero_le_two, mem_ball_zero_iff.1 h.1]
    · refine lt_of_lt_of_le ?_ (norm_fst_le _)
      norm_num [eye]
    · filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with t ht
      have h := hreal t (by linarith [ht.1])
      exact hfree _ (by linarith [ht.2]) (by norm_num) (Or.inl (by linarith [ht.1])) (hlow _ rfl)
  · refine ⟨((1 / 2 : ℝ), 0), ⟨mem_closedBall_zero_iff.2 ?_, by norm_num⟩, hfar _ ?_,
      mem_closure_of_tendsto (b := 𝓝[>] (1 / 2 : ℝ))
      ((hline.tendsto _).mono_left nhdsWithin_le_nhds) ?_⟩
    · exact (hreal _ (by norm_num)).le
    · linarith [hreal (1 / 2) (by norm_num)]
    · filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      have h := hreal t (by linarith [ht.1])
      exact hfree _ (by linarith [ht.2]) (by norm_num) (Or.inl (by linarith [ht.1])) (hlow _ rfl)
  · obtain ⟨p, hp, hpc⟩ := T.edge_levelHole k
    have hps := levelHole_subset_source hroot k hp
    refine ⟨polar p, ⟨p, hp, rfl⟩, hfar _ (by linarith [norm_polar_fst_le p]),
      closure_mono ?_ (mem_closure_image (s := (closure (⋃ l, T.levelHole l))ᶜ ∩ polarPartial.source)
        continuous_polar.continuousAt
        (IsOpen.closure_inter polarPartial.open_source ⟨hpc, hps⟩))⟩
    rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ : ‖(polar z).1‖ < 1 ∧ 1 / 4 < ‖(polar z).2‖ ∧ ‖(polar z).2‖ < 3 / 4 :=
      polarPartial.map_source hzs
    exact hfree _ (by linarith) (by linarith) (Or.inr h2)
      fun ⟨q, hq, he⟩ => hz (injective_polar he ▸ hq)

end DiscEmbedding
