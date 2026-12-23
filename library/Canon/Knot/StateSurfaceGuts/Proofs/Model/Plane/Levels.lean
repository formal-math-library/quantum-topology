/-
The levels of the white discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Collars

/-!
# The levels of the white discs

Over the closure of a face the levels are one continuous injective map of the level and the point:
off the collars of the entered strips they are horizontal, in a collar they follow the leaves, and
the horizontal parts of the leaves stand over the collars.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.IsFace.continuousOn_levelMap`
* `SkeinStructure.StateSurface.BoxSystem.IsFace.injOn_levelMap`
-/

open Real Set Filter Topology

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

variable {h : ℝ → ℝ} {r c s p t : ℝ}

/-- A level is at the height of the leaves beside the band, or over the strip coordinates. -/
theorem levelPoint_cases (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    (∃ u, |u| ≤ reach ∧ 0 < t * u ∧ (levelPoint h r c s p t).2.1 = stripPos h p u) ∨
      (-(3 / 4) ≤ (levelPoint h r c s p t).2.2 ∧ |(levelPoint h r c s p t).2.1| ≤ 2) := by
  have hr3 : (3 : ℝ) < reach := by norm_num [reach]
  rcases le_or_gt |t| 2 with h2 | h2
  · rw [levelPoint_of_le h2]
    rcases le_or_gt (leafParam t) 1 with h1 | h1
    · refine Or.inr ?_
      have hl : leafParam t ∈ Icc (0 : ℝ) 1 := ⟨by rw [leafParam_of_le h2]; linarith [ht.1], h1⟩
      rw [point_of_le_one h1]
      set τ := innerParam c p (leafOf s t)
      set ρ := (1 - leafParam t) * innerRadius r τ + leafParam t * outer with hρdef
      have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
        obtain ⟨e1, e2⟩ := innerRadius_mem hr.2 τ
        constructor <;> simp only [hρdef] <;> nlinarith [hl.1, hl.2, hr.1, hr.2]
      have h4 : ((bend h r c p (leafOf s t) (leafParam t)).2.1 + p) ^ 2 +
          ((bend h r c p (leafOf s t) (leafParam t)).2.2 + h p) ^ 2 =
          (ρ * halfLength (h p) p) ^ 2 := sectionPoint_dist_sq _ _ _ _
      have hL := hh.halfLength_le hp
      have hL0 := halfLength_pos (hh.ne_zero p)
      have h5 : (ρ * halfLength (h p) p) ^ 2 ≤ (5 / 16) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hρ.1 hL0.le)
          ((mul_le_mul hρ.2 hL hL0.le (by norm_num [outer])).trans (by norm_num [outer])) 2
      obtain ⟨z1, z2⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_right
        (h4.trans_le h5) (sq_nonneg _)) (by norm_num))
      obtain ⟨q1, q2⟩ := abs_le.1 (abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_left
        (h4.trans_le h5) (sq_nonneg _)) (by norm_num))
      refine ⟨by linarith [hh.le_quarter p], abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [hp.1, hp.2]
    · refine Or.inl ⟨leafOf s t, by rw [(leafOf_mem hs t).1]; linarith [hs.2], ?_, ?_⟩
      · unfold leafOf
        split_ifs with h0
        · exact mul_pos (by rw [abs_of_nonneg h0] at ht; linarith [ht.1]) (by linarith [hs.1])
        · exact mul_pos_of_neg_of_neg (not_le.1 h0) (by linarith [hs.1])
      rw [point_of_one_lt h1, knee_eq hh]
      rfl
  · obtain ⟨h1, h3, h4⟩ := slide_mem hs ⟨h2, ht.2⟩
    refine Or.inl ⟨slide s t, ?_, ?_, by rw [levelPoint_of_lt h2]⟩
    swap
    · by_cases h0 : 0 ≤ t
      · rw [h1 h0]
        exact mul_pos (by rw [abs_of_nonneg h0] at h2; linarith) (by linarith [h4.1, hs.1])
      · rw [h3 h0]
        exact mul_pos_of_neg_of_neg (not_le.1 h0) (by linarith [h4.1, hs.1])
    by_cases h0 : 0 ≤ t
    · rw [h1 h0, abs_of_pos (by linarith [h4.1, hs.1])]
      exact h4.2
    · rw [h3 h0, abs_neg, abs_of_pos (by linarith [h4.1, hs.1])]
      exact h4.2

/-- The heights of the horizontal parts are near `-1`. -/
theorem floor_lt (hs : s ∈ Ioo (-1 : ℝ) 1) : floor (2 + s) < -(3 / 4) := by
  simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s)]
  linarith [hs.2]

/-- The height of a horizontal part tells the level. -/
theorem floor_inj {s' : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1)
    (e : floor (2 + s) = floor (2 + s')) : s = s' := by
  simp only [floor, speed, abs_of_pos (by linarith [hs.1] : 0 < 2 + s),
    abs_of_pos (by linarith [hs'.1] : 0 < 2 + s')] at e
  linarith

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D} {K : Set (EuclideanSpace ℝ (Fin 2))}
  {r : ℝ}

/-- Box coordinates in space tell the coordinates. -/
theorem boxSpace_inj (X : BoxSystem D) {x : D.crossings} {P Q : ℝ × ℝ × ℝ}
    (hP : |P.1| ≤ 2 ∧ |P.2.1| ≤ 2) (hQ : |Q.1| ≤ 2 ∧ |Q.2.1| ≤ 2)
    (e : X.boxSpace x P = X.boxSpace x Q) : P = Q := by
  obtain ⟨e1, e2⟩ := lift_inj.1 e
  obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (X.injOn_boxPlane x
    (show (P.1, P.2.1) ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from hP)
    (show (Q.1, Q.2.1) ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from hQ) e1)
  exact Prod.ext e3 (Prod.ext e4 e2)

/-- Box coordinates in space are continuous. -/
theorem continuous_boxSpace (X : BoxSystem D) (x : D.crossings) : Continuous (X.boxSpace x) := by
  unfold boxSpace boxPlane
  exact liftHomeo.continuous.comp
    (((X.continuous_box x).comp (by fun_prop)).prodMk (by fun_prop))

/-- The second coordinate of a level stays in the box. -/
theorem abs_levelPoint_snd_le {s p t : ℝ} (hr : r ∈ Ioo 0 outer) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ∈ Icc (3 / 2) reach) :
    |(levelPoint bandProfile r crossingWidth s p t).2.1| ≤ 2 := by
  rcases levelPoint_cases isHeight_bandProfile hr hs hp ht with ⟨u, -, -, e⟩ | h
  · rw [e]
    exact abs_stripPos_le_two ((abs_le.2 hp).trans (by norm_num))
  · exact h.2

/-- The first coordinate of a level is that of its point. -/
theorem levelPoint_fst (r s p t : ℝ) : (levelPoint bandProfile r crossingWidth s p t).1 = p := by
  unfold levelPoint point
  split_ifs <;> rfl

/-- The part of the closure of a face where the levels are horizontal. -/
def flatPart (X : BoxSystem D) (K : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  closure K \ ⋃ x ∈ {x | X.Enters K x},
    X.stripPlane x '' (Ioo (-(6 / 5)) (6 / 5) ×ˢ Ioo (-reach) reach)

/-- The flat part is closed. -/
theorem isClosed_flatPart : IsClosed (X.flatPart K) :=
  isClosed_closure.sdiff (isOpen_biUnion fun x _ => X.isOpen_image_stripPlane x
    (isOpen_Ioo.prod isOpen_Ioo) (prod_mono (Subset.refl _)
      (Ioo_subset_Ioo (by norm_num [reach]) (by norm_num [reach]))))

/-- On the flat part the levels are horizontal. -/
theorem levelMap_of_mem_flatPart {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ X.flatPart K) (s : ℝ) :
    X.levelMap K r s q = lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + s)) := by
  by_cases h : ∃ P, X.IsCollar K q P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := h
    obtain ⟨hx, hp, ht, e⟩ := id hP
    have hp6 : p ∈ Ioo (-(6 / 5) : ℝ) (6 / 5) := ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have ht' : |t| = reach := le_antisymm ht.2 (not_lt.1 fun hlt => hq.2
      (mem_biUnion (show x ∈ {x | X.Enters K x} from hx)
        ⟨(p, t), ⟨hp6, abs_lt.1 hlt⟩, e⟩))
    rw [X.levelMap_of_isCollar hP, levelPoint_reach ht', ← e]
    rfl
  · push Not at h
    exact X.levelMap_of_forall_not h

/-- The closure of a face is its flat part and the collars it enters. -/
theorem IsFace.mem_flatPart_or_collar (S : X.StateDiscs) (hK : X.IsFace K)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ closure K) :
    q ∈ X.flatPart K ∨ ∃ P, X.IsCollar K q P := by
  by_cases h : q ∈ ⋃ x ∈ {x | X.Enters K x},
      X.stripPlane x '' (Ioo (-(6 / 5)) (6 / 5) ×ˢ Ioo (-reach) reach)
  · obtain ⟨x, hx, ⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := mem_iUnion₂.1 h
    obtain ⟨h1, h2⟩ := hK.collar_of_mem_closure S hx (abs_lt.2 hp) (abs_lt.2 ht).le hq
    exact Or.inr ⟨(x, p, t), hx, abs_le.1 h1, ⟨h2, (abs_lt.2 ht).le⟩, rfl⟩
  · exact Or.inl ⟨hq, h⟩

/-- **The levels of a face are continuous** in the level and the point. -/
theorem IsFace.continuousOn_levelMap (S : X.StateDiscs) (hK : X.IsFace K) (r : ℝ) :
    ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin 2) => X.levelMap K r x.1 x.2)
      (Ioo (-1) 1 ×ˢ closure K) := by
  set dom : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ {t | |t| ∈ Icc (3 / 2) reach}
  have hdom : IsCompact dom := isCompact_Icc.prod <| (isCompact_Icc (a := -reach) (b := reach)
    ).of_isClosed_subset (isClosed_Icc.preimage continuous_abs) fun t ht => abs_le.1 ht.2
  have : CompactSpace dom := isCompact_iff_compactSpace.1 hdom
  let C : Option D.crossings → Set (EuclideanSpace ℝ (Fin 2)) := fun i => i.elim (X.flatPart K)
    fun x => X.stripPlane x '' dom ∩ {_q | X.Enters K x}
  have hCc : ∀ i, IsClosed (C i) := by
    rintro (_ | x)
    · exact isClosed_flatPart
    · exact ((hdom.image (X.continuous_stripPlane x)).isClosed).inter isClosed_const
  have hcont : ∀ i, ContinuousOn (fun x : ℝ × EuclideanSpace ℝ (Fin 2) => X.levelMap K r x.1 x.2)
      (Ioo (-1) 1 ×ˢ C i) := by
    rintro (_ | x)
    · refine (Continuous.continuousOn ?_).congr fun y hy => levelMap_of_mem_flatPart hy.2 y.1
      simp only [SkeinStructure.Guts.BoxLeaf.floor]
      exact liftHomeo.continuous.comp (continuous_snd.prodMk (by fun_prop))
    · by_cases hx : X.Enters K x
      swap
      · refine continuousOn_empty _ |>.mono fun y hy => absurd hy.2.2 hx
      let e : dom ≃ₜ X.stripPlane x '' dom :=
        Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn _ _
          ((X.injOn_stripPlane x).mono (prod_mono Subset.rfl fun t ht =>
            abs_le.1 (ht.2.trans (by norm_num [reach])))))
          (((X.continuous_stripPlane x).comp continuous_subtype_val).subtype_mk _)
      rw [continuousOn_iff_continuous_domRestrict]
      have hlp := continuousOn_levelPoint (c := crossingWidth) isHeight_bandProfile r
      have h1 : Continuous fun y : ↥(Ioo (-1 : ℝ) 1 ×ˢ C (some x)) =>
          X.boxSpace x (levelPoint bandProfile r crossingWidth y.1.1
            (e.symm ⟨y.1.2, y.2.2.1⟩ : ℝ × ℝ).1 (e.symm ⟨y.1.2, y.2.2.1⟩ : ℝ × ℝ).2) := by
        refine (X.continuous_boxSpace x).comp (hlp.comp_continuous
          (f := fun y : ↥(Ioo (-1 : ℝ) 1 ×ˢ C (some x)) =>
            (y.1.1, (e.symm ⟨y.1.2, y.2.2.1⟩ : ℝ × ℝ))) (by fun_prop) fun y => ⟨y.2.1, ?_⟩)
        have := (e.symm ⟨y.1.2, y.2.2.1⟩).2.2.1
        exact fun h0 => by rw [h0, abs_zero] at this; norm_num at this
      refine h1.congr fun y => ?_
      have hP : X.IsCollar K y.1.2 (x, (e.symm ⟨y.1.2, y.2.2.1⟩ : ℝ × ℝ)) :=
        ⟨hx, (e.symm ⟨y.1.2, y.2.2.1⟩).2.1, (e.symm ⟨y.1.2, y.2.2.1⟩).2.2,
          congrArg Subtype.val (e.apply_symm_apply ⟨y.1.2, y.2.2.1⟩)⟩
      exact (X.levelMap_of_isCollar hP).symm
  refine ContinuousOn.mono (s := ⋃ i, Ioo (-1 : ℝ) 1 ×ˢ C i) ?_ fun y hy => ?_
  · intro y hy
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro i
    by_cases hi : y.2 ∈ C i
    · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hy
      exact hcont i y ⟨hj, hi⟩
    · have : y ∉ closure (Ioo (-1 : ℝ) 1 ×ˢ C i) := fun h => by
        rw [closure_prod_eq, (hCc i).closure_eq] at h
        exact hi h.2
      rw [notMem_closure_iff_nhdsWithin_eq_bot.1 this]
      exact tendsto_bot
  · rcases hK.mem_flatPart_or_collar S hy.2 with h | ⟨⟨x, p, t⟩, hx, hp, ht, e⟩
    · exact mem_iUnion.2 ⟨none, hy.1, h⟩
    · exact mem_iUnion.2 ⟨some x, hy.1, ⟨(p, t), ⟨hp, ht⟩, e⟩, hx⟩

/-- The point of a collar level over the plane is in the collar, or the level is beside the band. -/
theorem IsFace.isCollar_or_high (S : X.StateDiscs) (hK : X.IsFace K) (hr : r ∈ Ioo 0 outer)
    {x : D.crossings} {p t s : ℝ} (hx : X.Enters K x) (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ∈ Icc (3 / 2) reach) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ closure K) {z : ℝ}
    (e : X.boxSpace x (levelPoint bandProfile r crossingWidth s p t) = lift q z) :
    (∃ P, X.IsCollar K q P) ∨ -(3 / 4) ≤ z := by
  obtain ⟨e1, e2⟩ := lift_inj.1 e
  rcases levelPoint_cases isHeight_bandProfile hr hs hp ht with ⟨u, hu, -, hu'⟩ | h
  · rw [levelPoint_fst, hu'] at e1
    have e1' : X.stripPlane x (p, u) = q := e1
    obtain ⟨-, h2⟩ := hK.collar_of_mem_closure S hx (p := p) (t := u)
      ((abs_le.2 hp).trans_lt (by norm_num)) hu (e1' ▸ hq)
    exact Or.inl ⟨(x, p, u), hx, hp, ⟨h2, hu⟩, e1'⟩
  · exact Or.inr (e2 ▸ h.1)

/-- **The levels of a face are one injective map** of the level and the point. -/
theorem IsFace.injOn_levelMap (S : X.StateDiscs) (hK : X.IsFace K) (hr : r ∈ Ioo 0 outer) :
    InjOn (fun x : ℝ × EuclideanSpace ℝ (Fin 2) => X.levelMap K r x.1 x.2)
      (Ioo (-1) 1 ×ˢ closure K) := by
  rintro ⟨s, q⟩ ⟨hs, hq⟩ ⟨s', q'⟩ ⟨hs', hq'⟩ e
  simp only at e
  have hmixed : ∀ {s s' : ℝ} {q q' : EuclideanSpace ℝ (Fin 2)}, s ∈ Ioo (-1 : ℝ) 1 →
      s' ∈ Ioo (-1 : ℝ) 1 → q' ∈ closure K → (∃ P, X.IsCollar K q P) →
      (∀ P, ¬ X.IsCollar K q' P) → X.levelMap K r s q = X.levelMap K r s' q' → False := by
    rintro s s' q q' hs hs' hq' ⟨⟨x, p, t⟩, hP⟩ hq'n e
    rw [X.levelMap_of_isCollar hP, X.levelMap_of_forall_not hq'n] at e
    rcases hK.isCollar_or_high S hr hP.1 hs hP.2.1 hP.2.2.1 hq' e with ⟨P, hP'⟩ | h
    · exact hq'n P hP'
    · exact h.not_gt (floor_lt hs')
  by_cases hc : ∃ P, X.IsCollar K q P <;> by_cases hc' : ∃ P, X.IsCollar K q' P
  · obtain ⟨⟨x, p, t⟩, hP⟩ := hc
    obtain ⟨⟨y, p', t'⟩, hP'⟩ := hc'
    rw [X.levelMap_of_isCollar hP, X.levelMap_of_isCollar hP'] at e
    obtain ⟨-, hp, ht, e₀⟩ := hP
    obtain ⟨-, hp', ht', e₀'⟩ := hP'
    simp only at hp ht e₀ hp' ht' e₀'
    have hb : ∀ {s p t : ℝ}, s ∈ Ioo (-1 : ℝ) 1 → p ∈ Icc (-1 : ℝ) 1 → |t| ∈ Icc (3 / 2) reach →
        |(levelPoint bandProfile r crossingWidth s p t).1| ≤ 2 ∧
          |(levelPoint bandProfile r crossingWidth s p t).2.1| ≤ 2 := fun hs hp ht =>
      ⟨by rw [levelPoint_fst]; exact (abs_le.2 hp).trans one_le_two,
        abs_levelPoint_snd_le hr hs hp ht⟩
    obtain rfl : x = y := by
      by_contra hne
      have hw : ∀ {z : D.crossings} {P : ℝ × ℝ × ℝ}, |P.1| ≤ 2 → |P.2.1| ≤ 2 →
          X.boxPlane z (P.1, P.2.1) ∈ X.box z '' wide := fun {z P} h1 h2 => by
        obtain ⟨a1, a2⟩ := abs_le.1 h1
        obtain ⟨b1, b2⟩ := abs_le.1 h2
        refine ⟨_, ?_, rfl⟩
        simp only [wide, mem_prod, mem_Icc]
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      exact disjoint_left.1 (X.disjoint_box hne) (hw (hb hs hp ht).1 (hb hs hp ht).2)
        ((lift_inj.1 e).1 ▸ hw (hb hs' hp' ht').1 (hb hs' hp' ht').2)
    have e' := injOn_levelPoint (c := crossingWidth) isHeight_bandProfile hr
      (show (s, p, t) ∈ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧
        |x.2.2| ∈ Icc (3 / 2) reach} from ⟨hs, hp, ht⟩)
      (show (s', p', t') ∈ {x : ℝ × ℝ × ℝ | x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Icc (-1 : ℝ) 1 ∧
        |x.2.2| ∈ Icc (3 / 2) reach} from ⟨hs', hp', ht'⟩)
      (X.boxSpace_inj (hb hs hp ht) (hb hs' hp' ht') e)
    simp only [Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl, rfl⟩ := e'
    exact Prod.ext rfl (e₀.symm.trans e₀')
  · push Not at hc'
    exact (hmixed hs hs' hq' hc hc' e).elim
  · push Not at hc
    exact (hmixed hs' hs hq hc' hc e.symm).elim
  · push Not at hc hc'
    rw [X.levelMap_of_forall_not hc, X.levelMap_of_forall_not hc'] at e
    obtain ⟨rfl, e2⟩ := lift_inj.1 e
    exact Prod.ext (floor_inj hs hs' e2) rfl

end SkeinStructure.StateSurface.BoxSystem

end
