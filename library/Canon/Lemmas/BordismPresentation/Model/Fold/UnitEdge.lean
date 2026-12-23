/-
The profiles of the unit isomorphisms of the gluing along the collars.
-/
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitRight
import Canon.Lemmas.Bordism.Oriented.TwoClassUnitLeft
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Fold.Profile
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum

/-!
# The unit isomorphisms along a collar

The left unit isomorphism carries the cylinder over a point of the incoming end followed by the
line of the collar of height one over that point onto that line, by a profile independent of the
point, and fixes all other points; likewise for the right unit isomorphism and the outgoing end.

## Main results

* `BordismPresentation.Fold.exists_leftUnit_profile`, `exists_rightUnit_profile`.
-/

open scoped Manifold ContDiff
open Set Function BordismB Topology
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

/-- Two paths in turn along one line of an embedded collar, meeting only at their seam and
running from the height zero to the height one, have a profile as their height: the first path in
a quarter of the time, the second in the rest. -/
theorem exists_profile_of_paths {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : EuclideanHalfSpace 1 × X → Z} (hf : IsEmbedding f) {x₀ : X}
    {l : Y → Z} (hl : Continuous l) (hli : Injective l) {a b : Icc (0 : ℝ) 1 → Y}
    (ha : Continuous a) (hb : Continuous b) (hai : Injective a) (hbi : Injective b)
    (hab : a right = b left) (hcross : ∀ u t, a u = b t → t = left)
    {β σ : Icc (0 : ℝ) 1 → EuclideanHalfSpace 1} (hβ : ∀ u, l (a u) = f (β u, x₀))
    (hσ : ∀ t, l (b t) = f (σ t, x₀)) (h₀ : halfLineCoord (β left) = 0)
    (h₁ : halfLineCoord (σ right) = 1) :
    ∃ ψ : ℝ → ℝ, IsProfile ψ ∧ (∀ u : Icc (0 : ℝ) 1, halfLineMk (ψ ((u : ℝ) / 4)) = β u) ∧
      ∀ t : Icc (0 : ℝ) 1, halfLineMk (ψ (1 / 4 + 3 * (t : ℝ) / 4)) = σ t := by
  let g : ℝ → EuclideanHalfSpace 1 := fun r => if r ≤ 1 / 4 then
    β (projIcc 0 1 zero_le_one (4 * r)) else σ (projIcc 0 1 zero_le_one ((4 * r - 1) / 3))
  let c : ℝ → Y := fun r => if r ≤ 1 / 4 then
    a (projIcc 0 1 zero_le_one (4 * r)) else b (projIcc 0 1 zero_le_one ((4 * r - 1) / 3))
  have he : ∀ r, l (c r) = f (g r, x₀) := fun r => by
    by_cases hr : r ≤ 1 / 4
    · simp only [c, g, if_pos hr, hβ]
    · simp only [c, g, if_neg hr, hσ]
  have hgc : Continuous g := by
    have hc : Continuous c := by
      refine Continuous.if_le (ha.comp (continuous_projIcc.comp (by fun_prop)))
        (hb.comp (continuous_projIcc.comp (by fun_prop))) continuous_id continuous_const
        fun r hr => ?_
      obtain rfl : r = 1 / 4 := hr
      rw [projIcc_of_right_le zero_le_one (by norm_num),
        projIcc_of_le_left zero_le_one (by norm_num)]
      exact hab
    exact continuous_fst.comp (hf.continuous_iff.2 ((hl.comp hc).congr fun r => he r) :
      Continuous fun r => (g r, x₀))
  have hi : InjOn c (Icc 0 1) := by
    intro r hr r' hr' h
    have hlo : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → s ≤ 1 / 4 →
        (projIcc 0 1 zero_le_one (4 * s) : ℝ) = 4 * s := fun {s} hs hs' => by
      rw [projIcc_of_mem zero_le_one ⟨by linarith [hs.1], by linarith⟩]
    have hhi : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ¬ s ≤ 1 / 4 →
        (projIcc 0 1 zero_le_one ((4 * s - 1) / 3) : ℝ) = (4 * s - 1) / 3 := fun {s} hs hs' => by
      rw [projIcc_of_mem zero_le_one ⟨by linarith [not_le.1 hs'], by linarith [hs.2]⟩]
    have hne : ∀ {s s' : ℝ}, s' ∈ Icc (0 : ℝ) 1 → ¬ s' ≤ 1 / 4 →
        a (projIcc 0 1 zero_le_one (4 * s)) ≠ b (projIcc 0 1 zero_le_one ((4 * s' - 1) / 3)) :=
      fun {s s'} hs hs' he => by
      have h0 := congrArg Subtype.val (hcross _ _ he)
      rw [hhi hs hs'] at h0
      simp only at h0
      linarith [not_le.1 hs']
    by_cases hr4 : r ≤ 1 / 4 <;> by_cases hr4' : r' ≤ 1 / 4 <;>
      simp only [c, hr4, hr4', if_true, if_false] at h
    · have := congrArg Subtype.val (hai h)
      rw [hlo hr hr4, hlo hr' hr4'] at this
      linarith
    · exact absurd h (hne hr' hr4')
    · exact absurd h.symm (hne hr hr4)
    · have := congrArg Subtype.val (hbi h)
      rw [hhi hr hr4, hhi hr' hr4'] at this
      linarith
  have g0 : g 0 = β left := by simp [g]
  have g1 : g 1 = σ right := by
    simp only [g, show ¬ ((1 : ℝ) ≤ 1 / 4) by norm_num, if_false]
    rw [projIcc_of_right_le zero_le_one (by norm_num)]
  have hcont := Manifold.continuous_halfLineCoord.comp hgc
  refine ⟨fun r => halfLineCoord (g r),
    ⟨hcont, ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one
      (by show halfLineCoord (g 0) ≤ halfLineCoord (g 1); rw [g0, g1, h₀, h₁]; exact zero_le_one)
      hcont.continuousOn fun r hr r' hr' h => hi hr hr' (hli ?_), by rw [g0, h₀], by rw [g1, h₁]⟩,
    fun u => ?_, fun t => ?_⟩
  · rw [he, he, Manifold.halfLine_ext h]
  · rw [Manifold.halfLineMk_coord]
    simp only [g, show (u : ℝ) / 4 ≤ 1 / 4 by linarith [u.2.2], if_true]
    rw [show 4 * ((u : ℝ) / 4) = u by ring, projIcc_val]
  · rw [Manifold.halfLineMk_coord]
    by_cases ht : 1 / 4 + 3 * (t : ℝ) / 4 ≤ 1 / 4
    · obtain rfl : t = left := Subtype.ext (le_antisymm (by linarith) t.2.1)
      have h := congrArg l hab
      rw [hβ, hσ] at h
      simp only [g, ht, if_true]
      rw [show 4 * (1 / 4 + 3 * ((left : Icc (0 : ℝ) 1) : ℝ) / 4) = 1 by norm_num, projIcc_right]
      exact congrArg Prod.fst (hf.injective h)
    · simp only [g, ht, if_false]
      rw [show (4 * (1 / 4 + 3 * (t : ℝ) / 4) - 1) / 3 = t by ring, projIcc_val]

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)

/-- **The profile of the left unit isomorphism.**  It carries the segment over a point of the
incoming end, in a quarter of the time, and then the line of height one onto that line; it fixes
the outgoing collar and the core. -/
theorem exists_leftUnit_profile : ∃ ψ : ℝ → ℝ, IsProfile ψ ∧
    (∀ (u : Icc (0 : ℝ) 1) x, leftUnitDiffeo S 1 one_pos
        (glueL (cylinder M) S ((cylinderDiffeomorph M).symm (u, x))) =
      S.inCollar (halfLineMk (ψ ((u : ℝ) / 4)), x)) ∧
    (∀ (t : Icc (0 : ℝ) 1) x, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S (colIn S (t, x))) =
      S.inCollar (halfLineMk (ψ (1 / 4 + 3 * (t : ℝ) / 4)), x)) ∧
    (∀ p ∈ core S, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S p) = p) ∧
    ∀ c, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S (colOut S c)) = colOut S c := by
  obtain ⟨σ, β, hβ, hσ, hfix⟩ := exists_leftUnitDiffeo_form S one_pos
  have hout : ∀ c, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S (colOut S c)) = colOut S c :=
    fun c => hfix _ fun ⟨q, _, hq⟩ => disjoint_left.1 S.disjoint_range ⟨_, hq⟩ ⟨_, rfl⟩
  have hcore : ∀ p ∈ core S, leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S p) = p :=
    fun p hp => hfix p fun hq => hp (.inl hq)
  rcases isEmpty_or_nonempty M.carrier with hM | ⟨⟨x₀⟩⟩
  · exact ⟨id, IsProfile.id, fun _ x => isEmptyElim x, fun _ x => isEmptyElim x, hcore, hout⟩
  have hj := isGluing_glueL_glueR (cylinder M) S
  have h0 : halfLineCoord (β left) = 0 := by
    obtain ⟨ε, hε, hl⟩ := (leftUnitDiffeo S 1 one_pos).inCollar
    obtain ⟨δ, hδ, hi⟩ := hj.exists_inCollar
    have hz : ∀ {a : ℝ}, 0 < a → (halfLineMk 0).1 0 < a := fun {a} ha => by
      show halfLineCoord (halfLineMk 0) < a
      rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have h := hl (halfLineMk 0, x₀) (hz hε)
    rw [← hi (halfLineMk 0, x₀) (hz hδ),
      show (cylinder M).inCollar (halfLineMk 0, x₀) = (cylinderDiffeomorph M).symm (left, x₀)
        from Model.cylinderInCollar_zero x₀, hβ, Diffeomorph.apply_symm_apply] at h
    rw [show β left = halfLineMk 0 from congrArg Prod.fst (S.injective_inCollar h),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  have h1 : halfLineCoord (σ (halfLineMk (right : ℝ))) = 1 := by
    have h : leftUnitDiffeo S 1 one_pos (glueR (cylinder M) S (colIn S (right, x₀))) =
        colIn S (right, x₀) := hcore _ ((colIn_mem_core_iff S _).2 rfl)
    rw [colIn, hσ] at h
    rw [show σ (halfLineMk (right : ℝ)) = halfLineMk 1 from
      congrArg Prod.fst (S.injective_inCollar h), Manifold.halfLineCoord_mk_of_nonneg zero_le_one]
  obtain ⟨ψ, hψ, hψβ, hψσ⟩ := exists_profile_of_paths S.isOpenEmbedding_inCollar.isEmbedding
    (x₀ := x₀) (leftUnitDiffeo S 1 one_pos).toDiffeomorph.continuous
    (leftUnitDiffeo S 1 one_pos).toDiffeomorph.injective
    (a := fun u => glueL (cylinder M) S ((cylinderDiffeomorph M).symm (u, x₀)))
    (b := fun t => glueR (cylinder M) S (colIn S (t, x₀))) (β := β)
    (σ := fun t => σ (halfLineMk t))
    (hj.continuous_left.comp ((cylinderDiffeomorph M).symm.continuous.comp
      (continuous_id.prodMk continuous_const)))
    (hj.continuous_right.comp ((continuous_colIn S).comp
      (continuous_id.prodMk continuous_const)))
    (fun u u' h => (Prod.ext_iff.1 ((cylinderDiffeomorph M).symm.injective
      (hj.injective_left h))).1)
    (fun t t' h => (Prod.ext_iff.1 (injective_colIn S (hj.injective_right h))).1)
    ((hj.eq_iff _ _).2 ⟨x₀, (Model.cylinderOutCollar_zero x₀).symm, rfl⟩)
    (fun u t h => by
      obtain ⟨y, -, hy⟩ := (hj.eq_iff _ _).1 h
      exact (Prod.ext_iff.1 (injective_colIn S (a₂ := (left, y)) hy)).1)
    (fun u => by rw [hβ, Diffeomorph.apply_symm_apply]) (fun t => hσ _ x₀) h0 h1
  refine ⟨ψ, hψ, fun u x => ?_, fun t x => ?_, hcore, hout⟩
  · rw [hβ, Diffeomorph.apply_symm_apply, hψβ]
  · rw [colIn, hσ, hψσ]

/-- **The profile of the right unit isomorphism.**  It carries the line of height one over a
point of the outgoing end and the segment over that point, in the last three quarters and the
first quarter of the time counted from the end, onto that line; it fixes the incoming collar and
the core. -/
theorem exists_rightUnit_profile : ∃ ψ : ℝ → ℝ, IsProfile ψ ∧
    (∀ (u : Icc (0 : ℝ) 1) y, rightUnitDiffeo S 1 one_pos
        (glueR S (cylinder N) ((cylinderDiffeomorph N).symm (u, y))) =
      S.outCollar (halfLineMk (ψ ((1 - (u : ℝ)) / 4)), y)) ∧
    (∀ (t : Icc (0 : ℝ) 1) y, rightUnitDiffeo S 1 one_pos
        (glueL S (cylinder N) (colOut S (t, y))) =
      S.outCollar (halfLineMk (ψ (1 / 4 + 3 * (t : ℝ) / 4)), y)) ∧
    (∀ p ∈ core S, rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) p) = p) ∧
    ∀ c, rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) (colIn S c)) = colIn S c := by
  obtain ⟨σ, β, hβ, hσ, hfix⟩ := exists_rightUnitDiffeo_form S one_pos
  have hin : ∀ c, rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) (colIn S c)) = colIn S c :=
    fun c => hfix _ fun ⟨q, _, hq⟩ => disjoint_left.1 S.disjoint_range ⟨_, rfl⟩ ⟨_, hq⟩
  have hcore : ∀ p ∈ core S, rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) p) = p :=
    fun p hp => hfix p fun hq => hp (.inr hq)
  rcases isEmpty_or_nonempty N.carrier with hN | ⟨⟨y₀⟩⟩
  · exact ⟨id, IsProfile.id, fun _ y => isEmptyElim y, fun _ y => isEmptyElim y, hcore, hin⟩
  have hj := isGluing_glueL_glueR S (cylinder N)
  have flip_right : segmentFlip right = left := Subtype.ext (by simp)
  have flip_left : segmentFlip left = right := Subtype.ext (by simp)
  have h0 : halfLineCoord (β (segmentFlip left)) = 0 := by
    obtain ⟨ε, hε, hl⟩ := (rightUnitDiffeo S 1 one_pos).outCollar
    obtain ⟨δ, hδ, hi⟩ := hj.exists_outCollar
    have hz : ∀ {a : ℝ}, 0 < a → (halfLineMk 0).1 0 < a := fun {a} ha => by
      show halfLineCoord (halfLineMk 0) < a
      rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have h := hl (halfLineMk 0, y₀) (hz hε)
    rw [← hi (halfLineMk 0, y₀) (hz hδ),
      show (cylinder N).outCollar (halfLineMk 0, y₀) = (cylinderDiffeomorph N).symm (right, y₀)
        from Model.cylinderOutCollar_zero y₀, hβ, Diffeomorph.apply_symm_apply] at h
    rw [flip_left, show β right = halfLineMk 0 from congrArg Prod.fst (S.injective_outCollar h),
      Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  have h1 : halfLineCoord (σ (halfLineMk (right : ℝ))) = 1 := by
    have h : rightUnitDiffeo S 1 one_pos (glueL S (cylinder N) (colOut S (right, y₀))) =
        colOut S (right, y₀) := hcore _ ((colOut_mem_core_iff S _).2 rfl)
    rw [colOut, hσ] at h
    rw [show σ (halfLineMk (right : ℝ)) = halfLineMk 1 from
      congrArg Prod.fst (S.injective_outCollar h), Manifold.halfLineCoord_mk_of_nonneg zero_le_one]
  obtain ⟨ψ, hψ, hψβ, hψσ⟩ := exists_profile_of_paths S.isOpenEmbedding_outCollar.isEmbedding
    (x₀ := y₀) (rightUnitDiffeo S 1 one_pos).toDiffeomorph.continuous
    (rightUnitDiffeo S 1 one_pos).toDiffeomorph.injective
    (a := fun u => glueR S (cylinder N) ((cylinderDiffeomorph N).symm (segmentFlip u, y₀)))
    (b := fun t => glueL S (cylinder N) (colOut S (t, y₀))) (β := fun u => β (segmentFlip u))
    (σ := fun t => σ (halfLineMk t))
    (hj.continuous_right.comp ((cylinderDiffeomorph N).symm.continuous.comp
      (segmentFlip.continuous.prodMk continuous_const)))
    (hj.continuous_left.comp ((continuous_colOut S).comp
      (continuous_id.prodMk continuous_const)))
    (fun u u' h => segmentFlip.injective (Prod.ext_iff.1 ((cylinderDiffeomorph N).symm.injective
      (hj.injective_right h))).1)
    (fun t t' h => (Prod.ext_iff.1 (injective_colOut S (hj.injective_left h))).1)
    (((hj.eq_iff _ _).2 ⟨y₀, rfl,
      by rw [flip_right]; exact (Model.cylinderInCollar_zero y₀).symm⟩).symm)
    (fun u t h => by
      obtain ⟨y, hy, -⟩ := (hj.eq_iff _ _).1 h.symm
      exact (Prod.ext_iff.1 (injective_colOut S (a₂ := (left, y)) hy)).1)
    (fun u => by rw [hβ, Diffeomorph.apply_symm_apply]) (fun t => hσ _ y₀) h0 h1
  refine ⟨ψ, hψ, fun u y => ?_, fun t y => ?_, hcore, hin⟩
  · rw [hβ, Diffeomorph.apply_symm_apply]
    have h := hψβ (segmentFlip u)
    rw [coe_segmentFlip, segmentFlip_segmentFlip] at h
    rw [h]
  · rw [colOut, hσ, hψσ]

end BordismPresentation.Fold
