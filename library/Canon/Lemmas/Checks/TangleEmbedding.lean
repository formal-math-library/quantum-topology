/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Checks.OneManifoldComponents
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Tangle.Basic
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Parametrised tangles are smooth embeddings of compact one-manifolds

The page defines a parametrised tangle as a smooth embedding of a compact oriented one-manifold,
possibly with boundary, in a box `[w₀, w₁] × [-1, 1] × [h₀, h₁]`.  `TangleB a c` lists `a` arcs and
`c` closed curves in a box with corner at the origin instead.  The two say the same.

## Main definitions

* `Checks.TangleEmbedding.IsParametrisedTangle`: the page's definition.
* `Checks.TangleEmbedding.IsListing`: the curves of a `TangleB` are an embedding on the components.

## Main results

* `Checks.TangleEmbedding.isParametrisedTangle_iff`: a map is a parametrised tangle exactly when
  its curves form a `TangleB` of the width and height of the box.
* `Checks.TangleEmbedding.exists_isListing_of_tangle`: every `TangleB` arises in this way.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §1.7.1
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace Checks.TangleEmbedding

open CompactOrientedCurve OneManifold

/-- Parameters that differ by one give the same point of the circle. -/
theorem circlePoint_add_one (t : ℝ) : circlePoint (t + 1) = circlePoint t :=
  circlePoint_eq_iff.2 ⟨1, by simp⟩

/-- Different parameters in `[0, 1)` give different points of the circle. -/
theorem circlePoint_injOn : InjOn circlePoint (Ico 0 1) := fun s hs t ht h => by
  obtain ⟨m, hm⟩ := circlePoint_eq_iff.1 h
  have h1 : (m : ℝ) < 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) < m := by linarith [hs.1, ht.2]
  have h3 : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [hm, h3, Int.cast_zero, add_zero]

/-! ### Velocities -/

section Velocity

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a curve vanishes exactly when its velocity does. -/
theorem mfderiv_line_eq_zero_iff {γ : ℝ → F} {t : ℝ} :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t = 0 ↔ deriv γ t = 0 := by
  rw [mfderiv_eq_fderiv]
  constructor
  · intro h
    exact (fderiv_apply_one_eq_deriv (f := γ)).symm.trans (DFunLike.congr_fun h (1 : ℝ))
  · intro h
    refine ContinuousLinearMap.ext_ring ?_
    exact (fderiv_apply_one_eq_deriv (f := γ)).trans h

/-- The same for the restriction of a curve to the interval. -/
theorem mfderiv_interval_eq_zero_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (t : Icc (0 : ℝ) 1) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun s : Icc (0 : ℝ) 1 => γ s) t = 0 ↔ deriv γ t = 0 := by
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, F) (fun s : Icc (0 : ℝ) 1 => γ s) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t) :=
    mfderiv_comp t (hγ.contMDiff.mdifferentiableAt (by simp)) hv
  rw [h1]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
    have hne : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t w ≠ (0 : ℝ) := fun h0 =>
      hw (((isSmoothEmbedding_subtypeVal_Icc (n := 1)).isImmersion.isImmersionAt
        t).mfderiv_injective one_ne_zero (h0.trans (map_zero _).symm))
    have h2 := DFunLike.congr_fun h w
    rw [mfderiv_eq_fderiv] at h2
    have h3 : ∀ r : ℝ, fderiv ℝ γ t r = r • deriv γ t := fun r => by
      rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
    exact (smul_eq_zero.1 ((h3 _).symm.trans h2)).resolve_left hne
  · intro h
    rw [mfderiv_line_eq_zero_iff.2 h]
    exact ContinuousLinearMap.zero_comp _

/-- A linear map from a line is injective unless it is zero. -/
theorem injective_of_ne_zero {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] F} (hA : A ≠ 0) :
    Injective A := by
  have : IsSimpleModule ℝ (EuclideanSpace ℝ (Fin 1)) :=
    isSimpleModule_iff_finrank_eq_one.2 (by simp)
  exact (LinearMap.injective_or_eq_zero A.toLinearMap).resolve_right
    fun h => hA (ContinuousLinearMap.coe_injective h)

/-- The differential of a smooth embedding of a one-manifold vanishes nowhere. -/
theorem mfderiv_ne_zero_of_isSmoothEmbedding {X : CompactOrientedCurve} {φ : X.carrier → F}
    (hφ : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, F) ∞ φ) (x : X.carrier) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, F) φ x ≠ 0 := fun h0 => by
  obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 1))
  refine hw ((hφ.isImmersion.isImmersionAt x).mfderiv_injective (by simp) ?_)
  rw [h0]
  rfl

/-- A smooth map from the interval extends to the line. -/
theorem exists_contDiff_extension [CompleteSpace F] {f : interval.carrier → F}
    (hf : ContMDiff (𝓡∂ 1) 𝓘(ℝ, F) ∞ f) :
    ∃ γ : ℝ → F, ContDiff ℝ ∞ γ ∧ ∀ t, γ (intervalVal t) = f t := by
  have h0 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞
      (fun t => f (projIcc (0 : ℝ) 1 zero_le_one t)) (Icc 0 1) :=
    hf.comp_contMDiffOn (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1))
  have h1 := contMDiffOn_iff_contDiffOn.1 h0
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := PUnit.{u + 1}) (S := univ) convex_univ (by rw [interior_univ]; exact univ_nonempty)
    isClosed_univ (zero_lt_one' ℝ) (f := fun x => f (projIcc (0 : ℝ) 1 zero_le_one x.2))
    (h1.comp contDiff_snd.contDiffOn fun x hx => hx.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  refine ⟨fun t => g (PUnit.unit, t), hg.comp (by fun_prop), fun t => ?_⟩
  exact (hgf PUnit.unit (mem_univ _) _ t.2).trans (congrArg f (projIcc_val zero_le_one t))

end Velocity

/-- **The page's definition.**  A parametrised tangle is a smooth embedding `φ` of a compact
oriented one-manifold `X`, possibly with boundary, in the box `[w₀, w₁] × [-1, 1] × [h₀, h₁]`: it
sends the boundary of `X` to the parts of the open lower and upper faces in the plane `y = 0`, and
the interior of `X` to the interior of the box. -/
structure IsParametrisedTangle (X : CompactOrientedCurve) (φ : X.carrier → ℝ × ℝ × ℝ)
    (w₀ w₁ h₀ h₁ : ℝ) : Prop where
  isSmoothEmbedding : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ φ
  boundary_mem : ∀ x, (𝓡∂ 1).IsBoundaryPoint x →
    w₀ < (φ x).1 ∧ (φ x).1 < w₁ ∧ (φ x).2.1 = 0 ∧ ((φ x).2.2 = h₀ ∨ (φ x).2.2 = h₁)
  interior_mem : ∀ x, (𝓡∂ 1).IsInteriorPoint x → w₀ < (φ x).1 ∧ (φ x).1 < w₁ ∧
    -1 < (φ x).2.1 ∧ (φ x).2.1 < 1 ∧ h₀ < (φ x).2.2 ∧ (φ x).2.2 < h₁

/-- The curves of the tangle `T`, moved by `v`, are the map `φ` on the components of `X`, the
intervals `α` and the circles `β`. -/
structure IsListing {a c : ℕ} (T : TangleB a c) (X : CompactOrientedCurve)
    (φ : X.carrier → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) (α : Fin a → interval.carrier → X.carrier)
    (β : Fin c → circle.carrier → X.carrier) : Prop extends AreComponents X α β where
  arc_eq : ∀ i t, φ (α i t) = T.arc i (intervalVal t) + v
  circle_eq : ∀ j t, φ (β j (circlePoint t)) = T.circle j t + v

/-- Every parametrised tangle of the page is a value of `TangleB`. -/
theorem exists_isListing {X : CompactOrientedCurve} {φ : X.carrier → ℝ × ℝ × ℝ}
    {w₀ w₁ h₀ h₁ : ℝ} (hw : w₀ < w₁) (hh : h₀ < h₁)
    (h : IsParametrisedTangle X φ w₀ w₁ h₀ h₁) :
    ∃ (a c : ℕ) (T : TangleB a c) (α : Fin a → interval.carrier → X.carrier)
      (β : Fin c → circle.carrier → X.carrier), T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
        IsListing T X φ (w₀, 0, h₀) α β := by
  have hsm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ φ := h.isSmoothEmbedding.isImmersion.contMDiff
  have hmd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) φ := hsm.mdifferentiable (by simp)
  have hne := mfderiv_ne_zero_of_isSmoothEmbedding h.isSmoothEmbedding
  have hφi : Injective φ := h.isSmoothEmbedding.isEmbedding.injective
  obtain ⟨a, c, α, β, hc⟩ := exists_areComponents X
  choose γ hγ hγf using fun i => exists_contDiff_extension
    (hsm.comp (hc.arc_isPart i).isLocalDiffeomorph.contMDiff)
  have hγ' : ∀ i (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), γ i t = φ (α i (⟨t, ht⟩ : Icc (0 : ℝ) 1)) :=
    fun i t ht => hγf i (⟨t, ht⟩ : Icc (0 : ℝ) 1)
  have hend : ∀ i (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1), t = 0 ∨ t = 1 →
      γ i t - (w₀, 0, h₀) ∈ TangleB.endLines (w₁ - w₀) (h₁ - h₀) := fun i t ht h01 => by
    obtain ⟨h1, h2, h3, h4⟩ := h.boundary_mem _ ((hc.isBoundaryPoint_arc_iff i ⟨t, ht⟩).2 h01)
    rw [hγ' i t ht]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub]
    · exact sub_pos.2 h1
    · exact sub_lt_sub_right h2 w₀
    · rw [h3, sub_zero]
    · exact h4.imp (fun h => sub_eq_zero.2 h) fun h => by rw [h]
  have hopen : ∀ x, ¬ (𝓡∂ 1).IsBoundaryPoint x →
      φ x - (w₀, 0, h₀) ∈ TangleB.openBox (w₁ - w₀) (h₁ - h₀) := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.interior_mem x
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 hx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub]
    · exact sub_pos.2 h1
    · exact sub_lt_sub_right h2 w₀
    · rwa [sub_zero]
    · rwa [sub_zero]
    · exact sub_pos.2 h5
    · exact sub_lt_sub_right h6 h₀
  let T : TangleB a c :=
    { width := w₁ - w₀
      height := h₁ - h₀
      width_pos := sub_pos.2 hw
      height_pos := sub_pos.2 hh
      arc := fun i t => γ i t - (w₀, 0, h₀)
      circle := fun j t => φ (β j (circlePoint t)) - (w₀, 0, h₀)
      arc_contDiff := fun i => (hγ i).sub contDiff_const
      circle_contDiff := fun j => (contMDiff_iff_contDiff.1
        (hsm.comp (hc.isLocalDiffeomorph_circle j).contMDiff)).sub contDiff_const
      circle_periodic := fun j t => by simp only [circlePoint_add_one]
      arc_deriv_ne_zero := fun i t ht h0 => by
        rw [deriv_sub_const] at h0
        refine hne _ ((mfderiv_comp_eq_zero_iff ((hc.arc_isPart i).isLocalDiffeomorph
          (⟨t, ht⟩ : Icc (0 : ℝ) 1)) (hmd _)).1 ?_)
        rw [show φ ∘ α i = fun s : Icc (0 : ℝ) 1 => γ i s from funext fun s => (hγf i s).symm]
        exact (mfderiv_interval_eq_zero_iff (hγ i) ⟨t, ht⟩).2 h0
      circle_deriv_ne_zero := fun j t h0 => by
        rw [deriv_sub_const] at h0
        exact hne _ ((mfderiv_comp_eq_zero_iff (p := β j ∘ circlePoint)
          (hc.isLocalDiffeomorph_circle j t) (hmd _)).1 (mfderiv_line_eq_zero_iff.2 h0))
      arc_injective := fun i i' t ht t' ht' he => by
        have he := sub_left_injective he
        rw [hγ' i t ht, hγ' i' t' ht'] at he
        obtain ⟨h1, h2⟩ := hc.arc_injective (hφi he)
        exact ⟨h1, congrArg intervalVal h2⟩
      circle_injective := fun j j' t ht t' ht' he => by
        obtain ⟨h1, h2⟩ := hc.circle_injective (hφi (sub_left_injective he))
        exact ⟨h1, circlePoint_injOn ht ht' h2⟩
      arc_ne_circle := fun i j t ht t' he => by
        have he := sub_left_injective he
        rw [hγ' i t ht] at he
        exact hc.arc_ne_circle _ _ _ _ (hφi he)
      arc_mem_openBox := fun i t ht => by
        rw [hγ' i t ⟨ht.1.le, ht.2.le⟩]
        exact hopen _ fun hb => ((hc.isBoundaryPoint_arc_iff i _).1 hb).elim ht.1.ne' ht.2.ne
      circle_mem_openBox := fun j t => hopen _ (hc.not_isBoundaryPoint_circle j _)
      arc_zero_mem := fun i => hend i 0 ⟨le_rfl, zero_le_one⟩ (.inl rfl)
      arc_one_mem := fun i => hend i 1 ⟨zero_le_one, le_rfl⟩ (.inr rfl) }
  refine ⟨_, _, T, α, β, rfl, rfl, hc, fun i t => ?_, fun j t => ?_⟩
  · show φ (α i t) = γ i (intervalVal t) - _ + _
    rw [sub_add_cancel]
    exact (hγf i t).symm
  · show φ (β j (circlePoint t)) = φ (β j (circlePoint t)) - _ + _
    rw [sub_add_cancel]

/-- Every value of `TangleB` whose curves are those of a map is a parametrised tangle of the
page. -/
theorem IsListing.isParametrisedTangle {a c : ℕ} {T : TangleB a c} {X : CompactOrientedCurve}
    {φ : X.carrier → ℝ × ℝ × ℝ} {w₀ h₀ : ℝ} {α : Fin a → interval.carrier → X.carrier}
    {β : Fin c → circle.carrier → X.carrier} (h : IsListing T X φ (w₀, 0, h₀) α β) :
    IsParametrisedTangle X φ w₀ (w₀ + T.width) h₀ (h₀ + T.height) := by
  have hαf : ∀ i, φ ∘ α i = fun t => (fun s => T.arc i s + (w₀, 0, h₀)) (intervalVal t) :=
    fun i => funext fun t => h.arc_eq i t
  have hβf : ∀ j, φ ∘ (β j ∘ circlePoint) = fun t => T.circle j t + (w₀, 0, h₀) :=
    fun j => funext fun t => h.circle_eq j t
  have hsm : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ φ := by
    refine h.contMDiff (fun i => ?_) fun j => ?_
    · rw [hαf]
      exact ((T.arc_contDiff i).add contDiff_const).contMDiff.comp
        (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞))
    · exact (congrArg (ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞) (hβf j)).mpr
        ((T.circle_contDiff j).add contDiff_const).contMDiff
  have hmd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) φ := hsm.mdifferentiable (by simp)
  have hne : ∀ x, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) φ x ≠ 0 := fun x h0 => by
    rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · have h1 := (mfderiv_comp_eq_zero_iff ((h.arc_isPart i).isLocalDiffeomorph t) (hmd _)).2 h0
      rw [hαf] at h1
      refine T.arc_deriv_ne_zero i _ t.2 ?_
      rw [← deriv_add_const]
      exact (mfderiv_interval_eq_zero_iff ((T.arc_contDiff i).add contDiff_const) t).1 h1
    · have h1 := (mfderiv_comp_eq_zero_iff (p := β j ∘ circlePoint)
        (h.isLocalDiffeomorph_circle j t) (hmd _)).2 h0
      rw [hβf] at h1
      refine T.circle_deriv_ne_zero j t ?_
      rw [← deriv_add_const]
      exact mfderiv_line_eq_zero_iff.1 h1
  have hi : Injective φ := fun x y hxy => by
    rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩ <;>
      rcases h.exists_eq y with ⟨i', t', rfl⟩ | ⟨j', t', ht', rfl⟩
    · have h1 := add_right_cancel ((h.arc_eq i t).symm.trans (hxy.trans (h.arc_eq i' t')))
      obtain ⟨rfl, h2⟩ := T.arc_injective i i' _ t.2 _ t'.2 h1
      exact congrArg (α i) (Subtype.ext h2)
    · exact absurd (add_right_cancel ((h.arc_eq i t).symm.trans (hxy.trans (h.circle_eq j' t'))))
        (T.arc_ne_circle i j' _ t.2 t')
    · exact absurd (add_right_cancel ((h.arc_eq i' t').symm.trans
        (hxy.symm.trans (h.circle_eq j t)))) (T.arc_ne_circle i' j _ t'.2 t)
    · have h1 := add_right_cancel ((h.circle_eq j t).symm.trans (hxy.trans (h.circle_eq j' t')))
      obtain ⟨rfl, h2⟩ := T.circle_injective j j' t ht t' ht' h1
      rw [h2]
  have hbox : ∀ q ∈ TangleB.openBox T.width T.height, ∀ x, φ x = q + (w₀, 0, h₀) →
      w₀ < (φ x).1 ∧ (φ x).1 < w₀ + T.width ∧ -1 < (φ x).2.1 ∧ (φ x).2.1 < 1 ∧
        h₀ < (φ x).2.2 ∧ (φ x).2.2 < h₀ + T.height := fun q hq x hx => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    simp only [hx, Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hi
    fun x => injective_of_ne_zero (F := ℝ × ℝ × ℝ) (hne x), fun x hx => ?_, fun x hx => ?_⟩
  · rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · have h2 : T.arc i (intervalVal t) ∈ TangleB.endLines T.width T.height := by
        rcases (h.isBoundaryPoint_arc_iff i t).1 hx with h3 | h3
        · rw [show intervalVal t = 0 from h3]
          exact T.arc_zero_mem i
        · rw [show intervalVal t = 1 from h3]
          exact T.arc_one_mem i
      obtain ⟨h3, h4, h5, h6⟩ := h2
      simp only [h.arc_eq i t, Prod.fst_add, Prod.snd_add]
      exact ⟨by linarith, by linarith, by rw [h5, add_zero],
        h6.imp (fun h => by rw [h, zero_add]) fun h => by rw [h, add_comm]⟩
    · exact absurd hx (h.not_isBoundaryPoint_circle j _)
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hx
    rcases h.exists_eq x with ⟨i, t, rfl⟩ | ⟨j, t, -, rfl⟩
    · rw [h.isBoundaryPoint_arc_iff i t, not_or] at hx
      exact hbox _ (T.arc_mem_openBox i _ ⟨t.2.1.lt_of_ne' hx.1, t.2.2.lt_of_ne hx.2⟩) _
        (h.arc_eq i t)
    · exact hbox _ (T.circle_mem_openBox j t) _ (h.circle_eq j t)

/-- **Agreement.**  The maps `φ` that the page calls parametrised tangles are those whose curves,
moved to the box with lower left corner at the origin, form a value of `TangleB`. -/
theorem isParametrisedTangle_iff {X : CompactOrientedCurve} {φ : X.carrier → ℝ × ℝ × ℝ}
    {w₀ w₁ h₀ h₁ : ℝ} (hw : w₀ < w₁) (hh : h₀ < h₁) :
    IsParametrisedTangle X φ w₀ w₁ h₀ h₁ ↔
      ∃ (a c : ℕ) (T : TangleB a c) (α : Fin a → interval.carrier → X.carrier)
        (β : Fin c → circle.carrier → X.carrier), T.width = w₁ - w₀ ∧ T.height = h₁ - h₀ ∧
          IsListing T X φ (w₀, 0, h₀) α β := by
  refine ⟨exists_isListing hw hh, fun ⟨a, c, T, α, β, hTw, hTh, h⟩ => ?_⟩
  have := h.isParametrisedTangle
  rwa [hTw, hTh, add_sub_cancel, add_sub_cancel] at this

/-- Every value of `TangleB` comes from a parametrised tangle of the page. -/
theorem exists_isListing_of_tangle {a c : ℕ} (T : TangleB a c) :
    ∃ (X : CompactOrientedCurve) (φ : X.carrier → ℝ × ℝ × ℝ)
      (α : Fin a → interval.carrier → X.carrier) (β : Fin c → circle.carrier → X.carrier),
      IsListing T X φ (0, 0, 0) α β := by
  obtain ⟨X, α, β, hc⟩ := exists_areComponents_of_numbers a c
  obtain ⟨φ, hα, hβ⟩ := hc.exists_map (fun i t => T.arc i (intervalVal t)) T.circle
    T.circle_periodic
  exact ⟨X, φ, α, β, hc, fun i t => (hα i t).trans (add_zero _).symm,
    fun j t => (hβ j t).trans (add_zero _).symm⟩

end Checks.TangleEmbedding
