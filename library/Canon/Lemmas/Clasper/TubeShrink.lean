/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Analysis/InnerProductSpace/Calculus.lean
  Copyright (c) 2020 Yury Kudryashov. Authors: Yury Kudryashov
-/
/-
Surgery along a family of solid tori depends only on the open solid tori.
-/
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Surgery along solid tori depends only on the open solid tori

A solid torus `κ i : ℝ × ℂ → M` of the relation `Clasper.IsTubeSurgery oM κ oN` embeds all of
`S¹ × ℂ`: the solid torus proper is the image of the points `(t, w)` with `‖w‖ ≤ 1`, and the rest
is a collar around it.  The collar does not matter for the result of the surgery.  The radial map
`Clasper.discShrink` of the plane onto the open unit disc turns a tube into the tube of its open
solid tori, around the same link, and the gluing data of a surgery along the first are gluing
data of a surgery along the second, the new solid tori being shrunk in the same way.

## Main results

* `Clasper.IsTubeSurgery.comp_discShrink`: a surgery along solid tori is also a surgery along
  their open solid tori, parametrized over the whole plane.
* `Clasper.IsTubeSurgery.diffeomorphic_of_eqOn`: two families of solid tori which agree on the
  open solid tori have results related by an orientation-preserving diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Clasper

/-- The radial map `w ↦ w / √(1 + ‖w‖²)` of the plane onto the open unit disc. -/
def discShrink (w : ℂ) : ℂ :=
  (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) w

/-- The radial map of the plane onto the open unit disc fixes the origin. -/
theorem discShrink_zero : discShrink 0 = 0 :=
  OpenPartialHomeomorph.univUnitBall_apply_zero

/-- The radial map of the plane onto the open unit disc takes its values in that disc. -/
theorem norm_discShrink_lt_one (w : ℂ) : ‖discShrink w‖ < 1 := by
  have h := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).map_source
    (x := w) (by simp [OpenPartialHomeomorph.univUnitBall_source])
  rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff] at h
  exact h

/-- The radial map of the plane onto the open unit disc is injective. -/
theorem discShrink_injective : Function.Injective discShrink := fun a b hab =>
  (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).injOn
    (by simp [OpenPartialHomeomorph.univUnitBall_source])
    (by simp [OpenPartialHomeomorph.univUnitBall_source]) hab

/-- The radial map of the plane onto the open unit disc is smooth. -/
theorem contDiff_discShrink : ContDiff ℝ ∞ discShrink :=
  OpenPartialHomeomorph.contDiff_univUnitBall

/-- The radial map of the plane onto the open unit disc keeps the argument of a point and
changes its modulus only, in a way that does not depend on the argument. -/
theorem exists_discShrink_exp (u : ℝ) : ∃ u' : ℝ, ∀ θ : ℝ,
    discShrink (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u' : ℂ) + (θ : ℂ) * Complex.I) := by
  have hpos : 0 < (Real.sqrt (1 + Real.exp u ^ 2))⁻¹ * Real.exp u :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) (Real.exp_pos u)
  refine ⟨Real.log ((Real.sqrt (1 + Real.exp u ^ 2))⁻¹ * Real.exp u), fun θ => ?_⟩
  have hn : ‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp u := by
    rw [Complex.norm_exp]
    simp
  rw [discShrink, OpenPartialHomeomorph.univUnitBall_apply, hn, Complex.exp_add,
    Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Real.exp_log hpos,
    Complex.real_smul]
  push_cast
  ring

/-- The differential of the radial map of the plane onto the open unit disc is injective. -/
theorem injective_fderiv_discShrink (w : ℂ) : Function.Injective (fderiv ℝ discShrink w) := by
  have hD : DifferentiableAt ℝ discShrink w := contDiff_discShrink.differentiable (by simp) w
  have hE : DifferentiableAt ℝ
      ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).symm : ℂ → ℂ)
      (discShrink w) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (norm_discShrink_lt_one w)))
      ).differentiableAt (by simp)
  have hid : ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).symm : ℂ → ℂ) ∘
      discShrink = id := funext fun z =>
    (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).left_inv
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
  have hcomp := fderiv_comp w hE hD
  rw [hid, fderiv_id] at hcomp
  intro a b hab
  have h1 : ∀ v, fderiv ℝ
      ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).symm : ℂ → ℂ)
      (discShrink w) (fderiv ℝ discShrink w v) = v := fun v =>
    (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp).symm
  rw [← h1 a, hab, h1 b]

/-- The differential at the origin of the radial map of the plane onto the open unit disc is the
identity. -/
theorem fderiv_discShrink_zero : fderiv ℝ discShrink 0 = ContinuousLinearMap.id ℝ ℂ := by
  have hc : ContDiff ℝ ∞ fun x : ℂ => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ := by
    have h : ∀ x : ℂ, (0 : ℝ) < (1 : ℝ) + ‖x‖ ^ 2 := fun x => by positivity
    refine ContDiff.inv ?_ fun x => Real.sqrt_ne_zero'.mpr (h x)
    exact (contDiff_const.add <| contDiff_norm_sq ℝ).sqrt fun x => (h x).ne'
  have h1 := ((hc.differentiable (by simp) (0 : ℂ)).hasFDerivAt).smul
    (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
  have h2 : HasFDerivAt discShrink (ContinuousLinearMap.id ℝ ℂ) 0 := by
    refine h1.congr_fderiv ?_
    ext v
    simp
  exact h2.fderiv

/-- The map `(t, w) ↦ (t, discShrink w)` of `ℝ × ℂ` onto the open solid cylinder is smooth. -/
theorem contDiff_discMap_discShrink : ContDiff ℝ ∞ (discMap discShrink) :=
  contDiff_fst.prodMk (contDiff_discShrink.comp contDiff_snd)

/-- The derivative of the map `(t, w) ↦ (t, discShrink w)`. -/
theorem hasFDerivAt_discMap_discShrink (p : ℝ × ℂ) :
    HasFDerivAt (discMap discShrink) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
  have h1 : HasFDerivAt discShrink (fderiv ℝ discShrink p.2) p.2 :=
    ((contDiff_discShrink.differentiable (by simp)) p.2).hasFDerivAt
  exact hasFDerivAt_fst.prodMk (h1.comp p hasFDerivAt_snd)

/-- The derivative of the map `(t, w) ↦ (t, discShrink w)` is bijective. -/
theorem bijective_fderiv_discMap_discShrink (p : ℝ × ℂ) :
    Function.Bijective (fderiv ℝ (discMap discShrink) p) := by
  rw [(hasFDerivAt_discMap_discShrink p).fderiv]
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
    intro a b hab
    have hab' : ((a.1, fderiv ℝ discShrink p.2 a.2) : ℝ × ℂ) =
        (b.1, fderiv ℝ discShrink p.2 b.2) := hab
    exact Prod.ext (Prod.mk.inj hab').1 (injective_fderiv_discShrink p.2 (Prod.mk.inj hab').2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ discShrink p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap)).1 hinj⟩

/-- The map `(t, w) ↦ (t, discShrink w)` preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_discMap_discShrink (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (discMap discShrink) p := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => (contDiff_discMap_discShrink.contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_discMap_discShrink x
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have h1 : (ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) =
        ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
      ext v <;> simp
    rw [(hasFDerivAt_discMap_discShrink 0).fderiv]
    change 0 < ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((fderiv ℝ discShrink 0).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).det
    rw [fderiv_discShrink_zero, h1]
    change 0 < LinearMap.det (LinearMap.id : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ)
    rw [LinearMap.det_id]
    exact one_pos

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {N' : Type*} [TopologicalSpace N']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) ∞ N']
  {ι : Type*} {oM : Manifold.Orientation (𝓡 3) M} {κ κ' : ι → ℝ × ℂ → M}
  {oN : Manifold.Orientation (𝓡 3) N} {oN' : Manifold.Orientation (𝓡 3) N'}

/-- The tube around the same link whose solid tori are the open solid tori of the tube `T`,
parametrized over the whole plane by the radial map `Clasper.discShrink`. -/
def shrinkTube {c : ℕ} {L : Knot.Link (𝓡 3) M c} (T : Knot.Tube L) : Knot.Tube L where
  toFun i := T i ∘ discMap discShrink
  contMDiff' i := by
    have h : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i ∘ discMap discShrink) :=
      (T.contMDiff_self i).comp contDiff_discMap_discShrink.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    have h : Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ discMap discShrink) p) := by
      rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
        (contDiff_discMap_discShrink.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (T.mfderiv_self_injective i _).comp (bijective_fderiv_discMap_discShrink p).1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := T.injective h
    exact ⟨h1, discShrink_injective h2, h3⟩
  core' i t := by
    change T i (t, discShrink 0) = L i t
    rw [discShrink_zero, T.core]

/-- Surgery along a family of solid tori is also surgery along their open solid tori,
parametrized over the whole plane by the radial map `Clasper.discShrink`. -/
theorem IsTubeSurgery.comp_discShrink (h : IsTubeSurgery oM κ oN) :
    IsTubeSurgery oM (fun x => κ x ∘ discMap discShrink) oN := by
  obtain ⟨c, e, L, T, hT, hN2, hTo, f, g, r, s, hf, hfs, hfo, hgs, hgo, hcov, hdet, hglue⟩ := h
  have hC : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (discMap discShrink) p := fun p =>
    contDiff_discMap_discShrink.contMDiff.mdifferentiableAt (by simp)
  refine ⟨c, e, L, shrinkTube T, fun j => ?_, hN2, fun i p => ?_, f,
    fun i => g i ∘ discMap discShrink, r, s, hf, hfs, hfo, fun i => ?_, fun i p => ?_, ?_, hdet,
    ?_⟩
  · change T j ∘ discMap discShrink = _
    rw [hT]
  · exact Manifold.Orientation.PreservesAt.comp (f := discMap discShrink) (g := T i)
      (hTo i (discMap discShrink p)) (preservesAt_discMap_discShrink p)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hC p)
  · exact (hgs i).comp contDiff_discMap_discShrink.contMDiff
  · exact Manifold.Orientation.PreservesAt.comp (f := discMap discShrink) (g := g i)
      (hgo i (discMap discShrink p)) (preservesAt_discMap_discShrink p)
      ((hgs i).mdifferentiableAt (by simp)) (hC p)
  · ext m
    simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hm : m ∈ Set.range f ∪ ⋃ i, Set.range (g i) := by rw [hcov]; trivial
    rcases hm with ⟨y, hy⟩ | hm
    · exact Or.inl ⟨y, hy⟩
    · obtain ⟨i, ⟨t, w⟩, hx⟩ := Set.mem_iUnion.1 hm
      by_cases hw : w = 0
      · subst hw
        refine Or.inr ⟨i, (t, 0), ?_⟩
        change g i (t, discShrink 0) = m
        rw [discShrink_zero, hx]
      · obtain ⟨y, hy⟩ := Manifold3.SurgeryData.apply_mem_range hglue i t hw
        exact Or.inl ⟨y, hy.trans hx⟩
  · intro i y t u θ hy
    obtain ⟨u', hu'⟩ := exists_discShrink_exp u
    have h1 : f y = g i (t, Complex.exp ((u' : ℂ) + (θ : ℂ) * Complex.I)) := by
      refine hglue i y t u' θ ?_
      rw [hy, ← hu']
      rfl
    rw [h1, ← hu']
    rfl

/-- The result of the surgery along a family of solid tori depends only on the open solid tori,
the images of the points `(t, w)` with `‖w‖ < 1`: two families which agree there have results
related by an orientation-preserving diffeomorphism. -/
theorem IsTubeSurgery.diffeomorphic_of_eqOn (h : IsTubeSurgery oM κ oN)
    (h' : IsTubeSurgery oM κ' oN') (heq : ∀ x t w, ‖w‖ < 1 → κ x (t, w) = κ' x (t, w)) :
    oN.Diffeomorphic oN' := by
  have e : (fun x => κ x ∘ discMap discShrink) = fun x => κ' x ∘ discMap discShrink := by
    funext x p
    exact heq x p.1 _ (norm_discShrink_lt_one p.2)
  have h1 := h'.comp_discShrink
  rw [← e] at h1
  exact h.comp_discShrink.diffeomorphic h1

end Clasper
