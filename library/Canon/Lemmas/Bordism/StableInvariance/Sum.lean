/-
Connected sums formed in the interior of four-dimensional bordisms.
-/
import Canon.Bordism.Bend
import Canon.Bordism.StablyDiffeomorphic
import Canon.Lemmas.Bordism.Equiv
import Canon.Lemmas.Bordism.StableInvariance.Profile
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The data of an interior connected sum

## Main definitions

* `BordismB.IsSumData o S W W' i₁ i₂ j₁ j₂`: the data of `BordismB.IsInteriorSum`, with the
  orientation of the model space as a parameter.

## Main results

* `BordismB.IsSumData.map`, `BordismB.IsSumData.map_right`, `BordismB.IsSumData.map_summand`,
  `BordismB.IsSumData.comp_isometry`: transport of the data.
* `BordismB.IsInteriorSum.exists_euclidean`: the first ball may be taken positive.
* `BordismB.IsStabilisation.succ_head`: a stabilisation may begin with a single sum.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The standard orientation of `ℝ⁴` as a vector space, indexed by its dimension. -/
def stdOrientation : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

variable {A B A' B' : ClosedOrientedManifold 3}

/-- The maps `i₁, i₂, j₁, j₂` exhibit `W'` as the sum of `W` with `S` formed in the interior. -/
structure IsSumData
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
    (S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (W W' : BordismB A B) (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier)
    (i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier) (j₁ : W.carrier → W'.carrier)
    (j₂ : S.carrier → W'.carrier) : Prop where
  left : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₁
  left_inj : Injective i₁
  right : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i₂
  right_inj : Injective i₂
  preserves : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Preserves
    W.orientation i₁
  reverses : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses
    S.orientation i₂
  smooth₁ : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ {i₁ 0}ᶜ
  injOn₁ : InjOn j₁ {i₁ 0}ᶜ
  smooth₂ : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ j₂ {i₂ 0}ᶜ
  injOn₂ : InjOn j₂ {i₂ 0}ᶜ
  preserves₁ : ∀ x, x ≠ i₁ 0 → W.orientation.PreservesAt W'.orientation j₁ x
  preserves₂ : ∀ y, y ≠ i₂ 0 → S.orientation.PreservesAt W'.orientation j₂ y
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  inter : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  glue : ∀ x : EuclideanSpace ℝ (Fin 4), x ≠ 0 →
    j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x))
  map_inEnd : ∀ a, j₁ (W.inEnd a) = W'.inEnd a
  map_outEnd : ∀ b, j₁ (W.outEnd b) = W'.outEnd b

variable {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
  {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {j₁ : W.carrier → W'.carrier}
  {j₂ : S.carrier → W'.carrier}

/-- Sum data give an interior sum. -/
theorem IsSumData.isInteriorSum (h : IsSumData o S W W' i₁ i₂ j₁ j₂) :
    IsInteriorSum S W W' :=
  ⟨i₁, i₂, j₁, j₂, h.left, h.left_inj, h.right, h.right_inj, ⟨o, h.preserves, h.reverses⟩,
    h.smooth₁, h.injOn₁, h.smooth₂, h.injOn₂, h.preserves₁, h.preserves₂, h.cover, h.inter,
    h.glue, h.map_inEnd, h.map_outEnd⟩

/-- An interior sum has sum data. -/
theorem IsInteriorSum.exists_sumData (h : IsInteriorSum S W W') :
    ∃ o i₁ i₂ j₁ j₂, IsSumData o S W W' i₁ i₂ j₁ j₂ := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, ⟨o, h5, h6⟩, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17⟩ := h
  exact ⟨o, i₁, i₂, j₁, j₂,
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩⟩

/-- The first map of sum data for the standard orientation is a ball. -/
theorem IsSumData.isBall (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) : W.IsBall i₁ :=
  ⟨h.left, h.left_inj, h.preserves⟩

/-- The first gluing map is injective off the centre. -/
theorem IsSumData.inj_left (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {x y : W.carrier}
    (hx : x ≠ i₁ 0) (hy : y ≠ i₁ 0) (e : j₁ x = j₁ y) : x = y :=
  h.injOn₁ hx hy e

/-- The two pieces of a sum meet only in the neck. -/
theorem IsSumData.exists_of_eq (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {x : W.carrier}
    {y : S.carrier} (hx : x ≠ i₁ 0) (hy : y ≠ i₂ 0) (e : j₁ x = j₂ y) :
    ∃ v : EuclideanSpace ℝ (Fin 4), v ≠ 0 ∧ x = i₁ v ∧
      y = i₂ (EuclideanGeometry.inversion 0 1 v) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hv'⟩ :=
    h.inter.subset (show j₁ x ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ from
      ⟨⟨x, hx, rfl⟩, ⟨y, hy, e.symm⟩⟩)
  have hxv : x = i₁ v := h.inj_left hx (fun e' => hv (h.left_inj e')) hv'.symm
  refine ⟨v, hv, hxv, h.injOn₂ hy (fun e' => ?_) ?_⟩
  · exact hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right_inj e'))
  · rw [← e, hxv, h.glue v hv]

section transport

variable {U : BordismB A' B'} {U' : BordismB A' B'}

/-- The data are carried by an orientation-preserving diffeomorphism of the summand. -/
theorem IsSumData.map_summand (h : IsSumData o S W W' i₁ i₂ j₁ j₂)
    {S' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (g : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S'.carrier) (hg : S.orientation.Preserves S'.orientation g) :
    IsSumData o S' W W' i₁ (g ∘ i₂) j₁ (j₂ ∘ g.symm) := by
  have hgs : S'.orientation.Preserves S.orientation g.symm :=
    Manifold.Orientation.Preserves.of_inverse hg g.apply_symm_apply
      (g.contMDiff.mdifferentiable (by simp)) (g.symm.contMDiff.mdifferentiable (by simp))
  have hne : ∀ {y}, y ≠ g (i₂ 0) → g.symm y ≠ i₂ 0 := fun hy e =>
    hy (by rw [← e, g.apply_symm_apply])
  have himg : (j₂ ∘ g.symm) '' {g (i₂ 0)}ᶜ = j₂ '' {i₂ 0}ᶜ := by
    rw [image_comp]
    congr 1
    ext y
    simp only [mem_image, mem_compl_singleton_iff]
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ hne hz, fun hy => ⟨g y, fun e => hy (g.injective e),
      g.symm_apply_apply y⟩⟩
  exact
    { h with
      right := fun v => IsLocalDiffeomorphAt.comp _ _ (h.right v) (g.isLocalDiffeomorph _)
      right_inj := g.injective.comp h.right_inj
      reverses := fun v => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preserves_neg_neg_iff.2 hg (i₂ v)) (h.reverses v)
        (g.contMDiff.mdifferentiableAt (by simp)) ((h.right v).contMDiffAt.mdifferentiableAt
          (by simp))
      smooth₂ := fun y => IsLocalDiffeomorphAt.comp _ _ (g.symm.isLocalDiffeomorph _)
        (h.smooth₂ ⟨g.symm y, hne y.2⟩)
      injOn₂ := fun x hx y hy e => g.symm.injective (h.injOn₂ (hne hx) (hne hy) e)
      preserves₂ := fun y hy => Manifold.Orientation.PreservesAt.comp (h.preserves₂ _ (hne hy))
        (hgs y) ((h.smooth₂ ⟨_, hne hy⟩).contMDiffAt.mdifferentiableAt (by simp))
        (g.symm.contMDiff.mdifferentiableAt (by simp))
      cover := by rw [Function.comp_apply, himg, h.cover]
      inter := by rw [Function.comp_apply, himg, h.inter]
      glue := fun x hx => by simp only [Function.comp_apply, g.symm_apply_apply, h.glue x hx] }

/-- The data are carried along a diffeomorphism of the bordism which is summed with `S`, the ends
of the target being named through it. -/
theorem IsSumData.map (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {U : BordismB A B}
    (φ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U.carrier) (hφ : W.orientation.Preserves U.orientation φ)
    (hin : ∀ a, φ (W.inEnd a) = U.inEnd a) (hout : ∀ b, φ (W.outEnd b) = U.outEnd b) :
    IsSumData o S U W' (φ ∘ i₁) i₂ (j₁ ∘ φ.symm) j₂ := by
  have hφs : U.orientation.Preserves W.orientation φ.symm :=
    Manifold.Orientation.Preserves.of_inverse hφ φ.apply_symm_apply
      (φ.contMDiff.mdifferentiable (by simp)) (φ.symm.contMDiff.mdifferentiable (by simp))
  have hne : ∀ {y}, y ≠ φ (i₁ 0) → φ.symm y ≠ i₁ 0 := fun hy e =>
    hy (by rw [← e, φ.apply_symm_apply])
  have himg : (j₁ ∘ φ.symm) '' {φ (i₁ 0)}ᶜ = j₁ '' {i₁ 0}ᶜ := by
    rw [image_comp]
    congr 1
    ext y
    simp only [mem_image, mem_compl_singleton_iff]
    exact ⟨fun ⟨z, hz, e⟩ => e ▸ hne hz, fun hy => ⟨φ y, fun e => hy (φ.injective e),
      φ.symm_apply_apply y⟩⟩
  exact
    { h with
      left := fun v => IsLocalDiffeomorphAt.comp _ _ (h.left v) (φ.isLocalDiffeomorph _)
      left_inj := φ.injective.comp h.left_inj
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (hφ (i₁ v)) (h.preserves v)
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((h.left v).contMDiffAt.mdifferentiableAt (by simp))
      smooth₁ := fun y => IsLocalDiffeomorphAt.comp _ _ (φ.symm.isLocalDiffeomorph _)
        (h.smooth₁ ⟨φ.symm y, hne y.2⟩)
      injOn₁ := fun x hx y hy e => φ.symm.injective (h.injOn₁ (hne hx) (hne hy) e)
      preserves₁ := fun y hy => Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (hne hy))
        (hφs y) ((h.smooth₁ ⟨_, hne hy⟩).contMDiffAt.mdifferentiableAt (by simp))
        (φ.symm.contMDiff.mdifferentiableAt (by simp))
      cover := by rw [Function.comp_apply, himg, h.cover]
      inter := by
        rw [Function.comp_apply, himg, h.inter]
        simp only [image_image, Function.comp_apply, φ.symm_apply_apply]
      glue := fun x hx => by simp only [Function.comp_apply, φ.symm_apply_apply, h.glue x hx]
      map_inEnd := fun a => by
        simp only [Function.comp_apply, ← hin, φ.symm_apply_apply, h.map_inEnd]
      map_outEnd := fun b => by
        simp only [Function.comp_apply, ← hout, φ.symm_apply_apply, h.map_outEnd] }

/-- The data are carried along a diffeomorphism of the sum. -/
theorem IsSumData.map_right (h : IsSumData o S W W' i₁ i₂ j₁ j₂) {U : BordismB A B}
    (χ : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U.carrier)
    (hχ : W'.orientation.Preserves U.orientation χ)
    (hin : ∀ a, χ (W'.inEnd a) = U.inEnd a) (hout : ∀ b, χ (W'.outEnd b) = U.outEnd b) :
    IsSumData o S W U i₁ i₂ (χ ∘ j₁) (χ ∘ j₂) :=
  { h with
    smooth₁ := fun y => IsLocalDiffeomorphAt.comp _ _ (h.smooth₁ y) (χ.isLocalDiffeomorph _)
    injOn₁ := fun x hx y hy e => h.injOn₁ hx hy (χ.injective e)
    smooth₂ := fun y => IsLocalDiffeomorphAt.comp _ _ (h.smooth₂ y) (χ.isLocalDiffeomorph _)
    injOn₂ := fun x hx y hy e => h.injOn₂ hx hy (χ.injective e)
    preserves₁ := fun y hy => Manifold.Orientation.PreservesAt.comp (hχ _) (h.preserves₁ y hy)
      (χ.contMDiff.mdifferentiableAt (by simp))
      ((h.smooth₁ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp))
    preserves₂ := fun y hy => Manifold.Orientation.PreservesAt.comp (hχ _) (h.preserves₂ y hy)
      (χ.contMDiff.mdifferentiableAt (by simp))
      ((h.smooth₂ ⟨y, hy⟩).contMDiffAt.mdifferentiableAt (by simp))
    cover := by
      rw [image_comp, image_comp, ← image_union, h.cover, image_univ]
      exact χ.surjective.range_eq
    inter := by
      rw [image_comp, image_comp, ← image_inter (f := (χ : W'.carrier → U.carrier)) χ.injective,
        h.inter, ← image_comp]
    glue := fun x hx => congrArg χ (h.glue x hx)
    map_inEnd := fun a => by rw [Function.comp_apply, h.map_inEnd, hin]
    map_outEnd := fun b => by rw [Function.comp_apply, h.map_outEnd, hout] }

end transport

/-- Both charts may be precomposed with a linear isometry. -/
theorem IsSumData.comp_isometry (h : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (r : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    IsSumData (_root_.Orientation.map _ r.symm.toLinearEquiv o) S W W' (i₁ ∘ r) (i₂ ∘ r) j₁ j₂ := by
  let D : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))⟯ EuclideanSpace ℝ (Fin 4) :=
    r.toContinuousLinearEquiv.toDiffeomorph
  have hD : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (_root_.Orientation.map _ r.symm.toLinearEquiv o)).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o) r := by
    intro v
    refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
    · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
          (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
          v := r.toContinuousLinearEquiv.hasFDerivAt
      exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      show _root_.Orientation.map _ r.toLinearEquiv
        (_root_.Orientation.map _ r.symm.toLinearEquiv o) = o
      rw [show r.symm.toLinearEquiv = r.toLinearEquiv.symm from rfl, ← _root_.Orientation.map_symm]
      exact Equiv.apply_symm_apply _ o
  have hinv : ∀ x, r (EuclideanGeometry.inversion 0 1 x) =
      EuclideanGeometry.inversion 0 1 (r x) := fun x => by
    rw [Manifold.inversion_eq_div_sq_smul, Manifold.inversion_eq_div_sq_smul, map_smul, r.norm_map]
  have hr : r '' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) = {0}ᶜ := by
    rw [image_compl_eq r.bijective, image_singleton, map_zero]
  exact
    { h with
      left := fun v => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (h.left _)
      left_inj := h.left_inj.comp r.injective
      right := fun v => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (h.right _)
      right_inj := h.right_inj.comp r.injective
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (h.preserves (r v)) (hD v)
        ((h.left _).contMDiffAt.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp))
      reverses := fun v => Manifold.Orientation.PreservesAt.comp (h.reverses (r v)) (hD v)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        (D.contMDiff.mdifferentiableAt (by simp))
      smooth₁ := by simpa only [Function.comp_apply, map_zero] using h.smooth₁
      injOn₁ := by simpa only [Function.comp_apply, map_zero] using h.injOn₁
      smooth₂ := by simpa only [Function.comp_apply, map_zero] using h.smooth₂
      injOn₂ := by simpa only [Function.comp_apply, map_zero] using h.injOn₂
      preserves₁ := by simpa only [Function.comp_apply, map_zero] using h.preserves₁
      preserves₂ := by simpa only [Function.comp_apply, map_zero] using h.preserves₂
      cover := by simpa only [Function.comp_apply, map_zero] using h.cover
      inter := by
        rw [Function.comp_apply, Function.comp_apply, map_zero, image_comp i₁ r, hr]
        exact h.inter
      glue := fun x hx => by
        rw [Function.comp_apply, Function.comp_apply, hinv]
        exact h.glue _ fun e => hx (r.injective (e.trans (map_zero r).symm)) }

/-- The first ball of a sum may be taken positive. -/
theorem IsInteriorSum.exists_euclidean (h : IsInteriorSum S W W') :
    ∃ i₁ i₂ j₁ j₂, IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂ := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  rcases _root_.Orientation.eq_or_eq_neg o stdOrientation (Fintype.card_fin _) with rfl | rfl
  · exact ⟨_, _, _, _, hd⟩
  · have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by simp
    let r := (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    have hr : _root_.Orientation.map _ r.symm.toLinearEquiv (-stdOrientation) = stdOrientation := by
      have e : _root_.Orientation.map _ r.toLinearEquiv stdOrientation = -stdOrientation := by
        refine (congrArg (fun F : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) =>
          _root_.Orientation.map _ F stdOrientation) ?_).trans
          (Manifold.Orientation.map_smul_reflection_eq_neg he one_ne_zero one_pos stdOrientation)
        ext v : 1
        simp [r]
      rw [Submodule.reflection_symm, _root_.Orientation.map_neg, e]
      exact neg_neg stdOrientation
    have := hd.comp_isometry r
    rw [hr] at this
    exact ⟨_, _, _, _, this⟩

/-- Equivalent bordisms are diffeomorphic by a map which respects both ends. -/
theorem exists_boundary_fix {U U' : BordismB A B} (h : U.Equiv U') :
    ∃ φ : U.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ U'.carrier, U.orientation.Preserves U'.orientation φ ∧
      (∀ a, φ (U.inEnd a) = U'.inEnd a) ∧ ∀ b, φ (U.outEnd b) = U'.outEnd b := by
  obtain ⟨φ, hφ, ⟨ε₁, hε₁, h₁⟩, ⟨ε₂, hε₂, h₂⟩⟩ := h
  exact ⟨φ, hφ, fun a => h₁ _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε₁),
    fun b => h₂ _ ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε₂)⟩

/-- The summand may be replaced by an equivalent bordism. -/
theorem IsInteriorSum.of_equiv_left {U : BordismB A B} (hU : W.Equiv U)
    (h : IsInteriorSum S W W') : IsInteriorSum S U W' := by
  obtain ⟨φ, hφ, hi, ho⟩ := exists_boundary_fix hU
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  exact (hd.map φ hφ hi ho).isInteriorSum

/-- The sum may be replaced by an equivalent bordism. -/
theorem IsInteriorSum.of_equiv_right {U : BordismB A B} (hU : W'.Equiv U)
    (h : IsInteriorSum S W W') : IsInteriorSum S W U := by
  obtain ⟨χ, hχ, hi, ho⟩ := exists_boundary_fix hU
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  exact (hd.map_right χ hχ hi ho).isInteriorSum

/-- A sum with `S² × S²` depends on the summand up to equivalence. -/
theorem IsSphereProductSum.of_equiv_left {U : BordismB A B} (hU : W.Equiv U)
    (h : IsSphereProductSum W W') : IsSphereProductSum U W' :=
  let ⟨S, ψ, hψ, hs⟩ := h; ⟨S, ψ, hψ, hs.of_equiv_left hU⟩

/-- A sum with `S² × S²` may be replaced by an equivalent bordism. -/
theorem IsSphereProductSum.of_equiv_right {U : BordismB A B} (hU : W'.Equiv U)
    (h : IsSphereProductSum W W') : IsSphereProductSum W U :=
  let ⟨S, ψ, hψ, hs⟩ := h; ⟨S, ψ, hψ, hs.of_equiv_right hU⟩

/-- A stabilisation depends on the bordism up to equivalence. -/
theorem IsStabilisation.of_equiv_left {n : ℕ} :
    ∀ {W U V : BordismB A B}, W.Equiv U → IsStabilisation n W V → IsStabilisation n U V := by
  induction n with
  | zero => exact fun hU h => hU.symm.trans h
  | succ n ih => exact fun hU ⟨X, hX, hs⟩ => ⟨X, ih hU hX, hs⟩

/-- A stabilisation may be replaced by an equivalent bordism. -/
theorem IsStabilisation.of_equiv_right {n : ℕ} {W V V' : BordismB A B} (hV : V.Equiv V')
    (h : IsStabilisation n W V) : IsStabilisation n W V' := by
  cases n with
  | zero => exact Equiv.trans h hV
  | succ n => exact let ⟨X, hX, hs⟩ := h; ⟨X, hX, hs.of_equiv_right hV⟩

/-- A stabilisation by `n + 1` copies may begin with one sum. -/
theorem IsStabilisation.succ_head :
    ∀ {n : ℕ} {W V : BordismB A B}, IsStabilisation (n + 1) W V →
      ∃ W₁, IsSphereProductSum W W₁ ∧ IsStabilisation n W₁ V
  | 0, W, V, ⟨X, hX, hs⟩ => ⟨V, hs.of_equiv_left (Equiv.symm hX), Equiv.refl V⟩
  | n + 1, W, V, ⟨X, hX, hs⟩ => by
    obtain ⟨W₁, h₁, h₂⟩ := IsStabilisation.succ_head hX
    exact ⟨W₁, h₁, X, h₂, hs⟩

/-- Bending the source commutes with interior sums. -/
theorem IsInteriorSum.bendIn (h : IsInteriorSum S W W') :
    IsInteriorSum S W.bendIn W'.bendIn := by
  obtain ⟨o, i₁, i₂, j₁, j₂, hd⟩ := h.exists_sumData
  refine IsSumData.isInteriorSum (o := o) (W := W.bendIn) (W' := W'.bendIn) (i₁ := i₁) (i₂ := i₂)
    (j₁ := j₁) (j₂ := j₂) ⟨hd.left, hd.left_inj, hd.right, hd.right_inj, hd.preserves, hd.reverses,
      hd.smooth₁, hd.injOn₁, hd.smooth₂, hd.injOn₂, hd.preserves₁, hd.preserves₂, hd.cover,
      hd.inter, hd.glue, fun a => isEmptyElim a, ?_⟩
  rintro (b | a)
  · exact hd.map_outEnd b
  · exact hd.map_inEnd a

/-- Bending the source respects equivalence. -/
theorem Equiv.bendIn {U U' : BordismB A B} (h : U.Equiv U') : U.bendIn.Equiv U'.bendIn := by
  obtain ⟨φ, hφ, hi, ho⟩ := exists_boundary_fix h
  refine equiv_of_boundary φ hφ (fun a => isEmptyElim a) ?_
  rintro (b | a)
  · exact ho b
  · exact hi a

/-- Bending the source commutes with stabilisation. -/
theorem IsStabilisation.bendIn :
    ∀ {n : ℕ} {W V : BordismB A B}, IsStabilisation n W V →
      IsStabilisation n W.bendIn V.bendIn
  | 0, _, _, h => Equiv.bendIn h
  | _ + 1, _, _, ⟨X, hX, S, ψ, hψ, hs⟩ => ⟨X.bendIn, hX.bendIn, S, ψ, hψ, hs.bendIn⟩

/-- Four-space has rank greater than one. -/
theorem rank_euclidean_four : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) :=
  Module.one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)

end BordismB
