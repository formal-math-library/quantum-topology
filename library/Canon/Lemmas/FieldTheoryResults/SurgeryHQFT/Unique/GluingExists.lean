/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Collar
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Glue
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.LocalDiffeo
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Geometry.Manifold.Bordism.HQFTBridge.Back
import Canon.Lemmas.HQFT.OrientationPreserving
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation

/-!
# X-cobordisms glue

Two X-cobordisms whose middle bases correspond under an X-homeomorphism have a gluing: the
underlying manifolds glue as oriented cobordisms of closed manifolds, and the characteristic maps
agree on the seam.

## Main results

* `FieldTheoryResults.HQFTUnique.exists_continuousMap_of_cover`: continuous maps on two closed pieces of a
  compact space that agree on common points define one on the space.
* `FieldTheoryResults.HQFTUnique.exists_gluing`: the gluing of two X-cobordisms.
-/

open Set Topology Manifold Bordism.HQFTBridge
open scoped Manifold ContDiff

universe u v

noncomputable section

namespace FieldTheoryResults.HQFTUnique

/-- Continuous maps on two compact spaces that cover a Hausdorff space and agree at points with
the same image come from a continuous map on it. -/
theorem exists_continuousMap_of_cover {A B Z Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] [CompactSpace B] [TopologicalSpace Z] [T2Space Z] [TopologicalSpace Y]
    {i : A → Z} {j : B → Z} (hi : Continuous i) (hj : Continuous j)
    (hi' : Function.Injective i) (hj' : Function.Injective j) (hu : range i ∪ range j = univ)
    (a : C(A, Y)) (b : C(B, Y)) (h : ∀ p q, i p = j q → a p = b q) :
    ∃ c : C(Z, Y), (∀ p, c (i p) = a p) ∧ ∀ q, c (j q) = b q := by
  have hs : Function.Surjective (Sum.elim i j) := fun z => by
    rcases (Set.ext_iff.1 hu z).2 trivial with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr q, rfl⟩
  have hcont : Continuous (Sum.elim i j) := hi.sumElim hj
  have hq : IsQuotientMap (Sum.elim i j) := hcont.isClosedMap.isQuotientMap hcont hs
  let ab : C(A ⊕ B, Y) := ⟨Sum.elim a b, a.continuous.sumElim b.continuous⟩
  have hf : Function.FactorsThrough ab (Sum.elim i j) := by
    rintro (p | p) (q | q) e
    · exact congrArg a (hi' e)
    · exact h p q e
    · exact (h q p e.symm).symm
    · exact congrArg b (hj' e)
  let ij : C(A ⊕ B, Z) := ⟨Sum.elim i j, hcont⟩
  refine ⟨IsQuotientMap.lift (f := ij) hq ab hf, fun p => ?_, fun q => ?_⟩
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ij) hq ab hf) (.inl p)
  · exact DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ij) hq ab hf) (.inr q)

variable {n : ℕ}

/-- A map between re-charted manifolds with boundary that preserves the chart signs still does
after the charts are changed back. -/
theorem isPreserving_unrecharted {M N : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 1 M]
    [TopologicalSpace N]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)) N]
    [IsManifold ((𝓡 n).prod (𝓡∂ 1)) 1 N] (o : HQFT.ManifoldOrientation (𝓡∂ (n + 1)) M)
    (o' : HQFT.ManifoldOrientation ((𝓡 n).prod (𝓡∂ 1)) N) {k : Recharted n M → N}
    (hd : MDifferentiable ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k)
    (hk : (rechartManifoldOrientation o).IsPreserving o' k) :
    o.IsPreserving (unrechartedOrientation o')
      (toUnrecharted n N ∘ k ∘ toRecharted n M) := by
  intro m
  have h₁ : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (toRecharted n M) m :=
    ((contMDiff_toRecharted 1) m).mdifferentiableAt one_ne_zero
  have h₂ : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡∂ (n + 1)) (toUnrecharted n N)
      (k (toRecharted n M m)) := ((contMDiff_toUnrecharted 1) _).mdifferentiableAt one_ne_zero
  let D : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k (toRecharted n M m)
  have hm : (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (toUnrecharted n N ∘ k ∘ toRecharted n M) m :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (((rechartCLE n).symm : _ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))).comp D).comp
          (rechartCLE n : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) := by
    have hc : MDifferentiableAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) (k ∘ toRecharted n M) m :=
      MDifferentiableAt.comp m (hd _) h₁
    exact ((mfderiv_comp m (g := toUnrecharted n N) (f := k ∘ toRecharted n M) h₂ hc).trans
      (congrArg₂ ContinuousLinearMap.comp (mfderiv_toUnrecharted _)
        ((mfderiv_comp m (g := k) (f := toRecharted n M) (hd _) h₁).trans
          (congrArg₂ ContinuousLinearMap.comp rfl (mfderiv_toRecharted m))))).trans rfl
  have hdet : LinearMap.det (show EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
        (toUnrecharted n N ∘ k ∘ toRecharted n M) m).toLinearMap = LinearMap.det D.toLinearMap := by
    rw [hm]
    exact LinearMap.det_conj _ (rechartCLE n).symm.toLinearEquiv
  have h := hk (toRecharted n M m)
  change 0 < _ * LinearMap.det D.toLinearMap at h
  rw [hdet]
  exact h

/-- An injective endomorphism of a finite-dimensional space has nonzero determinant. -/
theorem det_ne_zero_of_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : E →L[ℝ] E} (hD : Function.Injective D) :
    LinearMap.det D.toLinearMap ≠ 0 :=
  (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).isUnit_det'.ne_zero

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- **Two X-cobordisms glue along an X-homeomorphism of their middle bases.** -/
theorem exists_gluing (W₀ W₁ : HQFT.XCobordism.{u} X x n)
    (f : W₀.xBase₁.XHomeomorph W₁.xBase₀) :
    ∃ W : HQFT.XCobordism.{u} X x n, Nonempty (HQFT.XCobordism.Gluing W₀ W₁ W f) := by
  let f' : W₀.base₁.M ≃ₘ⟮𝓡 n, 𝓡 n⟯ W₁.base₀.M := f.toDiffeomorph
  -- the second cobordism with its incoming base read on the middle base
  let W₁' : HQFT.Cobordism.{u} n :=
    { W₁.toCobordism with
      base₀ := W₀.base₁
      incl₀ := W₁.incl₀ ∘ f'
      isClosedEmbedding₀ := W₁.isClosedEmbedding₀.comp f'.toHomeomorph.isClosedEmbedding
      contMDiff₀ := W₁.contMDiff₀.comp f'.contMDiff
      disjoint_range := by
        rw [range_comp, (show Function.Surjective f' from f'.surjective).range_eq, image_univ]
        exact W₁.disjoint_range
      range_union := by
        rw [range_comp, (show Function.Surjective f' from f'.surjective).range_eq, image_univ]
        exact W₁.range_union
      orientation₀ := fun m => by
        have hd : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1)) W₁.incl₀ (f' m) :=
          (W₁.contMDiff₀ _).mdifferentiableAt (by simp)
        have h0 := fun v => mfderiv_apply_zero_of_mem_boundary hd
          (W₁.range_union ▸ Or.inl ⟨f' m, rfl⟩) v
        have hm : (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (W₁.incl₀ ∘ f') m :
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
            (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
              mfderiv (𝓡 n) (𝓡∂ (n + 1)) W₁.incl₀ (f' m)).comp
              (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
                mfderiv (𝓡 n) (𝓡 n) f' m) :=
          mfderiv_comp m hd (f'.mdifferentiable (by simp) m)
        rw [show HQFT.boundaryOrientationDet
            (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (W₁.incl₀ ∘ f') m) = _ from
          (congrArg HQFT.boundaryOrientationDet hm).trans
            (HQFT.boundaryOrientationDet_comp_right h0 _)]
        have h₁ := W₁.orientation₀ (f' m)
        have h₂ : 0 < (((W₀.base₁.orientation.sign m * W₁.base₀.orientation.sign (f' m) : ℤˣ) :
            ℤ) : ℝ) * LinearMap.det (show EuclideanSpace ℝ (Fin n) →L[ℝ]
              EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) f' m).toLinearMap :=
          f.isPreserving m
        have h₃ := HQFT.ManifoldOrientation.coe_sign_mul_self
          (W₁.base₀.orientation.sign (f' m))
        have h₄ := mul_neg_of_neg_of_pos h₁ h₂
        push_cast at h₄ ⊢
        simp only [Function.comp_apply] at h₄ ⊢
        nlinarith [h₃, h₄] }
  obtain ⟨Z, k₁, k₂, hk₁, he₁, hi₁, hk₂, he₂, hi₂, hp₁, hp₂, hcov, hint, hseam, hin, hout⟩ :=
    BordismConstruction.glueEx n (BordismConstruction.collar1 n (BordismConstruction.localDiffeo n)
      (BordismConstruction.retract n)) _ _ _ (forgetAll W₀.toCobordism).2.2 (forgetAll W₁').2.2
  have hZ : EndsInjective Z := by
    constructor <;> intro y
    · rw [← hin, mfderiv_comp y ((hk₁ _).mdifferentiableAt (by simp))
        (((forgetAll W₀.toCobordism).2.2.isSmoothEmbedding_inclIn.contMDiff y).mdifferentiableAt
          (by simp))]
      exact (hi₁ _).comp ((endsInjective_forgetAll W₀.toCobordism).1 y)
    · rw [← hout, mfderiv_comp y ((hk₂ _).mdifferentiableAt (by simp))
        (((forgetAll W₁').2.2.isSmoothEmbedding_inclOut.contMDiff y).mdifferentiableAt (by simp))]
      exact (hi₂ _).comp ((endsInjective_forgetAll W₁').2 y)
  let B := back Z hZ W₀.base₀.basepoints W₀.base₀.existsUnique_basepoint W₁.base₁.basepoints
    W₁.base₁.existsUnique_basepoint
  let j₀ : W₀.W → B.W := toUnrecharted n Z.W ∘ k₁ ∘ toRecharted n W₀.W
  let j₁ : W₁.W → B.W := toUnrecharted n Z.W ∘ k₂ ∘ toRecharted n W₁.W
  have hj₀ : IsClosedEmbedding j₀ := he₁
  have hj₁ : IsClosedEmbedding j₁ := he₂
  have hinter : range j₀ ∩ range j₁ = range (j₀ ∘ W₀.incl₁) := hint
  have hseam' : ∀ m, j₀ (W₀.incl₁ m) = j₁ (W₁.incl₀ (f.toDiffeomorph m)) := congrFun hseam
  obtain ⟨g, hg₀, hg₁⟩ := exists_continuousMap_of_cover hj₀.continuous hj₁.continuous
    hj₀.injective hj₁.injective hcov W₀.charMap W₁.charMap fun p q e => by
      obtain ⟨m, hm⟩ : j₀ p ∈ range (j₀ ∘ W₀.incl₁) := hinter ▸ ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
      obtain rfl : W₀.incl₁ m = p := hj₀.injective hm
      obtain rfl : W₁.incl₀ (f.toDiffeomorph m) = q :=
        hj₁.injective ((hseam' m).symm.trans e)
      exact (f.charMap_comp m).symm
  let W : HQFT.XCobordism.{u} X x n :=
    { W := B.W
      orientation := B.orientation
      base₀ := W₀.base₀
      base₁ := W₁.base₁
      incl₀ := B.incl₀
      incl₁ := B.incl₁
      isClosedEmbedding₀ := B.isClosedEmbedding₀
      isClosedEmbedding₁ := B.isClosedEmbedding₁
      contMDiff₀ := B.contMDiff₀
      contMDiff₁ := B.contMDiff₁
      disjoint_range := B.disjoint_range
      range_union := B.range_union
      orientation₀ := fun m => by
        have h := B.orientation₀ m
        have e : B.base₀.orientation = W₀.base₀.orientation :=
          manifoldOrientation_ext (fun y => by
            show (-1 : ℤˣ) ^ n * signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                ((-1 : ℤˣ) ^ n * W₀.base₀.orientation.sign y)) = W₀.base₀.orientation.sign y
            rw [signOfOrientation_orientationOfSign, ← mul_assoc, ← mul_pow, neg_one_mul,
              neg_neg, one_pow, one_mul])
        rw [e] at h
        exact h
      orientation₁ := fun m => by
        have h := B.orientation₁ m
        have e : B.base₁.orientation = W₁.base₁.orientation :=
          manifoldOrientation_ext (fun y => by
            show (-1 : ℤˣ) ^ n * signOfOrientation (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
              (orientationOfSign (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
                ((-1 : ℤˣ) ^ n * W₁.base₁.orientation.sign y)) = W₁.base₁.orientation.sign y
            rw [signOfOrientation_orientationOfSign, ← mul_assoc, ← mul_pow, neg_one_mul,
              neg_neg, one_pow, one_mul])
        rw [e] at h
        exact h
      charMap := g
      charMap_basepoint₀ := fun p hp => by
        rw [show B.incl₀ p = j₀ (W₀.incl₀ p) from (congrFun hin p).symm, hg₀]
        exact W₀.charMap_basepoint₀ p hp
      charMap_basepoint₁ := fun p hp => by
        rw [show B.incl₁ p = j₁ (W₁.incl₁ p) from (congrFun hout p).symm, hg₁]
        exact W₁.charMap_basepoint₁ p hp }
  have hpres : ∀ {A : HQFT.Cobordism.{u} n} {k : Recharted n A.W → Z.W},
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ k →
      (∀ y, Function.Injective (mfderiv ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) k y)) →
      (toRechartedTangentOrientation A.orientation).IsPreservedBy Z.orientation k →
      A.orientation.IsPreserving (backOrientation Z)
        (toUnrecharted n Z.W ∘ k ∘ toRecharted n A.W) := by
    intro A k hk hi hp
    refine isPreserving_unrecharted A.orientation _ (hk.mdifferentiable (by simp))
      (isPreserving_of_isPreservedBy (rechartStdBasis n)
        (fun y => det_ne_zero_of_injective (hi y)) ?_)
    rw [toTangentOrientation_toManifoldOrientation]
    exact hp
  have hc : ∀ {A : HQFT.Cobordism.{u} n} {k : Recharted n A.W → Z.W},
      ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞ k →
      ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞
        (toUnrecharted n Z.W ∘ k ∘ toRecharted n A.W) := fun hk =>
    (contMDiff_toUnrecharted (n := n) ∞).comp (hk.comp (contMDiff_toRecharted (n := n) ∞))
  exact ⟨W, ⟨{
    j₀ := j₀
    j₁ := j₁
    isClosedEmbedding₀ := hj₀
    isClosedEmbedding₁ := hj₁
    contMDiff₀ := hc hk₁
    contMDiff₁ := hc (A := W₁') hk₂
    isPreserving₀ := hpres hk₁ hi₁ hp₁
    isPreserving₁ := hpres (A := W₁') hk₂ hi₂ hp₂
    glue := hseam'
    range_inter := hinter
    range_union := hcov
    base₀ := ⟨Diffeomorph.refl (𝓡 n) _ ∞, W₀.base₀.orientation.isPreserving_id, image_id _,
      fun m => (congrArg g (congrFun hin m).symm).trans (hg₀ _)⟩
    base₁ := ⟨Diffeomorph.refl (𝓡 n) _ ∞, W₁.base₁.orientation.isPreserving_id, image_id _,
      fun m => (congrArg g (congrFun hout m).symm).trans (hg₁ _)⟩
    incl₀_comp := congrFun hin
    incl₁_comp := congrFun hout
    charMap₀ := hg₀
    charMap₁ := hg₁ }⟩⟩

end FieldTheoryResults.HQFTUnique

end
