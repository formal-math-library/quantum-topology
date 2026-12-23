/-
The cobordism under a collared bordism.
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.CobordismBordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.HQFT.OrientationSigns

/-!
# Cobordisms with base points are bordisms

A cobordism between pointed closed oriented manifolds carries its ends as embeddings onto the
boundary, a bordism carries them with collars.  Choosing collars gives a bordism, and every bordism
between the closed manifolds of two pointed manifolds arises in this way, up to equivalence: the
collars are forgotten, and any two collars of an end differ by a diffeomorphism.

## Main definitions

* `ComplementaryLemmas.cobordismOfBordism`: the cobordism under a collared bordism.

## Main results

* `ComplementaryLemmas.equiv_cobordismBordism`: its bordism is the given one, up to equivalence.
* `ComplementaryLemmas.exists_equiv_cobordismBordism`: every bordism comes from a cobordism.
-/

open Set Function HQFT Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {n : ℕ}

/-- Where a collar reverses the orientations, its bottom obeys the sign rule of an outgoing end. -/
theorem orientation_rule_of_reverses {W Y : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (o : ManifoldOrientation (𝓡∂ (n + 1)) W) (oY : ManifoldOrientation (𝓡 n) Y)
    {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c)
    (hrev : (BordismB.halfLine.prod oY.toOrientation).Reverses o.toOrientation c) {y : Y}
    (hb : c (halfLineMk 0, y) ∈ (𝓡∂ (n + 1)).boundary W) :
    0 < (((o.sign (c (halfLineMk 0, y)) * oY.sign y : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun x => c (halfLineMk 0, x)) y) := by
  have hne : boundaryOrientationDet
      (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun x => c (halfLineMk 0, x)) y) ≠ 0 :=
    boundaryOrientationDet_ne_zero_of_injective _
      (BordismB.injective_mfderiv_comp_prodMk_zero hc y) fun v =>
        Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary
          (((hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) y).mdifferentiableAt
            (by simp)) hb v
  rcases lt_or_gt_of_ne (mul_ne_zero (show (((o.sign (c (halfLineMk 0, y)) *
      oY.sign y : ℤˣ) : ℤ) : ℝ) ≠ 0 by exact_mod_cast Units.ne_zero _) hne) with h | h
  · obtain ⟨A, hA, hA'⟩ :=
      DefectTQFT.SurgeryHQFT.preservesAt_collar o oY hc (fun _ => rfl) hb h
    obtain ⟨B, hB, hB'⟩ := hrev (halfLineMk 0, y)
    obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
    exact absurd (hA'.symm.trans hB') (Module.Ray.ne_neg_self _)
  · exact h

/-- Where a collar preserves the orientations, its bottom obeys the sign rule of an ingoing end. -/
theorem orientation_rule_of_preserves {W Y : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (o : ManifoldOrientation (𝓡∂ (n + 1)) W) (oY : ManifoldOrientation (𝓡 n) Y)
    {c : EuclideanHalfSpace 1 × Y → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c)
    (hpre : (BordismB.halfLine.prod oY.toOrientation).Preserves o.toOrientation c) {y : Y}
    (hb : c (halfLineMk 0, y) ∈ (𝓡∂ (n + 1)).boundary W) :
    (((o.sign (c (halfLineMk 0, y)) * oY.sign y : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun x => c (halfLineMk 0, x)) y) < 0 := by
  have h := orientation_rule_of_reverses o.reverse oY hc (y := y) (by
    rw [ManifoldOrientation.toOrientation_reverse]
    exact Manifold.Orientation.reverses_neg_iff.2 hpre) hb
  simp only [ManifoldOrientation.reverse, neg_mul, Units.val_neg, Units.val_mul, Int.cast_neg,
    Int.cast_mul, Left.neg_pos_iff] at h ⊢
  exact h

variable {M N : PointedClosedManifold.{0} n} (V : BordismB (closedManifold M) (closedManifold N))

/-- The signs of the orientation of a bordism. -/
def orientationSigns : ManifoldOrientation (𝓡∂ (n + 1)) V.carrier :=
  (ManifoldOrientation.bijective_toOrientation.2 V.orientation).choose

/-- They give its orientation. -/
theorem toOrientation_orientationSigns : (orientationSigns V).toOrientation = V.orientation :=
  (ManifoldOrientation.bijective_toOrientation.2 V.orientation).choose_spec

/-- The cobordism under a collared bordism. -/
def cobordismOfBordism : HQFT.Cobordism.{0} n where
  W := V.carrier
  orientation := orientationSigns V
  base₀ := M
  base₁ := N
  incl₀ := V.inEnd
  incl₁ := V.outEnd
  isClosedEmbedding₀ := V.inEnd.continuous.isClosedEmbedding fun _ _ h =>
    congrArg Prod.snd (V.injective_inCollar h)
  isClosedEmbedding₁ := V.outEnd.continuous.isClosedEmbedding fun _ _ h =>
    congrArg Prod.snd (V.injective_outCollar h)
  contMDiff₀ := V.contMDiff_inEnd
  contMDiff₁ := V.contMDiff_outEnd
  disjoint_range := Set.disjoint_left.2 fun _ ⟨_, ha⟩ ⟨_, hb⟩ =>
    V.inCollar_ne_outCollar _ _ (ha.trans hb.symm)
  range_union := (Set.Sum.elim_range _ _).symm.trans V.range_sumElim_ends
  orientation₀ m := orientation_rule_of_preserves (orientationSigns V) M.orientation
    V.isLocalDiffeomorph_inCollar (toOrientation_orientationSigns V ▸ V.preserves_inCollar)
    (V.range_sumElim_ends.subset ⟨Sum.inl m, rfl⟩)
  orientation₁ m := orientation_rule_of_reverses (orientationSigns V) N.orientation
    V.isLocalDiffeomorph_outCollar (toOrientation_orientationSigns V ▸ V.reverses_outCollar)
    (V.range_sumElim_ends.subset ⟨Sum.inr m, rfl⟩)

/-- **The bordism of the cobordism under a bordism is the given bordism.** -/
theorem equiv_cobordismBordism : (cobordismBordism (cobordismOfBordism V)).Equiv V :=
  BordismB.equiv_of_boundary (Diffeomorph.refl _ _ _)
    (by
      change (orientationSigns V).toOrientation.Preserves V.orientation id
      rw [toOrientation_orientationSigns]
      exact fun p => V.orientation.preservesAt_id p)
    (fun x => DFunLike.congr_fun (cobordismBordism_inEnd (cobordismOfBordism V)) x)
    fun y => DFunLike.congr_fun (cobordismBordism_outEnd (cobordismOfBordism V)) y

/-- **The cobordisms of pointed manifolds are the bordisms without their collars.**  Every bordism
between the closed manifolds under `M` and `N` is, up to equivalence, the bordism of a cobordism
with the bases `M` and `N`. -/
theorem exists_equiv_cobordismBordism :
    ∃ (W : HQFT.Cobordism.{0} n) (h₀ : W.base₀ = M) (h₁ : W.base₁ = N),
      BordismB.Equiv (h₀ ▸ h₁ ▸ cobordismBordism W) V :=
  ⟨cobordismOfBordism V, rfl, rfl, equiv_cobordismBordism V⟩

end ComplementaryLemmas

end
