/-
Loops of a surface in any universe read on a marked surface of the older part of the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SupportedMove
import Canon.Other.Proofs.Lemmas.Topology.SegmentValue
import Canon.Other.Proofs.Skein.Marked.Diagram

/-!
# A small model of a marked surface, and the values of loops

A compact oriented surface of any universe with finitely many marked points is diffeomorphic to
a marked surface of the older part of the library.  Loops given by paths, as in the statements, have there
the values of segments up to conjugation.

## Main results

* `Export.Skein.exists_markedSurface_diffeomorph`
* `Export.Skein.not_isNullSegment_of_not_homotopic`
* `Export.Skein.isConj_inv_segmentValue`
* `Export.Skein.isTransverseMulticurve_single`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export.Skein

/-- A compact oriented surface with finitely many marked points is diffeomorphic to a marked
surface of the older part of the library. -/
theorem exists_markedSurface_diffeomorph {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {M : Set S} (hM : M.Finite) :
    ∃ (T : Canon.MarkedSurface) (Φ : T.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S),
      Φ '' (T.marked : Set T.carrier) = M := by
  have : Small.{0} S := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 2) S
  let h : S ≃ₜ Shrink.{0} S := Shrink.homeomorph S
  let cs : ChartedSpace (EuclideanHalfSpace 2) (Shrink.{0} S) :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  have hman : IsManifold (𝓡∂ 2) ∞ (Shrink.{0} S) :=
    Manifold.isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (Manifold.hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ h :=
    Manifold.isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (Manifold.hasContMDiffTransitions_of_injective h.injective)
  obtain ⟨o', -⟩ := (Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) o hld h.surjective fun x y hxy =>
      ⟨id, h.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
        mdifferentiableAt_id, o.preservesAt_id x⟩).exists
  have : T2Space (Shrink.{0} S) := h.t2Space
  have : CompactSpace (Shrink.{0} S) := h.compactSpace
  let Φ : Shrink.{0} S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S := (hld.diffeomorphOfBijective h.bijective).symm
  refine ⟨⟨Shrink.{0} S, o'.toOther, (hM.image Φ.symm).toFinset⟩, Φ, ?_⟩
  show Φ '' ((hM.image Φ.symm).toFinset : Set (Shrink.{0} S)) = M
  rw [Set.Finite.coe_toFinset, Set.image_image]
  simp only [Diffeomorph.apply_symm_apply, Set.image_id']

/-- Powers of conjugate elements of a group are conjugate. -/
theorem isConj_zpow {G : Type*} [Group G] {x y : G} (h : IsConj x y) (k : ℤ) :
    IsConj (x ^ k) (y ^ k) :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.zpow_right k⟩

/-- A loop through any connection is conjugate to the loop through the chosen one. -/
theorem isConj_fromPath_throughLoop {X : Type*} [TopologicalSpace X] {x₀ y : X}
    (hy : Joined x₀ y) (p : Path x₀ y) (a : Path y y) :
    IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (Canon.throughLoop hy hy a) := by
  refine ⟨toUnits (FundamentalGroup.fromPath ⟦p.trans hy.somePath.symm⟧), ?_⟩
  show FundamentalGroup.fromPath ⟦p.trans hy.somePath.symm⟧ *
      FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧ =
    Canon.throughLoop hy hy a * FundamentalGroup.fromPath ⟦p.trans hy.somePath.symm⟧
  rw [Canon.throughLoop, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  show Path.Homotopic.Quotient.trans (.mk ((p.trans a).trans p.symm))
      (.mk (p.trans hy.somePath.symm)) =
    Path.Homotopic.Quotient.trans (.mk (p.trans hy.somePath.symm))
      (.trans (.mk hy.somePath) (.trans (.mk a) (.mk hy.somePath.symm)))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk hy.somePath)),
    ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk p)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

section Values

variable {Y : Type*} [TopologicalSpace Y] {W : Set Y}

/-- The image of a continuous curve of the set runs in the component of a point joined to one of
its values. -/
theorem runsIn_val {x₀ : W} (F : C(ℝ, W)) {r : ℝ} (p : Joined x₀ (F r)) :
    Canon.RunsIn x₀ (fun t => (F t : Y)) univ :=
  ⟨(continuous_subtype_val.comp F.continuous).continuousOn,
    fun t _ => ⟨(F t).2, p.trans ⟨(Path.segment r t).map F.continuous⟩⟩⟩

/-- A stretch of a curve that no homotopy of loops contracts in the set is not a null segment. -/
theorem not_isNullSegment_of_not_homotopic (F : C(ℝ, W)) {s t : ℝ}
    (h : ∀ P : Path (F s) (F s), (∀ u : unitInterval, P u = F (s + u * (t - s))) →
      ¬P.Homotopic (Path.refl (F s))) :
    ¬Canon.IsNullSegment W (fun r => (F r : Y)) s t := by
  intro hn
  have he : F t = F s := Subtype.ext hn.apply_eq.symm
  let P : Path (F s) (F s) := ((Path.segment s t).map F.continuous).cast rfl he.symm
  have hr := runsIn_val F (Joined.refl (F s))
  have hv := hn.segmentValue_eq_one (hr.mono (subset_univ _))
  have hjoin : ∀ r, Joined (F s) (F r) := fun r => ⟨(Path.segment s r).map F.continuous⟩
  have hval : Canon.segmentValue (F s) (fun r => (F r : Y)) t s =
      Canon.throughLoop (hjoin s) (hjoin s) P := by
    rw [Canon.segmentValue_eq (hr.mono (subset_univ _)) F hjoin fun _ _ => rfl]
    exact Canon.throughLoop_congr fun _ => rfl
  rw [Canon.segmentValue_swap (hr.mono (subset_univ _)), hv, inv_one] at hval
  refine h P (fun u => ?_) ((Canon.throughLoop_eq_one_iff _ P).1 hval.symm)
  show F (AffineMap.lineMap s t (u : ℝ)) = _
  rw [AffineMap.lineMap_apply, vsub_eq_sub, smul_eq_mul, vadd_eq_add, add_comm]

/-- The class of a loop through any connection is conjugate to the inverse of the value of its
period. -/
theorem isConj_inv_segmentValue {x₀ : W} (F : C(ℝ, W)) (p : Path x₀ (F 0))
    (a : Path (F 0) (F 0)) (ha : ∀ u : unitInterval, a u = F u) :
    IsConj (FundamentalGroup.fromPath ⟦(p.trans a).trans p.symm⟧)
      (Canon.segmentValue x₀ (fun r => (F r : Y)) 0 1)⁻¹ := by
  have hjoin : ∀ r, Joined x₀ (F r) := fun r =>
    Joined.trans ⟨p⟩ ⟨(Path.segment 0 r).map F.continuous⟩
  have hr := (runsIn_val F ⟨p⟩).mono (subset_univ (uIcc 0 1))
  have hr' := (runsIn_val F ⟨p⟩).mono (subset_univ (uIcc 1 0))
  rw [← Canon.segmentValue_swap hr, Canon.segmentValue_eq hr' F hjoin fun _ _ => rfl,
    Canon.continuousSegmentValue, Canon.throughLoop_congr (hy' := hjoin 0) (hz' := hjoin 0)
      (q := a) fun u => ?_]
  · exact isConj_fromPath_throughLoop (hjoin 0) p a
  · show F (AffineMap.lineMap (0 : ℝ) 1 (u : ℝ)) = a u
    rw [ha, AffineMap.lineMap_apply]
    simp

end Values

/-- A periodic immersion into the free points with transverse double points alone is a transverse
multicurve of one loop. -/
theorem isTransverseMulticurve_single {T : Canon.MarkedSurface} {c : ℝ → T.carrier}
    (hper : Periodic c 1) (hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c)
    (hi : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t (1 : ℝ) ≠ 0) (hfree : ∀ t, c t ∈ T.freePoints)
    (h2 : ∀ s t, c s = c t → (¬∃ m : ℤ, t = s + m) → LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (h3 : ∀ r s t, c r = c s → c s = c t →
      (∃ m : ℤ, s = r + m) ∨ (∃ m : ℤ, t = s + m) ∨ ∃ m : ℤ, t = r + m) :
    Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false) fun _ => c := by
  have hv : ∀ t, Canon.MarkedSurface.curveVelocityWithin T false c t =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t (1 : ℝ) := fun t => by
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) c univ t (1 : ℝ) = _
    rw [mfderivWithin_univ]
  refine ⟨fun _ _ => hper, fun _ => hs.contMDiffOn, fun _ t _ => by rw [hv]; exact hi t,
    fun _ h => absurd h (by simp), fun _ t _ => hfree t, fun i j s _ t _ he hk => ?_,
    fun i j l r _ s _ t _ hrs hst => ?_, fun _ _ h => absurd h (by simp)⟩
  · rw [hv, hv]
    exact h2 s t he fun hm => hk ⟨Subsingleton.elim i j, hm⟩
  · exact (h3 r s t hrs hst).imp (fun h => ⟨Subsingleton.elim i j, h⟩)
      (Or.imp (fun h => ⟨Subsingleton.elim j l, h⟩) fun h => ⟨Subsingleton.elim i l, h⟩)

end Export.Skein
