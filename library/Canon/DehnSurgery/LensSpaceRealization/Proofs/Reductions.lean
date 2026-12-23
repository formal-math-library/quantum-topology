/-
Greene's realisation of lens space surgeries: the reduction to positive slopes.
-/
import Canon.Knot.Framing
import Canon.Lemmas.Knot.DoublyPrimitiveUnknot
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Manifold3.OrientedLensSpace
import Canon.Surgery.UnknotCharacterisation.Proofs.Mirror

/-!
# Realisation of lens space surgeries: the reduction to positive slopes

The first homology of `S³_p(K)` has order `|p|`, so a surgery that gives `L(n, q)` has `|p| = n`.
For `n = 1` the surgery is realised by the unknot, which is doubly primitive, and a negative slope
is the positive slope of the mirror image, whose doubly primitive realisation is mirrored back.
So Greene's theorem follows from the case `p = n ≥ 2`.

## Main results

* `Knot.natAbs_eq_of_surgery_homeomorph_lensSpace`: `|p| = n`.
* `Knot.exists_isDoublyPrimitive_surgery_sphere`: the slopes `±1` on the unknot.
* `Knot.exists_isDoublyPrimitive_surgery_of_pos_slope`: the theorem from its positive case.
-/

open Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open SphereTunnel (S3)

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}

/-- A surgery with slope `p` along a zero-framed tube that is homeomorphic to a lens space
`L(n, q)` has `|p| = n`, by the first homology. -/
theorem natAbs_eq_of_surgery_homeomorph_lensSpace {K : Link (𝓡 3) S3 1} {T : Tube K}
    (hT : T.IsZeroFramed) {p : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    {n : ℕ} {q : ℤ} (hL : Manifold3.IsOrientedLensSpace n q oL) (h : M ≃ₜ L) :
    p.natAbs = n := by
  obtain ⟨hn, π, hπ, -⟩ := hL
  let x : M := h.symm (π (Manifold3.complexCoordinates Manifold3.ComplexSphere.samplePoint))
  obtain ⟨E₁⟩ := hM.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  rw [(Tube.isZeroFramed_iff_sphereLinkingNumber_corePair T).1 hT 0, mul_zero, add_zero,
    Matrix.cons_val_zero] at E₁
  obtain ⟨E₂⟩ := hπ.nonempty_fundamentalGroup_mulEquiv hn (h x)
  let E₃ : FundamentalGroup M x ≃* FundamentalGroup L (h x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h x)
  have e := Nat.card_congr (E₁.symm.trans ((E₃.trans E₂).abelianizationCongr.trans
    Abelianization.equivOfComm.symm)).toEquiv
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_zmod] at e

/-- For the oriented sphere `L(1, q)` both slopes `±1` are realised by the unknot, which is doubly
primitive.

Route: the twist of the complement of the great circle puts the sphere back with slope `1`, and
the reflection of the sphere gives the slope `-1`. -/
theorem exists_isDoublyPrimitive_surgery_sphere {p : ℤ} (hp : p = 1 ∨ p = -1) {q : ℤ}
    (hL : Manifold3.IsOrientedLensSpace 1 q oL) :
    ∃ (B : Link (𝓡 3) S3 1) (T : Tube B) (oS : Manifold.Orientation (𝓡 3) S3) (h : S3 ≃ₜ L),
      IsDoublyPrimitive B ∧ T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oS ∧
        oS.HomeomorphPreserves oL h := by
  obtain ⟨-, π, hπ, ho⟩ := hL
  have ec : Manifold3.complexCoordinates = Manifold3.coordSphere :=
    funext fun x => Subtype.ext rfl
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := fun y => by
    have h1 := (Manifold3.coordSphere.symm.isLocalDiffeomorph y).comp (𝓡 3) L
      (hπ.1 (Manifold3.coordSphere.symm y))
    rwa [ec, Function.comp_assoc, show
      (Manifold3.coordSphere : _ → S3) ∘ Manifold3.coordSphere.symm = id from
      funext Manifold3.coordSphere.apply_symm_apply, Function.comp_id] at h1
  have hbij : Function.Bijective π := by
    refine ⟨fun a b hab => ?_, (hπ.2.1).of_comp⟩
    obtain ⟨a', rfl⟩ := Manifold3.coordSphere.surjective a
    obtain ⟨b', rfl⟩ := Manifold3.coordSphere.surjective b
    refine congrArg _ ?_
    obtain ⟨k, h₀, h₁⟩ := (hπ.eq_iff_exists_zpow a' b').1 (by simpa [ec] using hab)
    refine Manifold3.ComplexSphere.ext ?_ ?_ <;> simp_all
  let P : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ L := hloc.diffeomorphOfBijective hbij
  have hd : ∀ {o : Manifold.Orientation (𝓡 3) S3} (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ L),
      o.Preserves oL Φ → o.HomeomorphPreserves oL Φ.toHomeomorph := fun Φ h =>
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => Φ.contMDiff.mdifferentiableAt (by simp)) fun x _ => h x
  have h0 : (SphereTube.tube 0).IsZeroFramed := (SphereTube.tube_isZeroFramed_iff 0).2 rfl
  have ho0 : (SphereTube.tube 0).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    SphereTube.preserves_sphereOrientation 0 i
  have h1 : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (SphereTube.tube 0)
      ![1] ![1] (Manifold.sphereOrientation 3) := by
    refine ⟨inferInstance, ho0, Manifold3.UnknotSurgery.twistMap 1, fun _ => SphereTube.tubeMap 0,
      fun _ => 0, fun _ => 1, Manifold3.UnknotSurgery.isOpenEmbedding_twistMap 1,
      Manifold3.UnknotSurgery.contMDiff_twistMap 1,
      ⟨(Manifold.sphereOrientation 3).restrictOpens SphereTube.greatCircle.complement,
        Manifold.Orientation.restrictOpens_preserves _ _,
        Manifold3.UnknotSurgery.twistMap_preserves 1 _⟩,
      fun i => (SphereTube.tube 0).contMDiff_self i, ho0, ?_, fun i => ?_,
      fun i y t u θ hy => ?_⟩
    · rw [Set.iUnion_const]
      exact Manifold3.UnknotSurgery.range_twistMap_union_range_tubeMap 1
    · obtain rfl := Subsingleton.elim i 0
      simp
    · obtain rfl := Subsingleton.elim i 0
      simp only [Matrix.cons_val_zero, Int.cast_one, Int.cast_zero, one_mul, zero_mul,
        add_zero] at hy
      exact Manifold3.UnknotSurgery.twistMap_eq_tubeMap 1 y t u θ (by simpa using! hy)
  rcases hp with rfl | rfl
  · exact ⟨_, _, _, P.toHomeomorph, isDoublyPrimitive_greatCircle, h0, h1, hd P ho⟩
  · obtain ⟨T', hT', hM'⟩ := exists_mirror_surgery h0 h1
    let R := Braid.reflectDiffeomorph
    refine ⟨_, T', _, (R.trans P).toHomeomorph, isDoublyPrimitive_greatCircle.mapDiffeo R, hT',
      hM', hd _ fun x => ?_⟩
    refine (ho (R x)).comp (f := R) ?_ (P.contMDiff.mdifferentiableAt (by simp))
      (R.contMDiff.mdifferentiableAt (by simp))
    have h2 := (Braid.reflectDiffeomorph_reverses x).neg_neg
    rwa [Manifold.Orientation.neg_neg] at h2

/-- **Greene's theorem from its positive case.** If every surgery with slope `n ≥ 2` that gives an
oriented `L(n, q)` is realised by a doubly primitive knot, then so is every integral surgery that
gives a lens space, the sphere included.

Route: `|p| = n` by homology; `n = 1` is the unknot; `p = -n` is the mirror image
(`Knot.exists_mirror_surgery`, `Knot.IsDoublyPrimitive.mapDiffeo`). -/
theorem exists_isDoublyPrimitive_surgery_of_pos_slope
    (hpos : ∀ (K : Link (𝓡 3) S3 1) (T : Tube K), T.IsZeroFramed → ∀ (n : ℕ) (q : ℤ), 2 ≤ n →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM →
      ∀ {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
        [IsManifold (𝓡 3) ∞ L] (oL : Manifold.Orientation (𝓡 3) L),
      Manifold3.IsOrientedLensSpace n q oL → ∀ h : M ≃ₜ L, oM.HomeomorphPreserves oL h →
      ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
        (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
        IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
          Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
          oM'.HomeomorphPreserves oL h')
    (K : Link (𝓡 3) S3 1) (T : Tube K) (hT : T.IsZeroFramed) (p : ℤ)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    (n : ℕ) (q : ℤ) (hn : 1 ≤ n) (hL : Manifold3.IsOrientedLensSpace n q oL) (h : M ≃ₜ L)
    (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ M),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oM h' := by
  have hback := hh.symm_of_isInteriorPoint fun y _ => BoundarylessManifold.isInteriorPoint
  suffices H : ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![p] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' by
    obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh'⟩ := H
    exact ⟨B, T', M', i₁, i₂, i₃, oM', h'.trans h.symm, hB, hT', hM',
      hh'.trans_of_isInteriorPoint hback fun y _ => BoundarylessManifold.isInteriorPoint⟩
  have hpn := natAbs_eq_of_surgery_homeomorph_lensSpace hT hM hL h
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨B, T', oS, h', hB, hT', hM', hh'⟩ :=
      exists_isDoublyPrimitive_surgery_sphere (p := p) (by omega) hL
    exact ⟨B, T', S3, inferInstance, inferInstance, inferInstance, oS, h', hB, hT', hM', hh'⟩
  rcases (show p = (n : ℤ) ∨ p = -(n : ℤ) by omega) with rfl | rfl
  · exact hpos K T hT n q hn2 oM hM oL hL h hh
  obtain ⟨T₀, hT₀, hM₀⟩ := exists_mirror_surgery hT hM
  rw [neg_neg] at hM₀
  obtain ⟨hn0, π, hπ, ho⟩ := hL
  rw [show Manifold3.complexCoordinates = Manifold3.coordSphere from
    funext fun x => Subtype.ext rfl] at hπ
  obtain ⟨π', hπ', ho'⟩ := Manifold3.exists_projection_neg hπ ho (Int.ModEq.refl (-q))
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh'⟩ :=
    hpos _ T₀ hT₀ n (-q) hn2 (-oM) hM₀ (-oL)
      ⟨hn0, π', by rw [show Manifold3.complexCoordinates = Manifold3.coordSphere from
        funext fun x => Subtype.ext rfl]; exact hπ', ho'⟩ h hh.neg_neg
  obtain ⟨T'', hT'', hM''⟩ := exists_mirror_surgery hT' hM'
  refine ⟨_, T'', M', i₁, i₂, i₃, _, h', hB.mapDiffeo _, hT'', hM'', ?_⟩
  have := hh'.neg_neg
  rwa [Manifold.Orientation.neg_neg] at this

end Knot

end
