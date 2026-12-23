/-
Tests for the surgery along the Borromean rings with the coefficients `-1/i`, `-1/j`, `-1/k`.
-/
import Canon.DehnSurgery.BorromeanSurgery
import Canon.Lemmas.DehnSurgery.BorromeanSurgery
import Canon.Manifold3.OrientedSurgery.Sanity
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Knot.BorromeanComplement
import Canon.Lemmas.Hyperbolic.Borromean.Orientation
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeFraming
import Canon.Lemmas.Manifold3.DehnSurgeryTube
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# Tests for the manifolds `M_{i,j,k}`

* The manifold `M_{i,j,k}` exists for all integers `i`, `j`, `k`, and it is an integral homology
  sphere, as the source says; it is compact, and its homeomorphism type does not depend on the
  tube of the Borromean rings used for the surgery.
* The manifold `M_{0,0,0}` is the 3-sphere: the oriented manifolds with this property are
  exactly those which receive an orientation-preserving diffeomorphism from the 3-sphere.
* The coefficients and the framing matter: a surgery along a zero-framed tube of the Borromean
  rings whose coefficients `p / q` have some numerator other than `±1`, such as the surgery
  with the coefficients `0 / 1`, is no `M_{i,j,k}`; nor is the surgery with the coefficients
  `-1 / 1` along a tube whose parallels have the framing `3`.
* Other manifolds that are no `M_{i,j,k}`: Euclidean space, and the result of the surgery with
  the coefficient `0 / 1` on the unknot.
* The link `Knot.borromeanRings` of the definition: its components are pairwise unlinked, and
  it is hyperbolic.

The example of the source, that `M_{1,1,1}` is the Poincaré homology sphere, is not proved.
-/

namespace DehnSurgery.BorromeanSurgerySanity

universe u

open scoped Manifold ContDiff

open Manifold3 Manifold3.OrientedSurgerySanity Metric Set

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-! ### Existence and the homology -/

/-- Example. For all integers `i`, `j`, `k` the manifold `M_{i,j,k}` exists: there is an
oriented smooth 3-manifold obtained from the 3-sphere by the surgery along the Borromean rings
with the coefficients `-1/i`, `-1/j`, `-1/k`. -/
theorem exists_isBorromeanSurgery (i j k : ℤ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsBorromeanSurgery i j k oN := by
  obtain ⟨T, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.borromeanRings isOpen_univ (subset_univ _)
  obtain ⟨N, _, _, _, oN, hs⟩ := exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => -1) (q := ![i, j, k]) fun a => isCoprime_one_left.neg_left
  exact ⟨N, inferInstance, inferInstance, inferInstance, oN, T, hz, hs⟩

/-- Property, the one of the source. The manifold `M_{i,j,k}` is an integral homology sphere:
the Borromean rings are pairwise unlinked, the parallels of the tube are null-homologous, and
the numerators of the coefficients are `-1`. -/
theorem isIntegralHomologySphere_of_isBorromeanSurgery {i j k : ℤ}
    {oM : Manifold.Orientation (𝓡 3) M} (h : IsBorromeanSurgery i j k oM) :
    IsIntegralHomologySphere (𝓡 3) M := by
  obtain ⟨T, hz, hs⟩ := h
  exact hs.isIntegralHomologySphere_of_isAlgebraicallySplit (fun _ => Or.inr rfl) hz
    fun _ _ hab => linkingHomology_borromeanRings hab

/-- Property. The manifold `M_{i,j,k}` is compact. -/
theorem compactSpace_of_isBorromeanSurgery {i j k : ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsBorromeanSurgery i j k oM) : CompactSpace M := by
  obtain ⟨T, -, hs⟩ := h
  exact compactSpace_of_isOrientedDehnSurgery hs

/-! ### The 3-sphere -/

/-- Value. The manifold `M_{0,0,0}` is the 3-sphere: the coefficients `-1/0` are the slopes of
the meridians, and the surgery does nothing.  The oriented 3-manifolds which are `M_{0,0,0}`
are exactly those which receive an orientation-preserving diffeomorphism from the 3-sphere. -/
theorem isBorromeanSurgery_zero_iff (oM : Manifold.Orientation (𝓡 3) M) :
    IsBorromeanSurgery 0 0 0 oM ↔
      ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
        (Manifold.sphereOrientation 3).Preserves oM φ := by
  have hp : (-(fun _ : Fin 3 => (1 : ℤ))) = fun _ => -1 := rfl
  have hq : (-(fun _ : Fin 3 => (0 : ℤ))) = ![0, 0, 0] := by
    funext a
    fin_cases a <;> simp
  constructor
  · rintro ⟨T, -, hs⟩
    have h1 := isOrientedDehnSurgery_neg (trivial_surgery (Manifold.sphereOrientation 3) T hs.2.1)
    rw [hp, hq] at h1
    exact exists_diffeomorph_of_isOrientedDehnSurgery h1 hs
  · rintro ⟨φ, hφ⟩
    obtain ⟨T, hz, ho, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
      Knot.borromeanRings isOpen_univ (subset_univ _)
    have h1 := isOrientedDehnSurgery_neg (trivial_surgery (Manifold.sphereOrientation 3) T ho)
    rw [hp, hq] at h1
    exact ⟨T, hz, isOrientedDehnSurgery_of_diffeomorph h1 φ hφ⟩

/-- Example. The 3-sphere with its standard orientation is `M_{0,0,0}`. -/
theorem isBorromeanSurgery_zero_sphere :
    IsBorromeanSurgery 0 0 0 (Manifold.sphereOrientation 3) :=
  (isBorromeanSurgery_zero_iff _).2
    ⟨Diffeomorph.refl (𝓡 3) _ ∞, fun x => Manifold.Orientation.preservesAt_id _ x⟩

/-! ### Independence of the choices -/

/-- Property. The relation sees the manifold up to orientation-preserving diffeomorphism: an
oriented manifold that receives an orientation-preserving diffeomorphism from `M_{i,j,k}` is
`M_{i,j,k}`. -/
theorem isBorromeanSurgery_of_diffeomorph {i j k : ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    {oM' : Manifold.Orientation (𝓡 3) M'} (h : IsBorromeanSurgery i j k oM)
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hφ : oM.Preserves oM' φ) : IsBorromeanSurgery i j k oM' := by
  obtain ⟨T, hz, hs⟩ := h
  exact ⟨T, hz, isOrientedDehnSurgery_of_diffeomorph hs φ hφ⟩

/-- Property. The manifold `M_{i,j,k}` is well defined up to homeomorphism: two manifolds
obtained by the surgery with the same `i`, `j`, `k` are homeomorphic, whatever the zero-framed
tubes of the Borromean rings used for them.  Two such tubes correspond, on their closed solid
tori, under a diffeomorphism of the 3-sphere. -/
theorem nonempty_homeomorph_of_isBorromeanSurgery {i j k : ℤ}
    {oM : Manifold.Orientation (𝓡 3) M} {oM' : Manifold.Orientation (𝓡 3) M'}
    (h : IsBorromeanSurgery i j k oM) (h' : IsBorromeanSurgery i j k oM') :
    Nonempty (M ≃ₜ M') := by
  obtain ⟨T, hz, hs⟩ := h
  obtain ⟨T', hz', hs'⟩ := h'
  obtain ⟨Ξ, -, hΞ⟩ := T.exists_diffeomorph_of_sphereLinkingNumber_eq T' hs.2.1 hs'.2.1
    fun a => by
      rw [(T.abelianization_parallel_eq_one_iff a (T.parallelLoop a) fun _ => rfl).1 (hz a),
        (T'.abelianization_parallel_eq_one_iff a (T'.parallelLoop a) fun _ => rfl).1 (hz' a)]
  have himage : ∀ (a : Fin 3) (S : Set ℂ), S ⊆ closedBall 0 1 →
      ∀ x, Ξ x ∈ T' a '' (univ ×ˢ S) ↔ x ∈ T a '' (univ ×ˢ S) := by
    intro a S hS x
    constructor
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, hx⟩
      have hΞx : Ξ (T a (t, w)) = Ξ x := by
        rw [hΞ a t w (mem_closedBall_zero_iff.1 (hS hw)), hx]
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, Ξ.injective hΞx⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨mem_univ _, hw⟩, (hΞ a t w (mem_closedBall_zero_iff.1 (hS hw))).symm⟩
  have hopen : ∀ x, Ξ x ∈ T'.openTube ↔ x ∈ T.openTube := fun x => by
    simp only [Knot.Tube.openTube, mem_iUnion]
    exact exists_congr fun a => himage a _ ball_subset_closedBall x
  have hd : IsDehnSurgery T' (fun _ => -1) ![i, j, k] M :=
    (isDehnSurgery_of_isOrientedDehnSurgery hs).of_ambient_homeomorph Ξ.toHomeomorph hopen
      (fun a x => himage a _ sphere_subset_closedBall x) fun a u => by
        simp only [tubeCurve]
        exact (hΞ a _ _ (Circle.norm_coe _).le).symm
  exact hd.nonempty_homeomorph (isDehnSurgery_of_isOrientedDehnSurgery hs')

/-! ### The coefficients and the framing -/

/-- Non-example. The numerators of the coefficients matter.  A manifold obtained from the
3-sphere by a surgery along a zero-framed tube of the Borromean rings with coefficients
`p a / q a`, where some numerator `p b` is neither `1` nor `-1`, is no `M_{i,j,k}`: its first
homology is not trivial.  This holds for the coefficients `0 / 1`, and for the coefficients
`i / (-1)`, `j / (-1)`, `k / (-1)` unless `i`, `j`, `k` are `±1`. -/
theorem not_isBorromeanSurgery_of_isOrientedDehnSurgery {T : Knot.Tube Knot.borromeanRings}
    (hz : T.IsZeroFramed) {p q : Fin 3 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) (b : Fin 3)
    (h1 : p b ≠ 1) (h2 : p b ≠ -1) (i j k : ℤ) : ¬ IsBorromeanSurgery i j k oM := by
  intro hB
  rcases hs.eq_one_or_eq_neg_one_of_isIntegralHomologySphere b
    ((Knot.Tube.isZeroFramed_iff_forall_hasFraming_zero T).1 hz b)
    (fun a h => linkingHomology_borromeanRings h)
    (isIntegralHomologySphere_of_isBorromeanSurgery hB) with h | h
  · exact h1 (by simpa using h)
  · exact h2 (by simpa using h)

/-- Non-example. The framing matters: the coefficients refer to the null-homologous parallels.
There are a tube of the Borromean rings whose parallels have the framing `3` and a manifold
obtained from the 3-sphere by the surgery along this tube with the coefficients `-1 / 1` which
is no `M_{i,j,k}`. -/
theorem exists_isOrientedDehnSurgery_not_isBorromeanSurgery :
    ∃ (T : Knot.Tube Knot.borromeanRings) (N : Type) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      (∀ a, T.HasFraming a 3) ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -1) (fun _ => 1) oN ∧
        ∀ i j k : ℤ, ¬ IsBorromeanSurgery i j k oN := by
  obtain ⟨T, N, _, _, _, oN, hf, hs, hN⟩ :=
    exists_surgery_borromeanRings_not_isIntegralHomologySphere (fun _ => 3) (fun _ => -1)
      (fun _ => 1) (fun _ => isCoprime_one_right) 0 (by norm_num) (by norm_num)
  exact ⟨T, N, inferInstance, inferInstance, inferInstance, oN, hf, hs,
    fun i j k hB => hN (isIntegralHomologySphere_of_isBorromeanSurgery hB)⟩

/-! ### Other manifolds -/

/-- Non-example. Euclidean 3-space is no `M_{i,j,k}`, whatever its orientation: it is not
compact. -/
theorem not_isBorromeanSurgery_euclideanSpace (i j k : ℤ)
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsBorromeanSurgery i j k o := fun ⟨_, _, hs⟩ =>
  not_isOrientedDehnSurgery_euclideanSpace o hs

/-- Non-example. The manifold obtained from the 3-sphere by the surgery with the coefficient
`0 / 1` on the unknot, along its untwisted standard tube, which is homeomorphic to `S¹ × S²`,
is no `M_{i,j,k}`: it is not an integral homology sphere. -/
theorem not_isBorromeanSurgery_of_zero_surgery_unknot {oM : Manifold.Orientation (𝓡 3) M}
    (h : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0)
      (fun _ => 0) (fun _ => 1) oM) (i j k : ℤ) : ¬ IsBorromeanSurgery i j k oM := fun hB =>
  not_isIntegralHomologySphere_of_zero_surgery h (isIntegralHomologySphere_of_isBorromeanSurgery hB)

/-! ### The link -/

/-- The link of the definition. The link `Knot.borromeanRings` has three components in the
3-sphere, the closed curves `Knot.borromeanCurve` on the unit sphere of `ℝ⁴`.  Its components are
pairwise unlinked, each one being null-homologous in the complement of each other one; and yet
the link is not split: it is hyperbolic, its complement having a complete hyperbolic structure
of finite volume.  The manifolds `M_{i,j,k}` are the results of the surgeries along the
zero-framed tubes of this link with the coefficients `-1/i`, `-1/j`, `-1/k`. -/
theorem exists_link_forall_isBorromeanSurgery_iff :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      IsAlgebraicallySplit L ∧ L.IsHyperbolic ∧
        ∀ (i j k : ℤ) (oM : Manifold.Orientation (𝓡 3) M),
          IsBorromeanSurgery i j k oM ↔ ∃ T : Knot.Tube L, T.IsZeroFramed ∧
            IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => -1) ![i, j, k] oM := by
  obtain ⟨S, hΓ, hS⟩ := Knot.exists_completeStructure_complement_borromeanRings
  exact ⟨Knot.borromeanRings,
    ⟨isIntegralHomologySphere_sphere, fun _ _ h => linkingHomology_borromeanRings h⟩,
    ⟨S, hΓ ▸ Hyperbolic.Borromean.group_le_orientationPreserving, hS⟩, fun _ _ _ _ => Iff.rfl⟩

end DehnSurgery.BorromeanSurgerySanity
