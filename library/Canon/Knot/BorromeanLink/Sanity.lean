/-
Tests of the Borromean rings as a type of links.
-/
import Canon.Knot.BorromeanLink
import Canon.Knot.BingDouble.Sanity
import Canon.Knot.Brunnian.Sanity
import Canon.Lemmas.Knot.BorromeanEllipsesModel
import Canon.Lemmas.Knot.HyperbolicNonSplit
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Knot.Torus.Witnesses.Three

/-!
# Tests of the Borromean rings as a type of links

The model is an example, the notion is invariant under equivalence of unoriented links, it is
Milnor's link `L₃`, the three components have linking number `0`, and neither the Hopf link with
a distant circle nor the trivial link of three components is one. The model turned by a right
angle in the plane of the first and the last coordinate, on other great spheres, is one too, and so
are three ellipses in the coordinate planes of space. Every two of the rings are unlinked, whereas
the torus link `T(3, 3)`, three rings of six crossings that are linked in pairs, is not a copy.
-/

namespace Knot.BorromeanLinkSanity

open scoped Manifold
open Metric Set

variable {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}

/-- The model is an example. -/
theorem isBorromeanRings_borromeanRings : borromeanRings.IsBorromeanRings :=
  Link.UnorientedEquivalent.refl _

/-- The notion passes to equivalent unoriented links: relabelled, reversed and isotopic ones. -/
theorem isBorromeanRings_congr (h : L.UnorientedEquivalent L') :
    L.IsBorromeanRings ↔ L'.IsBorromeanRings :=
  ⟨fun hL => h.symm.trans hL, fun hL => h.trans hL⟩

/-- Property: the Borromean rings are Milnor's link `L₃`. -/
theorem isBorromeanRings_iff_isMilnorLink : L.IsBorromeanRings ↔ L.IsMilnorLink 2 :=
  ⟨fun h => BingDoubleSanity.isMilnorLink_two_iff_borromeanRings.2 h.symm,
    fun h => (BingDoubleSanity.isMilnorLink_two_iff_borromeanRings.1 h).symm⟩

/-- Property: the Borromean rings are algebraically split. -/
theorem isAlgebraicallySplit_of_isBorromeanRings (h : L.IsBorromeanRings) :
    L.IsAlgebraicallySplit :=
  (BingDoubleSanity.isIteratedBingDouble_three_iff.2 h.symm).isAlgebraicallySplit le_rfl

/-- An example that is not carried by the three curves: the model turned by a right angle in the
plane of the first and the last coordinate. -/
theorem isBorromeanRings_turned [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1)] :
    (borromeanRings.rotate (InnerProductGeometry.coordRotation (0 : Fin 4) 3 (by decide)
      (Real.pi / 2))).IsBorromeanRings :=
  Link.Equivalent.unorientedEquivalent ⟨1, by
    rw [Link.reindex_one]
    exact (Link.isotopic_rotate_coordRotation borromeanRings _ _).symm⟩

/-- A non-example: the Hopf link with a distant circle. -/
theorem not_isBorromeanRings_hopfWithCircle :
    ¬ hopfWithCircle.toSphere.IsBorromeanRings := fun h =>
  BingDoubleSanity.not_isIteratedBingDouble_hopfWithCircle
    (BingDoubleSanity.isIteratedBingDouble_three_iff.2 h.symm)

/-- A non-example with linking numbers `0`: the trivial link of three components, which is
split. -/
theorem not_isBorromeanRings_trivialLink : ¬ (trivialLink 3).toSphere.IsBorromeanRings := by
  rintro ⟨σ, ε, h⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
  have hval : ∀ (k : Fin 3) (s : ℝ),
      inner ℝ (!₂[1, 0, 0, (1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 4))
          ((trivialLink 3).toSphere k s : EuclideanSpace ℝ (Fin 4)) - 1 / 2 =
        2 * ((k : ℕ) + Real.cos s / 4 - 1 / 2) / (‖trivialLink 3 k s‖ ^ 2 + 1) := by
    intro k s
    rw [Link.toSphere_apply, stereoInv_apply, PiLp.inner_apply, Fin.sum_univ_four]
    have hpos : ‖trivialLink 3 k s‖ ^ 2 + 1 ≠ 0 := by positivity
    have h0 : trivialLink 3 k s 0 = (k : ℕ) + Real.cos s / 4 := rfl
    simp [h0]
    field_simp
    ring
  refine not_isSplitOn_univ_borromeanRings
    ⟨φ.symm, !₂[1, 0, 0, (1 / 2 : ℝ)], 1 / 2, {i | σ i = 0}, ⟨σ.symm 0, trivial, by simp⟩,
      ⟨σ.symm 1, trivial, by simp⟩, fun i hi t => ?_, fun i hi t => ?_⟩
  · rw [← hφ i t, φ.symm_apply_apply, Link.reorient_apply, Link.reindex_apply, hi.2]
    set s := Link.flip (ε i) t
    have h1 := hval 0 s
    have h2 := Real.cos_le_one s
    have h3 : 2 * (((0 : Fin 3) : ℕ) + Real.cos s / 4 - 1 / 2) /
        (‖trivialLink 3 0 s‖ ^ 2 + 1) < 0 :=
      div_neg_of_neg_of_pos (by simp; linarith) (by positivity)
    linarith
  · rw [← hφ i t, φ.symm_apply_apply, Link.reorient_apply, Link.reindex_apply]
    set s := Link.flip (ε i) t
    have h1 := hval (σ i) s
    have hk : (1 : ℝ) ≤ ((σ i : Fin 3) : ℕ) := by
      have : ((σ i : Fin 3) : ℕ) ≠ 0 := fun e => hi.2 (Fin.ext e)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have h2 := Real.neg_one_le_cos s
    have h3 : 0 < 2 * (((σ i : Fin 3) : ℕ) + Real.cos s / 4 - 1 / 2) /
        (‖trivialLink 3 (σ i) s‖ ^ 2 + 1) := div_pos (by linarith) (by positivity)
    linarith

/-- An example in space: the ellipses `(2 cos t, sin t, 0)`, `(0, 2 cos t, sin t)` and
`(sin t, 0, 2 cos t)`, the usual picture of the rings. -/
theorem isBorromeanRings_ellipses : borromeanEllipses.toSphere.IsBorromeanRings :=
  isBorromeanRings_borromeanEllipses

/-- Property: the rings with any one of them deleted form a trivial link, and so does every
proper sublink. -/
theorem isBrunnian_of_isBorromeanRings (h : L.IsBorromeanRings) : L.IsBrunnian := by
  have hT : (trivialLink 2).toSphere.Equivalent (unlink 2).toSphere :=
    (trivialLink_isotopic_unlink 2).toSphere.equivalent
  have hB : borromeanEllipses.toSphere.IsBrunnian := by
    refine (Brunnian.Sanity.isBrunnian_iff_unorientedEquivalent _).2 fun m f hm => ?_
    interval_cases m
    · exact (Link.isotopic_of_zero _ _).equivalent.unorientedEquivalent
    · obtain ⟨k, hk⟩ : ∃ k, k ≠ f 0 := exists_ne _
      obtain ⟨z, hz⟩ := Fin.exists_succAbove_eq hk.symm
      have e : borromeanEllipses.toSphere.sublink f =
          (borromeanEllipses.toSphere.sublink (Fin.succAboveEmb k)).component z :=
        Link.ext fun j t => by
          obtain rfl : j = 0 := Subsingleton.elim _ _
          show _ = borromeanEllipses.toSphere (k.succAbove z) t
          rw [hz]
          rfl
      obtain ⟨σ, hσ⟩ : (borromeanEllipses.toSphere.sublink (Fin.succAboveEmb k)).Equivalent
          (trivialLink 2).toSphere := by
        rw [← Link.toSphere_sublink]
        exact (Link.equivalent_toSphere_iff.2
          (equivalent_sublink_borromeanEllipses_unlink k)).trans hT.symm
      let g : Fin 1 ↪ Fin 2 := ⟨fun _ => σ.symm z, fun a b _ => Subsingleton.elim a b⟩
      have h1 := hσ.sublink g
      have e' : ((borromeanEllipses.toSphere.sublink (Fin.succAboveEmb k)).reindex σ).sublink g =
          borromeanEllipses.toSphere.sublink f := by
        rw [e]
        exact Link.ext fun j t => by simp [g]; erw [Equiv.apply_symm_apply]
      rw [e', ← Link.toSphere_sublink] at h1
      rw [← Link.toSphere_sublink]
      exact (h1.trans
        (Brunnian.Sanity.isBrunnian_trivialLink 2 1 _ one_lt_two)).equivalent.unorientedEquivalent
    · obtain ⟨k, hk⟩ : ∃ k, k ∉ Set.range f := by
        by_contra hall
        have := Fintype.card_le_of_surjective f fun i => by_contra fun h => hall ⟨i, h⟩
        simp at this
      have hg : ∀ j : Fin 2, ∃ z : Fin 2, k.succAbove z = f j := fun j =>
        Fin.exists_succAbove_eq fun h => hk ⟨j, h⟩
      choose g hg using hg
      have hginj : Function.Injective g := fun a b hab => f.injective (by rw [← hg a, ← hg b, hab])
      have e : borromeanEllipses.toSphere.sublink f =
          (borromeanEllipses.toSphere.sublink (Fin.succAboveEmb k)).reindex
            (Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)) :=
        Link.ext fun j t => by
          show _ = borromeanEllipses.toSphere (k.succAbove (g j)) t
          rw [hg j]
          rfl
      rw [e]
      refine ((Link.equivalent_reindex _ _).symm.trans ?_).unorientedEquivalent
      rw [← Link.toSphere_sublink]
      exact (Link.equivalent_toSphere_iff.2
        (equivalent_sublink_borromeanEllipses_unlink k)).trans hT.symm
  obtain ⟨σ, ε, hσ⟩ := (h.trans isBorromeanRings_borromeanEllipses.symm).symm
  exact (Brunnian.Sanity.isBrunnian_congr hσ).1
    ((Brunnian.Sanity.isBrunnian_reorient_iff _ ε).2
      ((Brunnian.Sanity.isBrunnian_reindex_iff _ σ).2 hB))

/-- A non-example with three rings and six crossings: the torus link `T(3, 3)`, whose rings are
linked in pairs. -/
theorem not_isBorromeanRings_torusLink_three_three :
    ¬ ((torusLink 3 3).sublink
      (finCongr (show 3 = Int.gcd 3 3 by decide)).toEmbedding).IsBorromeanRings := fun h => by
  obtain ⟨i, j, hij, hlk⟩ := exists_sphereLinkingNumber_torusLink_three_three
  rw [isAlgebraicallySplit_of_isBorromeanRings h i j hij] at hlk
  exact zero_ne_one hlk

end Knot.BorromeanLinkSanity
