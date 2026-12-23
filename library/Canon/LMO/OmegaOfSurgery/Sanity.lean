import Canon.LMO.OmegaOfSurgery
import Canon.LMO.Universal.Sanity
import Canon.LMO.Invariant.Sanity
import Canon.Lemmas.LMO.FramedKnot
import Canon.Lemmas.LMO.OmegaSeries
import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.Kirby.SurgeryClosed
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Tests for the element `Ω_n(M)` of a 3-manifold given by surgery

* `Ω_n(M)` computed from a link `L` is the element `Ω_n(L)` of the link, given by the formula
  with the classes of the two unknots and the signature of the linking matrix.
* The 3-sphere: computed from the link without components `Ω_n(S³)` is the unit for every `n`;
  the unknots with framings `1` and `-1`, two more presentations of the 3-sphere, give the same
  value for every `n`.
* The inverses in the formula are true inverses for every `n` (Lemma 3.6 of the source): the
  classes of the two unknots, raised to the numbers of positive and of negative eigenvalues,
  times `Ω_n(M)` give the class of the link, with any number of components.
* Lens spaces: for a manifold obtained by surgery on the unknot with framing `f`, `Ω_1` is
  `f - (f - 1)(f - 2)/48 θ` for `f > 0` and `|f| + (|f| - 1)(|f| - 2)/48 θ` for `f < 0`,
  where `θ` is the theta graph; for the real projective space, `f = 2`, it is twice the unit;
  for `f = 3`, where the manifold is the lens space `L(3, 1)`, it is `3 - θ/24`. So `Ω_1` is not
  constant: it tells the lens space `L(3, 1)` from the 3-sphere and from the same space with
  the opposite orientation, and in general two manifolds presented by knots with the same `Ω_1`
  have framings of the same absolute value.
* Independence of the presentation, where it is at hand: isotopic Morse framed knots with the
  same framing give the same element, for every `n`.
* The Hopf link with framings zero: the linking matrix has one positive and one negative
  eigenvalue, and the element carries the inverse classes of both unknots.
* Every framed link in `ℝ³` is isotopic to a Morse link which, with the same framings, presents
  a closed oriented 3-manifold: the element is defined for some position of every framed link.
  Every framed link of the 3-sphere is isotopic to the image of such a Morse link of `ℝ³`.
* The term of degree `n` of the series `Ω(M)` is the part of degree `n` of `Ω_n(M)`, and for a
  knot with framing `w` the element `Ω_1(M)` is `|w|` plus the term of degree one of `Ω(M)`.
* `n = 0`, which the source excludes: the element is the unit.
-/

noncomputable section

namespace LMO

namespace OmegaOfSurgerySanity

open scoped Manifold

open Jacobi UniversalSanity

section general

variable (n : ℕ) (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
  (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
  (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)

/-- Link with the element of a framed link: `Ω_n(M)` computed from `L` is `Ω_n(L)`. -/
theorem omegaOfSurgery_eq_omega : omegaOfSurgery n M L hL hM = omega n L :=
  rfl

/-- The formula of the source: the classes of the unknots with framings `1` and `-1`, inverted
and raised to the numbers of positive and of negative eigenvalues of the linking matrix, times
the class of the link. -/
theorem omegaOfSurgery_eq_formula :
    omegaOfSurgery n M L hL hM =
      Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
        omega.iotaClass ℂ n (modifiedIntegral L) :=
  rfl

/-- Value (`n = 0`, which the source excludes). The element is the unit. -/
theorem omegaOfSurgery_zero : omegaOfSurgery 0 M L hL hM = 1 :=
  InvariantSanity.omega_zero L

/-- Link with the series `Ω(M)`: for `n ≥ 1` its term of degree `n`, the term with `2n` trivalent
vertices, is the part of degree `n` of `Ω_n(M)`, both computed from the same link. -/
theorem component_omegaSeries_eq {n : ℕ} (hn : 0 < n) :
    GradedCompletion.component (Space.degreePart ℂ) n (omegaSeries M L hL hM) =
      omegaSeries.topPart ℂ n (omegaOfSurgery n M L hL hM) :=
  component_eq_topPart M L hL hM hn

/-- Property (Lemma 3.6 of the source). The negative powers in the formula are true negative
powers, for every `n` and every link: the classes of the two unknots, raised to the numbers of
positive and of negative eigenvalues, times `Ω_n(M)` give back the class of the link. -/
theorem iotaClass_pow_mul_omegaOfSurgery :
    omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1)) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
        omegaOfSurgery n M L hL hM =
      omega.iotaClass ℂ n (modifiedIntegral L) := by
  have key : ∀ (a b a' b' c : Space.Truncated ℂ n) (p q : ℕ),
      a ^ p * b ^ q * (a' ^ p * b' ^ q * c) = (a * a') ^ p * ((b * b') ^ q * c) := by
    intro a b a' b' c p q
    ring
  rw [omegaOfSurgery_eq_formula, key,
    Ring.mul_inverse_cancel _ (isUnit_iotaClass_unknot n (one_ne_zero (α := ℤ))),
    Ring.mul_inverse_cancel _ (isUnit_iotaClass_unknot n (neg_ne_zero.2 (one_ne_zero (α := ℤ)))),
    one_pow, one_pow, one_mul, one_mul]

end general

/-- Example. The element is defined for every framed link in `ℝ³`, put in Morse position: the
link is isotopic to a Morse link which, with the same framings, is a surgery presentation of a
closed oriented 3-manifold `M`, and `Ω_n(M)` computed from it is the element `Ω_n` of that
link. -/
theorem exists_omegaOfSurgery (n : ℕ) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL' : L'.toLink.IsMorse)
      (hM' : Kirby.IsSurgery L'.toSphere M.carrier M.orientation),
      L'.framing = L.framing ∧ L.toLink.IsotopicB L'.toLink ∧
        omegaOfSurgery n M L' hL' hM' = omega n L' := by
  obtain ⟨K, hiso, hK⟩ := L.toLink.exists_isotopic_isMorse
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery
    (⟨K, L.framing⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
  exact ⟨M, ⟨K, L.framing⟩, hK, hM, rfl, hiso, rfl⟩

/-- The generality of the source. Every oriented framed link of the 3-sphere is isotopic, with
the same framings, to the image of a Morse framed link `L` of `ℝ³`; surgery on that image gives
a closed oriented 3-manifold `M`, and `Ω_n(M)` is computed from `L`. So asking for a Morse link
of `ℝ³` leaves out no isotopy class of surgery links of the 3-sphere. -/
theorem exists_omegaOfSurgery_of_sphere (n : ℕ) {k : ℕ}
    (Λ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
      (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation),
      Λ.toLink.IsotopicB L.toSphere.toLink ∧ L.toSphere.framing = Λ.framing ∧
        omegaOfSurgery n M L hL hM = omega n L := by
  obtain ⟨K₀, hK₀⟩ := Λ.toLink.exists_isotopic_toSphere
  obtain ⟨K, hiso, hK⟩ := K₀.exists_isotopic_isMorse
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery
    (⟨K, Λ.framing⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
  exact ⟨M, ⟨K, Λ.framing⟩, hK, hM, hK₀.trans hiso.toSphere, rfl, rfl⟩

/-- Value. For a manifold presented by a link without components `Ω_n` is the unit, the empty
graph, for every `n`. -/
theorem omegaOfSurgery_of_fin_zero (n : ℕ) (M : BordismB.ClosedOrientedManifold 3)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    omegaOfSurgery n M L hL hM = 1 :=
  InvariantSanity.omega_empty n L

/-- Value. `Ω_n(S³) = 1` for every `n`: surgery on the link without components gives the
3-sphere. -/
theorem omegaOfSurgery_sphere (n : ℕ) :
    omegaOfSurgery n sphere emptyLink isMorse_emptyLink isSurgery_emptyLink = 1 :=
  omegaOfSurgery_of_fin_zero n _ _ _ _

/-- Value through two more surgery presentations. For a manifold obtained by surgery on the
unknot with framing `ε = ±1`, drawn as the hump, the element `Ω_n` is the unit, for every `n`. -/
theorem omegaOfSurgery_unknot_eq_one {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ)
    (M : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (omega.unknot ε).toSphere M.carrier M.orientation) :
    omegaOfSurgery n M (omega.unknot ε) (isMorse_unknot ε) hM = 1 := by
  have hu := isUnit_iotaClass_unknot n (show ε ≠ 0 by omega)
  rw [omegaOfSurgery_eq_omega]
  rcases hε with rfl | rfl
  · rw [InvariantSanity.omega_knot_pos n _ (show (0 : ℤ) < 1 by norm_num)]
    exact Ring.inverse_mul_cancel _ hu
  · rw [InvariantSanity.omega_knot_neg n _ (show (-1 : ℤ) < 0 by norm_num)]
    exact Ring.inverse_mul_cancel _ hu

/-- Value. The unknot with framing `ε = ±1`, drawn as the hump, is a Morse link on which surgery
gives the 3-sphere, and `Ω_n(S³)` computed from it is the unit, the value computed from the link
without components, for every `n`. -/
theorem omegaOfSurgery_sphere_unknot {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) :
    omegaOfSurgery n sphere (omega.unknot ε) (isMorse_unknot ε) (isSurgery_unknot hε) =
      omegaOfSurgery n sphere emptyLink isMorse_emptyLink isSurgery_emptyLink := by
  rw [omegaOfSurgery_sphere]
  exact omegaOfSurgery_unknot_eq_one hε n sphere (isSurgery_unknot hε)

section knots

variable (M : BordismB.ClosedOrientedManifold 3)
  (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL : L.toLink.IsMorse)
  (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation)

/-- Property. For a manifold presented by a knot with positive framing the inverse in the
formula is a true inverse, for every `n`: the class of the unknot with framing `1` times
`Ω_n(M)` is the class of the knot. -/
theorem iotaClass_unknot_mul_omegaOfSurgery (h : 0 < L.framing 0) (n : ℕ) :
    omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1)) * omegaOfSurgery n M L hL hM =
      omega.iotaClass ℂ n (modifiedIntegral L) := by
  have hu := isUnit_iotaClass_unknot n (one_ne_zero (α := ℤ))
  rw [omegaOfSurgery_eq_omega, InvariantSanity.omega_knot_pos n L h, ← mul_assoc,
    Ring.mul_inverse_cancel _ hu, one_mul]

/-- Value (Lemma 4.7 of the source for a framed knot). For a manifold `M` presented by a Morse
framed knot with framing `w`, the element `Ω_1(M)` is `|w|` times the empty graph plus the term
of degree one of the series `Ω(M)`. -/
theorem omegaOfSurgery_one_knot :
    omegaOfSurgery 1 M L hL hM =
      Space.Truncated.mk ℂ 1 (((|L.framing 0| : ℤ) : ℂ) • 1 +
        GradedCompletion.component (Space.degreePart ℂ) 1 (omegaSeries M L hL hM)) :=
  omega_one_knot M L hL hM

/-- Property. Isotopic Morse framed knots with the same framing, on which surgery gives the same
manifolds, give the same element `Ω_n`, for every `n`. -/
theorem omegaOfSurgery_knot_eq_of_isotopic (n : ℕ) (M' : BordismB.ClosedOrientedManifold 3)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL' : L'.toLink.IsMorse)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (h : L.toLink.IsotopicB L'.toLink) (hf : L'.framing = L.framing) :
    omegaOfSurgery n M L hL hM = omegaOfSurgery n M' L' hL' hM' :=
  omega_knot_eq_of_isotopic n hL hL' h hf

/-- Property. `Ω_1` is not constant: two manifolds presented by framed knots and with the same
`Ω_1` have framings of the same absolute value, the order of the first homology group when it is
not zero. -/
theorem abs_framing_eq_of_omegaOfSurgery_one_eq (M' : BordismB.ClosedOrientedManifold 3)
    (L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hL' : L'.toLink.IsMorse)
    (hM' : Kirby.IsSurgery L'.toSphere M'.carrier M'.orientation)
    (h : omegaOfSurgery 1 M L hL hM = omegaOfSurgery 1 M' L' hL' hM') :
    |L.framing 0| = |L'.framing 0| :=
  InvariantSanity.abs_framing_eq_of_omega_one_eq L L' h

end knots

section lens

variable (M : BordismB.ClosedOrientedManifold 3)

/-- Value (lens spaces). For the manifold `M` obtained by surgery on the unknot with framing
`f > 0`, the lens space `L(f, 1)`, the element `Ω_1(M)` is `f - (f - 1)(f - 2)/48 θ`, where `θ`
is the theta graph. -/
theorem omegaOfSurgery_one_unknot_of_pos (f : ℤ) (hf : 0 < f)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    omegaOfSurgery 1 M (omega.unknot f) (isMorse_unknot f) hM =
      Space.Truncated.mk ℂ 1
        ((f : ℂ) • 1 + (-(((f : ℂ) - 1) * ((f : ℂ) - 2) / 48)) • Diagram.theta.cls ℂ) :=
  InvariantSanity.omega_one_unknot_of_pos f hf

/-- Value (lens spaces). For the manifold `M` obtained by surgery on the unknot with framing
`f < 0` the element `Ω_1(M)` is `|f| + (|f| - 1)(|f| - 2)/48 θ`: the theta graph has the sign
opposite to that for the framing `-f`, whose manifold is `M` with the opposite orientation. -/
theorem omegaOfSurgery_one_unknot_of_neg (f : ℤ) (hf : f < 0)
    (hM : Kirby.IsSurgery (omega.unknot f).toSphere M.carrier M.orientation) :
    omegaOfSurgery 1 M (omega.unknot f) (isMorse_unknot f) hM =
      Space.Truncated.mk ℂ 1
        ((-(f : ℂ)) • 1 + (((f : ℂ) + 1) * ((f : ℂ) + 2) / 48) • Diagram.theta.cls ℂ) :=
  InvariantSanity.omega_one_unknot_of_neg f hf

/-- Value. For the manifold obtained by surgery on the unknot with framing `2`, the real
projective space, `Ω_1` is twice the unit: the order of the first homology group, with no theta
graph. -/
theorem omegaOfSurgery_one_unknot_two
    (hM : Kirby.IsSurgery (omega.unknot 2).toSphere M.carrier M.orientation) :
    omegaOfSurgery 1 M (omega.unknot 2) (isMorse_unknot 2) hM = 2 :=
  InvariantSanity.omega_one_unknot_two

/-- Value. For the manifold obtained by surgery on the unknot with framing `3`, the lens space
`L(3, 1)`, `Ω_1` is `3 - θ/24`. -/
theorem omegaOfSurgery_one_unknot_three
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation) :
    omegaOfSurgery 1 M (omega.unknot 3) (isMorse_unknot 3) hM =
      Space.Truncated.mk ℂ 1 ((3 : ℂ) • 1 + (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ) :=
  InvariantSanity.omega_one_unknot_three

/-- Example. There is a closed oriented 3-manifold obtained by surgery on the unknot with framing
`3`, drawn as the hump; it is homeomorphic to the lens space `L(3, 1)`, and its element `Ω_1` is
`3 - θ/24`. -/
theorem exists_omegaOfSurgery_unknot_three :
    ∃ (M : BordismB.ClosedOrientedManifold 3)
      (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation),
      Nonempty (Manifold3.LensSpace 3 1 ≃ₜ M.carrier) ∧
        omegaOfSurgery 1 M (omega.unknot 3) (isMorse_unknot 3) hM =
          Space.Truncated.mk ℂ 1 ((3 : ℂ) • 1 + (-(1 / 24 : ℂ)) • Diagram.theta.cls ℂ) := by
  obtain ⟨M, hM⟩ := Kirby.exists_closedOrientedManifold_isSurgery (omega.unknot 3)
  exact ⟨M, hM, nonempty_homeomorph_lensSpace M (f := 3) (by norm_num) hM,
    omegaOfSurgery_one_unknot_three M hM⟩

/-- Non-example. `Ω_1` of the lens space `L(3, 1)` is not `Ω_1` of the 3-sphere. -/
theorem omegaOfSurgery_one_unknot_three_ne_sphere
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation) :
    omegaOfSurgery 1 M (omega.unknot 3) (isMorse_unknot 3) hM ≠
      omegaOfSurgery 1 sphere emptyLink isMorse_emptyLink isSurgery_emptyLink := by
  intro h
  have h1 := abs_framing_eq_of_omegaOfSurgery_one_eq M (omega.unknot 3) (isMorse_unknot 3) hM
    sphere (omega.unknot 1) (isMorse_unknot 1) (isSurgery_unknot (Or.inl rfl))
    (h.trans (omegaOfSurgery_sphere_unknot (Or.inl rfl) 1).symm)
  exact absurd h1 (by decide)

/-- Non-example. The manifolds obtained by surgery on the unknots with framings `3` and `-3`,
the lens space `L(3, 1)` with its two orientations, have different elements `Ω_1`: the theta
graph has coefficients `-1/24` and `1/24`. -/
theorem omegaOfSurgery_one_unknot_three_ne_neg_three (M' : BordismB.ClosedOrientedManifold 3)
    (hM : Kirby.IsSurgery (omega.unknot 3).toSphere M.carrier M.orientation)
    (hM' : Kirby.IsSurgery (omega.unknot (-3)).toSphere M'.carrier M'.orientation) :
    omegaOfSurgery 1 M (omega.unknot 3) (isMorse_unknot 3) hM ≠
      omegaOfSurgery 1 M' (omega.unknot (-3)) (isMorse_unknot (-3)) hM' := by
  intro h
  have h2 := congrArg (omegaSeries.topPart ℂ 1) h
  rw [omegaOfSurgery_one_unknot_three M hM,
    omegaOfSurgery_one_unknot_of_neg M' (-3) (by norm_num) hM', topPart_one_add_theta,
    topPart_one_add_theta] at h2
  have h3 : ((-(1 / 24 : ℂ)) - ((((-3 : ℤ) : ℂ) + 1) * (((-3 : ℤ) : ℂ) + 2) / 48)) •
      Diagram.theta.cls ℂ = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with h5 | h5
  · push_cast at h5
    norm_num at h5
  · exact cls_theta_ne_zero ℂ h5

end lens

/-- Value. For a manifold presented by the Hopf link with both framings zero the linking matrix
has eigenvalues `1` and `-1`, though no framing is positive or negative: `Ω_n` is the class of
the link divided by the classes of both unknots. -/
theorem omegaOfSurgery_hopfLink_zero (n : ℕ) (M : BordismB.ClosedOrientedManifold 3)
    (hL : (⟨Knot.hopfLink, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).toLink.IsMorse)
    (hM : Kirby.IsSurgery (⟨Knot.hopfLink, fun _ => 0⟩ :
      Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2).toSphere M.carrier M.orientation) :
    omegaOfSurgery n M ⟨Knot.hopfLink, fun _ => 0⟩ hL hM =
      Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot 1))) *
        Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot (-1)))) *
        omega.iotaClass ℂ n (modifiedIntegral (⟨Knot.hopfLink, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2)) :=
  InvariantSanity.omega_hopfLink_zero n

end OmegaOfSurgerySanity

end LMO

end
