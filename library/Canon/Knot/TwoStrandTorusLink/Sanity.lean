/-
Tests for two-strand torus links.
-/
import Canon.Knot.TwoStrandTorusLink
import Canon.Knot.Torus.Witnesses.Hopf
import Canon.Knot.Torus.Witnesses.Isotopies
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Kirby.SlideLink
import Canon.Knot.Standard
import Canon.Knot.Cable.Sanity

/-!
# Tests for `Knot.Link.IsTwoStrandTorusLink`
-/

namespace Knot

namespace TwoStrandTorusLinkSanity

open Link
open scoped Manifold

variable {n : ℕ}

/-- Every torus link `T(2, m)` is a two-strand torus link. -/
theorem isTwoStrandTorusLink_torusLink (m : ℤ) : (torusLink 2 m).IsTwoStrandTorusLink :=
  ⟨m, rfl, UnorientedEquivalent.refl _⟩

/-- Every torus knot `T(2, m)` is a two-strand torus link. -/
theorem isTwoStrandTorusLink_torusKnot (m : ℤ) (h : Int.gcd 2 m = 1) :
    (torusKnot 2 m h).IsTwoStrandTorusLink := by
  refine ⟨m, h.symm, ?_⟩
  have e : torusKnot 2 m h = (torusLink 2 m).sublink (finCongr h.symm).toEmbedding := by
    ext i t
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [e]
  exact UnorientedEquivalent.refl _

/-- Being a two-strand torus link depends only on the unoriented link with unnumbered
components. -/
theorem isTwoStrandTorusLink_congr
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.UnorientedEquivalent K') : K.IsTwoStrandTorusLink ↔ K'.IsTwoStrandTorusLink :=
  ⟨fun ⟨m, e, he⟩ => ⟨m, e, h.symm.trans he⟩, fun ⟨m, e, he⟩ => ⟨m, e, h.trans he⟩⟩

/-- The property is invariant under isotopy. -/
theorem isTwoStrandTorusLink_of_isotopic
    {K K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.IsotopicB K') (hK' : K'.IsTwoStrandTorusLink) : K.IsTwoStrandTorusLink :=
  (isTwoStrandTorusLink_congr h.equivalent.unorientedEquivalent).2 hK'

/-- Reversing components does not matter. -/
theorem isTwoStrandTorusLink_reorient_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (ε : Fin n → Bool) :
    (K.reorient ε).IsTwoStrandTorusLink ↔ K.IsTwoStrandTorusLink :=
  (isTwoStrandTorusLink_congr (unorientedEquivalent_reorient K ε)).symm

/-- The numbering of the components does not matter. -/
theorem isTwoStrandTorusLink_reindex_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (σ : Equiv.Perm (Fin n)) :
    (K.reindex σ).IsTwoStrandTorusLink ↔ K.IsTwoStrandTorusLink :=
  (isTwoStrandTorusLink_congr
    ((show K.Equivalent (K.reindex σ) from ⟨σ, IsotopicB.refl _⟩).unorientedEquivalent)).symm

/-! ### Examples -/

/-- The right-handed trefoil is the torus knot `T(2, 3)`. -/
theorem isTwoStrandTorusLink_rightTrefoil : rightTrefoil.toSphere.IsTwoStrandTorusLink :=
  isTwoStrandTorusLink_of_isotopic
    ((TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
      (torusKnot_isotopic_swap 3 2 _ _))
    (isTwoStrandTorusLink_torusKnot 3 (by decide))

/-- The left-handed trefoil is the torus knot `T(2, -3)`. -/
theorem isTwoStrandTorusLink_leftTrefoil : leftTrefoil.toSphere.IsTwoStrandTorusLink :=
  isTwoStrandTorusLink_of_isotopic
    ((TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot (by decide)).trans
      (torusKnot_isotopic_swap (-3) 2 _ _))
    (isTwoStrandTorusLink_torusKnot (-3) (by decide))

/-- The torus knots `T(m, 2)` are two-strand torus links as well. -/
theorem isTwoStrandTorusLink_torusKnot_swap (m : ℤ) (h : Int.gcd m 2 = 1) :
    (torusKnot m 2 h).IsTwoStrandTorusLink :=
  isTwoStrandTorusLink_of_isotopic
    (torusKnot_isotopic_swap m 2 h ((Int.gcd_comm 2 m).trans h))
    (isTwoStrandTorusLink_torusKnot m ((Int.gcd_comm 2 m).trans h))

/-- The unknot is the torus knot `T(2, 1)`. -/
theorem isTwoStrandTorusLink_unknot : unknot.toSphere.IsTwoStrandTorusLink :=
  isTwoStrandTorusLink_of_isotopic
    (torusKnot_isotopic_unknot_of_dvd 2 1 (by decide) (Or.inr (one_dvd _))).symm
    (isTwoStrandTorusLink_torusKnot 1 (by decide))

/-- The Hopf link of two coordinate circles of `S³ ⊂ ℂ²` is the torus link `T(2, 2)`. -/
theorem isTwoStrandTorusLink_hopf
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
    (h0 : ∀ t, (L 0 t).1 = !₂[Real.cos t, Real.sin t, 0, 0])
    (h1 : ∀ t, (L 1 t).1 = !₂[0, 0, Real.cos t, Real.sin t]) : L.IsTwoStrandTorusLink := by
  have hL : L = TorusHopf.coordinateHopf := by
    refine Link.ext fun i t => Subtype.ext ?_
    fin_cases i
    · exact (h0 t).trans (TorusHopf.coordinateHopf_zero t).symm
    · exact (h1 t).trans (TorusHopf.coordinateHopf_one t).symm
  subst hL
  exact isTwoStrandTorusLink_of_isotopic TorusHopf.coordinateHopf_isotopic_torusLink
    (isTwoStrandTorusLink_torusLink 2)

/-! ### What fails -/

/-- A two-strand torus link has one or two components. -/
theorem card_of_isTwoStrandTorusLink
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : K.IsTwoStrandTorusLink) : n = 1 ∨ n = 2 := by
  obtain ⟨m, rfl, -⟩ := hK
  have h2 : Int.gcd 2 m ∣ 2 := by
    simpa using Int.gcd_dvd_natAbs_left (a := 2) (b := m)
  exact Nat.prime_two.eq_one_or_self_of_dvd _ h2

/-- The empty link is no two-strand torus link. -/
theorem not_isTwoStrandTorusLink_empty
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0) :
    ¬K.IsTwoStrandTorusLink :=
  fun h => by rcases card_of_isTwoStrandTorusLink h with h | h <;> simp at h

/-- A link with three components, such as `T(3, 3)`, is no two-strand torus link. -/
theorem not_isTwoStrandTorusLink_torusLink_three_three :
    ¬(torusLink 3 3).IsTwoStrandTorusLink :=
  fun h => by rcases card_of_isTwoStrandTorusLink h with h | h <;> simp at h

/-- The one-component case gives back the torus knots of the source: a knot is a two-strand
torus link exactly when it is, up to its direction, isotopic to a torus knot `T(2, m)`. -/
theorem isTwoStrandTorusLink_knot_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    K.IsTwoStrandTorusLink ↔
      ∃ (m : ℤ) (h : Int.gcd 2 m = 1), K.UnorientedEquivalent (torusKnot 2 m h) := by
  constructor
  · rintro ⟨m, h, hK⟩
    refine ⟨m, h.symm, hK.trans ?_⟩
    have e : torusKnot 2 m h.symm = (torusLink 2 m).sublink (finCongr h).toEmbedding := by
      ext i t
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    rw [e]
    exact UnorientedEquivalent.refl _
  · rintro ⟨m, h, hK⟩
    exact (isTwoStrandTorusLink_congr hK).2 (isTwoStrandTorusLink_torusKnot m h)

/-- Each component of a two-component two-strand torus link is an unknot. -/
theorem component_isotopic_unknot
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hK : K.IsTwoStrandTorusLink) (i : Fin 2) :
    (K.component i).IsotopicB unknot.toSphere := by
  obtain ⟨m, h, σ, ε, hiso⟩ := hK
  have hd : ((Int.gcd 2 m : ℕ) : ℤ) = 2 := by omega
  have hg : Int.gcd (2 / (Int.gcd 2 m : ℤ)) (m / (Int.gcd 2 m : ℤ)) = 1 := by
    rw [hd]
    simp
  have hu : ∀ j : Fin (Int.gcd 2 m),
      ((torusLink 2 m).component j).IsotopicB unknot.toSphere := fun j =>
    (torusLink_component_isotopic 2 m j hg).trans
      (torusKnot_isotopic_unknot_of_dvd _ _ hg (Or.inl (by rw [hd]; simp)))
  have hr : ∀ j : Fin (Int.gcd 2 m),
      ((torusLink 2 m).component j).reverse.IsotopicB unknot.toSphere := fun j =>
    ((torusLink_component_isotopic 2 m j hg).reverse).trans
      ((torusKnot_isotopic_reverse _ _ hg).symm.trans
        (torusKnot_isotopic_unknot_of_dvd _ _ hg (Or.inl (by rw [hd]; simp))))
  have hc := hiso.component (σ⁻¹ i)
  have e1 : ((torusLink 2 m).sublink (finCongr h).toEmbedding).component (σ⁻¹ i) =
      (torusLink 2 m).component (finCongr h (σ⁻¹ i)) := rfl
  rw [e1] at hc
  cases hε : ε (σ⁻¹ i)
  · rw [component_reorient_of_eq_false _ hε] at hc
    have e2 : (K.reindex σ).component (σ⁻¹ i) = K.component i := by
      refine Link.ext fun j t => ?_
      change K (σ (σ⁻¹ i)) t = K i t
      simp
    rw [e2] at hc
    exact hc.trans (hu _)
  · rw [component_reorient_of_eq_true _ hε] at hc
    have e2 : (K.reindex σ).component (σ⁻¹ i) = K.component i := by
      refine Link.ext fun j t => ?_
      change K (σ (σ⁻¹ i)) t = K i t
      simp
    rw [e2] at hc
    have h' := hc.reverse
    rw [reverse_reverse] at h'
    exact h'.trans (hr _)

/-- Non-example with two components: the torus link `T(4, 6)`, whose components are trefoils, is
no two-strand torus link. -/
theorem not_isTwoStrandTorusLink_torusLink_four_six :
    ¬((torusLink 4 6).sublink
      (finCongr (show 2 = Int.gcd 4 6 by decide)).toEmbedding).IsTwoStrandTorusLink := by
  intro hK
  have h0 := component_isotopic_unknot hK 0
  have hg : Int.gcd ((4 : ℤ) / (Int.gcd 4 6 : ℤ)) ((6 : ℤ) / (Int.gcd 4 6 : ℤ)) = 1 := by decide
  have h1 := torusLink_component_isotopic 4 6
    (finCongr (show 2 = Int.gcd 4 6 by decide) 0) hg
  have h2 := h1.symm.trans h0
  exact TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)
    ((torusKnot_isotopic_swap 3 2 _ _).trans h2)

/-- Non-example with one component: the figure-eight knot is no two-strand torus link, as
`T(2, m)` is a cable of the unknot that winds twice along it and the figure-eight knot is no such
cable of any knot. -/
theorem not_isTwoStrandTorusLink_figureEight :
    ¬figureEight.toSphere.IsTwoStrandTorusLink := by
  intro hK
  obtain ⟨m, h, he⟩ := (isTwoStrandTorusLink_knot_iff _).1 hK
  have h' : Int.gcd m 2 = 1 := (Int.gcd_comm m 2).trans h
  have hc := isCable_unknot_torusKnot m 2 h'
  have hiso : figureEight.toSphere.IsotopicB (torusKnot m 2 h') := by
    rcases unorientedEquivalent_iff.1 he with he | he
    · exact he.trans (torusKnot_isotopic_swap 2 m h h')
    · have he' := he.reverse
      rw [reverse_reverse] at he'
      exact (he'.trans (torusKnot_isotopic_reverse 2 m h).symm).trans
        (torusKnot_isotopic_swap 2 m h h')
  exact not_isCable_figureEight (by norm_num) (hc.of_isotopic hiso)

end TwoStrandTorusLinkSanity

end Knot
