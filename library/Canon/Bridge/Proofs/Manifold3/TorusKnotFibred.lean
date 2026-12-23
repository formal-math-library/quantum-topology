/-
Complements of torus knots are Seifert fibred.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Knot.TorusKnot
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# Complements of torus knots admit Seifert fibrations

A simple closed curve of the Clifford torus either is null-homotopic there, or is isotopic on the
torus to a linear curve of some type `(p, q)`.  In the second case it is a regular fibre of a
Seifert fibration of the 3-sphere, or one of the two circle factors when `p` or `q` is zero.

* `Manifold3.nonempty_seifertFibration_compl_of_isTorusKnot`: the complement of a torus knot
  admits a Seifert fibration.
* `Manifold3.nonempty_seifertFibration_compl_of_isFibredModel`: so does the complement of a set
  ambient isotopic to a link of fibres or to a key-chain link.
-/

namespace Manifold3

open Set Metric Topology Knot

/-- On the torus, seen on the Clifford torus, a linear curve has a complement that admits a
Seifert fibration. -/
theorem nonempty_seifertFibration_compl_range_torusCurve {p q : ℤ} (hpq : IsCoprime p q) :
    Nonempty (SeifertFibration
      ↥((fun x : Circle × Circle => cliffordMap x.1 x.2) '' range (Canon.torusCurve p q))ᶜ) := by
  have hunit : ∀ n : ℤ, IsUnit n → Function.Surjective fun z : Circle => z ^ n := by
    intro n hn u
    rcases Int.isUnit_iff.1 hn with rfl | rfl
    · exact ⟨u, zpow_one u⟩
    · exact ⟨u⁻¹, by simp⟩
  rcases eq_or_ne q 0 with rfl | hq
  · have hp := hunit p (isCoprime_zero_right.1 hpq)
    have h : range (Canon.torusCurve p 0) = {x | x.1 = 1} := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨z, hz⟩
        exact ((congrArg Prod.fst hz).symm.trans (zpow_zero z))
      · intro hu
        obtain ⟨z, hz⟩ := hp v
        exact ⟨z, Prod.ext ((zpow_zero z).trans (Eq.symm hu)) hz⟩
    rw [h]
    exact nonempty_seifertFibration_compl_cliffordMap_axis.1
  rcases eq_or_ne p 0 with rfl | hp
  · have hq' := hunit q (isCoprime_zero_left.1 hpq)
    have h : range (Canon.torusCurve 0 q) = {x | x.2 = 1} := by
      ext ⟨u, v⟩
      constructor
      · rintro ⟨z, hz⟩
        exact ((congrArg Prod.snd hz).symm.trans (zpow_zero z))
      · intro hv
        obtain ⟨z, hz⟩ := hq' u
        exact ⟨z, Prod.ext hz ((zpow_zero z).trans (Eq.symm hv))⟩
    rw [h]
    exact nonempty_seifertFibration_compl_cliffordMap_axis.2
  have h : (fun x : Circle × Circle => cliffordMap x.1 x.2) '' range (Canon.torusCurve p q) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ∃ θ : Circle,
        (⟨x.1 0, x.1 1⟩ : ℂ) = (θ ^ q : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧
          (⟨x.1 2, x.1 3⟩ : ℂ) = (θ ^ p : Circle) * (((√2)⁻¹ : ℝ) : ℂ)} := by
    rw [← range_comp]
    refine (range_cliffordCurve p q).trans ?_
    simp only [Circle.coe_zpow, Complex.ofReal_inv, div_eq_mul_inv]
  rw [h]
  exact nonempty_seifertFibration_compl_torusKnot hpq.symm hq hp

/-- **Torus knot complements are Seifert fibred.** -/
theorem nonempty_seifertFibration_compl_of_isTorusKnot
    {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hK : IsTorusKnot K) :
    Nonempty (SeifertFibration ↥Kᶜ) := by
  obtain ⟨γ, hγ, hsub, hiso⟩ := hK
  rw [nonempty_seifertFibration_compl_iff_of_ambientIsotopic hiso]
  have hex : ∀ z, ∃ x : Circle × Circle, cliffordMap x.1 x.2 = γ z := fun z =>
    let ⟨u, v, h⟩ := exists_cliffordMap_eq _ (hsub (mem_range_self z))
    ⟨(u, v), h⟩
  choose δ hδ using hex
  have hδe : IsEmbedding δ := by
    refine IsEmbedding.of_comp ?_ isEmbedding_cliffordMap.continuous ?_
    · exact isEmbedding_cliffordMap.continuous_iff.2 (by simpa [Function.comp_def, hδ] using
        hγ.continuous)
    · simpa [Function.comp_def, hδ] using hγ
  have hrange : range γ = (fun x : Circle × Circle => cliffordMap x.1 x.2) '' range δ := by
    rw [← range_comp]
    exact congrArg range (funext fun z => (hδ z).symm)
  rw [hrange]
  by_cases hnull : (⟨δ, hδe.continuous⟩ : C(Circle, Circle × Circle)).Nullhomotopic
  · exact nonempty_seifertFibration_compl_of_nullhomotopic
      (γ := ⟨δ, hδe.continuous⟩) hδe hnull
  · obtain ⟨p, q, hpq, hpq'⟩ := Canon.exists_areAmbientIsotopic_torusCurve
      ⟨⟨δ, hδe.continuous⟩, hδe, rfl, hnull⟩
    exact (nonempty_seifertFibration_compl_cliffordMap_iff hpq'.ambientIsotopic).2
      (nonempty_seifertFibration_compl_range_torusCurve hpq)

/-- The complement of a set ambient isotopic to a link `S(p, q | X)`, with `p` and `q` not zero,
or to a key-chain link admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_of_isFibredModel
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (∃ (p q : ℤ) (X : Set (Fin 2)), p ≠ 0 ∧ q ≠ 0 ∧
        AmbientIsotopic L (seifertLink p q X)) ∨
      ∃ k : ℕ, AmbientIsotopic L (keyChainLink k)) :
    Nonempty (SeifertFibration ↥Lᶜ) := by
  rcases hL with ⟨p, q, X, hp, hq, h⟩ | ⟨k, h⟩
  · exact (nonempty_seifertFibration_compl_iff_of_ambientIsotopic h).2
      (nonempty_seifertFibration_compl_seifertLink hp hq X)
  · exact (nonempty_seifertFibration_compl_iff_of_ambientIsotopic h).2
      (nonempty_seifertFibration_compl_keyChainLink k)

end Manifold3
