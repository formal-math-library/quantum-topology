/-
Connected sums of trefoils: the homomorphisms from their groups to the symmetric group on three
letters, and how many trefoils a sum is made of.
-/
import Canon.Lemmas.Knot.SumHomCount
import Canon.Knot.Torus.Witnesses.Trefoil

/-!
# Sums of trefoils

The groups of the two trefoils of `ℝ³` have `12` homomorphisms to the symmetric group on three
letters (`Knot.homCount_perm_three_leftTrefoil`, `Knot.homCount_perm_three_rightTrefoil`): the
trefoils are the torus knots `T(∓3, 2)` of the 3-sphere
(`Canon.Knot.Torus.Witnesses.Trefoil`), whose groups are known, and the count does not change
under stereographic projection.  With the formula for the count of a connected sum
(`Knot.IsConnectedSum.homCount_perm_three`) this gives:

* a sum of two trefoils, each of them left-handed or right-handed, has `30` homomorphisms
  (`Knot.IsConnectedSum.homCount_perm_three_of_trefoils`);
* a sum of a knot with a trefoil is never isotopic to that knot
  (`Knot.IsConnectedSum.not_isotopic_of_trefoil`), and a sum of a trefoil with any knot is never
  the trivial knot (`Knot.IsConnectedSum.not_unknot_of_trefoil`);
* a sum of a list of `n` trefoils has `3 ^ (n + 1) + 3` homomorphisms
  (`Knot.IsIteratedConnectedSum.homCount_perm_three_of_trefoils`), hence two lists of trefoils
  with isotopic sums have the same length (`Knot.IsIteratedConnectedSum.length_eq_of_trefoils`).
-/

open scoped Manifold ContDiff
open Set Metric Equiv

noncomputable section

namespace Knot

open scoped EuclideanSpace in
/-- The group of the left-handed trefoil of `ℝ³` has twelve homomorphisms to the symmetric group
on three letters. -/
theorem homCount_perm_three_leftTrefoil (x : ↥(leftTrefoil.carrierᶜ)) :
    leftTrefoil.homCount x (Perm (Fin 3)) = 12 := by
  have := Link.pathConnectedSpace_complement_knot leftTrefoil.toSphere
  obtain ⟨y⟩ : Nonempty ↥leftTrefoil.toSphere.complement := inferInstance
  obtain ⟨φ, hφ⟩ := (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot
    (by decide)).coarseEquivalent_carrier_sphere
  have hpc : PathConnectedSpace ↥((torusKnot (-3) 2 (by decide)).carrierᶜ) :=
    Link.pathConnectedSpace_complement_knot _
  obtain ⟨z⟩ : Nonempty ↥((torusKnot (-3) 2 (by decide)).carrierᶜ) := inferInstance
  rw [← Link.homCount_toSphere leftTrefoil x y,
    Link.homCount_eq_of_image_carrier_eq _ _ φ hφ y z]
  exact (card_monoidHom_fundamentalGroup_complement_torusKnot (-3) 2 (by decide) z _).trans
    Nat.card_perm_three_zpow_eq_zpow

open scoped EuclideanSpace in
/-- The group of the right-handed trefoil of `ℝ³` has twelve homomorphisms to the symmetric
group on three letters. -/
theorem homCount_perm_three_rightTrefoil (x : ↥(rightTrefoil.carrierᶜ)) :
    rightTrefoil.homCount x (Perm (Fin 3)) = 12 := by
  have := Link.pathConnectedSpace_complement_knot rightTrefoil.toSphere
  obtain ⟨y⟩ : Nonempty ↥rightTrefoil.toSphere.complement := inferInstance
  obtain ⟨φ, hφ⟩ := (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
    (by decide)).coarseEquivalent_carrier_sphere
  have hpc : PathConnectedSpace ↥((torusKnot 3 2 (by decide)).carrierᶜ) :=
    Link.pathConnectedSpace_complement_knot _
  obtain ⟨z⟩ : Nonempty ↥((torusKnot 3 2 (by decide)).carrierᶜ) := inferInstance
  rw [← Link.homCount_toSphere rightTrefoil x y,
    Link.homCount_eq_of_image_carrier_eq _ _ φ hφ y z]
  exact (card_monoidHom_fundamentalGroup_complement_torusKnot 3 2 (by decide) z _).trans
    Nat.card_perm_three_zpow_eq_zpow'

/-- **The granny knot and the square knot.**  The group of a connected sum of two trefoils, each
of them left-handed or right-handed, has thirty homomorphisms to the symmetric group on three
letters. -/
theorem IsConnectedSum.homCount_perm_three_of_trefoils
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil)
    (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) (x : ↥(K.carrierᶜ)) :
    K.homCount x (Perm (Fin 3)) = 30 := by
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K₂
  obtain ⟨x₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨x₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  refine h.homCount_perm_three_eq_thirty (x₁ := x₁) (x₂ := x₂) ?_ ?_ x
  · rcases h₁ with rfl | rfl
    · exact homCount_perm_three_leftTrefoil x₁
    · exact homCount_perm_three_rightTrefoil x₁
  · rcases h₂ with rfl | rfl
    · exact homCount_perm_three_leftTrefoil x₂
    · exact homCount_perm_three_rightTrefoil x₂

/-- **A sum with a trefoil is a new knot.**  A connected sum of a knot `K₁` and a trefoil,
left-handed or right-handed, is not isotopic to `K₁`. -/
theorem IsConnectedSum.not_isotopic_of_trefoil
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) :
    ¬ K.IsotopicB K₁ := by
  intro hK
  have := pathConnectedSpace_compl_carrier K₂
  obtain ⟨x₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  have h6 := h.homCount_perm_three_eq_six_of_isotopic hK x₂
  rcases h₂ with rfl | rfl
  · rw [homCount_perm_three_leftTrefoil] at h6
    omega
  · rw [homCount_perm_three_rightTrefoil] at h6
    omega

/-- **A trefoil has no inverse for the connected sum.**  The trivial knot is not a connected sum
of a trefoil, left-handed or right-handed, and another knot. -/
theorem IsConnectedSum.not_unknot_of_trefoil
    {K₁ K₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil) : ¬ IsConnectedSum K₁ K₂ unknot := by
  intro h
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K₂
  obtain ⟨x₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨x₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  have h6 := (h.homCount_perm_three_of_unknot x₁ x₂).1
  rcases h₁ with rfl | rfl
  · rw [homCount_perm_three_leftTrefoil] at h6
    omega
  · rw [homCount_perm_three_rightTrefoil] at h6
    omega

/-- **Sums of different numbers of trefoils are different knots.**  If two isotopic knots are
connected sums of the knots of two lists of trefoils, left-handed or right-handed, the two lists
have the same length: the granny knot is not a trefoil, a sum of three trefoils is not a sum of
two, and so on. -/
theorem IsIteratedConnectedSum.length_eq_of_trefoils
    {Ps Qs : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : IsIteratedConnectedSum Ps K) (hQ : IsIteratedConnectedSum Qs K')
    (hK : K.IsotopicB K') (hTP : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil)
    (hTQ : ∀ Q ∈ Qs, Q = leftTrefoil ∨ Q = rightTrefoil) : Ps.length = Qs.length := by
  refine hP.length_eq_of_homCount_perm_three hQ hK (fun P hPm y => ?_) (fun Q hQm y => ?_)
  · rcases hTP P hPm with rfl | rfl
    · exact homCount_perm_three_leftTrefoil y
    · exact homCount_perm_three_rightTrefoil y
  · rcases hTQ Q hQm with rfl | rfl
    · exact homCount_perm_three_leftTrefoil y
    · exact homCount_perm_three_rightTrefoil y

/-- The group of a connected sum of `n` trefoils, each of them left-handed or right-handed, has
`3 ^ (n + 1) + 3` homomorphisms to the symmetric group on three letters. -/
theorem IsIteratedConnectedSum.homCount_perm_three_of_trefoils
    {Ps : List (Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)}
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsIteratedConnectedSum Ps K) (hT : ∀ P ∈ Ps, P = leftTrefoil ∨ P = rightTrefoil)
    (x : ↥(K.carrierᶜ)) : K.homCount x (Perm (Fin 3)) = 3 ^ (Ps.length + 1) + 3 := by
  refine h.homCount_perm_three (fun P hPm y => ?_) x
  rcases hT P hPm with rfl | rfl
  · exact homCount_perm_three_leftTrefoil y
  · exact homCount_perm_three_rightTrefoil y

end Knot
