/-
Tests for the number of homomorphisms from the group of a knot of the 3-sphere to a finite group.
-/
import Canon.Knot.FiniteGroupHomCount
import Canon.Knot.HomCount.Sanity

namespace Knot

open scoped Manifold
open Metric

/-- The number is the count `Knot.Link.homCount` of the link group, read for a knot of the
3-sphere and a finite group. -/
theorem finiteGroupHomCount_eq_homCount (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] :
    finiteGroupHomCount K x G = K.homCount x G :=
  rfl

/-! ### General properties -/

/-- The number does not depend on the base point: the complement of a knot of the 3-sphere is
path-connected. -/
theorem finiteGroupHomCount_eq_of_basePoint
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x y : ↥(K.carrierᶜ))
    (G : Type*) [Group G] [Finite G] : finiteGroupHomCount K x G = finiteGroupHomCount K y G :=
  Link.homCount_eq_of_knot K x y G

/-- The set of homomorphisms is finite, as the group of a knot is finitely generated. -/
theorem finite_monoidHom_of_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] :
    Finite (FundamentalGroup ↥(K.carrierᶜ) x →* G) :=
  Link.finite_monoidHom_fundamentalGroup_complement_knot K x G

/-- The number is positive: the trivial homomorphism is counted, and the set is finite. -/
theorem finiteGroupHomCount_pos (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] : 0 < finiteGroupHomCount K x G :=
  Link.homCount_pos_of_knot K x G

/-- The number is at least the number of elements of `G`: the group of a knot maps onto the
integers, and the generator may be sent to any element. -/
theorem card_le_finiteGroupHomCount (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] :
    Nat.card G ≤ finiteGroupHomCount K x G :=
  Link.card_le_homCount_of_knot K x G

/-- A finite commutative group does not tell knots apart: the number is the number of elements of
the group, for every knot. -/
theorem finiteGroupHomCount_of_commGroup
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
    (G : Type*) [CommGroup G] [Finite G] : finiteGroupHomCount K x G = Nat.card G :=
  Link.homCount_eq_card_of_commGroup K x G

/-- There is one homomorphism to the group with one element. -/
theorem finiteGroupHomCount_of_subsingleton
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ))
    (G : Type*) [Group G] [Subsingleton G] : finiteGroupHomCount K x G = 1 :=
  Link.homCount_of_subsingleton K x G

/-- The number is an invariant of knots: isotopic knots of the 3-sphere have the same number, at
all base points. -/
theorem finiteGroupHomCount_eq_of_isotopic
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K')
    (x : ↥(K.carrierᶜ)) (x' : ↥(K'.carrierᶜ)) (G : Type*) [Group G] [Finite G] :
    finiteGroupHomCount K x G = finiteGroupHomCount K' x' G := by
  obtain ⟨y, hy⟩ := h.exists_homCount_eq_sphere x G
  exact hy.trans (Link.homCount_eq_of_knot K' y x' G)

/-! ### The unknot -/

/-- The unknot: its group is infinite cyclic, so the number is the number of elements of `G`. -/
theorem finiteGroupHomCount_unknot (x : ↥(unknot.toSphere.carrierᶜ)) (G : Type*) [Group G]
    [Finite G] : finiteGroupHomCount unknot.toSphere x G = Nat.card G :=
  Link.homCount_unknot_toSphere x G

/-- The unknot and the symmetric group on three letters: six homomorphisms. -/
theorem finiteGroupHomCount_unknot_perm (x : ↥(unknot.toSphere.carrierᶜ)) :
    finiteGroupHomCount unknot.toSphere x (Equiv.Perm (Fin 3)) = 6 :=
  Link.homCount_unknot_toSphere_perm x

/-- The unknot and the dihedral group of order ten: ten homomorphisms. -/
theorem finiteGroupHomCount_unknot_dihedral (x : ↥(unknot.toSphere.carrierᶜ)) :
    finiteGroupHomCount unknot.toSphere x (DihedralGroup 5) = 10 :=
  Link.homCount_unknot_toSphere_dihedral x

/-- The unknot and the dihedral group of order `2 p`: for every diagram of the unknot, with any
number of crossings, the number is the number of Fox colourings of the diagram modulo `p` plus
`p`. -/
theorem finiteGroupHomCount_unknot_dihedral_eq_numFoxColourings_add
    (x : ↥(unknot.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o unknot.toSphere) (p : ℕ) [NeZero p] :
    finiteGroupHomCount unknot.toSphere x (DihedralGroup p) = P.numFoxColourings p + p :=
  (Link.homCount_unknot_toSphere_eq_numFoxColourings_add_of_isDiagramOfSphere x P o hP).2 p

/-! ### The trefoil and the torus knots -/

/-- The left-handed trefoil and the symmetric group on three letters: twelve homomorphisms, six
more than for the unknot. -/
theorem finiteGroupHomCount_leftTrefoil_perm (x : ↥(leftTrefoil.toSphere.carrierᶜ)) :
    finiteGroupHomCount leftTrefoil.toSphere x (Equiv.Perm (Fin 3)) = 12 :=
  Link.homCount_leftTrefoil_toSphere_perm x

/-- The left-handed trefoil and the dihedral group of order ten: ten homomorphisms, as for the
unknot. -/
theorem finiteGroupHomCount_leftTrefoil_dihedral (x : ↥(leftTrefoil.toSphere.carrierᶜ)) :
    finiteGroupHomCount leftTrefoil.toSphere x (DihedralGroup 5) = 10 :=
  Link.homCount_leftTrefoil_toSphere_dihedral x

/-- The right-handed trefoil has the numbers of its mirror image. -/
theorem finiteGroupHomCount_rightTrefoil (x : ↥(rightTrefoil.toSphere.carrierᶜ)) :
    finiteGroupHomCount rightTrefoil.toSphere x (Equiv.Perm (Fin 3)) = 12 ∧
      finiteGroupHomCount rightTrefoil.toSphere x (DihedralGroup 5) = 10 :=
  Link.homCount_rightTrefoil_toSphere x

/-- Counting 3-colourings and 5-colourings: for every diagram of the left-handed trefoil, with
any number of crossings, the number for the symmetric group on three letters is the number of
Fox colourings of the diagram modulo `3` plus `3`, and the number for the dihedral group of order
ten is the number of Fox colourings modulo `5` plus `5`. -/
theorem finiteGroupHomCount_leftTrefoil_eq_numFoxColourings_add
    (x : ↥(leftTrefoil.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o leftTrefoil.toSphere) :
    finiteGroupHomCount leftTrefoil.toSphere x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
      finiteGroupHomCount leftTrefoil.toSphere x (DihedralGroup 5) = P.numFoxColourings 5 + 5 :=
  Link.homCount_leftTrefoil_toSphere_eq_numFoxColourings_add_of_isDiagramOfSphere x P o hP

/-- The torus knot `T(p, q)`: its group has the two generators `a`, `b` and the one relation
`a ^ p = b ^ q`, so the number is the number of pairs `(a, b)` of elements of `G` with
`a ^ p = b ^ q`. -/
theorem finiteGroupHomCount_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (x : ↥((torusKnot p q h).carrierᶜ)) (G : Type*) [Group G] [Finite G] :
    finiteGroupHomCount (torusKnot p q h) x G = Nat.card {g : G × G // g.1 ^ p = g.2 ^ q} :=
  Link.homCount_torusKnot p q h x G

/-- The number tells the trefoil from the unknot: twelve against six homomorphisms to the
symmetric group on three letters, at all base points, so the two knots are not isotopic. -/
theorem finiteGroupHomCount_leftTrefoil_ne_unknot :
    (∀ (x : ↥(leftTrefoil.toSphere.carrierᶜ)) (y : ↥(unknot.toSphere.carrierᶜ)),
      finiteGroupHomCount leftTrefoil.toSphere x (Equiv.Perm (Fin 3)) ≠
        finiteGroupHomCount unknot.toSphere y (Equiv.Perm (Fin 3))) ∧
      ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere :=
  Link.homCount_leftTrefoil_toSphere_ne_unknot_toSphere

/-- The granny knot and the square knot: every connected sum of two trefoils, of equal or of
opposite handedness, has thirty homomorphisms to the symmetric group on three letters. -/
theorem finiteGroupHomCount_of_isConnectedSum_trefoils
    (K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (h : IsConnectedSum K₁ K₂ K) (h₁ : K₁ = leftTrefoil ∨ K₁ = rightTrefoil)
    (h₂ : K₂ = leftTrefoil ∨ K₂ = rightTrefoil) (x : ↥(K.toSphere.carrierᶜ)) :
    finiteGroupHomCount K.toSphere x (Equiv.Perm (Fin 3)) = 30 :=
  Link.homCount_toSphere_perm_of_isConnectedSum_trefoils.2.2 K₁ K₂ K h h₁ h₂ x

end Knot
