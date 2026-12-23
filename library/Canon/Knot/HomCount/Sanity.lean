/-
Tests for the number of homomorphisms from a link group to a group.
-/
import Canon.Knot.HomCount
import Canon.Knot.Complement
import Canon.Diagram.FoxColouring.Sanity
import Canon.Diagram.Presents.Sanity
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Knot.ConnectedSum.Witnesses.TrefoilSums
import Canon.Lemmas.Knot.UnknotGroup
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.SumHomCount
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Diagram.PresentsComponents
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.Perm.Fin

namespace Knot

namespace Link

open scoped Manifold
open Metric

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The count is taken in the fundamental group of the link complement `Knot.Link.complement`. -/
theorem homCount_eq_card_complement [T2Space M] (L : Link I M n) (x : L.complement) (G : Type*)
    [Group G] : L.homCount x G = Nat.card (FundamentalGroup L.complement x →* G) :=
  rfl

/-- The count does not change when the base point moves along a path in the complement. -/
theorem homCount_eq_of_joined (L : Link I M n) {x y : ↥(L.carrierᶜ)} (h : Joined x y)
    (G : Type*) [Group G] : L.homCount x G = L.homCount y G := by
  obtain ⟨p⟩ := h
  exact Nat.card_congr
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).monoidHomCongrLeftEquiv

/-- A homeomorphism of the ambient spaces that maps one link onto another preserves the count,
for corresponding base points. -/
theorem homCount_eq_of_homeomorph {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] {n' : ℕ} (L : Link I M n) (L' : Link I' M' n')
    (e : M ≃ₜ M') (h : e '' L.carrier = L'.carrier) (x : ↥(L.carrierᶜ)) (G : Type*) [Group G] :
    ∃ y : ↥(L'.carrierᶜ), (y : M') = e x ∧ L.homCount x G = L'.homCount y G := by
  have hc : e '' L.carrierᶜ = L'.carrierᶜ := by rw [Set.image_compl_eq e.bijective, h]
  let f : ↥(L.carrierᶜ) ≃ₜ ↥(L'.carrierᶜ) := (e.image _).trans (Homeomorph.setCongr hc)
  exact ⟨f x, rfl, Nat.card_congr
    (FundamentalGroup.mulEquivOfHomotopyEquiv f.toHomotopyEquiv x).monoidHomCongrLeftEquiv⟩

/-- The count is an invariant of isotopy for links in a finite-dimensional normed space: isotopic
links have the same count, for suitable base points. -/
theorem IsotopicB.exists_homCount_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {L L' : Link 𝓘(ℝ, F) F n} (h : L.IsotopicB L') (x : ↥(L.carrierᶜ))
    (G : Type*) [Group G] : ∃ y : ↥(L'.carrierᶜ), L.homCount x G = L'.homCount y G := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_image_carrier
  obtain ⟨y, -, hy⟩ := homCount_eq_of_homeomorph L L' φ hφ x G
  exact ⟨y, hy⟩

/-- There is one homomorphism to a group with one element. -/
theorem homCount_of_subsingleton (L : Link I M n) (x : ↥(L.carrierᶜ)) (G : Type*) [Group G]
    [Subsingleton G] : L.homCount x G = 1 :=
  have : Subsingleton (FundamentalGroup ↥(L.carrierᶜ) x →* G) :=
    ⟨fun _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
  Nat.card_of_subsingleton (1 : FundamentalGroup ↥(L.carrierᶜ) x →* G)

/-! ### Knots of the 3-sphere and finite groups -/

/-- The count is `0` exactly when there are infinitely many homomorphisms. -/
theorem homCount_eq_zero_iff (L : Link I M n) (x : ↥(L.carrierᶜ)) (G : Type*) [Group G] :
    L.homCount x G = 0 ↔ Infinite (FundamentalGroup ↥(L.carrierᶜ) x →* G) := by
  have h : Nonempty (FundamentalGroup ↥(L.carrierᶜ) x →* G) := ⟨1⟩
  rw [homCount, Nat.card_eq_zero, or_iff_right (not_isEmpty_iff.2 h)]

end General

/-- The unknot of the 3-sphere has as many homomorphisms to `G` as `G` has elements: its group is
infinite cyclic. -/
theorem homCount_unknot_toSphere (x : ↥(unknot.toSphere.carrierᶜ)) (G : Type*) [Group G] :
    unknot.toSphere.homCount x G = Nat.card G :=
  card_unknotGroup_monoidHom x G

/-- The group of the unknot has six homomorphisms to the symmetric group on three letters. -/
theorem homCount_unknot_toSphere_perm (x : ↥(unknot.toSphere.carrierᶜ)) :
    unknot.toSphere.homCount x (Equiv.Perm (Fin 3)) = 6 := by
  rw [homCount_unknot_toSphere, Nat.card_eq_fintype_card, Fintype.card_perm]
  rfl

/-- The group of the unknot has ten homomorphisms to the dihedral group of order ten. -/
theorem homCount_unknot_toSphere_dihedral (x : ↥(unknot.toSphere.carrierᶜ)) :
    unknot.toSphere.homCount x (DihedralGroup 5) = 10 := by
  rw [homCount_unknot_toSphere, DihedralGroup.nat_card]

/-- The complement of the unknot of the 3-sphere has a point, so the count of the unknot is the
count at some base point. -/
theorem exists_homCount_unknot_toSphere (G : Type*) [Group G] :
    ∃ x : ↥(unknot.toSphere.carrierᶜ), unknot.toSphere.homCount x G = Nat.card G := by
  obtain ⟨x, hx⟩ := exists_notMem_carrier_unknot_toSphere
  exact ⟨⟨x, hx⟩, homCount_unknot_toSphere _ G⟩

/-- A link without components in the 3-sphere has one homomorphism to every group, at every base
point: the 3-sphere is simply connected. -/
theorem homCount_of_isEmpty (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0)
    (x : ↥(L.carrierᶜ)) (G : Type*) [Group G] : L.homCount x G = 1 := by
  have hc : L.carrierᶜ = Set.univ := by
    rw [Set.compl_univ_iff]
    ext y
    simp [carrier]
  have h1 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let f : ↥(L.carrierᶜ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Homeomorph.setCongr hc).trans (Homeomorph.Set.univ _)
  have h2 : Subsingleton (FundamentalGroup ↥(L.carrierᶜ) x) :=
    (FundamentalGroup.mulEquivOfHomotopyEquiv f.toHomotopyEquiv x).toEquiv.subsingleton
  have h3 : Subsingleton (FundamentalGroup ↥(L.carrierᶜ) x →* G) :=
    ⟨fun φ ψ => MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one]⟩
  exact Nat.card_of_subsingleton (1 : FundamentalGroup ↥(L.carrierᶜ) x →* G)

/-! ### Fox colourings of the unknot -/

/-- For every diagram without crossings of the unknot of the 3-sphere, the number of homomorphisms
from the group of the unknot to the dihedral group of order `2 * p` is the number of Fox
colourings of the diagram modulo `p` plus `p`: both sides are `2 * p`. -/
theorem homCount_unknot_toSphere_dihedral_eq_numFoxColourings_add
    (x : ↥(unknot.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o unknot.toSphere) (h0 : P.numCrossings = 0) (p : ℕ) :
    unknot.toSphere.homCount x (DihedralGroup p) = P.numFoxColourings p + p := by
  have h1 : P.loops = 1 := by
    rw [← Diagram.PD.numComponents_of_numCrossings_eq_zero P h0]
    exact hP.numComponents_eq
  rw [homCount_unknot_toSphere, DihedralGroup.nat_card,
    Diagram.PD.numFoxColourings_of_numCrossings_eq_zero P h0, h1, pow_one, two_mul]

/-- For every diagram without crossings of the unknot of the 3-sphere, the number of homomorphisms
from the group of the unknot to the symmetric group on three letters is the number of Fox
colourings of the diagram modulo `3` plus `3`. -/
theorem homCount_unknot_toSphere_perm_eq_numFoxColourings_add
    (x : ↥(unknot.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o unknot.toSphere) (h0 : P.numCrossings = 0) :
    unknot.toSphere.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 := by
  have h1 : P.loops = 1 := by
    rw [← Diagram.PD.numComponents_of_numCrossings_eq_zero P h0]
    exact hP.numComponents_eq
  rw [homCount_unknot_toSphere_perm, Diagram.PD.numFoxColourings_of_numCrossings_eq_zero P h0, h1,
    pow_one]

/-- The unknot of the 3-sphere has a diagram for which the two counts are related as for every
knot: six homomorphisms to the symmetric group on three letters against three colourings modulo
`3`, ten homomorphisms to the dihedral group of order ten against five colourings modulo `5`. -/
theorem exists_isDiagramOfSphere_unknot_homCount (x : ↥(unknot.toSphere.carrierᶜ)) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o unknot.toSphere ∧
      unknot.toSphere.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
      unknot.toSphere.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5 :=
  have h := Diagram.PD.PresentsSanity.isDiagramOfSphere_unknot
    (Diagram.Example.unlinkOrientation 1 fun _ => true)
  ⟨_, _, h, homCount_unknot_toSphere_perm_eq_numFoxColourings_add x _ _ h rfl,
    homCount_unknot_toSphere_dihedral_eq_numFoxColourings_add x _ _ h rfl 5⟩

/-- The unknot of the 3-sphere has infinitely many homomorphisms to an infinite group, and the
count is `0`: the source takes the group finite. -/
theorem homCount_unknot_toSphere_of_infinite (x : ↥(unknot.toSphere.carrierᶜ)) (G : Type*)
    [Group G] [Infinite G] : unknot.toSphere.homCount x G = 0 := by
  rw [homCount_unknot_toSphere, Nat.card_eq_zero_of_infinite]

/-- For a knot of the 3-sphere the count does not depend on the base point: the complement of the
knot is path-connected. -/
theorem homCount_eq_of_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x y : ↥(K.carrierᶜ)) (G : Type*) [Group G] : K.homCount x G = K.homCount y G :=
  have : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  homCount_eq_of_joined K (PathConnectedSpace.joined x y) G

/-- For a knot of the 3-sphere and a finite group the homomorphisms are finitely many and the
count is positive: the group of the knot is finitely generated.  The value `0` does not occur for
the knots and the groups of the source. -/
theorem homCount_pos_of_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] : 0 < K.homCount x G := by
  have h : Finite (FundamentalGroup ↥(K.carrierᶜ) x →* G) :=
    finite_monoidHom_fundamentalGroup_complement_knot K x G
  by_contra hcon
  exact not_finite_iff_infinite.2 ((homCount_eq_zero_iff K x G).1 (Nat.eq_zero_of_not_pos hcon)) h

/-- A finite commutative group `G` does not see more of a knot of the 3-sphere than of the
unknot: the count is at most the number of elements of `G`, since a homomorphism to `G` is
determined by the image of a meridian. -/
theorem homCount_le_card_of_commGroup (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [CommGroup G] [Finite G] : K.homCount x G ≤ Nat.card G :=
  card_monoidHom_fundamentalGroup_complement_knot_le K x G

/-! ### Isotopy in the 3-sphere, torus knots and the trefoil -/

open scoped EuclideanSpace in
/-- The count is an invariant of isotopy for links in the 3-sphere: isotopic links have the same
count, for suitable base points. -/
theorem IsotopicB.exists_homCount_eq_sphere {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    (x : ↥(L.carrierᶜ)) (G : Type*) [Group G] :
    ∃ y : ↥(L'.carrierᶜ), L.homCount x G = L'.homCount y G := by
  obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
  obtain ⟨y, -, hy⟩ := homCount_eq_of_homeomorph L L' φ hφ x G
  exact ⟨y, hy⟩

/-- The group of the torus knot `T(p, q)` is generated by two elements `a` and `b` with the one
relation `a ^ p = b ^ q`, so its homomorphisms to `G` are counted by the pairs `(a, b)` of
elements of `G` with `a ^ p = b ^ q`, at every base point. -/
theorem homCount_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (x : ↥((torusKnot p q h).carrierᶜ))
    (G : Type*) [Group G] :
    (torusKnot p q h).homCount x G = Nat.card {g : G × G // g.1 ^ p = g.2 ^ q} :=
  card_monoidHom_fundamentalGroup_complement_torusKnot p q h x G

/-- A commutative group does not tell a torus knot from the unknot: the count is the number of
elements of the group, as for the unknot. -/
theorem homCount_torusKnot_of_commGroup (p q : ℤ) (h : Int.gcd p q = 1)
    (x : ↥((torusKnot p q h).carrierᶜ)) (G : Type*) [CommGroup G] :
    (torusKnot p q h).homCount x G = Nat.card G := by
  rw [homCount_torusKnot, Nat.card_zpow_eq_zpow_of_isCoprime (Int.isCoprime_iff_gcd_eq_one.2 h)]

/-- The torus knot `T(p, 1)`, an unknot, has as many homomorphisms to `G` as `G` has elements. -/
theorem homCount_torusKnot_one (p : ℤ) (h : Int.gcd p 1 = 1)
    (x : ↥((torusKnot p 1 h).carrierᶜ)) (G : Type*) [Group G] :
    (torusKnot p 1 h).homCount x G = Nat.card G := by
  rw [homCount_torusKnot]
  exact Nat.card_congr ⟨fun g => g.1.1, fun a => ⟨(a, a ^ p), (zpow_one _).symm⟩,
    fun g => Subtype.ext (Prod.ext rfl (g.2.trans (zpow_one _))), fun _ => rfl⟩

/-- The group of the left-handed trefoil of the 3-sphere has twelve homomorphisms to the symmetric
group on three letters, at every base point. -/
theorem homCount_leftTrefoil_toSphere_perm (x : ↥(leftTrefoil.toSphere.carrierᶜ)) :
    leftTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) = 12 := by
  obtain ⟨y, hy⟩ := (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot
    (by decide)).exists_homCount_eq_sphere x (Equiv.Perm (Fin 3))
  rw [hy, homCount_torusKnot, Nat.card_perm_three_zpow_eq_zpow]

/-- The group of the left-handed trefoil of the 3-sphere has ten homomorphisms to the dihedral
group of order ten, at every base point. -/
theorem homCount_leftTrefoil_toSphere_dihedral (x : ↥(leftTrefoil.toSphere.carrierᶜ)) :
    leftTrefoil.toSphere.homCount x (DihedralGroup 5) = 10 := by
  obtain ⟨y, hy⟩ := (TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot
    (by decide)).exists_homCount_eq_sphere x (DihedralGroup 5)
  rw [hy, homCount_torusKnot, Nat.card_dihedralGroup_five_zpow_eq_zpow]

/-- The group of the right-handed trefoil of the 3-sphere has twelve homomorphisms to the
symmetric group on three letters and ten to the dihedral group of order ten, as for its mirror
image. -/
theorem homCount_rightTrefoil_toSphere (x : ↥(rightTrefoil.toSphere.carrierᶜ)) :
    rightTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) = 12 ∧
      rightTrefoil.toSphere.homCount x (DihedralGroup 5) = 10 := by
  obtain ⟨y, hy⟩ := (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
    (by decide)).exists_homCount_eq_sphere x (Equiv.Perm (Fin 3))
  obtain ⟨z, hz⟩ := (TrefoilTorus.rightTrefoil_toSphere_isotopic_torusKnot
    (by decide)).exists_homCount_eq_sphere x (DihedralGroup 5)
  rw [hy, hz, homCount_torusKnot, homCount_torusKnot, Nat.card_perm_three_zpow_eq_zpow',
    Nat.card_dihedralGroup_five_zpow_eq_zpow']
  exact ⟨rfl, rfl⟩

/-- The standard diagram of the left-handed trefoil: the number of homomorphisms from the group
of the trefoil to the symmetric group on three letters is the number of Fox colourings of the
diagram modulo `3` plus `3`, that is `12 = 9 + 3`, and the number of homomorphisms to the dihedral
group of order ten is the number of Fox colourings modulo `5` plus `5`, that is `10 = 5 + 5`. -/
theorem homCount_leftTrefoil_toSphere_eq_numFoxColourings_add
    (x : ↥(leftTrefoil.toSphere.carrierᶜ)) :
    Diagram.Example.trefoilLeft.IsDiagramOfSphere (Diagram.Example.trefoilCodeOrientation true)
        leftTrefoil.toSphere ∧
      leftTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) =
        Diagram.Example.trefoilLeft.numFoxColourings 3 + 3 ∧
      leftTrefoil.toSphere.homCount x (DihedralGroup 5) =
        Diagram.Example.trefoilLeft.numFoxColourings 5 + 5 := by
  refine ⟨Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil, ?_, ?_⟩
  · rw [homCount_leftTrefoil_toSphere_perm,
      Diagram.PD.numFoxColourings_trefoilLeft_three]
  · rw [homCount_leftTrefoil_toSphere_dihedral,
      Diagram.PD.numFoxColourings_trefoilLeft_five]

/-! ### All diagrams of one knot -/

/-- The relation between the number of homomorphisms to a group and the number of Fox colourings
does not depend on the diagram: if it holds for one diagram of a knot of the 3-sphere, it holds
for every diagram of the knot, as all diagrams of one knot have the same number of Fox
colourings by Reidemeister's theorem. -/
theorem homCount_eq_numFoxColourings_add_of_isDiagramOfSphere
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (x : ↥(K.carrierᶜ))
    {P P' : Diagram.PD} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K) (G : Type*) [Group G]
    (p : ℕ) (h : K.homCount x G = P.numFoxColourings p + p) :
    K.homCount x G = P'.numFoxColourings p + p := by
  rw [h, Diagram.PD.numFoxColourings_eq_of_isDiagramOfSphere hP hP' (Equivalent.refl K) p]

/-- Every diagram of the left-handed trefoil of the 3-sphere, with any number of crossings: the
number of homomorphisms from the group of the trefoil to the symmetric group on three letters is
the number of Fox colourings of the diagram modulo `3` plus `3`, and the number of homomorphisms
to the dihedral group of order ten is the number of Fox colourings modulo `5` plus `5`. -/
theorem homCount_leftTrefoil_toSphere_eq_numFoxColourings_add_of_isDiagramOfSphere
    (x : ↥(leftTrefoil.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o leftTrefoil.toSphere) :
    leftTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
      leftTrefoil.toSphere.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5 := by
  obtain ⟨h0, h3, h5⟩ := homCount_leftTrefoil_toSphere_eq_numFoxColourings_add x
  exact ⟨homCount_eq_numFoxColourings_add_of_isDiagramOfSphere x h0 hP _ 3 h3,
    homCount_eq_numFoxColourings_add_of_isDiagramOfSphere x h0 hP _ 5 h5⟩

/-- Every diagram of the unknot of the 3-sphere, with any number of crossings: the number of
homomorphisms from the group of the unknot to the symmetric group on three letters is the number
of Fox colourings of the diagram modulo `3` plus `3`, and the number of homomorphisms to the
dihedral group of order `2 * p` is the number of Fox colourings modulo `p` plus `p`. -/
theorem homCount_unknot_toSphere_eq_numFoxColourings_add_of_isDiagramOfSphere
    (x : ↥(unknot.toSphere.carrierᶜ)) (P : Diagram.PD) (o : P.Orientation)
    (hP : P.IsDiagramOfSphere o unknot.toSphere) :
    unknot.toSphere.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
      ∀ p : ℕ, unknot.toSphere.homCount x (DihedralGroup p) = P.numFoxColourings p + p := by
  have h := Diagram.PD.PresentsSanity.isDiagramOfSphere_unknot
    (Diagram.Example.unlinkOrientation 1 fun _ => true)
  exact ⟨homCount_eq_numFoxColourings_add_of_isDiagramOfSphere x h hP _ 3
      (homCount_unknot_toSphere_perm_eq_numFoxColourings_add x _ _ h rfl),
    fun p => homCount_eq_numFoxColourings_add_of_isDiagramOfSphere x h hP _ p
      (homCount_unknot_toSphere_dihedral_eq_numFoxColourings_add x _ _ h rfl p)⟩

open scoped EuclideanSpace in
/-- The count tells the trefoil from the unknot: at all base points the groups of the two knots
have twelve and six homomorphisms to the symmetric group on three letters, and so the two knots
of the 3-sphere are not isotopic. -/
theorem homCount_leftTrefoil_toSphere_ne_unknot_toSphere :
    (∀ (x : ↥(leftTrefoil.toSphere.carrierᶜ)) (y : ↥(unknot.toSphere.carrierᶜ)),
      leftTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) ≠
        unknot.toSphere.homCount y (Equiv.Perm (Fin 3))) ∧
      ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere := by
  have hne : ∀ (x : ↥(leftTrefoil.toSphere.carrierᶜ)) (y : ↥(unknot.toSphere.carrierᶜ)),
      leftTrefoil.toSphere.homCount x (Equiv.Perm (Fin 3)) ≠
        unknot.toSphere.homCount y (Equiv.Perm (Fin 3)) := by
    intro x y
    rw [homCount_leftTrefoil_toSphere_perm, homCount_unknot_toSphere_perm]
    decide
  refine ⟨hne, fun h => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∉ leftTrefoil.toSphere.carrier := by
    obtain ⟨φ, hφ⟩ := h.coarseEquivalent_carrier_sphere
    obtain ⟨y, hy⟩ := exists_notMem_carrier_unknot_toSphere
    refine ⟨φ.symm y, fun hmem => hy ?_⟩
    rw [← hφ]
    exact ⟨φ.symm y, hmem, φ.apply_symm_apply y⟩
  obtain ⟨y, hy⟩ := h.exists_homCount_eq_sphere ⟨x, hx⟩ (Equiv.Perm (Fin 3))
  exact hne _ _ hy


/-! ### Commutative groups, three-space and connected sums -/

/-- A finite group `G` has at least as many homomorphisms from the group of a knot of the
3-sphere as it has elements, the count of the unknot: the group of the knot maps onto the
integers. -/
theorem card_le_homCount_of_knot (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] : Nat.card G ≤ K.homCount x G := by
  obtain ⟨ψ, hψ⟩ := exists_surjective_fundamentalGroup_complement K x
  obtain ⟨c, hc⟩ := hψ (Multiplicative.ofAdd 1)
  have hfin : Finite (FundamentalGroup ↥(K.carrierᶜ) x →* G) :=
    finite_monoidHom_fundamentalGroup_complement_knot K x G
  refine Nat.card_le_card_of_injective (fun g : G => (zpowersHom G g).comp ψ) fun g g' hgg' => ?_
  have h3 : (zpowersHom G g).comp ψ c = (zpowersHom G g').comp ψ c := DFunLike.congr_fun hgg' c
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hc, zpowersHom_apply, zpowersHom_apply,
    toAdd_ofAdd, zpow_one, zpow_one] at h3
  exact h3

/-- For a finite commutative group `G` the count is the same for all knots of the 3-sphere: it
is the number of elements of `G`. -/
theorem homCount_eq_card_of_commGroup (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [CommGroup G] [Finite G] : K.homCount x G = Nat.card G :=
  le_antisymm (homCount_le_card_of_commGroup K x G) (card_le_homCount_of_knot K x G)

/-- A knot of three-space and the same knot in the 3-sphere have the same count, at all base
points. -/
theorem homCount_toSphere_eq_homCount
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(K.carrierᶜ)) (y : ↥(K.toSphere.carrierᶜ)) (G : Type*) [Group G] :
    K.toSphere.homCount y G = K.homCount x G :=
  homCount_toSphere K x y G

/-- The count is an invariant of knots of three-space: isotopic knots have the same count, at
all base points. -/
theorem homCount_eq_of_isotopic
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') (x : ↥(K.carrierᶜ)) (x' : ↥(K'.carrierᶜ)) (G : Type*) [Group G] :
    K.homCount x G = K'.homCount x' G :=
  h.homCount_eq x x' G

/-- The count of a connected sum, for the symmetric group on three letters: if the knot `K` is a
connected sum of the knots `K₁` and `K₂`, the numbers `h`, `h₁`, `h₂` of homomorphisms from the
groups of the three knots of the 3-sphere satisfy `3 (h - 3) = (h₁ - 3) (h₂ - 3)`, written here
without subtraction: the number of Fox colourings modulo `3`, divided by `3`, is multiplicative. -/
theorem homCount_toSphere_perm_of_isConnectedSum
    {K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K) (x₁ : ↥(K₁.toSphere.carrierᶜ)) (x₂ : ↥(K₂.toSphere.carrierᶜ))
    (x : ↥(K.toSphere.carrierᶜ)) :
    3 * K.toSphere.homCount x (Equiv.Perm (Fin 3)) +
        3 * K₁.toSphere.homCount x₁ (Equiv.Perm (Fin 3)) +
        3 * K₂.toSphere.homCount x₂ (Equiv.Perm (Fin 3)) =
      K₁.toSphere.homCount x₁ (Equiv.Perm (Fin 3)) *
        K₂.toSphere.homCount x₂ (Equiv.Perm (Fin 3)) + 18 := by
  have := pathConnectedSpace_compl_carrier K₁
  have := pathConnectedSpace_compl_carrier K₂
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨y₁⟩ : Nonempty ↥(K₁.carrierᶜ) := inferInstance
  obtain ⟨y₂⟩ : Nonempty ↥(K₂.carrierᶜ) := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  rw [homCount_toSphere K₁ y₁ x₁, homCount_toSphere K₂ y₂ x₂, homCount_toSphere K y x]
  exact h.homCount_perm_three y₁ y₂ y

/-- The granny knot and the square knot: connected sums of two trefoils exist, with equal or
with opposite handedness, and in the 3-sphere the group of each of them has thirty homomorphisms
to the symmetric group on three letters, against twelve for a trefoil and six for the unknot. -/
theorem homCount_toSphere_perm_of_isConnectedSum_trefoils :
    (∃ K, IsConnectedSum leftTrefoil leftTrefoil K) ∧
      (∃ K, IsConnectedSum leftTrefoil rightTrefoil K) ∧
      ∀ K₁ K₂ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsConnectedSum K₁ K₂ K → K₁ = leftTrefoil ∨ K₁ = rightTrefoil →
        K₂ = leftTrefoil ∨ K₂ = rightTrefoil → ∀ x : ↥(K.toSphere.carrierᶜ),
          K.toSphere.homCount x (Equiv.Perm (Fin 3)) = 30 := by
  refine ⟨exists_isConnectedSum _ _, exists_isConnectedSum _ _, fun K₁ K₂ K h h₁ h₂ x => ?_⟩
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨y⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  rw [homCount_toSphere K y x]
  exact h.homCount_perm_three_of_trefoils h₁ h₂ y

end Link

end Knot
