/-
Tests for primitive curves on handlebodies and doubly primitive knots.
-/
import Canon.GroupTheory.PrimitiveElement.Sanity
import Canon.Knot.DoublyPrimitive
import Canon.Knot.ConnectedSum.Witnesses.TrefoilSums
import Canon.Lemmas.Kirby.TrefoilSphere
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Knot.DoublyPrimitiveTorusKnot
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SurfaceKnotRank
import Canon.Lemmas.Knot.TorusKnotCliffordAngles
import Canon.Lemmas.Knot.TorusKnotSwap
import Canon.Lemmas.Manifold3.TunnelOneCurve

/-!
# Tests for `Manifold3.IsPrimitiveCurve` and `Knot.IsDoublyPrimitive`

* On the two solid tori of the Clifford splitting, where a primitive curve is one that winds once
  around the solid torus in one of the two directions, the torus knot `T(p, q)` is primitive in
  the lower one exactly for `p = ±1` and in the upper one exactly for `q = ±1`.  So `T(1, 1)` is
  primitive in both, `T(2, 3)` in neither, `T(2, 1)` in one only, and the meridian `T(0, 1)` is
  not primitive in the solid torus it bounds a disc in.
* A primitive curve is not null-homotopic in its handlebody.
* On the splitting of genus two given by a great circle with one tunnel, the circle
  `(sin t, -cos t, cos t, sin t) / √2` is primitive in both handlebodies, so it is doubly
  primitive.
* The trefoil `T(2, 3)`, which is knotted and primitive in neither side of the splitting of genus
  one on whose surface it lies, is doubly primitive on a surface of genus two.
* A connected sum of eight trefoils is not doubly primitive: its group has more homomorphisms
  to the symmetric group on three letters than that of any knot on a surface of genus two.
* A doubly primitive knot is isotopic to a curve on a Heegaard surface of genus two, and being
  doubly primitive does not depend on the orientation or the isotopy class of the knot.
-/

namespace Knot.DoublyPrimitiveSanity

open scoped Manifold ContDiff unitInterval Real
open Manifold3 Casson.CliffordSplitting IsFreeGroup IsFreeGroup.IsPrimitiveElementSanity
  Multiplicative

/-- The unit sphere of four-dimensional Euclidean space. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {p q : ℤ} (h : Int.gcd p q = 1)

/-- A loop whose angle is `s ↦ m (2πs)` has winding number `m`, so it is primitive in a space
where the winding number is bijective exactly for `m = ±1`. -/
theorem isPrimitiveElement_iff_of_angle {X : Type} [TopologicalSpace X] (r : C(X, Circle))
    {x : X} (γ : Path x x) (hr : Function.Bijective (winding r x)) (m : ℤ)
    (hγ : ∀ s : I, r (γ s) = Circle.exp (m * (2 * π * s))) :
    IsPrimitiveElement (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ↔
      m = 1 ∨ m = -1 := by
  have hw : winding r x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = ofAdd m := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map r.continuous)
      ⟨fun s => m * (2 * π * s), by fun_prop⟩ (fun s => ?_) m).2 (by simp)
    exact (hγ s).symm
  rw [← isPrimitiveElement_map_iff (MulEquiv.ofBijective (winding r x) hr)]
  change IsPrimitiveElement (winding r x _) ↔ _
  rw [hw, isPrimitiveElement_ofAdd_iff]

/-- **`T(p, q)` is primitive in the lower solid torus exactly when `p = ±1`.** -/
theorem isPrimitiveCurve_lower_iff :
    IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot p q h) ↔ p = 1 ∨ p = -1 := by
  have key := fun hk => isPrimitiveElement_iff_of_angle cliffordLowerAngle
    (curveLoop cliffordLowerSide (Knot.torusKnot p q h) hk) (bijective_winding_lower _) p
    fun s => lowerAngle_torusKnot h _
  exact ⟨fun ⟨hk, H⟩ => (key hk).1 H, fun H => ⟨torusKnot_mem_lower h, (key _).2 H⟩⟩

/-- **`T(p, q)` is primitive in the upper solid torus exactly when `q = ±1`.** -/
theorem isPrimitiveCurve_upper_iff :
    IsPrimitiveCurve cliffordUpperSide (Knot.torusKnot p q h) ↔ q = 1 ∨ q = -1 := by
  have key := fun hk => isPrimitiveElement_iff_of_angle upperAngle
    (curveLoop cliffordUpperSide (Knot.torusKnot p q h) hk) (bijective_winding_upper _) q
    fun s => upperAngle_torusKnot h _
  exact ⟨fun ⟨hk, H⟩ => (key hk).1 H, fun H => ⟨torusKnot_mem_upper h, (key _).2 H⟩⟩

/-- The circle `T(1, 1)` is primitive in both solid tori. -/
theorem isPrimitiveCurve_one_one :
    IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot 1 1 (by decide)) ∧
      IsPrimitiveCurve cliffordUpperSide (Knot.torusKnot 1 1 (by decide)) :=
  ⟨(isPrimitiveCurve_lower_iff _).2 (Or.inl rfl), (isPrimitiveCurve_upper_iff _).2 (Or.inl rfl)⟩

/-- The circle `T(-1, 1)`, which winds in the negative direction, is primitive as well. -/
theorem isPrimitiveCurve_neg_one :
    IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot (-1) 1 (by decide)) :=
  (isPrimitiveCurve_lower_iff _).2 (Or.inr rfl)

/-- The curve `T(2, 1)` winds twice around the lower solid torus and once around the upper one: it
is primitive in the second only. -/
theorem isPrimitiveCurve_two_one :
    ¬ IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot 2 1 (by decide)) ∧
      IsPrimitiveCurve cliffordUpperSide (Knot.torusKnot 2 1 (by decide)) :=
  ⟨by rw [isPrimitiveCurve_lower_iff]; decide, (isPrimitiveCurve_upper_iff _).2 (Or.inl rfl)⟩

/-- The trefoil on the Clifford torus is primitive in neither solid torus. -/
theorem not_isPrimitiveCurve_two_three :
    ¬ IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot 2 3 (by decide)) ∧
      ¬ IsPrimitiveCurve cliffordUpperSide (Knot.torusKnot 2 3 (by decide)) :=
  ⟨by rw [isPrimitiveCurve_lower_iff]; decide, by rw [isPrimitiveCurve_upper_iff]; decide⟩

/-- The meridian `T(0, 1)` is not primitive. -/
theorem not_isPrimitiveCurve_meridian :
    ¬ IsPrimitiveCurve cliffordLowerSide (Knot.torusKnot 0 1 (by decide)) := by
  rw [isPrimitiveCurve_lower_iff]
  decide

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A primitive curve lies in its handlebody and is not null-homotopic in it. -/
theorem not_nullhomotopic {H : Set M} {k : Knot.Link (𝓡 3) M 1} (hp : IsPrimitiveCurve H k) :
    ∃ hk : ∀ t, k 0 t ∈ H, ¬ (curveLoop H k hk).Homotopic (Path.refl _) := by
  obtain ⟨hk, hp⟩ := hp
  refine ⟨hk, fun hh => not_isPrimitiveElement_one (G := FundamentalGroup H ⟨k 0 0, hk 0⟩) ?_⟩
  rw [Path.Homotopic.Quotient.eq.2 hh] at hp
  exact hp

/-- A doubly primitive knot is, up to isotopy and reversal, a curve on a Heegaard surface of
genus two. -/
theorem exists_surface {K : Link (𝓡 3) S3 1} (hK : IsDoublyPrimitive K) :
    ∃ (S : Set S3) (k : Link (𝓡 3) S3 1), IsHeegaardSurface 2 S ∧ K.UnorientedEquivalent k ∧
      ∀ t, k 0 t ∈ S := by
  obtain ⟨H₁, H₂, k, hH, hk, ⟨h₁, -⟩, h₂, -⟩ := hK
  exact ⟨H₁ ∩ H₂, k, ⟨H₁, H₂, hH, rfl⟩, hk, fun t => ⟨h₁ t, h₂ t⟩⟩

/-- Being doubly primitive is a property of the unoriented isotopy class. -/
theorem isDoublyPrimitive_congr {K K' : Link (𝓡 3) S3 1} (hKK : K.UnorientedEquivalent K') :
    IsDoublyPrimitive K ↔ IsDoublyPrimitive K' := by
  constructor
  · rintro ⟨H₁, H₂, k, hH, hk, h⟩
    exact ⟨H₁, H₂, k, hH, hKK.symm.trans hk, h⟩
  · rintro ⟨H₁, H₂, k, hH, hk, h⟩
    exact ⟨H₁, H₂, k, hH, hKK.trans hk, h⟩

/-- A knot and its reverse are doubly primitive together. -/
theorem isDoublyPrimitive_reverse {K : Link (𝓡 3) S3 1} :
    IsDoublyPrimitive K.reverse ↔ IsDoublyPrimitive K :=
  (isDoublyPrimitive_congr (Link.unorientedEquivalent_reverse K)).symm

/-- A curve that is primitive in both pieces of a genus-two splitting is doubly primitive. -/
theorem isDoublyPrimitive_of_curve {H₁ H₂ : Set S3} {k : Link (𝓡 3) S3 1}
    (hH : IsSmoothHeegaardSplitting 2 H₁ H₂) (h₁ : IsPrimitiveCurve H₁ k)
    (h₂ : IsPrimitiveCurve H₂ k) : IsDoublyPrimitive k.reverse :=
  ⟨H₁, H₂, k, hH, (Link.unorientedEquivalent_reverse k).symm, h₁, h₂⟩

/-- The circle on the surface of genus two is primitive in the first handlebody. -/
theorem isPrimitiveCurve_circle_one :
    IsPrimitiveCurve TunnelOne.sideOne TunnelOne.circleKnot :=
  ⟨fun t => (TunnelOne.circleKnot_mem t).1, TunnelOne.isPrimitiveElement_circleLoop_one⟩

/-- The circle on the surface of genus two is primitive in the second handlebody. -/
theorem isPrimitiveCurve_circle_two :
    IsPrimitiveCurve TunnelOne.sideTwo TunnelOne.circleKnot :=
  ⟨fun t => (TunnelOne.circleKnot_mem t).2, TunnelOne.isPrimitiveElement_circleLoop_two⟩

/-- **The circle is doubly primitive**: the two handlebodies split the sphere with genus two and
the circle is primitive in both. -/
theorem isDoublyPrimitive_circle : IsDoublyPrimitive TunnelOne.circleKnot :=
  ⟨TunnelOne.sideOne, TunnelOne.sideTwo, TunnelOne.circleKnot,
    TunnelOne.isSmoothHeegaardSplitting_sides, Link.UnorientedEquivalent.refl _,
    isPrimitiveCurve_circle_one, isPrimitiveCurve_circle_two⟩

/-- **The trefoil is doubly primitive**, with a surface of genus two: on the torus of the Clifford
splitting it is primitive on neither side. -/
theorem isDoublyPrimitive_trefoil :
    IsDoublyPrimitive (torusKnot 2 3 (by decide)) ∧
      ¬ IsPrimitiveCurve cliffordLowerSide (torusKnot 2 3 (by decide)) ∧
      ¬ IsPrimitiveCurve cliffordUpperSide (torusKnot 2 3 (by decide)) :=
  ⟨isDoublyPrimitive_torusKnot_two_three, not_isPrimitiveCurve_two_three.1,
    not_isPrimitiveCurve_two_three.2⟩

/-- The trefoil is knotted: no homeomorphism of the sphere carries it onto a great circle. -/
theorem not_exists_homeomorph_trefoil_greatCircle :
    ¬ ∃ ψ : S3 ≃ₜ S3, ψ '' (torusKnot 2 3 (by decide)).carrier = Sphere3.greatCircle := by
  rintro ⟨ψ, hψ⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ :=
    (torusKnot_isotopic_swap 3 2 (by decide) (by decide)).coarseEquivalent_carrier_sphere
  refine Kirby.not_exists_homeomorph_image_range_torusKnot_three_two (by decide) ⟨φ.trans ψ, ?_⟩
  rw [show ⇑(φ.trans ψ) = ψ ∘ φ from rfl, Set.image_comp, ← hψ, ← hφ]
  congr 2
  exact ((Set.Subset.antisymm (Set.iUnion_subset fun i : Fin 1 => by rw [Subsingleton.elim i 0])
    (Set.subset_iUnion_of_subset 0 subset_rfl)) : (torusKnot 3 2 (by decide)).carrier = _).symm

/-- **A sum of eight trefoils is not doubly primitive**: on a surface of genus two it would have at
most `6 ^ 5` homomorphisms from its group to the symmetric group on three letters, and it has
`3 ^ 9 + 3`. -/
theorem not_isDoublyPrimitive_trefoilSum
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : IsIteratedConnectedSum (List.replicate 8 leftTrefoil) K) :
    ¬ IsDoublyPrimitive K.toSphere := by
  rintro ⟨H₁, H₂, k, hH, ⟨e, ε, hiso⟩, ⟨hk₁, -⟩, ⟨hk₂, -⟩⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨φ, hφ⟩ := hiso.coarseEquivalent_carrier_sphere
  rw [Link.carrier_reorient, Link.carrier_reindex] at hφ
  have : PathConnectedSpace ↥(k.carrierᶜ) := Link.pathConnectedSpace_complement_knot k
  have : PathConnectedSpace ↥(K.toSphere.carrierᶜ) :=
    Link.pathConnectedSpace_complement_knot K.toSphere
  have := pathConnectedSpace_compl_carrier K
  obtain ⟨x⟩ : Nonempty ↥(K.carrierᶜ) := inferInstance
  obtain ⟨y⟩ : Nonempty ↥(K.toSphere.carrierᶜ) := inferInstance
  obtain ⟨z⟩ : Nonempty ↥(k.carrierᶜ) := inferInstance
  have hle := Link.homCount_perm_three_le_of_mem_surface hH k hk₁ hk₂ z
  rw [← Link.homCount_eq_of_image_carrier_eq _ _ φ hφ y z, Link.homCount_toSphere K x y,
    hK.homCount_perm_three_of_trefoils (fun P hP => Or.inl (List.eq_of_mem_replicate hP)) x,
    List.length_replicate] at hle
  norm_num at hle

/-- Some knot of the 3-sphere is not doubly primitive. -/
theorem exists_not_isDoublyPrimitive : ∃ K : Link (𝓡 3) S3 1, ¬ IsDoublyPrimitive K := by
  obtain ⟨K, hK⟩ := exists_isIteratedConnectedSum (List.replicate 8 leftTrefoil)
  exact ⟨K.toSphere, not_isDoublyPrimitive_trefoilSum K hK⟩

end Knot.DoublyPrimitiveSanity
