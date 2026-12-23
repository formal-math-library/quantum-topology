import Canon.Lemmas.Cluster.SeedTorusAMutationIso
import Canon.Lemmas.Cluster.SeedTorusMutationMap
import Canon.Lemmas.Cluster.SeedTorusXMutationIso
import Canon.Lemmas.Cluster.TorusGluingUnique

/-!
# Schemes glued from copies of the torus along positive coordinate changes

A family of rational functions on the split torus `(G_m)^I` is a positive system of coordinates
when it is the pullback of the coordinates along a positive birational automorphism of the
torus.  The coordinates are one, and the mutation formulas of seed `X`-tori and of seed
`A`-tori carry positive systems of coordinates to positive systems of coordinates.  For
positive systems of coordinates `c v`, one for each element of a set `V`, with the coordinates
themselves at the root, the scheme glued from copies of the torus along the birational maps
with the coordinates `c` exists, and it is unique up to a unique isomorphism that respects the
charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I] {V : Type}

/-- A family `y` of rational functions on the torus `(G_m)^I` is a positive system of
coordinates: it is the pullback of the coordinates along a positive birational automorphism of
the torus. -/
def IsPositiveCoordinates (y : I → (torus I).functionField) : Prop :=
  ∃ P : PositiveBirationalIso (positiveTorus I) (positiveTorus I), ∀ i,
    latticeTorus.functionFieldEquiv (I → ℤ) (y i) = P.pullback (rationalCoordinate i)

/-- The coordinates of the torus are a positive system of coordinates. -/
theorem isPositiveCoordinates_coordinate :
    IsPositiveCoordinates (torus.coordinate : I → (torus I).functionField) :=
  ⟨⟨RingEquiv.refl _, fun _ hx => hx, fun _ hx => hx⟩,
    fun i => functionFieldEquiv_coordinate i⟩

/-- The mutation formula of seed `X`-tori carries a positive system of coordinates to a positive
system of coordinates. -/
theorem IsPositiveCoordinates.xMutation {y : I → (torus I).functionField}
    (h : IsPositiveCoordinates y) (t : CoordinateSeed I) (k : I) :
    IsPositiveCoordinates (IsSeedTorusMap.xMutation t k y) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨E, hE⟩ := exists_positiveBirationalIso_xMutation t k
  refine ⟨⟨E.pullback.trans P.pullback, fun _ hx => P.mapsTo_pullback (E.mapsTo_pullback hx),
    fun _ hx => E.mapsTo_pullback_symm (P.mapsTo_pullback_symm hx)⟩, fun i => ?_⟩
  show _ = P.pullback (E.pullback (rationalCoordinate i))
  rw [hE, ← RingEquiv.coe_toRingHom P.pullback, IsSeedTorusMap.map_xMutation,
    ← RingEquiv.coe_toRingHom (latticeTorus.functionFieldEquiv (I → ℤ)),
    IsSeedTorusMap.map_xMutation]
  congr 1
  funext j
  exact hP j

/-- The mutation formula of seed `A`-tori carries a positive system of coordinates to a positive
system of coordinates. -/
theorem IsPositiveCoordinates.aMutation {y : I → (torus I).functionField}
    (h : IsPositiveCoordinates y) (t : CoordinateSeed I) (k : I) :
    IsPositiveCoordinates (IsSeedTorusMap.aMutation t k y) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨E, hE⟩ := exists_positiveBirationalIso_aMutation t k
  refine ⟨⟨E.pullback.trans P.pullback, fun _ hx => P.mapsTo_pullback (E.mapsTo_pullback hx),
    fun _ hx => E.mapsTo_pullback_symm (P.mapsTo_pullback_symm hx)⟩, fun i => ?_⟩
  show _ = P.pullback (E.pullback (rationalCoordinate i))
  rw [hE, ← RingEquiv.coe_toRingHom P.pullback, IsSeedTorusMap.map_aMutation,
    ← RingEquiv.coe_toRingHom (latticeTorus.functionFieldEquiv (I → ℤ)),
    IsSeedTorusMap.map_aMutation]
  congr 1
  funext j
  exact hP j

/-- The scheme glued from copies of the torus along the birational maps with positive systems
of coordinates exists. -/
theorem exists_isTorusGluing_of_isPositiveCoordinates (root : V)
    (c : V → I → (torus I).functionField) (hroot : c root = torus.coordinate)
    (hc : ∀ v, IsPositiveCoordinates (c v)) :
    ∃ (X : Scheme.{0}) (ι : V → (torus I ⟶ X)), IsTorusGluing root c X ι := by
  classical
  choose P hP using hc
  let P' : V → PositiveBirationalIso (positiveTorus I) (positiveTorus I) := fun v =>
    if v = root then ⟨RingEquiv.refl _, fun _ hx => hx, fun _ hx => hx⟩ else P v
  refine exists_isTorusGluing root P' (fun F => ?_) c fun v i => ?_
  · simp only [P', if_true]
    rfl
  · by_cases hv : v = root
    · subst hv
      simp only [P', if_true]
      rw [hroot]
      exact functionFieldEquiv_coordinate i
    · simp only [P', if_neg hv]
      exact hP v i

/-- Two schemes glued from copies of the torus along the birational maps with the same positive
systems of coordinates are isomorphic by exactly one isomorphism that carries the charts of the
first to the charts of the second. -/
theorem IsTorusGluing.exists_iso {root : V} {c : V → I → (torus I).functionField}
    (hc : ∀ v, IsPositiveCoordinates (c v)) {X X' : Scheme.{0}} {ι : V → (torus I ⟶ X)}
    {ι' : V → (torus I ⟶ X')} (h : IsTorusGluing root c X ι)
    (h' : IsTorusGluing root c X' ι') :
    ∃ e : X ≅ X', (∀ v, ι v ≫ e.hom = ι' v) ∧
      ∀ f : X ⟶ X', (∀ v, ι v ≫ f = ι' v) → f = e.hom := by
  choose P hP using hc
  exact IsTorusGluing.exists_iso_of_family (P := P) hP h h'

end CoordinateSeed

end Cluster
