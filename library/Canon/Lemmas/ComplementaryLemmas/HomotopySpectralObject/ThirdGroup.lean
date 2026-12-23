import Canon.Lemmas.ComplementaryLemmas.HomotopySpectralObject.FibreSequence
import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.Basic
import Canon.Lemmas.HomotopyGroup.SphereSelfMap

/-!
# The boundary map of the 3-sphere

The third homotopy group of the 3-sphere has an element `x` with `2x ≠ 0`. Hence the diagram
`∗ ⟶ S³ ⟶ ∗` of spectra over the universe `ℝ⁰` has a boundary `y` with `2y ≠ 0`, so the boundary map
of this diagram is not its own negative.
-/

open CategoryTheory ComposableArrows CoordinateFree Topology.Homotopy BasedSetModel

noncomputable section

namespace ComplementaryLemmas

/-- The based 3-sphere. -/
def threeSphere : PointedTopCat.{0} :=
  PointedTopCat.of (SphereCollapse.roundSphere 3) (SphereCollapse.northPole 3)

/-- The third homotopy group of the 3-sphere has an element `x` with `2x ≠ 0`. -/
theorem exists_two_nsmul_ne_zero : ∃ x : (homotopyModule 1).obj threeSphere, 2 • x ≠ 0 := by
  refine ⟨cubeClass (X := threeSphere) (SphereCollapse.collapse 3), fun h => ?_⟩
  have := SphereCollapse.injective_zpow (d := 2) (a₁ := 2) (a₂ := 0)
    (((zpow_ofNat _ 2).trans h).trans (zpow_zero _).symm)
  omega

/-- A based space as a spectrum over the universe `ℝ⁰`. -/
def spectrumOfBasedSpace : PointedTopCat.{0} ⥤ Spectrum.{0, 0} univR0 where
  obj X := ⟨SeparateSmash.cPre X.right X.pt, isSpectrum_R0 _⟩
  map f := ObjectProperty.homMk
    { map := fun _ => f.right.hom
      map_base := fun _ => basedMap_pt f
      map_structureMap := fun V W h p => by
        obtain ⟨x, a⟩ := p
        induction a using OnePoint.rec with
        | infty => exact basedMap_pt f
        | coe a => rfl }

/-- The inclusion of the base point in a based space. -/
def basedPointIncl (X : PointedTopCat.{0}) : PointedTopCat.of PUnit ⟨⟩ ⟶ X :=
  Under.homMk (TopCat.ofHom (.const _ X.pt)) rfl

/-- The map from a based space to a point. -/
def toBasedPoint (X : PointedTopCat.{0}) : X ⟶ PointedTopCat.of PUnit ⟨⟩ :=
  Under.homMk (TopCat.ofHom (.const _ ⟨⟩)) rfl

/-- A point has no homotopy. -/
theorem homotopyModule_point_eq_zero (d : ℕ)
    (x : (homotopyModule d).obj (PointedTopCat.of PUnit.{1} ⟨⟩)) : x = 0 := by
  obtain ⟨γ, rfl⟩ := exists_cubeClass_eq x
  exact congrArg cubeClass (GenLoop.ext _ _ fun _ => rfl)

/-- The spectra `∗ ⟶ S³ ⟶ ∗` over the universe `ℝ⁰`. -/
def sphereDiagram : ComposableArrows (Spectrum.{0, 0} univR0) 2 :=
  mk₂ (basedPointIncl threeSphere) (toBasedPoint threeSphere) ⋙ spectrumOfBasedSpace

/-- The boundary map `π_3 F(S³ ⟶ ∗) → π_2 F(∗ ⟶ S³)` has a value `y` with `2y ≠ 0`. -/
theorem exists_two_nsmul_boundary_ne_zero :
    ∃ γ : Ω^ (Fin 3) (levelFibre sphereDiagram V0 (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)).right
        (levelFibre sphereDiagram V0 (homOfLE (by decide) : (1 : Fin 3) ⟶ 2)).pt,
      2 • (fibreClass (fibreBoundary _ _ γ) : (fibreHomotopy sphereDiagram V0 0).obj
        (mk₁ (homOfLE (by decide) : (0 : Fin 3) ⟶ 1))) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_two_nsmul_ne_zero
  obtain ⟨z, hz⟩ := (exact_fibreProj (toBasedPoint threeSphere) 1 x).1
    (homotopyModule_point_eq_zero 1 _)
  obtain ⟨γ, rfl⟩ := exists_cubeClass_eq z
  refine ⟨γ, fun h => hx ?_⟩
  have h' : fibreConnecting (basedPointIncl threeSphere) 0 (2 • x) = 0 := by
    rw [map_nsmul, ← hz]
    exact h
  obtain ⟨w, hw⟩ := (exact_map_fibreConnecting (basedPointIncl threeSphere) 0 (2 • x)).1 h'
  rw [← hw, homotopyModule_point_eq_zero 1 w, map_zero]

end ComplementaryLemmas
