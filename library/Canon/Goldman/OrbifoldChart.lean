/-
Orbifold charts of the classes of representations.
-/
import Canon.Goldman.LiouvilleMeasure

/-!
# Orbifold charts on `Hom(π, G)/G`

At a representation `φ` whose centraliser is finite modulo the centre, the classes of nearby
representations are locally modelled on `H¹(π; 𝔤_φ)` modulo the centraliser.  A chart is a smooth
family of representations through `φ` on an open set of parameters with a smooth action of the
centraliser, through the finite group of its classes modulo the centre, whose orbits are the
classes.

## Main definitions

* `Goldman.IsOrbifoldChart I U φ D σ a`: orbifold charts of the classes of `U`.
-/

open CharacterVariety (HomConj)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type} [Group π] {d : ℕ}

/-- An **orbifold chart** at `φ` of the classes of the set `U` of representations: a smooth family
`σ` of representations in `U` through `φ` over an open set `D` of `ℝᵈ`, and an action `a` on `D`
of the centraliser of `φ`, which is finite modulo the centre, smooth and trivial on the centre,
such that

* open parts of `D` have open sets of classes, two parameters have one class exactly when they
  lie in one orbit, and smooth families through these classes lift smoothly to `D`;
* the velocities at `φ` identify `ℝᵈ` with `H¹(π; 𝔤_φ)`, equivariantly for the centraliser.

So the classes near that of `φ` are `H¹(π; 𝔤_φ)` modulo a finite group, locally.

See more: goldman-symplectic-nature p.2
See more: standard textbooks
Convention: any set `U` and group `π`; the finite group of the chart is the centraliser of `φ` modulo the centre, acting through a function of all of `G` of which only the values on the centraliser are used, and the parameters are the coordinates of a basis of `H¹`. -/
structure IsOrbifoldChart (U : Set (π →* G)) (φ : π →* G)
    (D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (σ : EuclideanSpace ℝ (Fin d) → (π →* G))
    (a : G → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The origin is a parameter. -/
  zero_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ D
  /-- The family passes through `φ` at the origin. -/
  map_zero : σ 0 = φ
  /-- The family lies in `U`. -/
  mapsTo : Set.MapsTo σ (D : Set _) U
  /-- The family is smooth. -/
  contMDiffOn : ∀ γ, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (fun q => σ q γ) (D : Set _)
  /-- Open sets of parameters have open sets of classes. -/
  isOpen_image : ∀ O ⊆ (D : Set _), IsOpen O →
    IsOpen[homConjTopology π G] ((fun q => HomConj.mk (σ q)) '' O)
  /-- The centraliser is finite modulo the centre. -/
  finite_centralizer : ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
    {h | (MulAut.conj h).toMonoidHom.comp φ = φ}).Finite
  /-- The centraliser acts smoothly on the parameters and fixes the origin. -/
  action : ∀ h : G, (MulAut.conj h).toMonoidHom.comp φ = φ →
    Set.MapsTo (a h) (D : Set _) D ∧ ContDiffOn ℝ ∞ (a h) (D : Set _) ∧ a h 0 = 0
  /-- The centre acts trivially. -/
  eqOn_center : ∀ h ∈ Subgroup.center G, Set.EqOn (a h) id (D : Set _)
  /-- It is an action. -/
  eqOn_mul : ∀ h k : G, (MulAut.conj h).toMonoidHom.comp φ = φ →
    (MulAut.conj k).toMonoidHom.comp φ = φ → Set.EqOn (a (h * k)) (a h ∘ a k) (D : Set _)
  /-- The orbits are the classes. -/
  mk_eq_mk_iff : ∀ q ∈ D, ∀ q' ∈ D, HomConj.mk (σ q) = HomConj.mk (σ q') ↔
    ∃ h : G, (MulAut.conj h).toMonoidHom.comp φ = φ ∧ a h q = q'
  /-- Smooth families of representations through the classes lift smoothly. -/
  exists_lift : ∀ (τ : EuclideanSpace ℝ (Fin d) → (π →* G)) (y : EuclideanSpace ℝ (Fin d)),
    (∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I ∞ (fun w => τ w γ) y) →
      ∀ q ∈ D, HomConj.mk (τ y) = HomConj.mk (σ q) →
        ∃ s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
          ContDiffAt ℝ ∞ s y ∧ s y = q ∧
            ∀ᶠ w in 𝓝 y, s w ∈ D ∧ HomConj.mk (τ w) = HomConj.mk (σ (s w))
  /-- The velocities at `φ` map the parameters bijectively onto `H¹`. -/
  existsUnique_velocity :
    ∀ u : groupCohomology.cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ)),
      ∃! v, ∃ X, ∀ γ, u γ = velocity I (fun t : ℝ => σ (t • v)) γ +
        (LieGroup.adRepresentation I G (φ γ) X - X)
  /-- The velocities are equivariant. -/
  velocity_equivariant : ∀ h : G, (MulAut.conj h).toMonoidHom.comp φ = φ →
    ∀ v, ∃ X, ∀ γ, LieGroup.adRepresentation I G h (velocity I (fun t : ℝ => σ (t • v)) γ) =
      velocity I (fun t : ℝ => σ (t • fderiv ℝ (a h) 0 v)) γ +
        (LieGroup.adRepresentation I G (φ γ) X - X)

end Goldman

end
