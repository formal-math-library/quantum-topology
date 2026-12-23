/-
A torus level read on both halves of a double.
-/
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Topology.CircleBundle
import Canon.Manifold3.Hierarchy.Proofs.First.SeamPosition
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Parallel
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusIsotopy

/-!
# A torus level in a double

A function on the space of the weights that has rising directions at its zeros in all labelled
tetrahedra, no zero over the boundary and an injective torus as zeros, read through the fold of a
double, is in general position.  Its zeros are two copies of the torus, so they are injective in
the double, locally path connected and have an obstructed homomorphism.

## Main results

* `LowDimensionalTopology.Tower.hasObstructedHom_torus`.
* `LowDimensionalTopology.Tower.doubledLevel_spec`.
-/

open Set Function Topology NormalSurfaces.Haken NormalSurfaces.Retriangulate TetrahedralGluing
open NormalSurfaces.Haken.Hierarchy (isPi1Injective_of_sections)

namespace LowDimensionalTopology.Tower

/-- The torus has an obstructed homomorphism. -/
theorem hasObstructedHom_torus : HasObstructedHom (Circle × Circle) := by
  obtain ⟨e⟩ := Canon.exists_diffeomorph_surface_one
  exact hasObstructedHom_surface le_rfl e.toHomeomorph

variable {m N : ℕ} {V : Fin m → Fin 4 → Fin N} {X : Set (Fin N → ℝ)} [CompactSpace X]
  {g : TetrahedralGluing (Fin (m + m))} [T2Space g.space] {fold : C(g.space, X)}
  {i₀ i₁ : C(X, g.space)}
  (hplace : ∀ t z, (fold (Quot.mk g.Glued ⟨Fin.castAdd m t, z⟩) : Fin N → ℝ) = placeMap V t z ∧
    (fold (Quot.mk g.Glued ⟨Fin.natAdd m t, z⟩) : Fin N → ℝ) = placeMap V t z)
  (hsec : ∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x) (hcov : range i₀ ∪ range i₁ = univ)
  (hglue : ∀ x y, i₀ x = i₁ y ↔ x = y ∧ x ∈ TopManifold.boundary 3 X)
  {F : (Fin N → ℝ) → ℝ} (hFc : Continuous F)
  (hrise : ∀ t, ∀ z ∈ stdSimplex ℝ (Fin 4), F (placeMap V t z) = 0 →
    HasRisingDirection (F ∘ placeMap V t) z)
  (k : C(Circle × Circle, X)) (hk : IsEmbedding k) (hrange : range k = {x | F x.1 = 0})
  (hinj : ∀ p, Injective (FundamentalGroup.map k p))
  (hbd : ∀ x ∈ TopManifold.boundary 3 X, F x.1 ≠ 0)

include hplace hsec hcov hglue hFc hrise hk hrange hinj hbd

/-- **A torus level read on both halves of a double** is in general position, and its zeros are
injective, locally path connected and have an obstructed homomorphism. -/
theorem doubledLevel_spec :
    IsInGeneralPosition g (fun y => F (fold y)) ∧
      Manifold3.IsPi1Injective {y | F (fold y) = 0} ∧
      LocallyPathConnectedSpace {y | F (fold y) = 0} ∧
      HasObstructedHom {y | F (fold y) = 0} := by
  let i : Bool → C(X, g.space) := fun b => bif b then i₁ else i₀
  have hsec' : ∀ b x, fold (i b x) = x := by
    intro b x
    cases b
    exacts [(hsec x).1, (hsec x).2]
  have hcov' : ∀ y, ∃ b x, i b x = y := fun y =>
    (hcov.ge (mem_univ y)).elim (fun ⟨x, hx⟩ => ⟨false, x, hx⟩) fun ⟨x, hx⟩ => ⟨true, x, hx⟩
  let e : Circle × Circle ≃ₜ {x : X | F x.1 = 0} :=
    hk.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hval : ∀ u : Fin (m + m), ∃ t, ∀ z : stdSimplex ℝ (Fin 4),
        readTetrahedron (fun y => F (fold y)) u z = F (placeMap V t z) := fun u => by
      induction u using Fin.addCases with
      | left t => exact ⟨t, fun z => congrArg F (hplace t z).1⟩
      | right t => exact ⟨t, fun z => congrArg F (hplace t z).2⟩
    choose s hs using hval
    exact isInGeneralPosition_of_hasRisingDirection
      (hFc.comp (continuous_subtype_val.comp fold.continuous)) (fun u => F ∘ placeMap V (s u))
      (fun u z => (hs u z).symm) fun u z hz => hrise _ z z.2 ((hs u z).symm.trans hz)
  · have hZ : Manifold3.IsPi1Injective {x : X | F x.1 = 0} := fun z => by
      have hfun : (⟨Subtype.val, continuous_subtype_val⟩ : C({x : X | F x.1 = 0}, X)) =
          k.comp (e.symm : C(_, _)) := ContinuousMap.ext fun z =>
        congrArg Subtype.val (e.apply_symm_apply z).symm
      have h : Injective (FundamentalGroup.map (k.comp (e.symm : C(_, _))) z) := fun a b h => by
        rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
        refine FundamentalGroup.map_injective_of_homotopic_id (g := (e : C(_, _))) ?_ z
          (hinj _ h)
        refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl ?_⟩
        exact ContinuousMap.ext fun z => e.apply_symm_apply z
      rwa [← hfun] at h
    exact isPi1Injective_of_sections fold i hsec' hcov' (fun x hx x' h =>
      hbd x' ((hglue x' x).1 h.symm).2 (((hglue x' x).1 h.symm).1 ▸ hx)) hZ
  · let Φ : {x : X | F x.1 = 0} ⊕ {x : X | F x.1 = 0} → {y | F (fold y) = 0} :=
      Sum.elim
        (fun x => ⟨i₀ x, show F (fold (i₀ x)).1 = 0 by rw [(hsec x.1).1]; exact x.2⟩)
        fun x => ⟨i₁ x, show F (fold (i₁ x)).1 = 0 by rw [(hsec x.1).2]; exact x.2⟩
    have hΦ : Continuous Φ := ((i₀.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
      ((i₁.continuous.comp continuous_subtype_val).subtype_mk _)
    have : CompactSpace {x : X | F x.1 = 0} := e.compactSpace
    have : LocallyPathConnectedSpace Circle :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
    have : LocallyPathConnectedSpace {x : X | F x.1 = 0} :=
      e.isQuotientMap.locallyPathConnectedSpace
    refine (hΦ.isClosedMap.isQuotientMap hΦ fun y => ?_).locallyPathConnectedSpace
    have hy : F (fold y).1 = 0 := y.2
    rcases hcov.ge (mem_univ (y : g.space)) with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨.inl ⟨x, show F x.1 = 0 from ?_⟩, Subtype.ext hx⟩
      rw [← (hsec x).1, hx]
      exact hy
    · refine ⟨.inr ⟨x, show F x.1 = 0 from ?_⟩, Subtype.ext hx⟩
      rw [← (hsec x).2, hx]
      exact hy
  · refine hasObstructedHom_torus.of_retraction
      ⟨fun p => ⟨i₀ (e p).1, show F (fold (i₀ (e p).1)).1 = 0 by
          rw [(hsec _).1]; exact (e p).2⟩,
        (i₀.continuous.comp (continuous_subtype_val.comp e.continuous)).subtype_mk _⟩
      ⟨fun y => e.symm ⟨fold y, show F (fold y).1 = 0 from y.2⟩,
        e.symm.continuous.comp
          ((fold.continuous.comp continuous_subtype_val).subtype_mk _)⟩ fun p => ?_
    show e.symm ⟨fold (i₀ (e p).1), _⟩ = p
    refine e.symm_apply_eq.2 (Subtype.ext ?_)
    exact (hsec _).1

end LowDimensionalTopology.Tower
