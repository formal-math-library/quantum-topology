/-
Disjoint open tubular neighbourhoods of links in space: proof.
-/
import Canon.Knot.OpenTubes.Statements
import Canon.Lemmas.Knot.OpenSolidTori
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Manifold.Orientation.Sphere

/-!
# Proof that links in space have disjoint open tubular neighbourhoods

The open solid tori of a tube are the required neighbourhoods.
-/

open Set Metric Function Topology
open scoped Manifold

noncomputable section

namespace Knot

/-- A link with a tube has disjoint open tubular neighbourhoods. -/
theorem exists_openNeighbourhoods {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) :
    ∃ U : Fin n → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, range (L i) ⊆ U i) ∧
      Pairwise (Disjoint on U) ∧ ∀ i, ∃ h : U i ≃ₜ Circle × ball (0 : ℂ) 1,
        ∀ x : U i, (x : M) ∈ range (L i) ↔ ((h x).2 : ℂ) = 0 := by
  obtain ⟨e, he, hcore, hdisj⟩ := T.exists_openSolidTori
  refine ⟨fun i => range (e i), fun i => (he i).isOpen_range,
    fun i => range_subset_iff.2 fun t => ⟨_, hcore i t⟩, fun i j hij => hdisj i j hij,
    fun i => ⟨(he i).isEmbedding.toHomeomorph.symm, ?_⟩⟩
  rintro ⟨_, ⟨z, w⟩, rfl⟩
  rw [show (⟨e i (z, w), (z, w), rfl⟩ : range (e i)) = (he i).isEmbedding.toHomeomorph (z, w)
    from rfl, Homeomorph.symm_apply_apply]
  constructor
  · rintro ⟨t, ht⟩
    rw [← hcore i t] at ht
    exact congrArg (fun q : Circle × ball (0 : ℂ) 1 => (q.2 : ℂ)) ((he i).injective ht).symm
  · intro hw
    refine ⟨Complex.arg (z : ℂ), ?_⟩
    rw [← hcore, Circle.exp_arg]
    exact congrArg (fun v => e i (z, v)) (Subtype.ext hw.symm)

section

-- The statement is elaborated with the charts of a model space over itself.
attribute [local instance 2000] chartedSpaceSelf

/-- Links in three-space and in the three-sphere have disjoint open tubular neighbourhoods.

Route: tubular neighbourhood theorem, by `Knot.Tube.nonempty` in space and
`Knot.Link.nonempty_tube_of_compactSpace` in the sphere; the open solid tori of the tube are
homeomorphic to the circle times the open disc (`Knot.Tube.exists_openSolidTori`). -/
theorem exists_disjoint_open_tubularNeighbourhoods_proved :
    (∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      ∃ U : Fin n → Set (EuclideanSpace ℝ (Fin 3)),
        (∀ i, IsOpen (U i)) ∧ (∀ i, range (L i) ⊆ U i) ∧ Pairwise (Disjoint on U) ∧
          ∀ i, ∃ h : U i ≃ₜ Circle × ball (0 : ℂ) 1,
            ∀ x : U i, (x : EuclideanSpace ℝ (Fin 3)) ∈ range (L i) ↔ ((h x).2 : ℂ) = 0) ∧
    (∀ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ U : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i, IsOpen (U i)) ∧ (∀ i, range (L i) ⊆ U i) ∧ Pairwise (Disjoint on U) ∧
          ∀ i, ∃ h : U i ≃ₜ Circle × ball (0 : ℂ) 1,
            ∀ x : U i, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ range (L i) ↔
              ((h x).2 : ℂ) = 0) :=
  ⟨fun _ L => exists_openNeighbourhoods (Tube.nonempty L).some,
    fun _ L => exists_openNeighbourhoods
      (L.nonempty_tube_of_compactSpace (Manifold.sphereOrientation 3)).some⟩

end

end Knot
