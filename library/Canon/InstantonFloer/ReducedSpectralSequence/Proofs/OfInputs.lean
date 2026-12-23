/-
The spectral sequence from reduced Khovanov cohomology to reduced singular instanton homology, from
its analytic inputs.
-/
import Canon.InstantonFloer.CubeSpectralSequence.Proofs.OfInputs
import Canon.InstantonFloer.ReducedSpectralSequence.Statements
import Canon.Lemmas.Diagram.PointedExists
import Canon.Lemmas.InstantonFloer.TangentFieldExists
import Canon.Lemmas.Khovanov.ReducedRank
import Canon.Lemmas.FurtherProofs.SingularCube.KhovanovPage
import Canon.Lemmas.FurtherProofs.SingularCube.OfMaps

/-!
# The reduced spectral sequence from its inputs

The meridian disk, the tangent field, the diagram, the two pages and the convergence are supplied.
So the statement follows from auxiliary data and from a cube of groups and maps that computes `I♮`,
whose vertices are free on the labellings of the circles and whose edges are Khovanov's maps.

Kronheimer and Mrowka, *Khovanov homology is an unknot-detector*, Sections 6 to 8.

## Main definitions

* `FurtherProofs.SingularCube.ReducedCube P p H`: such a cube with the homology `H`.

## Main results

* `FurtherProofs.SingularCube.exists_spectralSequence_reducedKhovanov_reducedHomology_of_inputs`
-/

open scoped Manifold Quaternion
open SingularInstanton KhovanovB Diagram GaugeAnalysis CategoryTheory Finset

noncomputable section

namespace FurtherProofs.SingularCube

/-- A cube of groups and maps over the marked diagram `P` whose first page is the reduced Khovanov
complex of its mirror image, and whose homology is `H`. -/
structure ReducedCube (P : PD) (p : P.mirror.Edge) (H : Type) [AddCommGroup H] where
  /-- The group of a vertex. -/
  M : (Fin P.numCrossings → Fin 2) → Type
  [addCommGroup : ∀ v, AddCommGroup (M v)]
  /-- The differential of a vertex. -/
  D : ∀ v, M v →+ M v
  /-- The map of a pair of vertices. -/
  m : ∀ v u : Fin P.numCrossings → Fin 2, u < v → M v →+ M u
  /-- The orientations of the spaces of times. -/
  ε : (Fin P.numCrossings → Fin 2) → (Fin P.numCrossings → Fin 2) → ℤ
  isMetricOrientation : IsMetricOrientation ε
  isComplexOn : IsComplexOn (signedMap D fun v u h => ε v u • m v u h) univ
  /-- The homology of the whole cube. -/
  equiv : Homology (signedMap D fun v u h => ε v u • m v u h) univ ≃+ H
  /-- The homology of a vertex is free on the labellings. -/
  φ : ∀ v, (ReducedLabelling p v → ℤ) ≃+ homologyOfBoundary (D v)
  edge : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings) (h : u i = 0) g,
    inducedHom _ _ (CubePages.edgeMap m u i h) (φ _ g) = φ u fun y => ∑ x, g x *
      edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨_, x.1⟩) (enhance ⟨u, y.1⟩)

/-- An abelian group with an endomorphism of square zero, as a complex. -/
def complexOf {C : Type} [AddCommGroup C] (d : C →ₗ[ℤ] C) (hd : d ∘ₗ d = 0) :
    HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of ℤ C
  d _ _ := ModuleCat.ofHom d
  shape _ _ h := absurd rfl h
  d_comp_d' _ _ _ _ _ := by rw [← ModuleCat.ofHom_comp, hd]; rfl

/-- **The spectral sequence of a reduced cube.** -/
theorem ReducedCube.exists_filteredComplex {P : PD} {p : P.mirror.Edge} {H : Type} [AddCommGroup H]
    (X : ReducedCube P p H) (o : P.mirror.Orientation) :
    ∃ (C : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.refl Unit))
      (F : FilteredComplex.FiniteLengthFiltration C),
      Nonempty ((DirectSum ℤ fun q => FilteredComplex.page (C.d () ()).hom (C.d () ()).hom
          (fun k => F.term k ()) (fun k => F.term k ()) (fun k => F.term k ()) 2 q) ≃+
        DirectSum (ℤ × ℤ) fun ij => KhovanovB.reducedHomology ℤ P.mirror o p ij.1 ij.2) ∧
      FilteredComplex.Converges (C.d () ()).hom (C.d () ()).hom (fun k => F.term k ())
        (fun k => F.term k ()) (fun k => F.term k ()) ∧
      Nonempty ((↥(LinearMap.ker (C.d () ()).hom) ⧸
          (LinearMap.range (C.d () ()).hom).submoduleOf (LinearMap.ker (C.d () ()).hom)) ≃+ H) := by
  let _ := X.addCommGroup
  obtain ⟨C, _, d, hd, F, hC, ⟨E⟩⟩ := exists_isCubeComplexOf X.isComplexOn
  obtain ⟨e, h⟩ := CubePages.exists_exhibits hC
  obtain ⟨ψ, hψ⟩ := CubePages.exists_firstPage h X.isMetricOrientation hd
  obtain ⟨E₂⟩ := CubePages.nonempty_secondPage hd h.succ_le _ ψ hψ
  obtain ⟨e', he'⟩ := exists_cubeDifferential_eq_reduced
    (fun u i hu => inducedHom _ _ (CubePages.edgeMap X.m u i hu)) p X.φ X.edge
  obtain ⟨E₃⟩ := nonempty_kerQuotient_addEquiv _ (reducedDifferential ℤ P.mirror p) e' he'
  obtain ⟨E₄⟩ := nonempty_directSum_reducedHomology_equiv_total p ℤ o
  have hF : Antitone F := antitone_int_of_succ_le h.succ_le
  exact ⟨complexOf d hd,
    { lower := -(P.numCrossings : ℤ)
      upper := 1
      lower_le_upper := by omega
      term := fun k _ => F k
      antitone := fun _ _ hkl _ => hF hkl
      map_le := fun k _ _ => Submodule.map_le_iff_le_comap.2 (h.le_comap k)
      term_lower := funext fun _ => h.eq_top le_rfl
      term_upper := funext fun _ => h.eq_bot_one },
    ⟨E₂.trans (E₃.trans E₄.toAddEquiv.symm)⟩, CubePages.converges h hd, ⟨E.trans X.equiv⟩⟩

/-- **The spectral sequence from reduced Khovanov cohomology to `I♮`, from its inputs**: auxiliary
data for every meridian disk, and for every marked diagram a cube that computes `I♮`. -/
theorem exists_spectralSequence_reducedKhovanov_reducedHomology_of_inputs {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
    (hdata : ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v),
      ∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀))
    (hcube : ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v)
      (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
      (P : PD) (o : P.Orientation) (p : P.mirror.Edge), P.IsPointedDiagramOfSphere o p K i →
        Nonempty (ReducedCube P p (SingularInstanton.reducedHomology D a J))) :
    (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)),
        (∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) →
          Nonempty (MeridianDisk K i t v)) ∧
      (∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v),
        (∃ A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ], Nonempty (AuxData D.arcLink A₀)) ∧
          Nonempty (TangentField D.arcLink.link)) ∧
      (∃ (P : Diagram.PD) (o : P.Orientation) (p : P.Edge),
        P.IsPointedDiagramOfSphere o p K i) ∧
      ∀ (t : ℝ) (v : TangentSpace (𝓡 3) (K i t)) (D : MeridianDisk K i t v)
        (A₀ : Fin 3 → ℍ[ℝ] → ℍ[ℝ]) (a : AuxData D.arcLink A₀) (J : TangentField D.arcLink.link)
        (P : Diagram.PD) (o : P.Orientation) (p : P.mirror.Edge),
        P.IsPointedDiagramOfSphere o p K i → ∀ o' : P.mirror.Orientation,
          ∃ (C : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.refl Unit))
            (F : FilteredComplex.FiniteLengthFiltration C),
            Nonempty ((DirectSum ℤ fun q => FilteredComplex.page (C.d () ()).hom (C.d () ()).hom
                (fun k => F.term k ()) (fun k => F.term k ()) (fun k => F.term k ()) 2 q) ≃+
              DirectSum (ℤ × ℤ) fun ij =>
                KhovanovB.reducedHomology ℤ P.mirror o' p ij.1 ij.2) ∧
            FilteredComplex.Converges (C.d () ()).hom (C.d () ()).hom (fun k => F.term k ())
              (fun k => F.term k ()) (fun k => F.term k ()) ∧
            Nonempty ((↥(LinearMap.ker (C.d () ()).hom) ⧸
                (LinearMap.range (C.d () ()).hom).submoduleOf (LinearMap.ker (C.d () ()).hom)) ≃+
              SingularInstanton.reducedHomology D a J) := by
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_isDiagramOfSphere_link K
  obtain ⟨p, hp⟩ := hP.exists_isPointedDiagramOfSphere i
  exact ⟨fun t v hv => nonempty_meridianDisk K i t v hv,
    fun t v D => ⟨hdata t v D, nonempty_tangentField _⟩, ⟨P, o, p, hp⟩,
    fun t v D A₀ a J P o p hP o' => (hcube t v D A₀ a J P o p hP).some.exists_filteredComplex o'⟩

end FurtherProofs.SingularCube
