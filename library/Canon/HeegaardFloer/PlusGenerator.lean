/-
Homogeneous hat classes over the integers that map to generators of the plus group.
-/
import Canon.HeegaardFloer.IntegralHomology

/-!
# Hat classes that generate the plus group

The inclusion of the level `0` in the levels `i ≥ 0` is the natural map `ĤF → HF⁺`.  For a
fibred three-manifold with fibre of genus at least two and the `Spin^c` structure of the fibres
`HF⁺` is infinite cyclic, and the homogeneous hat class that goes to a generator is determined up
to sign; it starts the definition of the contact invariant of an open book.

## Main definition

* `HeegaardFloer.AnalyticDiagram.IsHomogeneousGenerator D or J G h`: the class `h` is homogeneous
  and its image generates `HF⁺`.
-/

open scoped Manifold ContDiff Polynomial

noncomputable section

namespace HeegaardFloer.AnalyticDiagram

variable {R : Type*} [CommRing R] {G : Type*}

/-- The inclusion of the chains of level `0` in those of the levels `i ≥ 0`. -/
def IsHomogeneousGenerator.inclusion (v : G × Flavour.hat.levels →₀ R) :
    G × Flavour.plus.levels →₀ R :=
  v.mapDomain fun p => (p.1, ⟨0, le_refl (0 : ℤ)⟩)

/-- For coefficients `c` and the relation `r` of having one degree: the class `h` has a cycle
whose generators are all in relation, and whose image in the plus complex is a cycle with a class
of which every class is a scalar multiple. -/
def IsHomogeneousGenerator.model (c : G → G → ℤ → R) (r : G → G → Prop)
    (h : levelHomology c Flavour.hat.levels) : Prop :=
  ∃ (v : ↥(stableCycles (lowerLevel R G Flavour.hat.levels)
        (levelDifferential c Flavour.hat.levels)))
    (w : ↥(stableCycles (lowerLevel R G Flavour.plus.levels)
        (levelDifferential c Flavour.plus.levels))),
    Submodule.Quotient.mk v = h ∧
    (Module.AEval'.of _).symm (w : Module.AEval' (lowerLevel R G Flavour.plus.levels)) =
      IsHomogeneousGenerator.inclusion
        ((Module.AEval'.of _).symm (v : Module.AEval' (lowerLevel R G Flavour.hat.levels))) ∧
    (∀ p ∈ ((Module.AEval'.of _).symm
        (v : Module.AEval' (lowerLevel R G Flavour.hat.levels))).support,
      ∀ p' ∈ ((Module.AEval'.of _).symm
        (v : Module.AEval' (lowerLevel R G Flavour.hat.levels))).support, r p.1 p'.1) ∧
    ∀ g : levelHomology c Flavour.plus.levels,
      ∃ k : R, Polynomial.C k • (Submodule.Quotient.mk w : levelHomology c Flavour.plus.levels) = g

/-- Two generators joined by classes in `Φ` with the given multiplicities and indices have one
degree: some class has its index twice its multiplicity. -/
def IsHomogeneousGenerator.sameDegree {Φ : Type*} (mult index : Φ → ℤ → Prop) : Prop :=
  ∃ φ n, mult φ n ∧ index φ (2 * n)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The class `h` of `ĤF` over `ℤ` of the generators in `G` of the diagram is *homogeneous and
maps to a generator of* `HF⁺`: it has a cycle any two of whose generators have one degree, that
is, are joined by a class of disks of index twice its multiplicity at the basepoint, and every
class of `HF⁺` is an integral multiple of the class of that cycle at the level `0`.

See more: ozsvath-szabo-genus-bounds p.16 ; ozsvath-szabo-heegaard-floer-homologies p.9
Convention: `G` is the generators of one `Spin^c` structure in use; degrees are compared by the relative grading, which is cyclic when `c₁` is not torsion; that such a class exists and is unique up to sign is a theorem, not built in. -/
def IsHomogeneousGenerator (D : AnalyticDiagram o) (or : D.Orientations) (J : D.StructurePath)
    (G : Set D.Generator) (h : D.integralHomology or J Flavour.hat G) : Prop :=
  IsHomogeneousGenerator.model
    (fun x y : G => integralHomology.count SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint J x.1.1 y.1.1
      (fun φ O => CoherentOrientation.diskSign or J φ O))
    (fun x y : G => IsHomogeneousGenerator.sameDegree
      (fun (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
          (x.1 : D.SymProduct) y.1) (n : ℤ) =>
        HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
          D.basepoint φ n)
      (HasClassMaslovIndex SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)))
    h

end HeegaardFloer.AnalyticDiagram
