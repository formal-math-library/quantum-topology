import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.Enriched
import Canon.HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected

universe u

open CategoryTheory

namespace EnrichedSanity
open ContAction ContAction.Based

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The morphism spaces are `G`-spaces: each orbit map `g ↦ g • f` is continuous.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example (X Y : Arrows G) [LocallyCompactSpace X.obj.right.obj.V]
    [LocallyCompactSpace Y.obj.right.obj.V] (f : X ⟶ Y) : Continuous fun g : G => g • f :=
  (Arrows.continuous_smul X Y).comp (continuous_id.prodMk continuous_const)

/-- Composition is given by `G`-maps: continuous and equivariant for the conjugation
actions (`smul_comp` stands in `...Diagram.Basic`).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example (X Y Z : Arrows G) [LocallyCompactSpace Y.obj.right.obj.V] (g : G) :
    (Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) ∧
      ∀ (f : X ⟶ Y) (h : Y ⟶ Z), g • (f ≫ h) = (g • f) ≫ (g • h) :=
  ⟨Arrows.continuous_comp X Y Z, fun f h => Arrows.smul_comp g f h⟩

/-- The units are `G`-fixed.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example (X : Arrows G) (g : G) : g • 𝟙 X = 𝟙 X := Arrows.smul_id X g

/-- A finite space is locally compact (every subset is compact).
See more: none; a standard fact of point-set topology, not from the print.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
theorem locallyCompact_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    LocallyCompactSpace X :=
  ⟨fun _ n hn => ⟨n, hn, subset_rfl, n.toFinite.isCompact⟩⟩

/-- (inhabitant): over `C₂`, the action on `T_{C₂}((C₂)₊, (C₂)₊)` is jointly continuous,
and composition there is continuous (`(C₂)₊` is finite, so locally compact).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example :
    let X := HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.freeOrbitPlus
    (Continuous fun p : HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.C2 ×
        (X ⟶ X) => p.1 • p.2) ∧
      Continuous fun p : (X ⟶ X) × (X ⟶ X) => p.1 ≫ p.2 := by
  intro X
  have : Finite X.obj.right.obj.V := by
    change Finite (((HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.C2 ⧸
      (⊥ : Subgroup HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace.C2)) ×
        PUnit) ⊕ PUnit)
    infer_instance
  have := locallyCompact_of_finite X.obj.right.obj.V
  exact ⟨Arrows.continuous_smul _ _, Arrows.continuous_comp _ _ _⟩

/-- The zero of `T_G(X, Y)`: the constant arrow at the basepoint of `Y`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
def zeroArrow (X Y : Arrows G) : X ⟶ Y := ⟨ContinuousMap.const _ (pt Y.obj), rfl⟩

/-- (basepoint): `g • 0 = 0` in `T_G(X, Y)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example (X Y : Arrows G) (g : G) : g • zeroArrow X Y = zeroArrow X Y :=
  Arrows.hom_ext fun _ => by
    change act Y.obj g (pt Y.obj) = pt Y.obj
    exact (ConcreteCategory.congr_hom (Y.obj.hom.hom.comm g) PUnit.unit).symm

/-- Zero composites: `f ≫ 0 = 0` and `0 ≫ h = 0`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example (W X Y : Arrows G) (f : W ⟶ X) (h : X ⟶ Y) :
    f ≫ zeroArrow X Y = zeroArrow W Y ∧ zeroArrow W X ≫ h = zeroArrow W Y :=
  ⟨Arrows.hom_ext fun _ => rfl, Arrows.hom_ext fun _ => h.2⟩

/-- A non-discrete inhabitant: over the circle group (not discrete), with `X = (S¹)₊` the
free circle orbit with a disjoint basepoint, the action on `T_{S¹}(X, X)` is jointly continuous
and composition on it is continuous (`X` is compact Hausdorff, so locally compact).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example :
    let X : Arrows Circle :=
      ⟨addBasepoint.obj ((orbitProd (⊥ : Subgroup Circle)).obj (TopCat.of PUnit))⟩
    ¬ DiscreteTopology Circle ∧ (Continuous fun p : Circle × (X ⟶ X) => p.1 • p.2) ∧
      Continuous fun p : (X ⟶ X) × (X ⟶ X) => p.1 ≫ p.2 := by
  intro X
  have : LocallyCompactSpace X.obj.right.obj.V := by
    change LocallyCompactSpace (((Circle ⧸ (⊥ : Subgroup Circle)) × PUnit) ⊕ PUnit)
    infer_instance
  refine ⟨fun _ => ?_, Arrows.continuous_smul _ _, Arrows.continuous_comp _ _ _⟩
  have : Subsingleton Circle := PreconnectedSpace.trivial_of_discrete
  have h : Circle.exp (Real.pi / 2) = 1 := Subsingleton.elim _ _
  have h2 : Complex.arg (Circle.exp (Real.pi / 2)) = Complex.arg ((1 : Circle) : ℂ) := by rw [h]
  rw [Circle.arg_exp (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h2
  simp at h2

/-- Circle representation sphere: with `S = ẼF` of the library on the free circle orbit,
the unreduced suspension of `S(λ) = S¹` (that is, the sphere `S^λ` of the standard representation
`λ`; the homeomorphism is not proved here), the circle action on `T_{S¹}((S¹)₊, S)` is jointly
continuous, and so is composition `T_{S¹}((S¹)₊, (S¹)₊) × T_{S¹}((S¹)₊, S) → T_{S¹}((S¹)₊, S)`.
No hypothesis is needed on `S` (the target), only on `(S¹)₊`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §1, unnumbered, prose.
Catalogue: ht-def-category-of-g-spaces-with-non-equivariant-arrows-t-g. -/
example :
    let X : Arrows Circle :=
      ⟨addBasepoint.obj ((orbitProd (⊥ : Subgroup Circle)).obj (TopCat.of PUnit))⟩
    let S : Arrows Circle :=
      ⟨collapseCofiber Circle ((orbitProd (⊥ : Subgroup Circle)).obj (TopCat.of PUnit))⟩
    (Continuous fun p : Circle × (X ⟶ S) => p.1 • p.2) ∧
      Continuous fun p : (X ⟶ X) × (X ⟶ S) => p.1 ≫ p.2 := by
  intro X S
  have : LocallyCompactSpace X.obj.right.obj.V := by
    change LocallyCompactSpace (((Circle ⧸ (⊥ : Subgroup Circle)) × PUnit) ⊕ PUnit)
    infer_instance
  exact ⟨Arrows.continuous_smul _ _, Arrows.continuous_comp _ _ _⟩

end EnrichedSanity
