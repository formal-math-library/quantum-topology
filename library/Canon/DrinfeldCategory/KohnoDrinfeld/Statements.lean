import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.DrinfeldCategory.Group
import Canon.Lie.Casimir
import Canon.Lie.KZAssociator
import Canon.Lie.RootLength
import Canon.LinearAlgebraicGroup.Torus
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# The Kohno–Drinfeld theorem

The Drinfeld category of a connected complex reductive group is equivalent, as a braided tensor
category, to the category of representations of its quantum group.
-/

open CategoryTheory MonoidalCategory LinearAlgebraicGroup QuantumGroup

/-- **Kohno–Drinfeld theorem.** Let `G` be a connected complex reductive group, a Zariski closed
subgroup of `GL n ℂ`, with Lie algebra `𝔤`, maximal torus `T`, the Lie algebra `𝔥` of `T`, and
character lattice `X*(T)` in the dual of `𝔥`. Let `κ` be a nondegenerate symmetric invariant
bilinear form on `𝔤`, normalised on each simple ideal so that long roots have square length `2`,
let `t` be its Casimir tensor and let `α` be a system of simple roots. Let `ħ` be a formal
parameter and `q = exp ħ`.

The Drinfeld category of `G` is the formal representation category `Rep_ħ G`, the full
subcategory of the topologically free `𝔤`-modules on the formal representations of `G`, with its
tensor product, with the associativity constraint given by the action of the
Knizhnik–Zamolodchikov associator `Φ_KZ(2 ħ t₁₂, 2 ħ t₂₃)` and with the braiding given by the
flip composed with the action of `exp (ħ t)`: it is the Drinfeld category structure of the tensor
`2 t` and of its Knizhnik–Zamolodchikov associator. The category `Rep_q G` consists of the finite-rank type-1 weight representations of the
quantum group `U_ħ(𝔤)` of the form induced by `κ`, with `q_i = q ^ ((α_i, α_i) / 2)`, whose
weights lie in `X*(T)`; it is braided by the universal R-matrix.

Then `𝔥` is a Cartan subalgebra of `𝔤`, so that roots and their lengths have their meaning. For
every such form `κ` and every system `α` of simple roots, the form induced by `κ` and `α`
are the form and simple roots of a symmetrizable Cartan matrix (`IsCartanForm`) and the simple
roots lie in `X*(T)`, so that the quantum group and its representations are defined; the
constraints above make `Rep_ħ G` a braided monoidal category,
the universal R-matrix makes `Rep_q G` a braided monoidal category,
and the two are equivalent as braided monoidal categories over `ℂ⟦ħ⟧`: some braided monoidal
functor from the first to the second, linear over `ℂ⟦ħ⟧`, is an equivalence of categories.

Catalogue: qt-thm-kohno-drinfeld-theorem
First proved or stated (we believe): Drinfeld (1989), Quasi-Hopf algebras; Drinfeld (1990), On quasitriangular quasi-Hopf algebras and a group closely connected with Gal(Q̄/Q). -/
theorem kohno_drinfeld {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
    [DecidableEq ι] (G T : Subgroup (GL n ℂ)) (hG : IsReductive G)
    (hconn : @IsConnected (GL n ℂ) (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
    (hT : IsMaximalTorus G T) :
    (lieSubalgebra G T).IsCartanSubalgebra ∧
      ∀ κ : LinearMap.BilinForm ℂ (lieAlgebra G), κ.Nondegenerate → κ.IsSymm →
        κ.lieInvariant (lieAlgebra G) → (lieSubalgebra G T).IsLongRootNormalized κ →
        ∀ α : ι → Module.Dual ℂ (lieSubalgebra G T), (lieSubalgebra G T).IsRootBase α →
          ∃ (_ : IsCartanForm ((lieSubalgebra G T).dualForm κ) α)
            (_ : Fact (∀ i, α i ∈ characterLattice G T))
            (_ : MonoidalCategory (IsFormalRep G).FullSubcategory)
            (_ : BraidedCategory (IsFormalRep G).FullSubcategory)
            (_ : BraidedCategory
              (HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)),
            TopologicallyFreeLieModule.IsDrinfeldCategory (IsFormalRep G)
              (2 • LieAlgebra.casimirTensor κ)
              (LieAlgebra.kzAssociator (lieAlgebra G) (2 • LieAlgebra.casimirTensor κ)) ∧
            (∀ M N : HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α,
              HadicWeightRep.IsRMatrixBraiding (β_ M N).hom) ∧
            ∃ (F : (IsFormalRep G).FullSubcategory ⥤
                HadicWeightRep (characterLattice G T) ((lieSubalgebra G T).dualForm κ) α)
              (_ : F.Braided) (_ : F.Additive), F.Linear (PowerSeries ℂ) ∧ F.IsEquivalence :=
  sorry
