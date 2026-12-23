/-
The intersection form of the standard surface by cup products.
-/
import Canon.Lemmas.Checks.Proofs.OneBoundarySurface
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CupForm

/-!
# The intersection form on `H_ℚ` as the cup product of dual classes

One of the two orientations of `F_g` has the rim run anticlockwise, seen from above, as its
boundary.  For this orientation the intersection form on `H₁(F_g; ℚ)` is the cup product of the
Lefschetz dual classes, evaluated on a chain with this boundary.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_rimChain`: such a chain exists.
* `FiniteTypeFoundations.CylinderLie.isIntersectionForm_iff_cupProduct`.
-/

open AlgebraicTopology Set Surface TopManifold
open scoped TensorProduct unitInterval

namespace FiniteTypeFoundations.CylinderLie

open SurfaceBoundary

/-- The boundary circle of a surface, run in either direction, bounds a chain whose class is the
fundamental class of an orientation. -/
theorem exists_chain_of_boundaryCircle {g : ℕ} {A : Type} [TopologicalSpace A]
    (hA : IsOfType A g 1 0) {γ : C(Circle, A)} (hγ : Function.Injective γ)
    (hrange : range γ = manifoldBoundary 2 A) : ∃ w : singularChain A 2,
      singularChainBoundary A 2 w =
        Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
      ∃ μ, IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 2 A) 2 w) := by
  obtain ⟨z, -, hz⟩ := Checks.OneBoundarySurface.exists_two_classes hA
  obtain ⟨ε, hε⟩ := exists_mulEquiv_circleLoop hA hγ hrange rfl
  let S : OneBoundary g := ⟨A, hA, z, (hz z).2 (.inl rfl), γ 1, hrange ▸ mem_range_self 1⟩
  obtain ⟨-, k, hk, -, -, -, w, hw, hcl⟩ :=
    S.exists_isIntersectionForm_symplectic hγ hrange rfl ε hε
  refine ⟨w, hw, (hz _).2 ?_⟩
  have hcl' : z = k • relChainClass (manifoldBoundary 2 A) 2 w := hcl
  rcases mul_self_eq_one_iff.1 hk with rfl | rfl
  · exact .inl (hcl'.trans (one_zsmul _)).symm
  · exact .inr (neg_eq_iff_eq_neg.1 (hcl'.trans (neg_one_zsmul _)).symm)

/-- **There is a chain of `F_g` bounded by the rim run anticlockwise**, and its class is the
fundamental class of an orientation. -/
theorem exists_rimChain (g : ℕ) : ∃ w : singularChain (standardSurface g) 2,
    singularChainBoundary (standardSurface g) 2 w =
      Finsupp.single (Hurewicz.pathSimplex (rimLoop g).symm) 1 ∧
    ∃ μ, IsRelativeFundamentalClass μ
      (relChainClass (manifoldBoundary 2 (standardSurface g)) 2 w) := by
  obtain ⟨γ, hγ, hrange, hrim⟩ := exists_rimCircle g
  have hx : γ 1 = surfaceBasepoint g := by simpa using hrim 0
  have hloop : (FundamentalGroup.circleLoop γ).cast hx.symm hx.symm = (rimLoop g).symm :=
    Path.ext (funext hrim)
  have hsimp : Hurewicz.pathSimplex (rimLoop g).symm =
      Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ) :=
    (congrArg Hurewicz.pathSimplex hloop).symm
  rw [hsimp]
  exact exists_chain_of_boundaryCircle (isOfType_standardSurface g) hγ hrange

/-- Two chains with the same boundary on the boundary circle have the same relative class. -/
theorem relChainClass_eq_of_isOfType {g : ℕ} {A : Type} [TopologicalSpace A]
    (hA : IsOfType A g 1 0) {x : A} (hx : x ∈ manifoldBoundary 2 A) {w w' : singularChain A 2}
    (h : singularChainBoundary A 2 w = singularChainBoundary A 2 w')
    (hS : singularChainBoundary A 2 w ∈ singularChainsIn A (manifoldBoundary 2 A) 1)
    (hz : ∃ μ, IsRelativeFundamentalClass μ (relChainClass (manifoldBoundary 2 A) 2 w')) :
    relChainClass (manifoldBoundary 2 A) 2 w = relChainClass (manifoldBoundary 2 A) 2 w' :=
  relChainClass_eq_of_boundary_eq
    (OneBoundary.subsingleton_homology_two ⟨A, hA, _, hz, x, hx⟩) h hS

/-- **The intersection form by cup products.**  Let `w` be a chain of `F_g` whose boundary is the
rim run anticlockwise seen from above, so that `w` represents `[F_g, ∂F_g]` for the orientation of
`F_g` which induces this orientation of its boundary; there is one (`exists_rimChain`).  A form on
`H_ℚ` is the intersection form if and only if, for all cocycles `α`, `β` of `(F_g, ∂F_g)`, the
intersection number of the dual classes `α ∩ w` and `β ∩ w` is the value of `α ∪ β` on `w`. -/
theorem isIntersectionForm_iff_cupProduct {g : ℕ}
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    {w : singularChain (standardSurface g) 2}
    (hw : singularChainBoundary (standardSurface g) 2 w =
      Finsupp.single (Hurewicz.pathSimplex (rimLoop g).symm) 1) :
    IsIntersectionForm ω ↔
      ∀ α ∈ relativeCocycles ℤ (standardSurface g) ℤ (manifoldBoundary 2 (standardSurface g)) 1,
      ∀ β ∈ relativeCocycles ℤ (standardSurface g) ℤ (manifoldBoundary 2 (standardSurface g)) 1,
      ω ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ℤ (singularChainComplexB ℤ (standardSurface g)) 1
          ((singularChainLinearEquivFinsupp ℤ (standardSurface g) 1).symm (capChain 1 1 2 α w)))
        ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ℤ (singularChainComplexB ℤ (standardSurface g)) 1
          ((singularChainLinearEquivFinsupp ℤ (standardSurface g) 1).symm (capChain 1 1 2 β w))) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) w := by
  obtain ⟨w', hw', hz'⟩ := exists_rimChain g
  have hS : singularChainBoundary (standardSurface g) 2 w ∈
      singularChainsIn (standardSurface g) (manifoldBoundary 2 (standardSurface g)) 1 := by
    classical
    rw [hw]
    refine (mem_singularChainsIn_iff _).2 fun s hs t => ?_
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs)]
    exact range_rimLoop.subset (mem_range_self _)
  have hp : surfaceBasepoint g ∈ manifoldBoundary 2 (standardSurface g) :=
    range_rimLoop.subset ⟨0, (rimLoop g).source⟩
  have hz : ∃ μ, IsRelativeFundamentalClass μ
      (relChainClass (manifoldBoundary 2 (standardSurface g)) 2 w) := by
    rw [relChainClass_eq_of_isOfType (isOfType_standardSurface g) hp (hw.trans hw'.symm) hS hz']
    exact hz'
  rw [isIntersectionForm_iff_cup hw hz hp]
  let S : OneBoundary g := ⟨standardSurface g, isOfType_standardSurface g, _, hz, _, hp⟩
  have key := S.isIntersectionForm_iff_forall_cocycles hS rfl
  constructor
  · rintro ⟨Q, hQ, h⟩ α hα β hβ
    exact (h _ _).trans (congrArg Int.cast ((key Q).1 hQ α hα β hβ))
  · intro h
    obtain ⟨Q, hQ, -⟩ := exists_isIntersectionForm hw hz hp
    refine ⟨Q, hQ, fun x y => ?_⟩
    obtain ⟨α, hα, rfl⟩ := S.exists_cycleClass_capChain_eq hS rfl x
    obtain ⟨β, hβ, rfl⟩ := S.exists_cycleClass_capChain_eq hS rfl y
    exact (h α hα β hβ).trans (congrArg Int.cast ((key Q).1 hQ α hα β hβ)).symm

end FiniteTypeFoundations.CylinderLie
