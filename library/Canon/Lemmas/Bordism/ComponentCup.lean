/-
The cup product of cohomology classes carried by different connected components.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Duality.SmallCochains

/-!
# Classes of different connected components have zero cup product pairing

A singular simplex is connected, so it lies in one connected component of the space.  A cocycle
whose class vanishes on the complement of a component can therefore be replaced, within its
class, by a cocycle which vanishes on every simplex outside that component, and the cup product
of two such cocycles for two different components vanishes on every simplex.  Hence the cup
product pairing of a closed oriented manifold vanishes on two classes carried by different
components, and a subgroup of the first cohomology of a closed oriented surface which is
Lagrangian component by component is isotropic for the pairing of the whole surface.

## Main results

* `AlgebraicTopology.exists_cocycle_vanishing_off`: a class which vanishes on a subset has a
  cocycle which vanishes on the simplices inside the subset.
* `BordismB.ClosedOrientedManifold.IsCupPairing.apply_eq_zero_of_connectedComponent_ne`: the
  pairing of two classes carried by different components is zero.
* `BordismB.ClosedOrientedManifold.IsCupLagrangian.apply_eq_zero`: a Lagrangian subgroup
  of a closed oriented surface is isotropic.
-/

open CategoryTheory Simplicial Opposite Set

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
  [Module R A]

/-- The inclusion of `U` carries the restricted simplex back to the simplex. -/
theorem map_val_restrictSimplex {n : ℕ} (U : Set X)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (h : ∀ z, SingularSimplex.toMap σ z ∈ U) :
    (TopCat.toSSet.map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)))).app (op ⦋n⦌) (restrictSimplex σ h) =
      σ :=
  (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).injective rfl

/-- The points of a face, or of any simplex obtained from a singular simplex by a map of the
simplex category, are points of the simplex. -/
theorem toMap_map_mem {m n : ℕ} (U : Set X) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (h : ∀ z, SingularSimplex.toMap σ z ∈ U)
    (z : stdSimplex ℝ (Fin (m + 1))) :
    SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map θ.op σ) z ∈ U :=
  h (stdSimplex.map θ.toOrderHom z)

/-- **A singular simplex lies in one connected component**: for a point `x` of the space, either
all points of the simplex lie in the connected component of `x`, or none does. -/
theorem toMap_mem_connectedComponent_or {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (x : X) :
    (∀ z, SingularSimplex.toMap σ z ∈ connectedComponent x) ∨
      ∀ z, SingularSimplex.toMap σ z ∈ (connectedComponent x)ᶜ := by
  by_cases h : ∃ z₀, SingularSimplex.toMap σ z₀ ∈ connectedComponent x
  · obtain ⟨z₀, hz₀⟩ := h
    refine Or.inl fun z => ?_
    rw [connectedComponent_eq hz₀]
    exact (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_connectedComponent
      (mem_range_self z₀) (mem_range_self z)
  · exact Or.inr fun z hz => h ⟨z, hz⟩

/-- **A class which vanishes on a subset has a cocycle which vanishes inside the subset.**  If
the restriction of a cohomology class of degree `n + 1` to a subset `U` is zero, the class is
the class of a cocycle whose value on every singular simplex with all its points in `U` is
zero: a cocycle `φ₀` of the class restricts to the coboundary of a cochain `χ` of `U`, and `χ`,
extended by zero to the simplices that are not inside `U`, has a coboundary which agrees with
`φ₀` on the simplices inside `U`. -/
theorem exists_cocycle_vanishing_off {n : ℕ} (U : Set X)
    (a : singularCohomologyB R X A (n + 1))
    (ha : singularCohomologyB.map R A (n + 1)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) a = 0) :
    ∃ φ : singularCocyclesB R X A (n + 1), Submodule.Quotient.mk φ = a ∧
      ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌,
        (∀ z, SingularSimplex.toMap σ z ∈ U) → φ.1 σ = 0 := by
  obtain ⟨φ₀, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff, coe_singularCocycleMap,
    mem_singularCoboundaries_succ_iff] at ha
  obtain ⟨χ, hχ⟩ := ha
  let χ' : singularCochain X A n := extendByZero U χ
  have hcob : singularCoboundary R X A n χ' ∈ singularCoboundariesB R X A (n + 1) :=
    mem_singularCoboundaries_succ_iff.2 ⟨χ', rfl⟩
  refine ⟨⟨φ₀.1 - singularCoboundary R X A n χ', Submodule.sub_mem _ φ₀.2
    (mem_singularCocycles_of_mem_singularCoboundaries R X A (n + 1) hcob)⟩, ?_, fun σ hσ => ?_⟩
  · refine singularCohomologyB.mk_eq_mk_iff.2 ?_
    have e : φ₀.1 - singularCoboundary R X A n χ' - φ₀.1 = -singularCoboundary R X A n χ' := by
      abel
    change φ₀.1 - singularCoboundary R X A n χ' - φ₀.1 ∈ _
    rw [e]
    exact Submodule.neg_mem _ hcob
  · have h1 : singularCoboundary R X A n χ' σ =
        singularCoboundary R ↥U A n χ (restrictSimplex σ hσ) := by
      rw [singularCoboundary_apply_eq_sum, singularCoboundary_apply_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ∀ z, SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) z ∈ U :=
        toMap_map_mem U (SimplexCategory.δ i) σ hσ
      have e : χ' ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
          χ (restrictSimplex ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) hi) :=
        extendByZero_apply_of_mem χ _ hi
      rw [e]
      rfl
    change φ₀.1 σ - singularCoboundary R X A n χ' σ = 0
    rw [h1, hχ, singularCochainMap_apply, map_val_restrictSimplex, sub_self]

end AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

open AlgebraicTopology

/-- **Classes carried by different connected components have zero cup product pairing.**  On a
closed oriented surface, if `a` vanishes on the complement of the connected component of `x`,
`b` vanishes on the complement of the connected component of `y`, and the two components are
different, then the cup product pairing of `a` and `b` is zero: `a` and `b` have cocycles which
vanish on the simplices outside these components, and every singular simplex lies in one
component, so the cup product of the two cocycles vanishes on every simplex. -/
theorem IsCupPairing.apply_eq_zero_of_connectedComponent_ne {S : ClosedOrientedManifold 2}
    {R : Type*} [CommRing R] {β : LinearMap.BilinForm R (singularCohomologyB R S.carrier R 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) R β) {x y : S.carrier}
    (hxy : connectedComponent x ≠ connectedComponent y)
    {a b : singularCohomologyB R S.carrier R 1}
    (ha : singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent x)ᶜ, S.carrier)) a = 0)
    (hb : singularCohomologyB.map R R 1
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponent y)ᶜ, S.carrier)) b = 0) :
    β a b = 0 := by
  obtain ⟨z, -, h⟩ := hβ
  obtain ⟨φ, rfl, hφ⟩ := exists_cocycle_vanishing_off (n := 0) _ a ha
  obtain ⟨ψ, rfl, hψ⟩ := exists_cocycle_vanishing_off (n := 0) _ b hb
  have h0 : cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1 = 0 := by
    funext τ
    rw [cochainCup_apply]
    rcases toMap_mem_connectedComponent_or τ x with hτ | hτ
    · have hτ' : ∀ w, SingularSimplex.toMap τ w ∈ (connectedComponent y)ᶜ := fun w hw =>
        hxy ((connectedComponent_eq (hτ w)).trans (connectedComponent_eq hw).symm)
      rw [hψ _ (toMap_map_mem _ (backFace 1 (1 + 1)) τ hτ')]
      simp
    · rw [hφ _ (toMap_map_mem _ (frontFace 1 (1 + 1)) τ hτ)]
      simp
  rw [h, h0]
  simp

/-- **A Lagrangian subgroup is isotropic.**  A subgroup of the first integral cohomology of a
closed oriented surface which is Lagrangian, component by component, is isotropic for the cup
product pairing of the whole surface: two of its classes in the summand of one component pair
to zero because the part in this summand is Lagrangian there, and classes in the summands of
different components always pair to zero. -/
theorem IsCupLagrangian.apply_eq_zero {S : ClosedOrientedManifold 2}
    {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hL : S.IsCupLagrangian L)
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) : ∀ a ∈ L, ∀ b ∈ L, β a b = 0 := by
  obtain ⟨β', hβ', hsup, hlag⟩ := hL
  obtain rfl : β' = β := IsCupPairing.eq (k := 1) hβ' hβ
  have key : ∀ (x y : S.carrier), ∀ a ∈ L ⊓ S.componentClasses x,
      ∀ b ∈ L ⊓ S.componentClasses y, β' a b = 0 := by
    intro x y a ha b hb
    by_cases hxy : connectedComponent x = connectedComponent y
    · have e : ∀ U V : Set S.carrier, U = V →
          LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, S.carrier))) =
          LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
            (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Vᶜ, S.carrier))) := by
        rintro U V rfl
        rfl
      have hb' : b ∈ S.componentClasses x := by
        have h2 : b ∈ LinearMap.ker (singularCohomologyB.map ℤ ℤ 1 (⟨Subtype.val,
            continuous_subtype_val⟩ : C(↥(connectedComponent y)ᶜ, S.carrier))) := hb.2
        rw [← e _ _ hxy] at h2
        exact h2
      exact (hlag x).1 ⟨a, ha.2⟩ ha.1 ⟨b, hb'⟩ hb.1
    · exact hβ'.apply_eq_zero_of_connectedComponent_ne hxy (LinearMap.mem_ker.1 ha.2)
        (LinearMap.mem_ker.1 hb.2)
  intro a ha b hb
  rw [hsup] at ha hb
  refine Submodule.iSup_induction _ (motive := fun a => β' a b = 0) ha (fun x a' ha' => ?_)
    (by simp) (fun a₁ a₂ h₁ h₂ => by rw [map_add, LinearMap.add_apply, h₁, h₂, add_zero])
  exact Submodule.iSup_induction _ (motive := fun b => β' a' b = 0) hb
    (fun y b' hb' => key x y a' ha' b' hb') (by simp)
    (fun b₁ b₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])

end BordismB.ClosedOrientedManifold
