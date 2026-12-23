/-
Lemmas only: the maximal abelian covering maps to every covering with commutative group.
-/
import Canon.Lemmas.Covering.KernelCovering
import Canon.Lemmas.Covering.MaximalAbelianExistence
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.CWComplex.CoveringBaseChange
import Canon.Lemmas.Covering.MaximalAbelianCircle

/-!
# Maps out of the maximal abelian covering

A covering with commutative group has trivial holonomy on null-homologous loops, so the maximal
abelian covering maps to it, equivariantly along a homomorphism out of the first homology which
takes the class of a closed curve to the translation between the ends of any of its lifts.

## Main results

* `IsMaximalAbelianCovering.exists_equivariant_lift`: the map and the homomorphism.
* `IsQuotientCoveringMap.forall_add_one_eq_smul`: lifts of periodic curves.
-/

open CategoryTheory AlgebraicTopology Topology SingularHomology

/-- A lift of a periodic curve whose ends differ by `g` is equivariant along the unit shift. -/
theorem IsQuotientCoveringMap.forall_add_one_eq_smul {F A G : Type*} [TopologicalSpace F]
    [TopologicalSpace A] [Group G] [MulAction G F] {q : F → A} (hq : IsQuotientCoveringMap q G)
    {Λ : C(ℝ, F)} {g : G} (hg : Λ 1 = g • Λ 0) (hΛ : ∀ x, q (Λ (x + 1)) = q (Λ x)) (x : ℝ) :
    Λ (x + 1) = g • Λ x := by
  have := hq.toContinuousConstSMul
  exact congrFun (hq.isCoveringMap.eq_of_comp_eq (g₁ := fun y => Λ (y + 1))
    (g₂ := fun y => g • Λ y) (by fun_prop) (by fun_prop)
    (funext fun y => (hΛ y).trans (hq.map_smul g).symm) 0 (by simpa using hg)) x

namespace IsMaximalAbelianCovering

variable {E F X : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  [AddAction (integralH1 X) E] {p : C(E, X)}

/-- A loop of the total space projects to the zero class. -/
theorem loopClass_map_eq_zero (hp : IsMaximalAbelianCovering p) (e : E)
    (a : FundamentalGroup E e) :
    Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) (p e)
      (Additive.ofMul (FundamentalGroup.map p e a)) = 0 := by
  induction a using Quotient.inductionOn with
  | _ γ =>
    let σ : C(stdSimplex ℝ (Fin 2), E) :=
      ⟨fun s => γ (stdSimplexHomeomorphUnitInterval s), by fun_prop⟩
    have hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0) := by
      show γ 1 = γ 0
      rw [γ.target, γ.source]
    obtain ⟨z, hz, h0⟩ := hp.exists_cycles_of_loop σ hσ
    obtain ⟨z', hz', hc⟩ := exists_cycles_homologyπ_eq_loopClass_of_simplex (p.comp σ)
      (γ.map p.continuous) fun t => by simp [σ]
    rw [Torsion.iCycles_injective _ 1 (hz'.trans hz.symm), h0] at hc
    exact hc.symm

/-- **The maximal abelian covering maps to every covering with commutative group**, along a
homomorphism which takes the class of a closed curve to the translation between the ends of its
lifts. -/
theorem exists_equivariant_lift [LocallyPathConnectedSpace X] (hp : IsMaximalAbelianCovering p)
    {G : Type} [CommGroup G] [MulAction G F] {q : F → X} (hq : IsQuotientCoveringMap q G) :
    ∃ (θ : Multiplicative (integralH1 X) →* G) (L : C(E, F)), (∀ x, q (L x) = p x) ∧
      (∀ (c : Multiplicative (integralH1 X)) (x : E), L (c.toAdd +ᵥ x) = θ c • L x) ∧
      ∀ (γ : C(Circle, X)) (Λ : C(ℝ, F)) (g : G),
        (∀ x, q (Λ x) = γ (Circle.exp (2 * Real.pi * x))) → Λ 1 = g • Λ 0 →
          θ (Multiplicative.ofAdd (integralH1.map γ integralH1.circleGenerator)) = g := by
  have := hq.toContinuousConstSMul
  have := hp.2.1
  have : LocallyPathConnectedSpace E := hp.isCoveringMap.locallyPathConnectedSpace
  have : PathConnectedSpace X := hp.pathConnectedSpace_base
  obtain ⟨x₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨y₀, hy₀⟩ := hq.surjective (p x₀)
  -- null-homologous loops have trivial holonomy
  let ξ : FundamentalGroup X (p x₀) →* G :=
    ({ toFun := MulOpposite.unop, map_one' := rfl, map_mul' := fun _ _ => mul_comm _ _ } :
      Gᵐᵒᵖ →* G).comp (hq.fundamentalGroupToMulOpposite ⟨y₀, hy₀⟩)
  have le : (FundamentalGroup.map p x₀).range ≤
      (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ hy₀).range := by
    rintro _ ⟨a, rfl⟩
    rw [hq.range_mapOfEq ⟨y₀, hy₀⟩ hy₀, MonoidHom.mem_ker]
    refine MulOpposite.unop_injective ?_
    show ξ _ = 1
    have h0 : Abelianization.of (FundamentalGroup.map p x₀ a) = 1 := by
      have h := hp.loopClass_map_eq_zero x₀ a
      rw [← Hurewicz.hurewiczAddEquiv_apply, map_eq_zero_iff _
        (Hurewicz.hurewiczAddEquiv _ _).injective] at h
      exact h
    rw [← Abelianization.lift_apply_of ξ, h0, map_one]
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    hq.isCoveringMap.existsUnique_continuousMap_lifts_of_range_le hy₀ le
  have hL' : ∀ x, q (L x) = p x := congrFun hL
  have := hp.1.toMultiplicative.toContinuousConstSMul
  choose θ hθ using fun c : Multiplicative (integralH1 X) =>
    RelCWComplex.exists_smul_eq_of_comp_eq hq L
      (L.comp ⟨fun x => c • x, continuous_const_smul c⟩) fun x => by
        show q (L x) = q (L (c • x))
        rw [hL', hL']
        exact (hp.apply_vadd c.toAdd x).symm
  have hθ' : ∀ (c : Multiplicative (integralH1 X)) (x : E), L (c.toAdd +ᵥ x) = θ c • L x :=
    fun c x => (hθ c x).symm
  have hcancel := hq.isCancelSMul
  have hmul : ∀ c d, θ (c * d) = θ c * θ d := fun c d =>
    hcancel.right_cancel' _ _ (L x₀) <| by
      rw [← hθ', toAdd_mul, add_vadd, hθ', hθ', mul_smul]
  refine ⟨MonoidHom.mk' θ hmul, L, hL', hθ', fun γ Λ g hΛ hg => ?_⟩
  obtain ⟨Λ₀, h₀, h₁⟩ := hp.exists_lift_circle γ
  obtain ⟨k, hk⟩ := RelCWComplex.exists_smul_eq_of_comp_eq hq (L.comp Λ₀) Λ fun x => by
    show q (L (Λ₀ x)) = q (Λ x)
    rw [hL', h₀, hΛ]
  refine hcancel.right_cancel' _ _ (k • L (Λ₀ 0)) ?_
  show θ _ • k • L (Λ₀ 0) = g • k • L (Λ₀ 0)
  rw [show k • L (Λ₀ 0) = Λ 0 from hk 0, ← hg, ← hk 1, ← hk 0]
  show θ _ • k • L (Λ₀ 0) = k • L (Λ₀ 1)
  rw [h₁, show integralH1.map γ integralH1.circleGenerator +ᵥ Λ₀ 0 =
    (Multiplicative.ofAdd (integralH1.map γ integralH1.circleGenerator)).toAdd +ᵥ Λ₀ 0 from rfl,
    hθ', smul_smul, smul_smul, mul_comm]

end IsMaximalAbelianCovering
