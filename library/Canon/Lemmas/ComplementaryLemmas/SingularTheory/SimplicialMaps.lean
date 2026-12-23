import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.SingularKan
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Singular cohomology and maps of singular complexes

A map between the singular complexes of two spaces pulls back singular cochains, whether it comes
from a continuous map or not, and homotopic maps induce the same homomorphism in cohomology. So a
continuous map whose map of singular complexes is a weak homotopy equivalence of simplicial sets
induces an isomorphism in singular cohomology.

## Main results

* `ComplementaryLemmas.SingularTheory.pull g`: the homomorphism induced by a map of singular complexes.
* `ComplementaryLemmas.SingularTheory.bijective_map_of_isWeakEquivalence`: the criterion.
-/

universe u v w

open CategoryTheory Simplicial Opposite AlgebraicTopology HigherCat

namespace ComplementaryLemmas.SingularTheory

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (A : Type v) [AddCommGroup A] [Module R A]

/-- The singular complex of a space. -/
noncomputable abbrev sing (X : Type u) [TopologicalSpace X] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of X)

/-- The pull-back of cochains along a map of singular complexes. -/
def pullCochain (g : sing X ⟶ sing Y) (n : ℕ) :
    singularCochain Y A n →ₗ[R] singularCochain X A n :=
  LinearMap.funLeft R A (g.app (op ⦋n⦌))

/-- The pull-back of cochains commutes with the coboundary. -/
theorem singularCoboundary_pullCochain (g : sing X ⟶ sing Y) (n : ℕ) (φ : singularCochain Y A n) :
    singularCoboundary R X A n (pullCochain R A g n φ) =
      pullCochain R A g (n + 1) (singularCoboundary R Y A n φ) := by
  funext σ
  simp only [pullCochain, singularCoboundary, LinearMap.funLeft_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by rw [SSet.δ_naturality_apply]

/-- The homomorphism in cohomology induced by a map of singular complexes. -/
noncomputable def pull (g : sing X ⟶ sing Y) (n : ℕ) :
    singularCohomologyB R Y A n →ₗ[R] singularCohomologyB R X A n :=
  Submodule.mapQ _ _ ((pullCochain R A g n).restrict fun φ hφ =>
      (singularCoboundary_pullCochain R A g n φ).trans
        ((congrArg (pullCochain R A g (n + 1)) hφ).trans (map_zero _))) <| by
    rintro ⟨φ, hφ⟩ hb
    cases n with
    | zero =>
      obtain rfl : φ = 0 := hb
      exact map_zero (pullCochain R A g 0)
    | succ m =>
      obtain ⟨ψ, rfl⟩ := hb
      exact ⟨pullCochain R A g m ψ, singularCoboundary_pullCochain R A g m ψ⟩

/-- The chain map of a map of singular complexes. -/
noncomputable abbrev chainMap (g : sing X ⟶ sing Y) :
    ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of X) ⟶
      ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
        (ModuleCat.of R (ULift.{u} R))).obj (TopCat.of Y) :=
  SSet.chainComplexMap g (ModuleCat.of R (ULift.{u} R))

variable {A} in
/-- The value of a pulled back cochain on a chain is the value on the image of the chain. -/
theorem singularChainEval_pullCochain (g : sing X ⟶ sing Y) (n : ℕ) (φ : singularCochain Y A n)
    (c) :
    singularChainEval R n (pullCochain R A g n φ) c =
      singularChainEval R n φ (((chainMap R g).f n).hom c) := by
  have key : singularChainEval R n (pullCochain R A g n φ) =
      (singularChainEval R n φ).comp ((chainMap R g).f n).hom := by
    refine singularChain_linearMap_ext R fun σ => ?_
    have h := congrArg (fun g => g.hom (ULift.up 1 : ULift.{u} R))
      (SSet.ι_chainComplexMap_f _ _ g (ModuleCat.of R (ULift.{u} R)) σ)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [singularChainEval_singularSimplexChain]
    exact (singularChainEval_singularSimplexChain R φ _).symm.trans
      (congrArg (singularChainEval R n φ) h.symm)
  exact congrArg (fun k => k c) key

/-- The pull-backs of a cocycle along homotopic maps differ by a coboundary. -/
theorem pullCochain_sub_mem {g g' : sing X ⟶ sing Y} (H : SSet.Homotopy g g') (n : ℕ)
    (φ : singularCocyclesB R Y A n) :
    pullCochain R A g n φ - pullCochain R A g' n φ ∈ singularCoboundariesB R X A n := by
  let h : Homotopy (chainMap R g) (chainMap R g') :=
    H.chainComplexMap (ModuleCat.of R (ULift.{u} R)) (C := ModuleCat.{max u w} R)
  have hφ : singularCoboundary R Y A n (φ : singularCochain Y A n) = 0 := φ.2
  have hv (c) : singularChainEval R n (φ : singularCochain Y A n)
      ((prevD n h.hom).hom c) = 0 := by
    rw [Homotopy.prevD_chainComplex, ModuleCat.hom_comp, LinearMap.comp_apply, singularChainEval_d,
      hφ, map_zero, LinearMap.zero_apply]
  have hc (c) : singularChainEval R n (pullCochain R A g n φ - pullCochain R A g' n φ) c =
      singularChainEval R n (φ : singularCochain Y A n) ((dNext n h.hom).hom c) := by
    rw [map_sub, LinearMap.sub_apply, singularChainEval_pullCochain, singularChainEval_pullCochain,
      h.comm n, ModuleCat.hom_add, ModuleCat.hom_add, LinearMap.add_apply, LinearMap.add_apply,
      map_add, map_add, hv, add_zero, add_sub_cancel_right]
  cases n with
  | zero =>
    refine (singularChainEval_bijective R 0).1 (LinearMap.ext fun c => (hc c).trans ?_)
    rw [Homotopy.dNext_zero_chainComplex, map_zero (singularChainEval R 0)]
    exact map_zero _
  | succ m =>
    let L := (singularChainEval R (m + 1) (φ : singularCochain Y A (m + 1))).comp
      (h.hom m (m + 1)).hom
    refine ⟨(singularChainEvalEquiv R m).symm L, ?_⟩
    refine (singularChainEval_bijective R (m + 1)).1 (LinearMap.ext fun c => ?_)
    refine .trans ?_ (hc c).symm
    rw [← singularChainEval_d, Homotopy.dNext_succ_chainComplex]
    exact DFunLike.congr_fun ((singularChainEvalEquiv R m).apply_symm_apply L) _

/-- Homotopic maps of singular complexes induce the same homomorphism in cohomology. -/
theorem pull_eq_of_homotopy {g g' : sing X ⟶ sing Y} (H : SSet.Homotopy g g') (n : ℕ) :
    pull R A g n = pull R A g' n := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact (Submodule.Quotient.eq _).2 (pullCochain_sub_mem R A H n φ)

/-- A map that is the identity up to homotopy induces the identity in cohomology. -/
theorem pull_eq_id {g : sing X ⟶ sing X} (h : HomotopyClass.mk g = HomotopyClass.mk (𝟙 _)) (n : ℕ)
    (a : singularCohomologyB R X A n) : pull R A g n a = a := by
  let F : HomotopyClass (sing X) (sing X) → singularCohomologyB R X A n :=
    Quot.lift (fun g => pull R A g n a) fun _ _ ⟨H⟩ => by rw [pull_eq_of_homotopy R A H n]
  refine (congrArg F h).trans ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- A continuous map whose map of singular complexes is a weak homotopy equivalence induces
isomorphisms in singular cohomology. -/
theorem bijective_map_of_isWeakEquivalence {f : C(X, Y)}
    (hf : IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom f))) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map R A n f) := by
  obtain ⟨s, h₁, h₂⟩ := hf.exists_homotopyInverse
  refine Function.bijective_iff_has_inverse.2 ⟨pull R A s n, fun a => ?_, fun a => ?_⟩
  · refine .trans ?_ (pull_eq_id R A h₂ n a)
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  · refine .trans ?_ (pull_eq_id R A h₁ n a)
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl

end ComplementaryLemmas.SingularTheory
