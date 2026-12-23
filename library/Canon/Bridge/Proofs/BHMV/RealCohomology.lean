/-
First real cohomology in the two parts of the library: cocycles modulo coboundaries against homomorphisms
on first homology.
-/
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Canon.Other.Proofs.Manifold.Surface.CupForm
import Canon.Other.Proofs.Manifold.RealFirstCohomology

/-!
# First real cohomology in the two parts of the library

`AlgebraicTopology.singularCohomologyB ℝ X ℝ 1` is made of cochains, `Canon.RealFirstCohomology X`
of additive maps on first homology.  Evaluating a cocycle on cycles gives a linear isomorphism of
the two, natural in the space, and the class of a cocycle is represented by that cocycle.

## Main results

* `AlgebraicTopology.otherRealCohomologyEquiv`: the linear isomorphism.
* `AlgebraicTopology.isRepresentedBy_otherRealCohomologyEquiv_mk`: the class of a cocycle is
  represented by it.
* `AlgebraicTopology.otherRealCohomologyEquiv_map`: naturality.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- A cochain on singular simplices as a function of the maps that give them. -/
def otherCochain {A : Type} (φ : singularCochain X A n) : Canon.SingularSimplex X n → A :=
  fun σ => φ (SingularSimplex.ofMap σ)

/-- The two evaluations of a cochain on a chain agree. -/
theorem evalChain_otherCochain {A : Type} [AddCommGroup A] (φ : singularCochain X A n)
    (z : singularChain X n) :
    Canon.evalChain (otherCochain φ) (otherChainEquiv X n z) =
      Finsupp.linearCombination ℤ φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c =>
    rw [otherChainEquiv_apply, chainToOther_single, map_zsmul, Canon.evalChain_toChain,
      otherCochain, SingularSimplex.ofMap_toMap, Finsupp.linearCombination_single]

/-- A cocycle vanishes on the boundaries of chains of the other part of the library. -/
theorem evalChain_otherCochain_boundary (φ : singularCocyclesB ℝ X ℝ 1)
    (w : Canon.singularChains X 2) :
    Canon.evalChain (otherCochain φ.1) (Canon.singularBoundary X 1 w) = 0 := by
  obtain ⟨w, rfl⟩ := (otherChainEquiv X 2).surjective w
  have hφ : singularCoboundary ℝ X ℝ 1 φ.1 = 0 := φ.2
  rw [← otherChainEquiv_boundary, evalChain_otherCochain,
    ← linearCombination_singularCoboundary_eq (R := ℝ), hφ, Finsupp.linearCombination_zero,
    LinearMap.zero_apply]

/-- The homomorphism on first homology given by the values of a cocycle on cycles. -/
def cocycleHom (φ : singularCocyclesB ℝ X ℝ 1) : Canon.RealFirstCohomology X :=
  AddMonoidHom.liftOfSurjective (Canon.cycleClass X 0) Canon.cycleClass_surjective
    ⟨(Canon.evalChain (otherCochain φ.1)).comp (Canon.singularCycles X 0).subtype, fun z hz => by
      obtain ⟨w, hw⟩ := (Canon.cycleClass_eq_zero_iff z).1 hz
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, ← hw,
        evalChain_otherCochain_boundary]⟩

/-- The homomorphism of a cocycle takes the value of the cocycle at the class of a cycle. -/
theorem cocycleHom_cycleClass (φ : singularCocyclesB ℝ X ℝ 1) (z : Canon.singularCycles X 0) :
    cocycleHom φ (Canon.cycleClass X 0 z) = Canon.evalChain (otherCochain φ.1) z.1 :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

/-- The homomorphism of a cocycle is represented by the cocycle. -/
theorem isRepresentedBy_cocycleHom (φ : singularCocyclesB ℝ X ℝ 1) :
    Canon.RealFirstCohomology.IsRepresentedBy (cocycleHom φ) (otherCochain φ.1) :=
  fun z => (cocycleHom_cycleClass φ z).symm

/-- Evaluation of cocycles on cycles, as a linear map. -/
def cocycleHomₗ (X : Type) [TopologicalSpace X] :
    singularCocyclesB ℝ X ℝ 1 →ₗ[ℝ] Canon.RealFirstCohomology X where
  toFun := cocycleHom
  map_add' φ ψ := AddMonoidHom.ext fun h => by
    obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective h
    exact ((isRepresentedBy_cocycleHom (φ + ψ)) z).symm.trans
      (((isRepresentedBy_cocycleHom φ).add (isRepresentedBy_cocycleHom ψ)) z)
  map_smul' r φ := AddMonoidHom.ext fun h => by
    obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective h
    exact ((isRepresentedBy_cocycleHom (r • φ)) z).symm.trans
      (((isRepresentedBy_cocycleHom φ).smul r) z)

/-- The cocycles that vanish on all cycles are the coboundaries. -/
theorem ker_cocycleHomₗ (X : Type) [TopologicalSpace X] :
    LinearMap.ker (cocycleHomₗ X) =
      (singularCoboundariesB ℝ X ℝ 1).submoduleOf (singularCocyclesB ℝ X ℝ 1) := by
  ext φ
  simp only [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply, singularCoboundariesB, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := Canon.exists_eq_sub_vertex (a := otherCochain φ.1) fun z hz => by
      rw [← cocycleHom_cycleClass φ ⟨z, hz⟩]
      exact DFunLike.congr_fun h _
    refine ⟨fun s => f (SingularSimplex.toMap s), funext fun s => ?_⟩
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    refine Eq.trans ?_ (hf σ).symm
    have hface : ∀ k : Fin 2, Canon.SingularSimplex.face σ k =
        Canon.SingularSimplex.vertex σ (k.succAbove 0) := fun k =>
      ContinuousMap.ext fun p => congrArg σ (congrArg (fun f => stdSimplex.map f p)
        (funext fun x => congrArg _ (Subsingleton.elim (α := Fin 1) x 0)))
    have h0 : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 0
        (SingularSimplex.ofMap σ)) = Canon.SingularSimplex.vertex σ 1 := by
      rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]; exact hface 0
    have h1 : SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 1
        (SingularSimplex.ofMap σ)) = Canon.SingularSimplex.vertex σ 0 := by
      rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]; exact hface 1
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, h0, h1]
    simp [sub_eq_add_neg]
  · rintro ⟨f, hf⟩
    refine AddMonoidHom.ext fun h => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := Canon.cycleClass_surjective h
    obtain ⟨z, rfl⟩ := (otherChainEquiv X 1).surjective z
    have hz0 : singularChainBoundary X 1 z = 0 := by
      apply (otherChainEquiv X 0).injective
      rw [otherChainEquiv_boundary, map_zero]
      exact hz
    refine (cocycleHom_cycleClass φ ⟨_, hz⟩).trans ?_
    rw [evalChain_otherCochain, ← hf, linearCombination_singularCoboundary_eq, hz0, map_zero]
    rfl

/-- Every class of the other part of the library is the homomorphism of a cocycle. -/
theorem cocycleHom_surjective :
    Function.Surjective (cocycleHom : _ → Canon.RealFirstCohomology X) := by
  intro u
  obtain ⟨a, ha⟩ := Canon.exists_cochain_eq_cycleClass u
  have hcoc : (fun s => a (SingularSimplex.toMap s)) ∈ singularCocyclesB ℝ X ℝ 1 := by
    refine LinearMap.mem_ker.2 (funext fun s => ?_)
    obtain ⟨σ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = s := ⟨_, SingularSimplex.ofMap_toMap s⟩
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
    simp only [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap, Pi.zero_apply]
    have h := Canon.isRealOneCocycle_of_cycleClass ha σ
    rw [← Canon.SingularSimplex.face_two_eq_edge, ← Canon.SingularSimplex.face_one_eq_edge,
      ← Canon.SingularSimplex.face_zero_eq_edge] at h
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two,
      neg_one_sq]
    simp only [Canon.SingularSimplex.face] at h
    linarith
  refine ⟨⟨_, hcoc⟩, AddMonoidHom.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective h
  rw [cocycleHom_cycleClass, ← ha z]
  exact congrArg (fun b => Canon.evalChain b z.1)
    (funext fun σ => congrArg a (SingularSimplex.toMap_ofMap σ))

/-- First real cohomology is the same in the two parts of the library. -/
def otherRealCohomologyEquiv (X : Type) [TopologicalSpace X] :
    singularCohomologyB ℝ X ℝ 1 ≃ₗ[ℝ] Canon.RealFirstCohomology X :=
  (Submodule.quotEquivOfEq _ _ (ker_cocycleHomₗ X).symm).trans
    ((cocycleHomₗ X).quotKerEquivOfSurjective cocycleHom_surjective)

/-- The isomorphism sends the class of a cocycle to its homomorphism. -/
theorem otherRealCohomologyEquiv_mk (φ : singularCocyclesB ℝ X ℝ 1) :
    otherRealCohomologyEquiv X (Submodule.Quotient.mk φ) = cocycleHom φ := rfl

/-- The class of a cocycle is represented by the cocycle. -/
theorem isRepresentedBy_otherRealCohomologyEquiv_mk (φ : singularCocyclesB ℝ X ℝ 1) :
    Canon.RealFirstCohomology.IsRepresentedBy
      (otherRealCohomologyEquiv X (Submodule.Quotient.mk φ)) (otherCochain φ.1) := by
  rw [otherRealCohomologyEquiv_mk]
  exact isRepresentedBy_cocycleHom φ

/-- The isomorphism commutes with pull-back. -/
theorem otherRealCohomologyEquiv_map (f : C(X, Y)) (c : singularCohomologyB ℝ Y ℝ 1) :
    otherRealCohomologyEquiv X (singularCohomologyB.map ℝ ℝ 1 f c) =
      Canon.RealFirstCohomology.map f (otherRealCohomologyEquiv Y c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [singularCohomologyB.map_mk, otherRealCohomologyEquiv_mk, otherRealCohomologyEquiv_mk]
  refine AddMonoidHom.ext fun h => ?_
  obtain ⟨z, rfl⟩ := Canon.cycleClass_surjective h
  have hz : Canon.pushChain f 1 z.1 ∈ Canon.singularCycles Y 0 := by
    show Canon.singularBoundary Y 0 _ = 0
    rw [← Canon.pushChain_singularBoundary, show Canon.singularBoundary X 0 z.1 = 0 from z.2,
      map_zero]
  refine (cocycleHom_cycleClass _ z).trans (Eq.symm ?_)
  show cocycleHom φ (Canon.singularHomologyMap 1 f (Canon.cycleClass X 0 z)) = _
  rw [Canon.singularHomologyMap_cycleClass f z hz, cocycleHom_cycleClass]
  obtain ⟨z₀, hz₀⟩ := (otherChainEquiv X 1).surjective z.1
  show Canon.evalChain (otherCochain φ.1) (Canon.pushChain f 1 z.1) = _
  rw [← hz₀, ← otherChainEquiv_mapDomain, evalChain_otherCochain, evalChain_otherCochain,
    Finsupp.linearCombination_mapDomain]
  rfl

/-- The inverse isomorphism commutes with pull-back. -/
theorem otherRealCohomologyEquiv_symm_map (f : C(X, Y)) (u : Canon.RealFirstCohomology Y) :
    (otherRealCohomologyEquiv X).symm (Canon.RealFirstCohomology.map f u) =
      singularCohomologyB.map ℝ ℝ 1 f ((otherRealCohomologyEquiv Y).symm u) := by
  rw [LinearEquiv.symm_apply_eq, otherRealCohomologyEquiv_map, LinearEquiv.apply_symm_apply]

end AlgebraicTopology

end
