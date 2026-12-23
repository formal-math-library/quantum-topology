/-
The mapping classes of a bordered surface read on the stabiliser of the surface word.
-/
import Canon.Bridge.Proofs.Surface.BorderedIntersectionForm
import Canon.Casson.Morita.Proofs.Core.Signature
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.HandleTwist
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.JohnsonValue
import Canon.LinearAlgebra.TripleContraction
import Canon.Surface.ToHomeoMod
import Canon.Surface.TorelliGroup

/-!
# The bordered surface and the stabiliser of the surface word

A boundary word frame of the fundamental group at a point of the boundary reads a mapping class as
an automorphism of the free group that fixes the surface word, its action on homology as the class
matrix, and the contraction of Johnson's homomorphism as the negative of the crossed homomorphism
of the word model.

## Main results

* `FiniteTypeFoundations.MoritaCore.frameHom`: the homomorphism to the stabiliser.
* `FiniteTypeFoundations.MoritaCore.homologyAction_frameVec`: the action on homology.
* `FiniteTypeFoundations.MoritaCore.tripleContraction_eq_neg_crossed`: Johnson's homomorphism.
-/

open CategoryTheory AlgebraicTopology Matrix Function
open scoped Manifold ContDiff commutatorElement

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer)

variable {g : ℕ}

/-- The function of the form vanishes on the third term of the lower central series. -/
theorem formFun_eq_zero_of_mem {x : FreeGroup (Fin g ⊕ Fin g)}
    (h : x ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    cl x = 0 ∧ formFun x = 0 := by
  have h1 : ∀ y ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1, cl y = 0 := by
    intro y hy
    obtain ⟨n, a, b, rfl⟩ := Subgroup.exists_prod_commutatorElement hy
    clear hy
    induction n with
    | zero => simp
    | succ n ih => simp [List.ofFn_succ, ih]
  refine (Subgroup.closure_le (K := ({
    carrier := {y | cl y = 0 ∧ formFun y = 0}
    one_mem' := ⟨cl_one, quadraticLift_one _ _⟩
    mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [formFun_mul, ha.1, ha.2, hb.2]⟩
    inv_mem' := fun {a} ha => ⟨by simp [ha.1], by
      have h := formFun_mul a a⁻¹
      rw [mul_inv_cancel, 
        show formFun (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 from quadraticLift_one _ _,
        ha.1, ha.2] at h
      simpa using h.symm⟩ } : Subgroup (FreeGroup (Fin g ⊕ Fin g))))).2 ?_ h
  rintro _ ⟨u, hu, v, -, rfl⟩
  refine ⟨cl_commutator u v, ?_⟩
  have h := quadraticLift_prod_commutator (fun a => Pi.single a (1 : ℤ)) omega (n := 1)
    (fun _ => u) (fun _ => v)
  simp [List.ofFn_succ, ← cl.eq_1, h1 u hu] at h
  exact h

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x₀ : S}

/-- The endomorphism of the free group of a diffeomorphism in a frame. -/
private def frameEnd (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (f : Surface.diffeoGroup o (∅ : Set S)) :
    FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g) :=
  E.toMonoidHom.comp
    ((FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)).comp
      E.symm.toMonoidHom)

/-- The endomorphism of a product. -/
private theorem frameEnd_mul (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (f f' : Surface.diffeoGroup o (∅ : Set S)) :
    frameEnd hx₀ E (f * f') = (frameEnd hx₀ E f).comp (frameEnd hx₀ E f') := by
  refine MonoidHom.ext fun x => ?_
  simp only [frameEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact congrArg E (DFunLike.congr_fun
    (FundamentalGroup.mapOfEq_comp ((f' : S ≃ₜ S) : C(S, S)) ((f : S ≃ₜ S) : C(S, S))
      (f'.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * f').2.1.2 x₀ hx₀)).symm _)

/-- The endomorphism of the identity. -/
private theorem frameEnd_one (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) :
    frameEnd hx₀ E (1 : Surface.diffeoGroup o (∅ : Set S)) = MonoidHom.id _ := by
  refine MonoidHom.ext fun x => ?_
  show E (FundamentalGroup.mapOfEq (ContinuousMap.id S) rfl (E.symm x)) = x
  rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.map_id_apply, E.apply_symm_apply]

/-- Isotopic diffeomorphisms have one endomorphism. -/
private theorem frameEnd_eq_of_mk_eq (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    {f f' : Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    frameEnd hx₀ E f = frameEnd hx₀ E f' := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  have he : FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) =
      FundamentalGroup.mapOfEq ((f' : S ≃ₜ S) : C(S, S)) (f'.2.1.2 x₀ hx₀) := by
    refine FundamentalGroup.mapOfEq_eq_of_homotopicRel ⟨⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩, ?_, ?_⟩,
      ?_⟩⟩ _ _
    · exact hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    · intro x
      simp [h0]
    · intro x
      simp [h1]
    · intro t x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ((hF t).1.2 _ hx₀).trans (f.2.1.2 _ hx₀).symm
  rw [frameEnd, frameEnd, he]

variable (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S)
  (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (γ : Path x₀ x₀)
  (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)

variable (o) in
/-- **The mapping classes read in a boundary word frame.** -/
def frameHom : Surface.Mod o (∅ : Set S) →* wordStabilizer g :=
  QuotientGroup.lift _
    { toFun := fun f => ⟨MonoidHom.toMulEquiv (frameEnd hx₀ E f) (frameEnd hx₀ E f⁻¹)
          (by rw [← frameEnd_mul, inv_mul_cancel, frameEnd_one])
          (by rw [← frameEnd_mul, mul_inv_cancel, frameEnd_one]), by
        rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, MonoidHom.toMulEquiv_apply, ← hE]
        simp only [frameEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          MulEquiv.symm_apply_apply]
        refine congrArg E ?_
        rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
          ← Path.Homotopic.Quotient.mk_cast]
        exact congrArg _ (Path.ext (funext fun t => f.2.1.2 _ (hγ t)))⟩
      map_one' := Subtype.ext (MulEquiv.ext fun x =>
        DFunLike.congr_fun (frameEnd_one (o := o) hx₀ E) x)
      map_mul' := fun f f' => Subtype.ext (MulEquiv.ext fun x =>
        DFunLike.congr_fun (frameEnd_mul (o := o) hx₀ E f f') x) }
    fun f hf => Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun
      ((frameEnd_eq_of_mk_eq (o := o) hx₀ E (f' := 1)
        ((QuotientGroup.eq_one_iff f).2 hf)).trans (frameEnd_one hx₀ E)) x)

/-- The automorphism of a diffeomorphism. -/
theorem frameHom_mk (f : Surface.diffeoGroup o (∅ : Set S)) (x : FreeGroup (Fin g ⊕ Fin g)) :
    (frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) : Aut g) x =
      E (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) (E.symm x)) := rfl

/-- A mapping class acts on homology as a diffeomorphism in it does. -/
private theorem homologyAction_mk (f : Surface.diffeoGroup o (∅ : Set S)) :
    Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ (QuotientGroup.mk f)) =
      (Surface.torelliGroup.homology.map (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)))).hom := rfl

/-- The homology class of a word in the frame. -/
def frameClass (x : FreeGroup (Fin g ⊕ Fin g)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul (E.symm x))

/-- The homology class of a vector in the frame. -/
def frameVec : Vec g →ₗ[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) :=
  Fintype.linearCombination ℤ fun a => frameClass E (FreeGroup.of a)

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The class of a word is that of its vector. -/
theorem frameVec_cl (x : FreeGroup (Fin g ⊕ Fin g)) : frameVec E (cl x) = frameClass E x := by
  rw [eq_sum_of_additive (fun y => frameClass E y)
    (fun y z => by rw [frameClass, map_mul, ofMul_mul, map_add]; rfl) x, frameVec,
    Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun a _ => int_smul_eq_zsmul ..

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Every class is that of a vector. -/
theorem frameVec_surjective [PathConnectedSpace S] : Surjective (frameVec E) := fun c => by
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ c
  exact ⟨cl (E a.toMul), by rw [frameVec_cl, frameClass, MulEquiv.symm_apply_apply]; rfl⟩

/-- **The action on homology is the class matrix.** -/
theorem homologyAction_frameVec (φ : Surface.Mod o (∅ : Set S)) (v : Vec g) :
    Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) (frameVec E v) =
      frameVec E (classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g) *ᵥ v) := by
  suffices h : (Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ)).comp
      (frameVec E) =
      (frameVec E).comp (Matrix.toLin' (classMatrix (frameHom o hx₀ E γ hγ hE φ : Aut g))) from
    LinearMap.congr_fun h v
  refine (Pi.basisFun ℤ _).ext fun a => ?_
  simp only [LinearMap.comp_apply, Pi.basisFun_apply, Matrix.toLin'_apply, ← cl_of, ← cl_apply,
    frameVec_cl]
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  rw [homologyAction_mk, frameHom_mk, frameClass, frameClass,
    MulEquiv.symm_apply_apply] 
  generalize E.symm (FreeGroup.of a) = c
  suffices key : ∀ (u : C(S, S)) {y : S} (hy : u x₀ = y),
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) y
        (Additive.ofMul (FundamentalGroup.mapOfEq u hy c)) =
        (Surface.torelliGroup.homology.map (TopCat.ofHom u)).hom
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul c)) from
    (key _ (f.2.1.2 x₀ hx₀)).symm
  intro u y hy
  subst hy
  rw [FundamentalGroup.mapOfEq_rfl_apply]
  exact (Hurewicz.loopClass_map _ u x₀ (Additive.ofMul c)).symm

section Form

variable [PathConnectedSpace S]
  {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))} {k : ℤ} (hk : k * k = 1)
  (hQv : ∀ u v, Q (frameVec E u) (frameVec E v) = k * omega u v)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [PathConnectedSpace S] in
/-- The form on the vectors from its values on the generators. -/
theorem form_frameVec (h : ∀ a b,
    Q (frameClass E (FreeGroup.of a)) (frameClass E (FreeGroup.of b)) =
      k * Surface.symplecticSum (Pi.single a 1) (Pi.single b 1)) (u v : Vec g) :
    Q (frameVec E u) (frameVec E v) = k * omega u v := by
  suffices e : Q.compl₁₂ (frameVec E) (frameVec E) = k • omega from
    LinearMap.congr_fun (LinearMap.congr_fun e u) v
  refine (Pi.basisFun ℤ _).ext fun a => (Pi.basisFun ℤ _).ext fun b => ?_
  simp [← cl_of, frameVec_cl, h, omega_apply, Surface.symplecticSum]

include hQv in
omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The form is alternating. -/
theorem form_self (z : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))) : Q z z = 0 := by
  obtain ⟨u, rfl⟩ := frameVec_surjective E z
  rw [hQv, omega_self, mul_zero]

include hQv hk in
omit [ChartedSpace (EuclideanHalfSpace 2) S] [PathConnectedSpace S] in
/-- The frame identifies the vectors with homology. -/
theorem frameVec_injective : Injective (frameVec E) := fun u v h => eq_of_omega_eq fun a => by
  have e := hQv u (Pi.single a 1)
  rw [h, hQv] at e
  calc omega u (Pi.single a 1) = k * k * omega u (Pi.single a 1) := by rw [hk, one_mul]
    _ = k * k * omega v (Pi.single a 1) := by rw [mul_assoc, ← e, ← mul_assoc]
    _ = omega v (Pi.single a 1) := by rw [hk, one_mul]

/-- The pairing of two vectors as an alternating map. -/
private def pairAlt {M : Type*} [AddCommGroup M] [Module ℤ M] (B : LinearMap.BilinForm ℤ M)
    (hB : ∀ z, B z z = 0) : M [⋀^Fin 2]→ₗ[ℤ] ℤ where
  toFun v := B (v 0) (v 1)
  map_update_add' {inst} v i x y := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp [Function.update_of_ne]
  map_update_smul' {inst} v i r x := by
    obtain rfl : inst = instDecidableEqFin 2 := Subsingleton.elim _ _
    fin_cases i <;> simp [Function.update_of_ne]
  map_eq_zero_of_eq' v i j h hij := by fin_cases i <;> fin_cases j <;> simp_all

/-- The degree two part of the exterior algebra paired by the form. -/
private theorem exists_pairing {M : Type*} [AddCommGroup M] [Module ℤ M]
    (B : LinearMap.BilinForm ℤ M) (hB : ∀ z, B z z = 0) :
    ∃ Ψ : ExteriorAlgebra ℤ M →ₗ[ℤ] ℤ,
      (∀ a b, Ψ (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) = B a b) ∧
      ∀ (φ : Module.Dual ℤ M) (t : ⋀[ℤ]^3 M),
        2 * Ψ (CliffordAlgebra.contractLeft φ (t : ExteriorAlgebra ℤ M)) =
          φ (exteriorPower.tripleContraction B t) := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ExteriorAlgebra ℤ M →ₗ[ℤ] ℤ,
      ∀ a b, Ψ (ExteriorAlgebra.ι ℤ a * ExteriorAlgebra.ι ℤ b) = B a b := by
    refine ⟨ExteriorAlgebra.liftAlternating
      (fun i => if h : i = 2 then h ▸ pairAlt B hB else 0), fun a b => ?_⟩
    have h := ExteriorAlgebra.liftAlternating_apply_ιMulti
      (fun i => if h : i = 2 then h ▸ pairAlt B hB else 0) (R := ℤ) ![a, b]
    rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_cons, List.prod_nil, mul_one] at h
    exact h
  refine ⟨Ψ, hΨ, fun φ t => ?_⟩
  have hc : ∀ a b (c : ℤ),
      Ψ (ExteriorAlgebra.ι ℤ a * (ExteriorAlgebra.ι ℤ b * (c : ExteriorAlgebra ℤ M))) =
      c * B a b := fun a b c => by
    rw [← mul_assoc, ← zsmul_one, mul_smul_comm, mul_one, map_zsmul, hΨ, smul_eq_mul]
  suffices h : (2 : ℤ) • Ψ.comp ((CliffordAlgebra.contractLeft φ).comp (⋀[ℤ]^3 M).subtype) =
      φ.comp (exteriorPower.tripleContraction B) from
    (smul_eq_mul (2 : ℤ) _).symm.trans (LinearMap.congr_fun h t)
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have hswap : ∀ a b, B b a = -B a b := fun a b => by
    have h := hB (a + b)
    simp only [map_add, LinearMap.add_apply, hB] at h
    linarith
  change (2 : ℤ) • Ψ (CliffordAlgebra.contractLeft φ
      ((exteriorPower.ιMulti ℤ 3 v : ⋀[ℤ]^3 M) : ExteriorAlgebra ℤ M)) =
    φ (exteriorPower.tripleContraction B (exteriorPower.ιMulti ℤ 3 v))
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply,
    exteriorPower.tripleContraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  simp [List.ofFn_succ, exteriorPower.tripleContractionMap, CliffordAlgebra.contractLeft_ι_mul,
    map_sub, mul_sub, hΨ, hc, hswap (v 0) (v 1), hswap (v 1) (v 2), hswap (v 2) (v 0)]
  ring

include hQv hk in
/-- **Johnson's homomorphism contracts to the negative of the crossed homomorphism.** -/
theorem tripleContraction_eq_neg_crossed
    {τ : Surface.torelliGroup o →* Multiplicative (⋀[ℤ]^3
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)))}
    (hτ : Surface.IsJohnsonHomomorphism o x₀ hx₀ τ)
    (huniq : ∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q)
    (φ : Surface.torelliGroup o) :
    exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ)) =
      -frameVec E (crossed (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g)) := by
  obtain ⟨Q', hQ', h⟩ := hτ
  rw [huniq Q' hQ'] at h
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  set α := frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) with hα
  obtain ⟨Ψ, hΨ, hcon⟩ := exists_pairing Q (form_self E hQv)
  -- the automorphism is trivial on the classes
  have hhom : Surface.torelliGroup.homology.map (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S))) = 𝟙 _ := by
    have h1 : Surface.torelliGroup.action o (QuotientGroup.mk f) = 1 :=
      (congrArg _ hf).trans φ.2
    exact congrArg CategoryTheory.Iso.hom h1
  have hM : classMatrix (α : Aut g) = 1 := by
    refine Matrix.ext_of_mulVec_single fun a => frameVec_injective E hk hQv ?_
    rw [Matrix.one_mulVec, ← homologyAction_frameVec, ← hf, homologyAction_mk, hhom]
    rfl
  have hinv : crossed ((α⁻¹ : wordStabilizer g) : Aut g) = -crossed (α : Aut g) := by
    have e := crossed_mul α α⁻¹
    rw [mul_inv_cancel, Subgroup.coe_one, crossed_one, hM, Matrix.one_mulVec] at e
    exact eq_neg_of_add_eq_zero_right e.symm
  refine eq_of_sub_eq_zero ?_
  obtain ⟨w, hw⟩ := frameVec_surjective E (exteriorPower.tripleContraction Q
    (Multiplicative.toAdd (τ φ)) - -frameVec E (crossed (α : Aut g)))
  rw [← hw, show w = 0 from eq_of_omega_eq fun a => ?_, map_zero]
  rw [map_zero, LinearMap.zero_apply]
  suffices hz : Q (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ)))
      (frameClass E (FreeGroup.of a)) + k * omega (crossed (α : Aut g)) (Pi.single a 1) = 0 by
    have e := hQv w (Pi.single a 1)
    rw [hw, sub_neg_eq_add, map_add, LinearMap.add_apply, hQv, ← cl_of, frameVec_cl, cl_of, hz] at e
    simpa [left_ne_zero_of_mul_eq_one hk] using e.symm
  -- the value at the generator
  obtain ⟨n, y, z, hy, hsum⟩ := h φ f hf (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹)
  let e : (FundamentalGroup S x₀)ᵐᵒᵖ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    (MulEquiv.inv' (FundamentalGroup S x₀)).symm.trans E
  have he : ∀ u, Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
      (Additive.ofMul u.unop) = -frameClass E (e u) := fun u => by
    simp [e, frameClass]
  set P := (List.ofFn fun i => ⁅e (y i), e (z i)⁆).prod
  have hmem := Subgroup.map_mem_lowerCentralSeries e.toMonoidHom le_top hy
  rw [map_mul, map_mul, map_inv, map_inv, map_list_prod, List.map_ofFn] at hmem
  have hθ : e (MulOpposite.op (FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S))
      (f.2.1.2 x₀ hx₀) (E.symm (FreeGroup.of a))⁻¹)) = (α : Aut g) (FreeGroup.of a) := by
    rw [hα, ← hf, frameHom_mk]
    simp [e]
  obtain ⟨hcl, hff⟩ := formFun_eq_zero_of_mem hmem
  simp only [Function.comp_def, MulEquiv.coe_toMonoidHom, map_commutatorElement,
    MulOpposite.unop_op] at hff hcl
  rw [hθ, show e (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹) = FreeGroup.of a by simp [e]]
    at hff hcl
  have hPcl : cl P = 0 := by
    simp [P, cl, freeClass, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement,
      fun u v : Multiplicative (Vec g) => commutatorElement_eq_one_iff_commute.2 (Commute.all u v)]
  have hPf : formFun P = 2 * ∑ i, omega (cl (e (y i))) (cl (e (z i))) := by
    simp only [P, formFun, quadraticLift_prod_commutator, cl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show freeClass (fun a => Pi.single a (1 : ℤ)) = cl (g := g) from rfl, omega_swap]
    ring
  have hval : omega (crossed (α : Aut g)) (Pi.single a 1) = formFun P := by
    have e₁ := omega_crossed α⁻¹ (FreeGroup.of a)
    rw [hinv, map_neg, LinearMap.neg_apply, cl_of, Subgroup.coe_inv, inv_inv] at e₁
    have e₂ := formFun_mul ((α : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹ * P⁻¹)
      (P * FreeGroup.of a)
    rw [hff, hcl, map_zero, LinearMap.zero_apply, formFun_mul P, hPcl, map_zero,
      LinearMap.zero_apply] at e₂
    simp only [zero_add, add_zero] at e₂
    rw [show (α : Aut g) (FreeGroup.of a) * (FreeGroup.of a)⁻¹ * P⁻¹ * (P * FreeGroup.of a) =
      (α : Aut g) (FreeGroup.of a) by group] at e₂
    linarith
  have hpair : 2 * ∑ i, k * omega (cl (e (y i))) (cl (e (z i))) =
      Q.flip (-frameClass E (FreeGroup.of a))
        (exteriorPower.tripleContraction Q (Multiplicative.toAdd (τ φ))) := by
    rw [← hcon]
    have e₃ := congrArg Ψ hsum
    simp only [map_sum, he, map_neg, neg_mul_neg, hΨ, LinearMap.neg_apply, ← frameVec_cl,
      hQv] at e₃
    rw [e₃, show e (MulOpposite.op (E.symm (FreeGroup.of a))⁻¹) = FreeGroup.of a by simp [e],
      frameVec_cl]
    simp
  rw [hval, hPf]
  simp only [← Finset.mul_sum, map_neg, LinearMap.neg_apply, LinearMap.BilinForm.flip_apply]
    at hpair
  linarith [hpair]

end Form

end FiniteTypeFoundations.MoritaCore
