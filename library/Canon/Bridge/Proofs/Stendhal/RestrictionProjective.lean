/-
Restriction along an added black strand keeps projective modules projective, for any colours.
-/
import Canon.Bridge.Proofs.Stendhal.AddStrand
import Canon.Bridge.Proofs.Stendhal.GeneralTower
import Canon.Bridge.Proofs.Stendhal.Modules
import Canon.KLR.TensorProductAction
import Canon.Lemmas.GradedModule.RestrictProjective
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.CategoricalAction.Proofs

/-!
# Restriction along an added black strand keeps projective modules projective

The module `e T^λ_{ν + i}` over `T^λ_ν`, for the idempotent `e` of the diagrams that end in a
black strand of colour `i`, is finitely generated and projective. The colours of `ν` and `i` form
a finite set; over it the module is the value of the categorical action on the regular module.

## Main statements

* `Canon.TensorProductAlgebra.finite_and_projective_restrict_one`: finitely many colours.
* `KLR.TensorProductAlgebra.isFGProjective_restriction_obj`: any colours.
-/

noncomputable section

universe u v w

open CategoryTheory Matrix

namespace Canon

namespace GradedProjective

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜]

omit [SetLike.GradedMonoid 𝒜] in
/-- The row vectors fixed by an idempotent matrix form a finitely generated projective module. -/
theorem finite_and_projective_rowModule (X : GradedProjective 𝒜) :
    Module.Finite A X.rowModule ∧ Module.Projective A X.rowModule := by
  let p : (X.index → A) →ₗ[A] X.rowModule :=
    LinearMap.codRestrict X.rowModule
      { toFun := fun v => v ᵥ* X.idem
        map_add' := fun v w => add_vecMul _ _ _
        map_smul' := fun c v => smul_vecMul _ _ _ }
      fun v => show (v ᵥ* X.idem) ᵥ* X.idem = v ᵥ* X.idem by
        rw [vecMul_vecMul, X.idem_mul_idem]
  have hp : p ∘ₗ X.rowModule.subtype = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext v.2
  exact ⟨Module.Finite.of_surjective p fun v => ⟨v.1, Subtype.ext v.2⟩,
    Module.Projective.of_split X.rowModule.subtype p hp⟩

/-- The free module of rank one, with its generator in degree zero. -/
def one (𝒜 : ℤ → Submodule k A) [SetLike.GradedMonoid 𝒜] : GradedProjective 𝒜 where
  index := Unit
  fintype := inferInstance
  deg _ := 0
  idem := 1
  idem_mem i j := by
    rw [Subsingleton.elim i j, Matrix.one_apply_eq, sub_self]
    exact SetLike.GradedOne.one_mem
  idem_mul_idem := one_mul 1

/-- The module of the free object of rank one is the algebra. -/
def oneRowEquiv : A ≃ₗ[A] (one 𝒜).rowModule where
  toFun a := ⟨fun _ => a, (vecMul_one (α := A) (m := Unit) _ : _)⟩
  invFun v := v.1 ()
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ => rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open GradedLeftModule in
/-- If a functor is a shifted restriction and takes a module to one of a graded projective, then
the restricted module is finitely generated and projective. -/
theorem finite_and_projective_of_restrict_iso {B : Type u} [Ring B] [Algebra k B]
    {ℬ : ℤ → Submodule k B} [IsNoetherianRing k] (φ : A →ₙₐ[k] B)
    (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n) {s : ℤ}
    {E : (finiteDimensional.{u} ℬ).FullSubcategory ⥤ (finiteDimensional.{u} 𝒜).FullSubcategory}
    (e : E ≅ finiteRestrictFunctor φ hφ ⋙ finiteShiftFunctor s)
    (Y : (finiteDimensional.{u} ℬ).FullSubcategory) {Z : GradedProjective 𝒜}
    (h : DirectSum.IsInternal 𝒜) (g : (E.obj Y).obj ≅ Z.toGradedModule h) :
    Module.Finite A (restrict hφ Y.obj).carrier ∧
      Module.Projective A (restrict hφ Y.obj).carrier := by
  let f : (restrict hφ Y.obj).shiftBy s ≅ Z.toGradedModule h :=
    ((finiteDimensional _).ι.mapIso (e.app Y)).symm ≪≫ g
  let l : (restrict hφ Y.obj).carrier ≃ₗ[A] Z.rowModule :=
    LinearEquiv.ofLinearMap f.hom.toLinearMap f.inv.toLinearMap
      (congrArg Hom.toLinearMap f.inv_hom_id) (congrArg Hom.toLinearMap f.hom_inv_id)
  obtain ⟨hZ, hZ'⟩ := Z.finite_and_projective_rowModule
  exact ⟨Module.Finite.equiv l.symm, Module.Projective.of_equiv l.symm⟩

end GradedProjective

namespace TensorProductAlgebra

open Stendhal GradedLeftModule GradedProjective

variable {I : Type u} [Finite I] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : CartanDatum I} (R : RootDatum D X)
  (hroot : LinearIndependent ℤ R.root) {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) (lamX : Fin ℓ → X) (hlam : ∀ m i, R.coroot i (lamX m) = lam m i)

include R hroot hlam in
/-- Restricting the free module of rank one along an added strand gives a finitely generated
projective module. -/
theorem finite_and_projective_restrict_one (ν : I →₀ ℕ) (i : I) :
    let M := restrict (fun _ _ h => addStrand_mem_degreePiece ν P lam i h)
      ((one (degreePiece P lam (ν + Finsupp.single i 1))).toGradedModule
        (isInternal_quotient_degreePiece P lam _))
    Module.Finite (TensorProductAlgebra P lam ν) M.carrier ∧
      Module.Projective (TensorProductAlgebra P lam ν) M.carrier := by
  classical
  intro M
  obtain ⟨ρ, Θ, η, -, -, -, hfin, -, hE, -⟩ :=
    exists_tensorProductCategoricalAction_proved R hroot P lam lamX hlam
  obtain ⟨s, hs⟩ := hE ν i
  obtain ⟨⟨e⟩, hY⟩ := hs ⟨[SignedIndex.pos i], by
    show _ + _ = _
    simp [GradedTwoQuiver.pathWeight, Finsupp.sum_add_index', add_smul]
    abel, 0⟩ rfl rfl
  obtain ⟨Z, ⟨g⟩, -⟩ := hY (one _) (hfin _ _)
  exact finite_and_projective_of_restrict_iso (addStrand ν P lam i)
    (fun _ _ h => addStrand_mem_degreePiece ν P lam i h) e ⟨_, hfin _ (one _)⟩
    (isInternal_quotient_degreePiece P lam ν) g

end TensorProductAlgebra

end Canon

/-- Restriction of the regular module along a map of algebras is finitely generated and projective
if it is so along an isomorphic map. -/
theorem GradedModuleCatB.isFGProjective_restrict_regular_of_equiv {k : Type v} [CommRing k]
    {A B A' B' : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring A'] [Algebra k A']
    [Ring B'] [Algebra k B'] {σ τ : Type*} [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B]
    [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]
    {𝒜' : ℤ → Submodule k A'} [SetLike.GradedMonoid 𝒜'] {ℬ' : ℤ → Submodule k B'}
    [SetLike.GradedMonoid ℬ'] (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    {φ' : A' →ₙₐ[k] B'} (hφ' : ∀ n, ∀ a ∈ 𝒜' n, φ' a ∈ ℬ' n) (h : DirectSum.IsInternal ℬ')
    (e : A ≃ₐ[k] A') (f : B ≃ₐ[k] B') (hf : ∀ a, f (φ a) = φ' (e a))
    (H : Module.Finite A'
        (Canon.GradedLeftModule.restrict hφ'
          ((Canon.GradedProjective.one ℬ').toGradedModule h)).carrier ∧
      Module.Projective A'
        (Canon.GradedLeftModule.restrict hφ'
          ((Canon.GradedProjective.one ℬ').toGradedModule h)).carrier) :
    isFGProjective 𝒜 ((restrict φ hφ).obj (regular ℬ)) := by
  have hf1 : f (φ 1) = φ' 1 := by rw [hf, map_one]
  let σ : A →+* A' := (e : A →+* A')
  let τ : A' →+* A := (e.symm : A' →+* A)
  have : RingHomInvPair σ τ := ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  have : RingHomInvPair τ σ := ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  let j := Canon.GradedProjective.oneRowEquiv (𝒜 := ℬ')
  let l : ((Canon.GradedLeftModule.restrict hφ'
      ((Canon.GradedProjective.one ℬ').toGradedModule h)).carrier) ≃ₛₗ[τ]
      (restrict φ hφ).obj (regular ℬ) :=
    { toFun := fun x => (⟨f.symm (j.symm x.1), by
          show φ 1 * f.symm (j.symm x.1) = _
          apply f.injective
          rw [map_mul, hf1, f.apply_symm_apply]
          exact ((j.symm.map_smul (φ' 1) x.1).symm.trans (congrArg j.symm x.2))⟩ :
        restrictCarrier φ (regular ℬ))
      invFun := fun y => ⟨j (f y.1), (j.map_smul (φ' 1) (f y.1)).symm.trans (congrArg j
          ((congrArg (· * f y.1) hf1.symm).trans
            ((map_mul f (φ 1) y.1).symm.trans (congrArg f y.2))))⟩
      left_inv := fun x => Subtype.ext ((congrArg j (f.apply_symm_apply _)).trans
        (j.apply_symm_apply _))
      right_inv := fun y => Subtype.ext ((congrArg f.symm (j.symm_apply_apply _)).trans
        (f.symm_apply_apply _))
      map_add' := fun x y => Subtype.ext (by
        exact (congrArg f.symm (j.symm.map_add x.1 y.1)).trans (map_add f.symm _ _))
      map_smul' := fun a x => Subtype.ext (by
        show f.symm (j.symm (φ' a • x.1)) = φ (τ a) * f.symm (j.symm x.1)
        apply f.injective
        rw [map_mul, hf, f.apply_symm_apply, f.apply_symm_apply]
        show j.symm (φ' a • x.1) = φ' (e (e.symm a)) * j.symm x.1
        rw [e.apply_symm_apply]
        exact j.symm.map_smul (φ' a) x.1) }
  have := H.1
  have := H.2
  have : RingHomSurjective τ := ⟨fun a => ⟨e a, e.symm_apply_apply a⟩⟩
  exact ⟨Module.Finite.of_surjective l.toLinearMap l.surjective, Module.Projective.of_equiv l⟩

namespace KLR.TensorProductAlgebra

variable {I : Type u} [DecidableEq I] {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  (lam : Fin l → I → ℕ)

include hQ in
/-- The restriction of the regular module along an added black strand is finitely generated and
projective. -/
theorem isFGProjective_restrict_regular (ν : Multiset I) (i : I) :
    GradedModuleCatB.isFGProjective (grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
      ((GradedModuleCatB.restrict (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
        (ℬ := grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i})) (addRight (ν := ν) Q lam i)
        fun _ _ h => addStrand_mem_grading Q lam i C.pairing (fun i => (C.d i : ℤ)) h).obj
        (GradedModuleCatB.regular (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i})))) := by
  classical
  let S : Finset I := insert i ν.toFinset
  let g : ↥S ↪ I := Function.Embedding.subtype (· ∈ S)
  let i₀ : ↥S := ⟨i, Finset.mem_insert_self _ _⟩
  let μ := Multiset.toFinsupp ν
  have hν : Finsupp.toMultiset μ = ν := Multiset.toFinsupp_toMultiset ν
  let ν₀ : ↥S →₀ ℕ := μ.comapDomain g g.injective.injOn
  have h₀ : ν₀.mapDomain g = μ := Finsupp.mapDomain_comapDomain g g.injective μ fun b hb =>
    ⟨⟨b, Finset.mem_insert_of_mem (by simpa [μ] using hb)⟩, rfl⟩
  have h₁ : (ν₀ + Finsupp.single i₀ 1).mapDomain g = μ + Finsupp.single i 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, h₀]
    rfl
  have hroot : LinearIndependent ℤ (Canon.Stendhal.Components.coordDatum C.toOther g).root := by
    refine LinearIndependent.of_comp (LinearMap.snd ℤ (↥S → ℤ) (↥S → ℤ)) ?_
    rw [show ⇑(LinearMap.snd ℤ (↥S → ℤ) (↥S → ℤ)) ∘
        (Canon.Stendhal.Components.coordDatum C.toOther g).root = ⇑(Pi.basisFun ℤ ↥S) from
      funext fun v => funext fun u => by
        simp [Canon.Stendhal.Components.coordDatum, Pi.single_apply]]
    exact (Pi.basisFun ℤ ↥S).linearIndependent
  refine GradedModuleCatB.isFGProjective_restrict_regular_of_equiv (k := k)
    (𝒜 := grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν)
    (ℬ := grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i})) (addRight Q lam i)
    (fun _ _ h => addStrand_mem_grading Q lam i C.pairing (fun i => (C.d i : ℤ)) h)
    (φ' := Canon.TensorProductAlgebra.addStrand ν₀ (hQ.out.toOther.comap g)
      (Canon.Stendhal.comapLabels g lam) i₀)
    (fun _ _ h => Canon.TensorProductAlgebra.addStrand_mem_degreePiece ν₀ _ _ i₀ h)
    (Canon.Stendhal.isInternal_quotient_degreePiece _ _ _)
    ((otherEquiv hQ.out lam hν).trans (Canon.Stendhal.relabel hQ.out.toOther g lam h₀).symm)
    ((otherEquiv hQ.out lam (StendhalTriple.toMultiset_add_single hν i)).trans
      (Canon.Stendhal.relabel hQ.out.toOther g lam h₁).symm) (fun a => ?_)
    (Canon.TensorProductAlgebra.finite_and_projective_restrict_one
      (Canon.Stendhal.Components.coordDatum C.toOther g) hroot (hQ.out.toOther.comap g)
      (Canon.Stendhal.comapLabels g lam) (fun m => (fun u => (lam m (g u) : ℤ), 0))
      (fun _ _ => rfl) ν₀ i₀)
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    ← otherEquiv_addStrand_symm Q lam hν i,
    AlgEquiv.symm_apply_eq]
  refine ((Canon.Stendhal.relabel_addStrand hQ.out.toOther g lam h₀ i₀ h₁ _).trans ?_).symm
  rw [AlgEquiv.apply_symm_apply]
  rfl

include hQ in
/-- Restriction along an added black strand, with its shift, carries finitely generated projective
modules to finitely generated projective modules. -/
theorem isFGProjective_restriction_obj (ν : Multiset I) (i : I)
    {M : GradedModuleCatB (grading C.pairing (fun i => (C.d i : ℤ)) Q lam (ν + {i}))}
    (hM : GradedModuleCatB.isFGProjective _ M) :
    GradedModuleCatB.isFGProjective _
      ((restriction C.pairing (fun i => (C.d i : ℤ)) Q lam ν i).obj M) := by
  exact (GradedModuleCatB.isFGProjective_shift_iff _ _).2
    (GradedModuleCatB.isFGProjective_restrict_obj _ _
      (isFGProjective_restrict_regular Q lam ν i) hM)

end KLR.TensorProductAlgebra

end
