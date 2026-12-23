import Canon.Lemmas.ClassicalLanglands.Differential.ConstantMorphism
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Chart
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Invariant
import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.SquareZero
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homomorphisms killing the tangent space are trivial in characteristic zero

A homomorphism of group schemes over a field that kills the tangent vectors at the identity kills
every infinitesimal deformation of every point. Over an algebraically closed field of
characteristic zero, with an integral source and separated target, it is then trivial.

For the homomorphism `a ↦ t_a^* L ⊗ L⁻¹` of a line bundle with a connection on an abelian variety
this puts the bundle in `Pic⁰`.

## Main results

* `AlgebraicGeometry.sqZeroLift_comp_of_tangent`: all deformations are killed.
* `AlgebraicGeometry.eq_one_of_tangent`: the homomorphism is trivial.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj TrivSqZeroExt

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- The lift of the zero derivation is constant. -/
theorem sqZeroLiftEquiv_zero {A B M : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra B A] [IsScalarTower k B A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsCentralScalar A M] [Module k M] [IsScalarTower k A M] [Module B M] [IsScalarTower B A M]
    {Y : Over (Spec (CommRingCat.of k))}
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ Y) [IsOpenImmersion j.left] :
    (sqZeroLiftEquiv (A := A) j (0 : Derivation k B M)).1 =
      sqZeroProj k A M ≫ chartPoint A B j := by
  rw [sqZeroLiftEquiv_apply, chartPoint, ← Category.assoc, ← Functor.map_comp, ← op_comp,
    ← CommAlgCat.ofHom_comp]
  congr 4
  exact AlgHom.ext fun b => by simp [derivationLift]

variable {G H : Over (Spec (CommRingCat.of k))} [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]
  (hf : ∀ v : SqZeroLift k k (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G),
    v.1 ≫ f = 1)

include hf

/-- If tangent vectors are killed, so are infinitesimal points with values in any vector space. -/
theorem sqZeroLift_comp_of_tangent_one {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M]
    (q : SqZeroLift k M (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G)) :
    q.1 ≫ f = 1 := by
  let x : (Spec (CommRingCat.of k)) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨V, (hV : IsAffineOpen V), rfl⟩, hxV, -⟩ :=
    H.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ H).left x))
    isOpen_univ
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hV
    (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ H) fun y => by
      rwa [show y = x from @Subsingleton.elim (PrimeSpectrum k) _ y x]
  let := chartAlgebra H V
  let : Algebra Γ(H.left, V) k := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k Γ(H.left, V) k :=
    IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
  let : Module Γ(H.left, V) M := Module.compHom M φ.hom.toRingHom
  have : IsScalarTower Γ(H.left, V) k M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k Γ(H.left, V) M := .of_algebraMap_smul fun r m => by
    change φ.hom (algebraMap k Γ(H.left, V) r) • m = r • m
    rw [φ.hom.commutes]
    rfl
  have hone : chartPoint k Γ(H.left, V) (affineChart hV) = 1 := hφ
  have : IsOpenImmersion (show (algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k Γ(H.left, V))) ⟶ H from affineChart hV).left :=
    isOpenImmersion_affineChart hV
  let δ := (sqZeroLiftEquiv (A := k) (affineChart hV)).symm ⟨q.1 ≫ f, by
    rw [← Category.assoc, q.2, MonObj.one_comp, hone]⟩
  have hδ : (sqZeroLiftEquiv (A := k) (affineChart hV) δ).1 = q.1 ≫ f := by
    rw [Equiv.apply_symm_apply]
  have hzero : δ = 0 := by
    refine Derivation.ext fun c => (Module.forall_dual_apply_eq_zero_iff k (δ c)).1 fun l => ?_
    have h : (l.restrictScalars Γ(H.left, V)).compDer δ = 0 := by
      apply (sqZeroLiftEquiv (A := k) (affineChart hV)).injective
      refine Subtype.ext ?_
      rw [sqZeroLiftEquiv_map, hδ, sqZeroLiftEquiv_zero, hone, MonObj.comp_one, ← Category.assoc]
      exact hf ⟨sqZeroMap l ≫ q.1, by rw [sqZeroIncl_map_assoc, q.2]⟩
    exact DFunLike.congr_fun h c
  rw [← hδ, hzero, sqZeroLiftEquiv_zero, hone, MonObj.comp_one]

/-- A homomorphism killing the tangent space kills every deformation of every point. -/
theorem sqZeroLift_comp_of_tangent {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M]
    [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [Module k M] [IsScalarTower k A M]
    [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ G) (q : SqZeroLift A M p) :
    q.1 ≫ f = sqZeroProj k A M ≫ p ≫ f := by
  let x : (Spec (CommRingCat.of k)) := ⟨⊥, Ideal.isPrime_bot⟩
  obtain ⟨_, ⟨U, (hU : IsAffineOpen U), rfl⟩, hxU, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G).left x))
    isOpen_univ
  obtain ⟨ε, hε⟩ := exists_affineChart_factor hU
    (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G) fun y => by
      rwa [show y = x from @Subsingleton.elim (PrimeSpectrum k) _ y x]
  let := chartAlgebra G U
  let : Algebra Γ(G.left, U) k := ε.hom.toRingHom.toAlgebra
  have : IsScalarTower k Γ(G.left, U) k :=
    IsScalarTower.of_algebraMap_eq' ε.hom.comp_algebraMap.symm
  let : Algebra Γ(G.left, U) A := ((Algebra.ofId k A).comp ε.hom).toRingHom.toAlgebra
  have : IsScalarTower k Γ(G.left, U) A :=
    IsScalarTower.of_algebraMap_eq' ((Algebra.ofId k A).comp ε.hom).comp_algebraMap.symm
  let : Module Γ(G.left, U) M := Module.compHom M ε.hom.toRingHom
  have : IsScalarTower Γ(G.left, U) k M := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(G.left, U) A M := .of_algebraMap_smul fun b m => by
    change algebraMap k A (ε.hom b) • m = ε.hom b • m
    exact algebraMap_smul A (ε.hom b) m
  have hone : chartPoint k Γ(G.left, U) (affineChart hU) = 1 := hε
  have honeA : chartPoint A Γ(G.left, U) (affineChart hU) = 1 := by
    rw [chartPoint, show IsScalarTower.toAlgHom k Γ(G.left, U) A =
        (Algebra.ofId k A).comp ε.hom from AlgHom.ext fun _ => rfl,
      CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, Category.assoc]
    rw [show (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ε.hom).op ≫ affineChart hU = 1
        from hε, MonObj.comp_one]
  -- translate to the identity
  let q₀ : SqZeroLift A M (chartPoint A Γ(G.left, U) (affineChart hU)) :=
    ⟨(sqZeroProj k A M ≫ p⁻¹) * q.1, by
      rw [honeA, MonObj.comp_mul, sqZeroIncl_proj_assoc, q.2, inv_mul_cancel]⟩
  have : IsOpenImmersion (show (algSpec (CommRingCat.of k)).obj
      (op (CommAlgCat.of k Γ(G.left, U))) ⟶ G from affineChart hU).left :=
    isOpenImmersion_affineChart hU
  let d := (sqZeroLiftEquiv (A := A) (affineChart hU)).symm q₀
  let q₁ := sqZeroLiftEquiv (A := k) (affineChart hU) d
  let r : TrivSqZeroExt k M →ₐ[k] TrivSqZeroExt A M :=
    { toFun := fun z => inl (algebraMap k A z.fst) + inr z.snd
      map_one' := TrivSqZeroExt.ext (by simp) (by simp)
      map_mul' := fun z w => TrivSqZeroExt.ext (by simp) (by simp)
      map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
      map_add' := fun z w => TrivSqZeroExt.ext (by simp) (by simp)
      commutes' := fun c => TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
        (by simp [algebraMap_eq_inl']) }
  have hq₀ : q₀.1 = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op ≫ q₁.1 := by
    have hd : q₀.1 = (sqZeroLiftEquiv (A := A) (affineChart hU) d).1 := by
      rw [Equiv.apply_symm_apply]
    rw [hd, sqZeroLiftEquiv_apply, sqZeroLiftEquiv_apply, ← Category.assoc, ← Functor.map_comp,
      ← op_comp, ← CommAlgCat.ofHom_comp]
    congr 4
    exact AlgHom.ext fun b => TrivSqZeroExt.ext
      (by simp [r, derivationLift]; rfl) (by simp [r, derivationLift])
  have hkill : q₀.1 ≫ f = 1 := by
    rw [hq₀, Category.assoc, sqZeroLift_comp_of_tangent_one f hf ⟨q₁.1, q₁.2.trans hone⟩,
      MonObj.comp_one]
  have hq : q.1 = (sqZeroProj k A M ≫ p) * q₀.1 := by
    rw [← _root_.mul_assoc, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, _root_.one_mul]
  rw [hq, MonObj.mul_comp, hkill, _root_.mul_one, Category.assoc]

/-- Over an algebraically closed field of characteristic zero, a homomorphism from an integral
group scheme to a separated one which kills the tangent vectors at the identity is trivial. -/
theorem eq_one_of_tangent [IsAlgClosed k] [CharZero k] [IsIntegral G.left]
    [IsSeparated H.hom] : f = 1 := by
  let ξ := genericPoint G.left
  let K := G.left.functionField
  let : Algebra k K := (constantsToFunctionField G.hom).toAlgebra
  let p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ G :=
    Over.homMk (G.left.fromSpecStalk ξ) (fromSpecStalk_genericPoint_comp G.hom)
  obtain ⟨_, ⟨V, (hV : IsAffineOpen V), rfl⟩, hxV, -⟩ :=
    H.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f.left ξ)) isOpen_univ
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hV (p ≫ f) fun y => by
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    have : y = IsLocalRing.closedPoint K :=
      @Subsingleton.elim (PrimeSpectrum K) _ y (IsLocalRing.closedPoint K)
    rw [this]
    change f.left ((G.left.fromSpecStalk ξ) (IsLocalRing.closedPoint K)) ∈ V
    rwa [Scheme.fromSpecStalk_closedPoint]
  let W := Ω[K⁄k]
  let : Module Kᵐᵒᵖ W := Module.compHom W (RingEquiv.toOpposite K).symm.toRingHom
  have : IsCentralScalar K W := ⟨fun _ _ => rfl⟩
  let : Module kᵐᵒᵖ W := Module.compHom W (RingEquiv.toOpposite k).symm.toRingHom
  have : IsCentralScalar k W := ⟨fun _ _ => rfl⟩
  let ψ := derivationLift (A := (K : Type u)) (KaehlerDifferential.D k K)
  let q : SqZeroLift (K : Type u) W p :=
    ⟨(algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom ψ).op ≫ p, by
      rw [← Category.assoc, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp,
        show (fstHom k (K : Type u) W).comp ψ = AlgHom.id k K from
          AlgHom.ext fun b => by simp [ψ, derivationLift], CommAlgCat.ofHom_id, op_id,
        (algSpec (CommRingCat.of k)).map_id, Category.id_comp]⟩
  have hq := sqZeroLift_comp_of_tangent f hf p q
  rw [show q.1 = _ from rfl, Category.assoc, ← hφ, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp] at hq
  have : Mono hV.fromSpec := inferInstance
  have : Mono (affineChart hV).left := this
  have hψ := congrArg (fun g => g.unop) (algSpec.fullyFaithful.map_injective
    (Over.OverMorphism.ext ((cancel_mono (affineChart hV).left).1
      (congrArg CommaMorphism.left hq))))
  let := chartAlgebra H V
  have hgerm : Spec.map (H.left.presheaf.germ V _ hxV ≫ f.left.stalkMap ξ) =
      Spec.map (CommRingCat.ofHom φ.hom.toRingHom) := by
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Category.assoc]
    have h := congrArg CommaMorphism.left hφ
    simp only [Over.comp_left, affineChart_left] at h
    refine Eq.trans ?_ h.symm
    rw [← IsAffineOpen.fromSpecStalk, hV.fromSpecStalk_eq_fromSpecStalk hxV,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
    rfl
  have hg := Spec.map_injective hgerm
  obtain ⟨y, hy, hfy⟩ := exists_section_comp_eq_of_D_eq_zero G.hom H.hom f.left (Over.w f) hV hxV
    fun s => by
      rw [hg]
      simpa [ψ, derivationLift] using congrArg
        (fun g : chartRing H V ⟶ CommAlgCat.of k (TrivSqZeroExt K W) => (g.hom s).snd) hψ
  -- a constant homomorphism is trivial
  let c : G ⟶ 𝟙_ (Over (Spec (CommRingCat.of k))) := toUnit G
  let z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H := Over.homMk y hy
  have hfz : f = c ≫ z := Over.OverMorphism.ext (by simpa [c, z] using hfy)
  have hz : z = 1 := by
    have h : (1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) ≫ f = 1 := MonObj.one_comp f
    rw [hfz, ← Category.assoc,
      toUnit_unique ((1 : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G) ≫ c) (𝟙 _),
      Category.id_comp] at h
    exact h
  rw [hfz, hz, MonObj.comp_one]

end AlgebraicGeometry

end
