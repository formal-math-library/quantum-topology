import Canon.Lemmas.ComplementaryLemmas.ArthurInduction.Projection
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Extension of scalars as a symmetric monoidal functor

Let `f : R →+* S` be a homomorphism of commutative rings. Extension of scalars along `f` is a
braided monoidal functor `ModuleCat R ⥤ ModuleCat S`, compatible with identities and composition,
and restriction of scalars, its right adjoint, satisfies the projection formula
`M ⊗[R] N ≅ (S ⊗[R] M) ⊗[S] N`. Extension of scalars is a right adjoint only if `S` is a finite
`R`-module, so not for a polynomial ring.

* `ComplementaryLemmas.instIsMonoidalExtendScalarsId`, `ComplementaryLemmas.instIsMonoidalExtendScalarsComp`:
  the isomorphisms of extension of scalars with the identity and with composites are monoidal.
* `ComplementaryLemmas.isIso_projectionHom_extendScalars`: the projection formula.
* `ComplementaryLemmas.finite_of_isRightAdjoint_extendScalars`: if extension of scalars along `f` is a
  right adjoint, then `f` is finite.
-/

universe u

open CategoryTheory ModuleCat MonoidalCategory TensorProduct Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace ComplementaryLemmas

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)

section Braided

/-- Extension of scalars carries the exchange of the factors of `M ⊗ N` to the exchange of the
factors. -/
theorem extendScalars_map_braiding (M N : ModuleCat.{u} R) :
    (extendScalars.{u, u, u} f).map (β_ M N).hom ≫ δ (extendScalars f) N M =
      δ (extendScalars f) M N ≫ (β_ _ _).hom :=
  ((extendRestrictScalarsAdj f).homEquiv _ _).injective
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)

/-- Extension of scalars is a braided monoidal functor. -/
@[reducible]
noncomputable def braidedExtendScalars : (extendScalars.{u, u, u} f).Braided where
  braided M N := by
    rw [← cancel_mono (δ (extendScalars f) N M), Category.assoc, Category.assoc,
      extendScalars_map_braiding, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]

end Braided

section Identity

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `R ⊗ M ≅ M` is compatible with the units. -/
theorem η_extendScalars_id :
    η (extendScalars (RingHom.id R)) = (extendScalarsId R).hom.app (𝟙_ (ModuleCat R)) := by
  refine ((extendRestrictScalarsAdj _).homEquiv _ _).injective
    (ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
  rw [extendRestrictScalarsAdj_homEquiv_apply, extendRestrictScalarsAdj_homEquiv_apply]
  exact (mul_one (r : R)).trans (extendScalarsId_hom_app_one_tmul (𝟙_ (ModuleCat R)) r).symm

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `R ⊗ M ≅ M` is compatible with tensor products. -/
theorem δ_comp_extendScalarsId (M N : ModuleCat.{u} R) :
    δ (extendScalars (RingHom.id R)) M N ≫
        ((extendScalarsId R).hom.app M ⊗ₘ (extendScalarsId R).hom.app N) =
      (extendScalarsId R).hom.app (M ⊗ N) := by
  refine ((extendRestrictScalarsAdj _).homEquiv _ _).injective
    (ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_)
  rw [extendRestrictScalarsAdj_homEquiv_apply, extendRestrictScalarsAdj_homEquiv_apply]
  exact (congrArg₂ (fun (a : M) (b : N) => a ⊗ₜ[R] b) (extendScalarsId_hom_app_one_tmul M m)
    (extendScalarsId_hom_app_one_tmul N n)).trans
      (extendScalarsId_hom_app_one_tmul (M ⊗ N) (m ⊗ₜ[R] n)).symm

/-- The isomorphism of extension of scalars along the identity with the identity functor is
monoidal. -/
instance instIsMonoidalExtendScalarsId : NatTrans.IsMonoidal (extendScalarsId R).hom where
  unit := by
    rw [← η_extendScalars_id]
    exact Functor.Monoidal.ε_η _
  tensor M N := by
    rw [← δ_comp_extendScalarsId, Functor.Monoidal.μ_δ_assoc]
    exact (Category.comp_id _).symm

end Identity

section Composition

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `T ⊗[R] M ≅ T ⊗[S] (S ⊗[R] M)` is compatible with the units. -/
theorem η_extendScalars_comp :
    η (extendScalars (g.comp f)) = (extendScalarsComp f g).hom.app (𝟙_ (ModuleCat R)) ≫
      η (extendScalars f ⋙ extendScalars g) := by
  refine ((extendRestrictScalarsAdj _).homEquiv _ _).injective
    (ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
  rw [extendRestrictScalarsAdj_homEquiv_apply, extendRestrictScalarsAdj_homEquiv_apply]
  refine Eq.trans ?_ (congrArg (η (extendScalars f ⋙ extendScalars g))
    (extendScalarsComp_hom_app_one_tmul f g (𝟙_ (ModuleCat R)) r)).symm
  change g (f r) * 1 = g (f r * 1) * 1
  rw [mul_one (f r)]

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism `T ⊗[R] M ≅ T ⊗[S] (S ⊗[R] M)` is compatible with tensor products. -/
theorem δ_comp_extendScalarsComp (M N : ModuleCat.{u} R) :
    δ (extendScalars (g.comp f)) M N ≫
        ((extendScalarsComp f g).hom.app M ⊗ₘ (extendScalarsComp f g).hom.app N) =
      (extendScalarsComp f g).hom.app (M ⊗ N) ≫ δ (extendScalars f ⋙ extendScalars g) M N := by
  refine ((extendRestrictScalarsAdj _).homEquiv _ _).injective
    (ModuleCat.MonoidalCategory.tensor_ext fun m n => ?_)
  rw [extendRestrictScalarsAdj_homEquiv_apply, extendRestrictScalarsAdj_homEquiv_apply]
  exact (congrArg₂ (fun a b : (extendScalars f ⋙ extendScalars g).obj _ => a ⊗ₜ[T] b)
    (extendScalarsComp_hom_app_one_tmul f g M m) (extendScalarsComp_hom_app_one_tmul f g N n)).trans
      (congrArg (δ (extendScalars f ⋙ extendScalars g) M N)
        (extendScalarsComp_hom_app_one_tmul f g (M ⊗ N) (m ⊗ₜ[R] n))).symm

/-- The isomorphism of extension of scalars along `g.comp f` with the composite of the extensions
along `f` and `g` is monoidal. -/
instance instIsMonoidalExtendScalarsComp : NatTrans.IsMonoidal (extendScalarsComp f g).hom where
  unit := by
    rw [← cancel_mono (η (extendScalars f ⋙ extendScalars g)), Category.assoc,
      ← η_extendScalars_comp, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  tensor M N := by
    rw [← cancel_mono (δ (extendScalars f ⋙ extendScalars g) M N), Category.assoc, Category.assoc,
      ← δ_comp_extendScalarsComp, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]

end Composition

section Projection

set_option backward.isDefEq.respectTransparency false in
/-- The canonical map `M ⊗[R] N ⟶ (S ⊗[R] M) ⊗[S] N` sends `m ⊗ n` to `(1 ⊗ m) ⊗ n`. -/
theorem projectionHom_extendScalars_tmul (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) (m : M)
    (n : N) :
    letI := f.toAlgebra
    (projectionHom (extendRestrictScalarsAdj.{u} f) M N).hom (m ⊗ₜ n) =
      (((1 : S) ⊗ₜ[R] m) ⊗ₜ[S] n : (S ⊗[R] M) ⊗[S] N) := by
  dsimp [projectionHom]
  erw [extendRestrictScalarsAdj_homEquiv_apply]
  dsimp
  rw [extendScalars_δ_tmul]
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
  rw [extendRestrictScalarsAdj_counit_app_apply_one_tmul]

/-- The projection formula for extension and restriction of scalars: the canonical map
`M ⊗[R] N ⟶ (S ⊗[R] M) ⊗[S] N` is an isomorphism of `R`-modules. -/
theorem isIso_projectionHom_extendScalars (M : ModuleCat.{u} R) (N : ModuleCat.{u} S) :
    IsIso (projectionHom (extendRestrictScalarsAdj.{u} f) M N) := by
  let := f.toAlgebra
  let : Module R N := Module.compHom N f
  have : IsScalarTower R S N := ⟨fun r s n => mul_smul (f r) s n⟩
  let e : M ⊗[R] N ≃ₗ[R] (S ⊗[R] M) ⊗[S] N := TensorProduct.comm R M N ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R S S N M).symm.restrictScalars R ≪≫ₗ
      (TensorProduct.comm S N (S ⊗[R] M)).restrictScalars R
  have h (x : M ⊗[R] N) : (projectionHom (extendRestrictScalarsAdj.{u} f) M N).hom x = e x := by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero e).symm
    | tmul m n => exact projectionHom_extendScalars_tmul f M N m n
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm)
  rw [ConcreteCategory.isIso_iff_bijective]
  exact (funext h) ▸ e.bijective

end Projection

section RightAdjoint

/-- The components of an element `z` of `M ⊗ Rᶥ` in `M ⊗ R = M` lie in one finitely generated
submodule of `M`. -/
theorem exists_finset_forall_mem_span {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {ι : Type*} (z : M ⊗[A] (ι → A)) :
    ∃ t : Finset M, ∀ i, TensorProduct.rid A M (LinearMap.lTensor M (LinearMap.proj i) z) ∈
      Submodule.span A (t : Set M) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun i => by simp⟩
  | tmul p v =>
    exact ⟨{p}, fun i => by
      simpa using Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a ∪ b, fun i => ?_⟩
    rw [map_add, map_add, Finset.coe_union]
    exact add_mem (Submodule.span_mono Set.subset_union_left (ha i))
      (Submodule.span_mono Set.subset_union_right (hb i))

set_option backward.isDefEq.respectTransparency false in
/-- If extension of scalars along `f : R →+* S` is a right adjoint, then `S` is a finite
`R`-module: the family of all elements of `S` comes from one element of `S ⊗[R] Rˢ`. -/
theorem finite_of_isRightAdjoint_extendScalars [(extendScalars.{u, u, u} f).IsRightAdjoint] :
    f.Finite := by
  let := f.toAlgebra
  let G := extendScalars.{u, u, u} f
  let adj := Adjunction.ofIsRightAdjoint G
  let y (s : S) : ModuleCat.of S S ⟶ G.obj (ModuleCat.of R R) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton S (S ⊗[R] R) (s ⊗ₜ[R] (1 : R)))
  let g : G.leftAdjoint.obj (ModuleCat.of S S) ⟶ ModuleCat.of R (S → R) :=
    ModuleCat.ofHom (LinearMap.pi fun s => ((adj.homEquiv _ _).symm (y s)).hom)
  let z : S ⊗[R] (S → R) := (adj.homEquiv _ _ g).hom (1 : S)
  obtain ⟨t, ht⟩ := exists_finset_forall_mem_span z
  have key (s : S) : LinearMap.lTensor S (LinearMap.proj s) z = s ⊗ₜ[R] (1 : R) := by
    have h : adj.homEquiv _ _ g ≫ G.map (ModuleCat.ofHom (LinearMap.proj s)) = y s := by
      rw [← adj.homEquiv_naturality_right]
      exact (adj.homEquiv _ _).apply_symm_apply (y s)
    exact (congrArg (fun t => t.hom (1 : S)) h).trans (one_smul S (s ⊗ₜ[R] (1 : R)))
  refine ⟨t, top_unique fun s _ => ?_⟩
  have := ht s
  rwa [key, TensorProduct.rid_tmul, one_smul] at this

/-- Extension of scalars from a nonzero ring to its polynomial ring is not a right adjoint. -/
theorem not_isRightAdjoint_extendScalars_C [Nontrivial R] :
    ¬ (extendScalars.{u, u, u} (Polynomial.C : R →+* Polynomial R)).IsRightAdjoint := fun _ =>
  Polynomial.not_finite (RingHom.finite_algebraMap.1
    (finite_of_isRightAdjoint_extendScalars (Polynomial.C : R →+* Polynomial R)))

end RightAdjoint

end ComplementaryLemmas
