import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Descent.Equivariant

/-!
# Uniqueness of the descended module

A quasi-coherent module on the quotient by a free action whose inverse image is equivariantly
isomorphic to a linearised module is the invariant module, by a unique isomorphism.

## Main results

* `AlgebraicGeometry.Scheme.Modules.existsUnique_iso_invariants`.
-/

universe u

open CategoryTheory TopologicalSpace TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A map of quasi-coherent modules is bijective over an affine open if its inverse image is
bijective over an affine open faithfully flat over it. -/
theorem bijective_app_of_bijective_pullback_map (f : X ⟶ Y) {N N' : Y.Modules} [N.IsQuasicoherent]
    [N'.IsQuasicoherent] (a : N ⟶ N') {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ f ⁻¹ᵁ U) (hf : (f.appLE U V h).hom.FaithfullyFlat)
    (ha : Function.Bijective (((pullback f).map a).app V)) : Function.Bijective (a.app U) := by
  let := (f.appLE U V h).hom.toAlgebra
  have : Module.FaithfullyFlat Γ(Y, U) Γ(X, V) := hf
  let : Module Γ(Y, U) Γ((pullback f).obj N, V) := Module.compHom _ (f.appLE U V h).hom
  let : Module Γ(Y, U) Γ((pullback f).obj N', V) := Module.compHom _ (f.appLE U V h).hom
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ((pullback f).obj N, V) :=
    .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(Y, U) Γ(X, V) Γ((pullback f).obj N', V) :=
    .of_algebraMap_smul fun _ _ => rfl
  have hN := isBaseChangeMap_pullbackSection f N hU hV h
  have hN' := isBaseChangeMap_pullbackSection f N' hU hV h
  let p : Γ(N, U) →ₗ[Γ(Y, U)] Γ((pullback f).obj N, V) :=
    { toFun := pullbackSectionHom f N h, map_add' := map_add _, map_smul' := hN.map_smul }
  let p' : Γ(N', U) →ₗ[Γ(Y, U)] Γ((pullback f).obj N', V) :=
    { toFun := pullbackSectionHom f N' h, map_add' := map_add _, map_smul' := hN'.map_smul }
  let e := (hN.isBaseChange rfl p fun _ => rfl).equiv
  let e' := (hN'.isBaseChange rfl p' fun _ => rfl).equiv
  let l : Γ(N, U) →ₗ[Γ(Y, U)] Γ(N', U) :=
    { toFun := a.app U, map_add' := map_add _, map_smul' := Hom.app_smul a }
  let b : Γ((pullback f).obj N, V) →ₗ[Γ(X, V)] Γ((pullback f).obj N', V) :=
    { toFun := ((pullback f).map a).app V, map_add' := map_add _, map_smul' := Hom.app_smul _ }
  have key (t : Γ(X, V) ⊗[Γ(Y, U)] Γ(N, U)) : b (e t) = e' (l.lTensor _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul s m =>
      rw [LinearMap.lTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul]
      exact (b.map_smul s (p m)).trans (congrArg (s • ·) (pullbackSection_naturality a h m))
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective Γ(Y, U) Γ(X, V) l).1 ?_
  refine (Function.Bijective.of_comp_iff' e'.bijective _).1 ?_
  exact (funext key : b ∘ e = e' ∘ l.lTensor Γ(X, V)) ▸ ha.comp e.bijective

variable {G : Type*} [Group G] [Finite G] {σ : G →* Aut X} {q : X ⟶ Y}
  (hq : IsInvariantQuotient σ q) (hσ : IsFreeAction σ) {M : X.Modules} [M.IsQuasicoherent]
  {φ : ∀ g : G, (pullback (σ g).hom).obj M ≅ M} (hφ : IsLinearisation σ φ)

include hσ hφ

/-- The descended module is unique up to a unique isomorphism. -/
theorem existsUnique_iso_invariants (N : Y.Modules) [N.IsQuasicoherent]
    (e : (pullback q).obj N ≅ M)
    (he : ∀ g : G, (pullback (σ g).hom).map e.hom ≫ (φ g).hom =
      (pullbackTranslateIso hq.comp_eq N g).hom ≫ e.hom) :
    ∃! u : N ≅ invariants hq.comp_eq φ,
      (pullback q).map u.hom ≫ pullbackInvariantsMap hq.comp_eq φ = e.hom := by
  have := hq.isAffineHom
  have := isQuasicoherent_invariants hq.comp_eq φ
  let adj := pullbackPushforwardAdjunction q
  have hadj (v : N ⟶ invariants hq.comp_eq φ) :
      (pullback q).map v ≫ pullbackInvariantsMap hq.comp_eq φ = e.hom ↔
        v ≫ invariantsι hq.comp_eq φ = adj.homEquiv _ _ e.hom := by
    rw [pullbackInvariantsMap, ← adj.homEquiv_naturality_left_symm, Equiv.symm_apply_eq]
  obtain ⟨v, hv⟩ := exists_comp_invariantsι_eq hq.comp_eq N φ e.hom he
  have hv' := (hadj v).2 hv
  have := isIso_pullbackInvariantsMap hq hσ hφ
  have : IsIso ((pullback q).map v ≫ pullbackInvariantsMap hq.comp_eq φ) := by
    rw [hv']
    infer_instance
  have : IsIso ((pullback q).map v) :=
    IsIso.of_isIso_comp_right _ (pullbackInvariantsMap hq.comp_eq φ)
  have : IsIso v := isIso_of_bijective_app_affine v IsAffineOpen
    (fun y U hy => exists_isAffineOpen_mem_and_subset hy) fun W hW => by
      refine bijective_app_of_bijective_pullback_map q v hW (hW.preimage q) le_rfl ?_
        (ConcreteCategory.bijective_of_isIso _)
      rw [← Scheme.Hom.app_eq_appLE]
      let := (hq.isStableOpen W).sectionsAction
      let := (q.app W).hom.toAlgebra
      obtain ⟨_, _, _⟩ := hq.isInvariant_app W
      exact Algebra.IsInvariant.faithfullyFlat_of_free Γ(Y, W)
        (hσ.span_smul_sub_eq_top (hq.isStableOpen W) (hW.preimage q))
  exact ⟨asIso v, hv', fun u hu => Iso.ext <| (cancel_mono (invariantsι hq.comp_eq φ)).1
    (((hadj u.hom).1 hu).trans hv.symm)⟩

end AlgebraicGeometry.Scheme.Modules
