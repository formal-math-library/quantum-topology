import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Support

/-!
# Extending submodules of sections over an affine open

On a locally Noetherian scheme every submodule of the sections of a coherent module over an affine
open is the module of sections of a coherent submodule: the kernel of the map to the direct image
of the quotient.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_coherent_subobject`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {B : X.Modules}

/-- A submodule of a module is cut out by the map of the associated sheaves to that of the
quotient. -/
theorem exists_tilde_hom_eq_zero_iff {R : CommRingCat.{u}} (P : ModuleCat.{u} R)
    (S : Submodule R P) :
    ∃ (C : (Spec R).Modules) (q : tilde P ⟶ C), C.IsQuasicoherent ∧
      ∀ p : P, q.app ⊤ (tilde.toOpen P ⊤ p) = 0 ↔ p ∈ S := by
  refine ⟨tilde (ModuleCat.of R (P ⧸ S)), tilde.map (ModuleCat.ofHom S.mkQ), inferInstance,
    fun p => ?_⟩
  have h : (tilde.map (ModuleCat.ofHom S.mkQ)).app ⊤ (tilde.toOpen P ⊤ p) =
      tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤ (S.mkQ p) :=
    ConcreteCategory.congr_hom (tilde.toOpen_map_app (ModuleCat.ofHom S.mkQ) ⊤) p
  rw [h]
  exact (map_eq_zero_iff (tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤).hom
    (ConcreteCategory.bijective_of_isIso (tilde.toOpen _ ⊤)).injective).trans
    (Submodule.Quotient.mk_eq_zero S)

/-- On an affine scheme a submodule of the global sections of a quasi-coherent module is cut out
by a map to a quasi-coherent module. -/
theorem exists_hom_app_top_eq_zero_iff {R : CommRingCat.{u}} (N : (Spec R).Modules)
    [N.IsQuasicoherent] (S : Submodule R Γ(N, ⊤)) :
    ∃ (C : (Spec R).Modules) (q : N ⟶ C), C.IsQuasicoherent ∧
      ∀ y : Γ(N, ⊤), q.app ⊤ y = 0 ↔ y ∈ S := by
  let P : ModuleCat R := (modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)
  have : IsIso N.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent N
  obtain ⟨C, q, hC, hq⟩ := exists_tilde_hom_eq_zero_iff P S
  refine ⟨C, inv N.fromTildeΓ ≫ q, hC, fun y => ?_⟩
  have h1 : (N.fromTildeΓ).app ⊤ (tilde.toOpen P ⊤ y) = y :=
    (ConcreteCategory.congr_hom (toOpen_fromTildeΓ_app N ⊤) y).trans (by simp; rfl)
  have h2 : (inv N.fromTildeΓ ≫ q).app ⊤ ((N.fromTildeΓ).app ⊤ (tilde.toOpen P ⊤ y)) =
      q.app ⊤ (tilde.toOpen P ⊤ y) := by
    refine (ConcreteCategory.comp_apply _ _ _).symm.trans ?_
    rw [← Hom.comp_app, IsIso.hom_inv_id_assoc]
  rw [h1] at h2
  exact (Eq.congr_left h2).trans (hq y)

/-- A submodule of the sections over an affine open of a quasi-coherent module is cut out by a
map to a quasi-coherent module whose sections are determined by their restrictions to that
open. -/
theorem exists_hom_app_eq_zero_iff [QuasiSeparatedSpace X] [B.IsQuasicoherent] {V : X.Opens}
    (hV : IsAffineOpen V) (S : Submodule Γ(X, V) Γ(B, V)) :
    ∃ (C : X.Modules) (q : B ⟶ C), C.IsQuasicoherent ∧ (∀ x, q.app V x = 0 ↔ x ∈ S) ∧
      ∀ U : X.Opens, Function.Injective (C.res (inf_le_left : U ⊓ V ≤ U)) := by
  let ψ := hV.fromSpec
  let N := B.restrict ψ
  have htop : ψ ''ᵁ ⊤ = V := by simp [ψ]
  have hL (r : Γ(X, V)) (y : Γ(N, ⊤)) :
      B.res htop.ge ((B.restrictAppIso ψ ⊤).hom (r • y)) =
        r • B.res htop.ge ((B.restrictAppIso ψ ⊤).hom y) := by
    rw [restrictAppIso_hom_smul_fromSpec hV ⊤ r htop.le y, res_smul]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    simp
    rfl
  let L : Γ(N, ⊤) →ₗ[Γ(X, V)] Γ(B, V) :=
    { toFun := fun y => B.res htop.ge ((B.restrictAppIso ψ ⊤).hom y)
      map_add' := fun y z => (congrArg _ (map_add _ y z)).trans (map_add _ _ _)
      map_smul' := hL }
  obtain ⟨C, q', hC, hq'⟩ := exists_hom_app_top_eq_zero_iff N (S.comap L)
  have : QuasiCompact ψ := inferInstance
  have : QuasiSeparated ψ := inferInstance
  refine ⟨_, (restrictAdjunction ψ).homEquiv B C q', isQuasicoherent_pushforward_obj ψ,
    fun x => ?_, fun U => res_injective_of_le (M := C) (ψ.preimage_mono inf_le_left) ?_⟩
  swap
  · intro z hz
    exact ⟨hz, htop.le ⟨z, trivial, rfl⟩⟩
  let W : (Spec Γ(X, V)).Opens := ψ ⁻¹ᵁ V
  let z : Γ(N, W) := B.res (Scheme.Hom.image_preimage_le ψ V) x
  have hq : ((restrictAdjunction ψ).homEquiv B C q').app V x = q'.app W z := by
    rw [Adjunction.homEquiv_unit, Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
      restrictAdjunction_unit_app_app]
    rfl
  have hW : (⊤ : (Spec Γ(X, V)).Opens) ≤ W := by simp [W, ψ]
  let y : Γ(N, ⊤) := N.res hW z
  have hy : L y = x := by
    change B.res htop.ge ((B.restrictAppIso ψ ⊤).hom (N.res hW z)) = x
    rw [show (B.restrictAppIso ψ ⊤).hom (N.res hW z) =
      B.res (ψ.image_mono hW) z from map_restrictAppIso_hom_apply _ _ _ _]
    simp only [z, res_res, res_self]
  have hW' : q'.app W z = 0 ↔ q'.app ⊤ y = 0 := by
    constructor
    · intro h
      exact (res_app q' hW z).symm.trans ((congrArg _ h).trans (map_zero _))
    · intro h
      exact res_injective_of_le hW le_top ((res_app q' hW z).trans (h.trans (map_zero _).symm))
  exact (Eq.congr_left hq).trans (hW'.trans ((hq' y).trans (by rw [Submodule.mem_comap, hy])))

/-- A submodule of the sections over an affine open of a coherent module extends to a coherent
submodule. -/
theorem exists_coherent_subobject [IsLocallyNoetherian X] (hB : coherent B) {V : X.Opens}
    (hV : IsAffineOpen V) (S : Submodule Γ(X, V) Γ(B, V)) :
    ∃ (E : X.Modules) (ι : E ⟶ B), Mono ι ∧ coherent E ∧ ∀ x, x ∈ S ↔ ∃ y, ι.app V y = x := by
  have := hB.1
  obtain ⟨C, q, hC, hq, -⟩ := exists_hom_app_eq_zero_iff hV S
  refine ⟨kernel q, kernel.ι q, inferInstance, coherent_kernel q hB, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · exact exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition q)) (kernelIsKernel q)) V x ((hq x).mpr hx)
  · rintro ⟨y, rfl⟩
    rw [← hq, ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
    rfl

end AlgebraicGeometry.Scheme.Modules
