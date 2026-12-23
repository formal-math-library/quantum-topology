/-
Modules with a differential and a variable as complexes of modules over polynomials.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Complexes with a variable are complexes of modules over polynomials

A module over `R` with an endomorphism `U`, the variable, and a differential `δ` that commutes with
it is a module over `R[X]` with a differential, that is a complex without a grading.  Equivariant
chain maps are the morphisms of these complexes, equivariant chain homotopies and homotopy inverses
are those of complexes, and the homology with its variable is the homology of the complex.

## Main definitions

* `FloerAnalysis.moduleComplex`: the complex of modules over `R[X]`.

## Main results

* `FloerAnalysis.isEquivariantChainMap_iff`
* `FloerAnalysis.areEquivariantlyHomotopic_iff`
* `FloerAnalysis.isEquivariantHomotopyInverse_iff`
* `FloerAnalysis.exists_polynomialHomology_iso_moduleComplex`
-/

open CategoryTheory HeegaardFloer Polynomial

universe u v

noncomputable section

namespace FloerAnalysis

variable {R : Type u} [CommRing R] {M M' : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] {U δ : Module.End R M} {U' δ' : Module.End R M'}

/-- A linear map that carries the endomorphism `U` to `U'` is a map of modules over `R[X]`. -/
def polynomialMap {φ : M →ₗ[R] M'} (h : φ ∘ₗ U = U' ∘ₗ φ) :
    Module.AEval' U →ₗ[R[X]] Module.AEval' U' :=
  LinearMap.ofAEval U ((Module.AEval'.of U').toLinearMap ∘ₗ φ) fun m => by
    have := LinearMap.congr_fun h m
    simpa [Module.AEval'.X_smul_of] using congrArg (Module.AEval'.of U') this

/-- The values of the map. -/
theorem polynomialMap_of {φ : M →ₗ[R] M'} (h : φ ∘ₗ U = U' ∘ₗ φ) (m : M) :
    polynomialMap h (Module.AEval'.of U m) = Module.AEval'.of U' (φ m) :=
  rfl

variable (U δ) in
/-- The complex of modules over `R[X]`, with one module and one differential, of a module with a
differential `δ` and an endomorphism `U` that commutes with it. -/
abbrev moduleComplex (h : Commute U δ) (hsq : δ ∘ₗ δ = 0) :
    HomologicalComplex (ModuleCat.{v} R[X]) (ComplexShape.refl Unit) where
  X _ := ModuleCat.of R[X] (Module.AEval' U)
  d _ _ := ModuleCat.ofHom (polynomialMap (φ := δ) h.eq.symm)
  shape _ _ h := (h rfl).elim
  d_comp_d' _ _ _ _ _ := by
    ext m
    obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective m
    exact congrArg (Module.AEval'.of U) (LinearMap.congr_fun hsq m)

variable (h : Commute U δ) (hsq : δ ∘ₗ δ = 0) (h' : Commute U' δ') (hsq' : δ' ∘ₗ δ' = 0)

/-- Maps of complexes with the same values are equal. -/
theorem moduleComplex_hom_ext {F G : moduleComplex U δ h hsq ⟶ moduleComplex U' δ' h' hsq'}
    (e : ∀ m, (F.f ()).hom (Module.AEval'.of U m) = (G.f ()).hom (Module.AEval'.of U m)) :
    F = G := by
  ext i m
  obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective m
  exact e m

/-- **Equivariant chain maps are the maps of complexes** of modules over `R[X]`. -/
theorem isEquivariantChainMap_iff (φ : M →ₗ[R] M') :
    IsEquivariantChainMap U δ U' δ' φ ↔
      ∃ F : moduleComplex U δ h hsq ⟶ moduleComplex U' δ' h' hsq',
        ∀ m, (F.f ()).hom (Module.AEval'.of U m) = Module.AEval'.of U' (φ m) := by
  constructor
  · rintro ⟨hU, hδ⟩
    refine ⟨{ f := fun _ => ModuleCat.ofHom (polynomialMap hU), comm' := fun _ _ _ => ?_ },
      fun _ => rfl⟩
    ext m
    obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective m
    exact congrArg (Module.AEval'.of U') (LinearMap.congr_fun hδ m).symm
  · rintro ⟨F, hF⟩
    refine ⟨LinearMap.ext fun m => (Module.AEval'.of U').injective ?_,
      LinearMap.ext fun m => (Module.AEval'.of U').injective ?_⟩
    · have e := (F.f ()).hom.map_smul (X : R[X]) (Module.AEval'.of U m)
      rw [hF, Module.AEval'.X_smul_of, Module.AEval'.X_smul_of] at e
      exact (hF _).symm.trans e
    · have e := congrArg (fun g => g.hom (Module.AEval'.of U m)) (F.comm () ())
      exact (hF _).symm.trans (e.symm.trans (congrArg (polynomialMap h'.eq.symm) (hF m)))

/-- **Equivariant chain homotopies are the homotopies of complexes** of modules over `R[X]`. -/
theorem areEquivariantlyHomotopic_iff (φ ψ : M →ₗ[R] M') :
    AreEquivariantlyHomotopic U δ U' δ' φ ψ ↔
      ∃ F G : moduleComplex U δ h hsq ⟶ moduleComplex U' δ' h' hsq',
        (∀ m, (F.f ()).hom (Module.AEval'.of U m) = Module.AEval'.of U' (φ m)) ∧
        (∀ m, (G.f ()).hom (Module.AEval'.of U m) = Module.AEval'.of U' (ψ m)) ∧
        Nonempty (Homotopy F G) := by
  constructor
  · rintro ⟨hφ, hψ, H, hU, hH⟩
    obtain ⟨F, hF⟩ := (isEquivariantChainMap_iff h hsq h' hsq' φ).1 hφ
    obtain ⟨G, hG⟩ := (isEquivariantChainMap_iff h hsq h' hsq' ψ).1 hψ
    refine ⟨F, G, hF, hG, ⟨{
      hom := fun _ _ => ModuleCat.ofHom (polynomialMap hU)
      zero := fun _ _ h => (h rfl).elim
      comm := fun i => ?_ }⟩⟩
    rw [dNext_eq _ (rfl : (ComplexShape.refl Unit).Rel i i),
      prevD_eq _ (rfl : (ComplexShape.refl Unit).Rel i i)]
    ext m
    obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective m
    have e := LinearMap.congr_fun (sub_eq_iff_eq_add.1 hH) m
    refine (hF m).trans ((congrArg (Module.AEval'.of U') e).trans ?_)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
    exact congrArg₂ (· + ·) (add_comm _ _) (hG m).symm
  · rintro ⟨F, G, hF, hG, ⟨K⟩⟩
    refine ⟨(isEquivariantChainMap_iff h hsq h' hsq' φ).2 ⟨F, hF⟩,
      (isEquivariantChainMap_iff h hsq h' hsq' ψ).2 ⟨G, hG⟩, ?_⟩
    let L : M →ₗ[R] M' := (Module.AEval'.of U').symm.toLinearMap ∘ₗ
      (K.hom () ()).hom.restrictScalars R ∘ₗ (Module.AEval'.of U).toLinearMap
    have e := K.comm ()
    rw [dNext_eq _ (rfl : (ComplexShape.refl Unit).Rel () ()),
      prevD_eq _ (rfl : (ComplexShape.refl Unit).Rel () ())] at e
    have hL : ∀ m, (K.hom () ()).hom (Module.AEval'.of U m) = Module.AEval'.of U' (L m) :=
      fun m => ((Module.AEval'.of U').apply_symm_apply _).symm
    refine ⟨L, LinearMap.ext fun m => (Module.AEval'.of U').injective ?_,
      LinearMap.ext fun m => (Module.AEval'.of U').injective ?_⟩
    · have e := (K.hom () ()).hom.map_smul (X : R[X]) (Module.AEval'.of U m)
      rw [hL, Module.AEval'.X_smul_of, Module.AEval'.X_smul_of] at e
      exact (hL _).symm.trans e
    · have e : Module.AEval'.of U' (φ m) = Module.AEval'.of U' (L (δ m)) +
          Module.AEval'.of U' (δ' (L m)) + Module.AEval'.of U' (ψ m) :=
        (hF m).symm.trans ((congrArg (fun g => g.hom (Module.AEval'.of U m)) e).trans
          (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hL (δ m))
            (congrArg (polynomialMap h'.eq.symm) (hL m))) (hG m)))
      rw [LinearMap.sub_apply, map_sub, e, add_sub_cancel_right, LinearMap.add_apply, map_add,
        add_comm]
      rfl

/-- **Equivariant homotopy inverses are the homotopy equivalences of complexes** of modules over
`R[X]`. -/
theorem isEquivariantHomotopyInverse_iff (φ : M →ₗ[R] M') (ψ : M' →ₗ[R] M) :
    IsEquivariantHomotopyInverse U δ U' δ' φ ψ ↔
      ∃ e : HomotopyEquiv (moduleComplex U δ h hsq) (moduleComplex U' δ' h' hsq'),
        (∀ m, (e.hom.f ()).hom (Module.AEval'.of U m) = Module.AEval'.of U' (φ m)) ∧
        ∀ m, (e.inv.f ()).hom (Module.AEval'.of U' m) = Module.AEval'.of U (ψ m) := by
  constructor
  · rintro ⟨hφ, hψ, h₁, h₂⟩
    obtain ⟨F, hF⟩ := (isEquivariantChainMap_iff h hsq h' hsq' φ).1 hφ
    obtain ⟨G, hG⟩ := (isEquivariantChainMap_iff h' hsq' h hsq ψ).1 hψ
    obtain ⟨A, B, hA, hB, ⟨K⟩⟩ := (areEquivariantlyHomotopic_iff h hsq h hsq _ _).1 h₁
    obtain ⟨A', B', hA', hB', ⟨K'⟩⟩ := (areEquivariantlyHomotopic_iff h' hsq' h' hsq' _ _).1 h₂
    obtain rfl : A = F ≫ G := moduleComplex_hom_ext _ _ _ _ fun m =>
      (hA m).trans ((congrArg (G.f ()).hom (hF m)).trans (hG _)).symm
    obtain rfl : A' = G ≫ F := moduleComplex_hom_ext _ _ _ _ fun m =>
      (hA' m).trans ((congrArg (F.f ()).hom (hG m)).trans (hF _)).symm
    obtain rfl : B = 𝟙 _ := moduleComplex_hom_ext _ _ _ _ hB
    obtain rfl : B' = 𝟙 _ := moduleComplex_hom_ext _ _ _ _ hB'
    exact ⟨⟨F, G, K, K'⟩, hF, hG⟩
  · rintro ⟨e, hF, hG⟩
    refine ⟨(isEquivariantChainMap_iff h hsq h' hsq' φ).2 ⟨_, hF⟩,
      (isEquivariantChainMap_iff h' hsq' h hsq ψ).2 ⟨_, hG⟩,
      (areEquivariantlyHomotopic_iff h hsq h hsq _ _).2 ⟨e.hom ≫ e.inv, 𝟙 _, fun m => ?_,
        fun _ => rfl, ⟨e.homotopyHomInvId⟩⟩,
      (areEquivariantlyHomotopic_iff h' hsq' h' hsq' _ _).2 ⟨e.inv ≫ e.hom, 𝟙 _, fun m => ?_,
        fun _ => rfl, ⟨e.homotopyInvHomId⟩⟩⟩
    · exact (congrArg (e.inv.f ()).hom (hF m)).trans (hG _)
    · exact (congrArg (e.hom.f ()).hom (hG m)).trans (hF _)

/-- **The homology with its variable is the homology of the complex** of modules over `R[X]`, the
class of a cycle going to the class of the cycle. -/
theorem exists_polynomialHomology_iso_moduleComplex :
    ∃ e : polynomialHomology U δ ≅ (moduleComplex U δ h hsq).homology (),
      ∀ (m : M) (hm : δ m = 0) (z : (moduleComplex U δ h hsq).cycles ()),
        ((moduleComplex U δ h hsq).iCycles ()).hom z = Module.AEval'.of U m →
          e.hom.hom (PolynomialHomology.cycleClass h m hm) =
            ((moduleComplex U δ h hsq).homologyπ ()).hom z := by
  let D : ModuleCat.of R[X] (Module.AEval' U) ⟶ ModuleCat.of R[X] (Module.AEval' U) :=
    ModuleCat.ofHom (polynomialMap h.eq.symm)
  let S : ShortComplex (ModuleCat.{v} R[X]) := ⟨D, D, (moduleComplex U δ h hsq).d_comp_d () () ()⟩
  have hker : stableCycles U δ = LinearMap.ker D.hom := by
    ext x
    obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective x
    exact (PolynomialHomology.mem_stableCycles h).trans
      (LinearEquiv.map_eq_zero_iff (Module.AEval'.of U)).symm
  have hq : ((Submodule.span R[X] (Module.AEval'.of U '' (LinearMap.range δ : Set M))).submoduleOf
      (stableCycles U δ)).map (LinearEquiv.ofEq _ _ hker).toLinearMap =
        LinearMap.range S.moduleCatToCycles := by
    ext x
    obtain ⟨⟨x, hx⟩, rfl⟩ := (LinearEquiv.ofEq _ _ hker).surjective x
    obtain ⟨m, rfl⟩ := (Module.AEval'.of U).surjective x
    refine (Submodule.mem_map_equiv (e := LinearEquiv.ofEq _ _ hker) _).trans
      ((PolynomialHomology.mem_span_range h).trans ?_)
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨Module.AEval'.of U n, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, rfl⟩ := (Module.AEval'.of U).surjective y
      exact ⟨n, (Module.AEval'.of U).injective (congrArg Subtype.val hy)⟩
  let e := (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) hq).toModuleIso ≪≫
    S.moduleCatHomologyIso.symm
  refine ⟨e, fun m hm z hz => ?_⟩
  change S.moduleCatHomologyIso.inv.hom _ = S.homologyπ.hom z
  have h₁ : S.moduleCatHomologyIso.hom.hom (S.homologyπ.hom z) =
      S.moduleCatLeftHomologyData.π.hom (S.moduleCatCyclesIso.hom.hom z) :=
    congrArg (fun g => g.hom z) S.π_moduleCatCyclesIso_hom
  have h₂ : (S.moduleCatCyclesIso.hom.hom z).1 = Module.AEval'.of U m :=
    (congrArg (fun g => g.hom z) S.moduleCatCyclesIso_hom_i).trans hz
  refine (congrArg S.moduleCatHomologyIso.inv.hom ?_).trans
    (congrArg (fun g => g.hom (S.homologyπ.hom z)) S.moduleCatHomologyIso.hom_inv_id)
  refine Eq.trans ?_ h₁.symm
  exact congrArg (LinearMap.range S.moduleCatToCycles).mkQ (Subtype.ext h₂.symm)

end FloerAnalysis
