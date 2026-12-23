import Canon.Lemmas.ClassicalLanglands.SquareRoot.PullbackComparisons
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafVolumePullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConst

/-!
# Tensor products with trivialised factors and inverse images

A trivialised factor drops out of a tensor product, compatibly with inverse images. The comparison
of determinants with inverse images is natural, and ranks pass along isomorphisms.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.tensorTrivLeftIso`, `tensorTrivRightIso`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.map_tensorTrivLeftIso`, `map_tensorTrivRightIso`.
* `AlgebraicGeometry.Scheme.Modules.detPullback_natural`.
* `AlgebraicGeometry.Scheme.Modules.IsLocallyFreeOfRank.of_iso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge (IsFrame frameMap exists_frame_fin tensorMap_app_tmul)

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- A trivialised left factor drops out of a tensor product. -/
def tensorTrivLeftIso {M : X.Modules} (e : M ≅ structureModule X) (N : X.Modules) :
    Scheme.Modules.tensorObj M N ≅ N :=
  tensorMapIso e (Iso.refl N) ≪≫ tensorUnitIso N

/-- The left factor dropped on a product of sections. -/
theorem tensorTrivLeftIso_tmul {M : X.Modules} (e : M ≅ structureModule X) {N : X.Modules}
    {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorTrivLeftIso e N).hom.app U (tmul m n) = (show Γ(X, U) from e.hom.app U m) • n := by
  rw [tensorTrivLeftIso, Iso.trans_hom, tensorMapIso_hom]
  exact (congrArg ((tensorUnitHom N).app U) (tensorMap_app_tmul e.hom (𝟙 N) m n)).trans
    (tensorUnitHom_tmul _ _)

/-- A trivialised right factor drops out of a tensor product. -/
def tensorTrivRightIso (N : X.Modules) {M : X.Modules} (e : M ≅ structureModule X) :
    Scheme.Modules.tensorObj N M ≅ N :=
  tensorSwap N M ≪≫ tensorTrivLeftIso e N

/-- The right factor dropped on a product of sections. -/
theorem tensorTrivRightIso_tmul {N M : X.Modules} (e : M ≅ structureModule X)
    {U : X.Opens} (n : Γ(N, U)) (m : Γ(M, U)) :
    (tensorTrivRightIso N e).hom.app U (tmul n m) = (show Γ(X, U) from e.hom.app U m) • n := by
  rw [tensorTrivRightIso, Iso.trans_hom]
  exact (congrArg ((tensorTrivLeftIso e N).hom.app U) (tensorSwapHom_tmul n m)).trans
    (tensorTrivLeftIso_tmul e m n)

section Pullback

variable (g : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules} (e : M ≅ structureModule Y)
  (e' : M' ≅ structureModule X) (φ : (pullback g).obj M ⟶ M') (ψ : (pullback g).obj N ⟶ N')
  (h : (pullback g).map e.hom ≫ unitPullback g = φ ≫ e'.hom)

include h in
/-- Compatible trivialisations have compatible values on pulled back sections. -/
theorem app_trivialisation_pullbackSec {U : Y.Opens} (m : Γ(M, U)) :
    (show Γ(X, g ⁻¹ᵁ U) from e'.hom.app (g ⁻¹ᵁ U) (φ.app (g ⁻¹ᵁ U) (pullbackSec g M U m))) =
      g.app U (show Γ(Y, U) from e.hom.app U m) :=
  ((congrArg (fun χ => χ.app (g ⁻¹ᵁ U) (pullbackSec g M U m)) h).symm.trans
    (pullback_map_comp_pullbackSec g e.hom _ m)).trans (unitPullback_pullbackSec g _)

include h in
/-- Dropping a trivialised left factor commutes with inverse images. -/
theorem map_tensorTrivLeftIso :
    (pullback g).map (tensorTrivLeftIso e N).hom ≫ ψ =
      tensorPullback g M N ≫ tensorMap φ ψ ≫ (tensorTrivLeftIso e' N').hom := by
  refine pullback_tensor_hom_ext fun U m n => ?_
  refine (pullback_map_comp_pullbackSec g _ _ _).trans ?_
  rw [tensorTrivLeftIso_tmul, pullbackSec_smul, Hom.app_smul]
  refine Eq.trans ?_ (congrArg (fun z => (tensorTrivLeftIso e' N').hom.app (g ⁻¹ᵁ U) z)
    (tensorPullback_tensorMap_pullbackSec g φ ψ m n)).symm
  rw [tensorTrivLeftIso_tmul, app_trivialisation_pullbackSec g e e' φ h]

include h in
/-- Dropping a trivialised right factor commutes with inverse images. -/
theorem map_tensorTrivRightIso :
    (pullback g).map (tensorTrivRightIso N e).hom ≫ ψ =
      tensorPullback g N M ≫ tensorMap ψ φ ≫ (tensorTrivRightIso N' e').hom := by
  refine pullback_tensor_hom_ext fun U n m => ?_
  refine (pullback_map_comp_pullbackSec g _ _ _).trans ?_
  rw [tensorTrivRightIso_tmul, pullbackSec_smul, Hom.app_smul]
  refine Eq.trans ?_ (congrArg (fun z => (tensorTrivRightIso N' e').hom.app (g ⁻¹ᵁ U) z)
    (tensorPullback_tensorMap_pullbackSec g ψ φ n m)).symm
  rw [tensorTrivRightIso_tmul, app_trivialisation_pullbackSec g e e' φ h]

/-- The comparison of determinants with inverse images is natural. -/
theorem detPullback_natural (φ₀ : M ⟶ N) (r : ℕ) :
    (pullback g).map (detMap φ₀ r) ≫ detPullback g N r =
      detPullback g M r ≫ detMap ((pullback g).map φ₀) r := by
  refine ((pullbackPushforwardAdjunction g).homEquiv _ _).injective (det_hom_ext fun U m => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (pullback_map_comp_pullbackSec g (detMap φ₀ r) (detPullback g N r) _).trans ?_
  refine (congrArg (fun z => (detPullback g N r).app (g ⁻¹ᵁ U) (pullbackSec g _ U z))
    (detMap_wedge φ₀ U m)).trans ?_
  refine (detPullback_app_wedge g N U fun j => φ₀.app U (m j)).trans ?_
  refine Eq.trans ?_ (congrArg ((detMap ((pullback g).map φ₀) r).app (g ⁻¹ᵁ U))
    (detPullback_app_wedge g M U m)).symm
  refine Eq.trans ?_ (detMap_wedge ((pullback g).map φ₀) (g ⁻¹ᵁ U) _).symm
  exact congrArg wedge (congrArg _ (funext fun j => (pullback_map_pullbackSec g φ₀ (m j)).symm))

end Pullback

/-- Determinants of composites. -/
theorem detMap_comp {M N Q : X.Modules} (φ : M ⟶ N) (ψ : N ⟶ Q) (r : ℕ) :
    detMap (φ ≫ ψ) r = detMap φ r ≫ detMap ψ r := by
  refine det_hom_ext fun U m => ?_
  refine (detMap_wedge (φ ≫ ψ) U m).trans ?_
  exact ((congrArg ((detMap ψ r).app U) (detMap_wedge φ U m)).trans (detMap_wedge ψ U _)).symm

/-- Local freeness of a given rank passes along isomorphisms. -/
theorem IsLocallyFreeOfRank.of_iso {M N : X.Modules} {r : ℕ} (h : IsLocallyFreeOfRank r M)
    (e : M ≅ N) : IsLocallyFreeOfRank r N :=
  isLocallyFreeOfRank_of_frames fun x => by
    obtain ⟨U, hx, s, hs⟩ := exists_frame_fin h x
    refine ⟨U, fun i => e.hom.app U (s i), hx, fun V hV => ?_⟩
    have happ : Function.Bijective (e.hom.app V).hom := by
      refine Function.bijective_iff_has_inverse.2 ⟨e.inv.app V, fun z => ?_, fun z => ?_⟩
      · exact congr(($(e.hom_inv_id)).app V z)
      · exact congr(($(e.inv_hom_id)).app V z)
    convert! happ.comp (hs V hV) using 1
    funext a
    refine Eq.symm ((map_sum (e.hom.app V).hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
    exact (Hom.app_smul e.hom (a i) _).trans (congrArg (a i • ·)
      (ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE hV).op) (s i)))

end AlgebraicGeometry.Scheme.Modules
