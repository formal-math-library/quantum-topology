import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SheafificationSection

/-!
# Tensor products of quasi-coherent modules on affine opens

The tensor product of modules on a scheme is the sheaf associated with the presheaf of tensor
products of sections. For quasi-coherent modules it is quasi-coherent, and its sections over an
affine open are the tensor product of the sections.

## Main results

* `Scheme.Modules.isBaseChangeMap_res_basicOpen`: restrictions to basic opens are localizations.
* `Scheme.Modules.bijective_tensorProductSection`, `Scheme.Modules.isQuasicoherent_tensorObj`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- For a quasi-coherent module, restriction from an affine open to a basic open is a base change
along the restriction of functions. -/
theorem isBaseChangeMap_res_basicOpen (M : X.Modules) [M.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom.IsBaseChangeMap
      (M.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := by
  have h := isLocalizingOn_of_isAffineOpen (M := M) hU
  exact (RingHom.isBaseChangeMap_iff_of_away f (hU.isLocalization_basicOpen f)
    (M.map_smul (homOfLE (X.basicOpen_le f)))).mpr
    ⟨fun y ↦ h.exists_lift f y, fun x hx ↦ h.exists_torsion f x hx⟩

variable (M N : X.Modules)

/-- The presheaf of tensor products of sections of two modules. -/
abbrev tensorPresheaf : X.PresheafOfModules :=
  _root_.PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val

/-- The canonical map from the tensor product of sections to sections of the tensor product. -/
def tensorProductSection (U : X.Opens) : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U) →+ Γ(tensorObj M N, U) :=
  sheafificationSection (tensorPresheaf M N) U

lemma tensorProductSection_smul (U : X.Opens) (r : Γ(X, U)) (x : Γ(M, U) ⊗[Γ(X, U)] Γ(N, U)) :
    tensorProductSection M N U (r • x) = r • tensorProductSection M N U x :=
  sheafificationSection_smul (tensorPresheaf M N) U r x

lemma res_tensorProductSection_tmul {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorObj M N).res h (tensorProductSection M N U (m ⊗ₜ n)) =
      tensorProductSection M N V (M.res h m ⊗ₜ N.res h n) :=
  res_sheafificationSection (tensorPresheaf M N) h (m ⊗ₜ n)

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- The presheaf of tensor products of quasi-coherent modules localizes on affine opens. -/
theorem isLocalizingPresheaf_tensorPresheaf : IsLocalizingPresheaf (tensorPresheaf M N) :=
  fun _ hU f ↦ RingHom.IsBaseChangeMap.tensorProduct (isBaseChangeMap_res_basicOpen M hU f)
    (isBaseChangeMap_res_basicOpen N hU f) fun _ _ ↦ rfl

/-- Over an affine open the tensor product of quasi-coherent modules has as sections the tensor
product of the sections. -/
theorem bijective_tensorProductSection {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (tensorProductSection M N U) :=
  bijective_sheafificationSection (isLocalizingPresheaf_tensorPresheaf M N) hU

/-- The tensor product of quasi-coherent modules is quasi-coherent. -/
theorem isQuasicoherent_tensorObj : (tensorObj M N).IsQuasicoherent :=
  isQuasicoherent_sheafification (isLocalizingPresheaf_tensorPresheaf M N)

end AlgebraicGeometry.Scheme.Modules
