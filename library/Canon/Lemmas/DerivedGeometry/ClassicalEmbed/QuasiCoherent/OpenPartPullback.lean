import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Inverse images of parts over affine opens

On a separated scheme, the inverse image of the part of a quasi-coherent module over an affine
open is its own part over the inverse image of the open.  For K-flat complexes of quasi-coherent
sheaves, being the part over an affine open, up to quasi-isomorphism, is thus stable under inverse
image.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_toOpenPart_pullback_openPart`;
* `AlgebraicGeometry.Scheme.quasiIso_openPart_map`;
* `AlgebraicGeometry.Scheme.quasiIso_toOpenPart_pullback`.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}}

namespace Scheme.Modules

/-- A direct image from an open is its own part over the open. -/
theorem isIso_toOpenPart_pushforward (W : X.Opens) (N : W.toScheme.Modules) :
    IsIso ((toOpenPart W).app ((pushforward W.ι).obj N)) := by
  show IsIso ((restrictAdjunction W.ι).unit.app ((pushforward W.ι).obj N))
  infer_instance

/-- The inverse image of the part of a quasi-coherent module over an affine open is its own part
over the inverse image of the open. -/
theorem isIso_toOpenPart_pullback_openPart [X.IsSeparated] (f : S ⟶ X) {W : X.Opens}
    (hW : IsAffineOpen W) (M : X.Modules) [M.IsQuasicoherent] :
    IsIso ((toOpenPart (f ⁻¹ᵁ W)).app ((pullback f).obj ((openPart W).obj M))) := by
  have : IsAffine W.toScheme := hW
  have : IsAffineHom (W.ι ≫ terminal.from X) := by
    rw [show W.ι ≫ terminal.from X = terminal.from _ from terminal.hom_ext _ _]
    infer_instance
  have : IsAffineHom W.ι := IsAffineHom.of_comp W.ι (terminal.from X)
  have : (M.restrict W.ι).IsQuasicoherent := inferInstance
  have H : IsPullback (f ⁻¹ᵁ W).ι (f ∣_ W) f W.ι := (isPullback_morphismRestrict f W).flip
  have : IsIso ((pushforwardBaseChangeMap W.ι f (f ⁻¹ᵁ W).ι (f ∣_ W) H.w.symm).app
      (M.restrict W.ι)) := isIso_pushforwardBaseChangeMap_app H _
  let e : (pullback f).obj ((openPart W).obj M) ≅
      (pushforward (f ⁻¹ᵁ W).ι).obj ((pullback (f ∣_ W)).obj (M.restrict W.ι)) :=
    asIso ((pushforwardBaseChangeMap W.ι f (f ⁻¹ᵁ W).ι (f ∣_ W) H.w.symm).app (M.restrict W.ι))
  exact (NatTrans.isIso_app_iff_of_iso (toOpenPart (f ⁻¹ᵁ W)) e).2
    (isIso_toOpenPart_pushforward _ _)

/-- The sections of the part over an open, naturally in the module. -/
def openPartSectionsIso (W V : X.Opens) :
    openPart W ⋙ openModuleSections V ≅ openModuleSections (partOpen W V) ⋙
      ModuleCat.restrictScalars (X.presheaf.map (homOfLE (partOpen_le W V)).op).hom :=
  NatIso.ofComponents (fun M ↦ (Scheme.openPartSectionsEquiv W V M).toModuleIso) fun _ ↦ rfl

/-- The map of a complex to its part over an open. -/
abbrev toOpenPartComplex (W : X.Opens) :
    (𝟭 X.Modules).mapHomologicalComplex (ComplexShape.up ℤ) ⟶
      (openPart W).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatTrans.mapHomologicalComplex (toOpenPart W) _

end Scheme.Modules

open Scheme.Modules

namespace Scheme

/-- On a separated scheme, taking the part over an affine open preserves quasi-isomorphisms of
complexes with quasi-coherent terms. -/
theorem quasiIso_openPart_map [X.IsSeparated] {W : X.Opens} (hW : IsAffineOpen W)
    {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n)) [QuasiIso φ] :
    QuasiIso (((openPart W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  refine quasiIso_of_moduleSections _ (fun n ↦ have := hK n; isQuasicoherent_openPart hW (K.X n))
    (fun n ↦ have := hL n; isQuasicoherent_openPart hW (L.X n)) fun V hV ↦ ?_
  have hWV : IsAffineOpen (partOpen W V) := partOpen_eq W V ▸ hW.inf hV
  have := quasiIso_moduleSections φ hK hL hWV
  let e := NatIso.mapHomologicalComplex (openPartSectionsIso W V) (ComplexShape.up ℤ)
  refine (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app K) (e.app L) (e.hom.naturality φ).symm)).2 ?_
  exact inferInstanceAs (QuasiIso
    (((ModuleCat.restrictScalars _).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((openModuleSections (partOpen W V)).mapHomologicalComplex _).map φ)))

/-- If a K-flat complex of quasi-coherent sheaves is its own part over an affine open up to
quasi-isomorphism, so is its inverse image, over the inverse image of the open. -/
theorem quasiIso_toOpenPart_pullback [X.IsSeparated] [S.IsSeparated] (f : S ⟶ X) {W : X.Opens}
    (hW : IsAffineOpen W) (hU : IsAffineOpen (f ⁻¹ᵁ W)) {K : CochainComplex X.Modules ℤ}
    (hK : isKFlatQuasicoherent X K) (h : QuasiIso ((toOpenPartComplex W).app K)) :
    QuasiIso ((toOpenPartComplex (f ⁻¹ᵁ W)).app
      (((Modules.pullback f).mapHomologicalComplex _).obj K)) := by
  have hP := isKFlatQuasicoherent_openPart hW hK
  have hq := quasiIso_pullback f hK hP ((toOpenPartComplex W).app K)
  have ho : QuasiIso (((openPart (f ⁻¹ᵁ W)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((toOpenPartComplex W).app K))) :=
    quasiIso_openPart_map hU _ (isKFlatQuasicoherent_pullback f hK).1
      (isKFlatQuasicoherent_pullback f hP).1
  have hi : IsIso ((toOpenPartComplex (f ⁻¹ᵁ W)).app
      (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((openPart W).mapHomologicalComplex _).obj K))) := by
    have (n : ℤ) : IsIso (((toOpenPartComplex (f ⁻¹ᵁ W)).app
        (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((openPart W).mapHomologicalComplex _).obj K))).f n) :=
      have : (K.X n).IsQuasicoherent := hK.1 n
      isIso_toOpenPart_pullback_openPart f hW (K.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have e := (toOpenPartComplex (f ⁻¹ᵁ W)).naturality
    (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((toOpenPartComplex W).app K))
  have hc : QuasiIso ((((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((toOpenPartComplex W).app K)) ≫ (toOpenPartComplex (f ⁻¹ᵁ W)).app
        (((Modules.pullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((openPart W).mapHomologicalComplex _).obj K))) := inferInstance
  exact quasiIso_of_comp_right _ _ (hφφ' := e ▸ hc)

end Scheme

end AlgebraicGeometry
