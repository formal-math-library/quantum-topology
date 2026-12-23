import Canon.Lemmas.CategoryTheory.Functor.ExactExchange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedAdjunction

/-!
# Flat base change for derived direct images

For a cartesian square with a flat base `g`, the map `g^* Rf_* ⟶ Rf'_* g'^*` that extends the
base change map of direct images is an isomorphism on unbounded derived categories of
quasi-coherent modules. It is the only extension, the derived direct image being absolute.

## Main results

* `Scheme.Modules.derivedPushforwardExchange`
* `Scheme.Modules.isIso_derivedPushforwardExchange`
-/

universe w₁ w₂ w₃ w₄ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  [QuasiCompact g] [QuasiSeparated g] [Flat g] [QuasiCompact g'] [QuasiSeparated g'] [Flat g']
  (H : IsPullback f' g' g f)
  {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  [HasDerivedCategory.{w₁} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
  [HasDerivedCategory.{w₃} (qcProp X').FullSubcategory]
  [HasDerivedCategory.{w₄} (qcProp Y').FullSubcategory]

omit [LinearOrder ι] [Fintype ι] [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  [∀ s : Finset ι, QuasiCompact (s.inf fun i ↦ g' ⁻¹ᵁ U i).ι]
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  [QuasiCompact g] [QuasiSeparated g] [Flat g] [QuasiCompact g'] [QuasiSeparated g'] [Flat g']
  [HasDerivedCategory.{w₁} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w₂} (qcProp Y).FullSubcategory]
  [HasDerivedCategory.{w₃} (qcProp X').FullSubcategory]
  [HasDerivedCategory.{w₄} (qcProp Y').FullSubcategory] in
include H hUf in
/-- The preimage of a cover affine over the base is affine over the new base. -/
lemma isAffineOpen_finsetInf_preimage_inf (s : Finset ι) (hs : s.Nonempty) (W : Y'.Opens)
    (hW : IsAffineOpen W) : IsAffineOpen ((s.inf fun i ↦ g' ⁻¹ᵁ U i) ⊓ f' ⁻¹ᵁ W) := by
  rw [← preimage_finsetInf]
  exact isAffineOpen_preimage_inf_of_isPullback H _ (hUf s hs) W hW

variable (hU : ⨆ i, U i = ⊤)

/-- **The exchange map** `g^* Rf_* ⟶ Rf'_* g'^*`. -/
def derivedPushforwardExchange :
    derivedPushforward f U hUf ⋙ (qcPullback g).mapDerivedCategory ⟶
      (qcPullback g').mapDerivedCategory ⋙ derivedPushforward f' (fun i ↦ g' ⁻¹ᵁ U i)
          (isAffineOpen_finsetInf_preimage_inf H U hUf) :=
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback g).mapDerivedCategory
  Functor.exactExchange (derivedPushforwardUnit f U hUf) (derivedPushforwardUnit f' _ _)
    (qcBaseChangeMap f g f' g' H.w.symm)

/-- **Flat base change**: the exchange map is an isomorphism, for a cover with affine
inclusions of intersections. -/
theorem isIso_derivedPushforwardExchange
    (hUi : ∀ s : Finset ι, s.Nonempty → IsAffineHom (s.inf U).ι) :
    IsIso (derivedPushforwardExchange H U hUf hU) := by
  have := isRightDerivedFunctor_derivedPushforward_comp f U hUf hU
    (qcPullback g).mapDerivedCategory
  have h₁ K := Functor.IsIsoAt.mk (isIso_derivedPushforwardUnit_app f U hUf K)
  have h₂ K := Functor.IsIsoAt.mk (isIso_qcBaseChangeMap_cechFunctor U H hUi hUf K)
  have h₃ K := Functor.isIsoAt_resolutionUnit (RF := derivedPushforward f' _
    (isAffineOpen_finsetInf_preimage_inf H U hUf)) _ _
      (quasiIso_map_cechUnit_pullback_cechFunctor (f' := f') (g' := g') U hUi K)
  exact Functor.isIso_exactExchange _ _ _ (cechUnit U) (quasiIso_cechUnit_app U hU) h₁ h₂ h₃

end AlgebraicGeometry.Scheme.Modules
