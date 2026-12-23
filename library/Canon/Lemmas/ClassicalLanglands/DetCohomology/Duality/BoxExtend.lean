import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box

/-!
# Functions and pulled back sections on products of affine opens

For affine opens `U` of `X` and `V` of `S` the functions on `U × V`, and the sections over it of
the pullback of a quasi-coherent module of `X`, are those over `U` with the scalars extended from
the field to the functions on `V`.

## Main statements

* `AlgebraicGeometry.DetCohomology.isPushout_box_constants`.
* `AlgebraicGeometry.DetCohomology.isBaseChangeMap_appLE_fst`,
  `AlgebraicGeometry.DetCohomology.isBaseChangeMap_pullbackSection_fst`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

/-- A ring map is a base change map along itself. -/
theorem RingHom.isBaseChangeMap_self {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    φ.IsBaseChangeMap φ.toAddMonoidHom where
  map_smul r x := map_mul φ r x
  existsUnique P _ _ v hv := by
    refine ⟨LinearMap.toSpanSingleton S P (v 1), fun x => ?_, fun w hw => LinearMap.ext_ring ?_⟩
    · rw [LinearMap.toSpanSingleton_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        ← hv, smul_eq_mul, mul_one]
    · rw [LinearMap.toSpanSingleton_apply, one_smul, ← hw 1]
      simp

namespace AlgebraicGeometry.DetCohomology

open ClassicalLanglands.CurveBridge

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {U : X.Opens} {V : S.left.Opens}

/-- The box lies over its first factor. -/
theorem box_le_preimage_fst (U : X.Opens) (V : S.left.Opens) :
    box f S U V ≤ pullback.fst f S.hom ⁻¹ᵁ U :=
  fun _ h => h.1


/-- The functions on `U × V` are the pushout of those on `U` and on `V` over the field. -/
theorem isPushout_box_constants (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    IsPushout (CommRingCat.ofHom (constants f U)) (CommRingCat.ofHom (constants S.hom V))
      ((pullback.fst f S.hom).appLE U (box f S U V) (box_le_preimage_fst U V))
      ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)) := by
  have hT : IsAffineOpen (⊤ : (Spec (.of k)).Opens) := isAffineOpen_top _
  have e := (isIso_pushoutSection_iff (IsPullback.of_hasPullback f S.hom) (US := ⊤) (UX := U)
      (UT := V) le_top le_top (show box f S U V = _ from rfl)).1
    (isIso_pushoutSection_of_isAffineOpen (IsPullback.of_hasPullback f S.hom) le_top le_top
      (show box f S U V = _ from rfl) hT hV hU)
  exact e.of_iso (Scheme.ΓSpecIso (.of k)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp; rfl) (by simp; rfl) (by simp) (by simp)

/-- The functions on `U × V` are those on `U` with scalars extended to the functions on `V`. -/
theorem isBaseChangeMap_appLE_fst (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    letI : Module k Γ(X, U) := Module.compHom _ (constants f U)
    letI : Module Γ(S.left, V) Γ(Total f S, box f S U V) :=
      Module.compHom _ ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V)).hom
    (constants S.hom V).IsBaseChangeMap
      ((pullback.fst f S.hom).appLE U (box f S U V)
        (box_le_preimage_fst U V)).hom.toAddMonoidHom :=
  CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box_constants hU hV).flip
    (RingHom.isBaseChangeMap_self _)

variable (M : X.Modules)

/-- Pullback of sections from the curve to a box, as an additive map. -/
def pullbackFst (U : X.Opens) (V : S.left.Opens) :
    Γ(M, U) →+ Γ((Scheme.Modules.pullback (pullback.fst f S.hom)).obj M, box f S U V) :=
  Scheme.Modules.pullbackSectionHom (pullback.fst f S.hom) M (box_le_preimage_fst U V)

/-- The sections over `U × V` of a pulled back module are those over `U` with scalars extended
to the functions on `V`. -/
theorem isBaseChangeMap_pullbackSection_fst [M.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    letI : Module k Γ(M, U) := Module.compHom _ (constants f U)
    (constants S.hom V).IsBaseChangeMap (pullbackFst (f := f) (S := S) M U V) :=
  CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box_constants hU hV).flip
    (Scheme.Modules.isBaseChangeMap_pullbackSection (pullback.fst f S.hom) M hU
      (isAffineOpen_box hU hV) (box_le_preimage_fst U V))

end AlgebraicGeometry.DetCohomology

end
