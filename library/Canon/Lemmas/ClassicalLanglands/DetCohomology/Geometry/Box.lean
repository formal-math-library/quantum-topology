import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChange
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover

/-!
# Base change of sections over products of affine opens

For a quasi-coherent module on `X × S` and affine opens `U` of `X`, `V` of `S`, the sections over
`U × V` commute with every change of affine bases `V' → V`, in particular with restriction to
affine opens inside `V`.

## Main statements

* `AlgebraicGeometry.DetCohomology.isPushout_box`.
* `AlgebraicGeometry.DetCohomology.isBaseChangeMap_pullbackSection`,
  `AlgebraicGeometry.DetCohomology.isBaseChangeMap_resSec`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} (φ : S' ⟶ S) (E : (Total f S).Modules)

/-- The square of a change of base is cartesian. -/
theorem isPullback_totalMap :
    IsPullback (totalMap f φ) (pullback.snd f S'.hom) (pullback.snd f S.hom) φ.left := by
  refine IsPullback.of_right ?_ (pullback.lift_snd ..) (IsPullback.of_hasPullback f S.hom)
  rw [pullback.lift_fst, Over.w φ]
  exact IsPullback.of_hasPullback f S'.hom

theorem box_eq_preimage_inf (U : X.Opens) {V : S.left.Opens} {V' : S'.left.Opens}
    (h : V' ≤ φ.left ⁻¹ᵁ V) :
    box f S' U V' = totalMap f φ ⁻¹ᵁ box f S U V ⊓ pullback.snd f S'.hom ⁻¹ᵁ V' := by
  refine le_antisymm (le_inf (box_le_preimage_totalMap φ U h) (box_le_preimage U V')) ?_
  intro x hx
  refine ⟨?_, hx.2⟩
  have := hx.1.1
  change (totalMap f φ ≫ pullback.fst f S.hom) x ∈ U at this
  rwa [totalMap, pullback.lift_fst] at this

variable {U : X.Opens} {V : S.left.Opens} {V' : S'.left.Opens}

/-- The functions on a product of affine opens form a pushout of rings under change of base. -/
theorem isPushout_box (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ φ.left ⁻¹ᵁ V) :
    IsPushout ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V))
      (φ.left.appLE V V' h)
      ((totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h))
      ((pullback.snd f S'.hom).appLE V' (box f S' U V') (box_le_preimage U V')) :=
  (isIso_pushoutSection_iff (isPullback_totalMap φ) h (box_le_preimage U V)
    (box_eq_preimage_inf φ U h)).1
    (isIso_pushoutSection_of_isAffineOpen (isPullback_totalMap φ) h (box_le_preimage U V)
      (box_eq_preimage_inf φ U h) hV hV' (isAffineOpen_box hU hV))

/-- Pullback of sections as an additive map. -/
def pullbackSectionHom (h : V' ≤ φ.left ⁻¹ᵁ V) :
    Γ(E, box f S U V) →+ Γ((Scheme.Modules.pullback (totalMap f φ)).obj E, box f S' U V') :=
  Scheme.Modules.pullbackSectionHom (totalMap f φ) E (box_le_preimage_totalMap φ U h)

theorem pullbackSectionHom_apply (h : V' ≤ φ.left ⁻¹ᵁ V) (m : Γ(E, box f S U V)) :
    pullbackSectionHom φ E h m = pullbackSection φ h m :=
  rfl

/-- Pullback of sections commutes with restriction in the curve direction. -/
theorem pullbackSectionHom_resSec {U' : X.Opens} (hle : U' ≤ U) (h : V' ≤ φ.left ⁻¹ᵁ V)
    (m : Γ(E, box f S U V)) :
    resSec ((Scheme.Modules.pullback (totalMap f φ)).obj E) (box_mono hle le_rfl)
        (pullbackSectionHom φ E h m) =
      pullbackSectionHom φ E h (resSec E (box_mono hle le_rfl) m) :=
  (Scheme.Modules.res_pullbackSection E _ _ m).trans
    (Scheme.Modules.pullbackSection_res E (box_le_preimage_totalMap φ U' h) _ m).symm

/-- Pullback of sections is semilinear along the map of bases. -/
theorem pullbackSectionHom_smul (h : V' ≤ φ.left ⁻¹ᵁ V) (r : Γ(S.left, V))
    (m : Γ(E, box f S U V)) :
    pullbackSectionHom φ E h (r • m) =
      φ.left.appLE V V' h r • pullbackSectionHom φ E h m := by
  refine (Scheme.Modules.pullbackSection_smul E (box_le_preimage_totalMap φ U h) _ m).trans ?_
  refine congrArg (· • pullbackSectionHom φ E h m) ?_
  refine ConcreteCategory.congr_hom (?_ :
    (pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V) ≫
        (totalMap f φ).appLE (box f S U V) (box f S' U V') (box_le_preimage_totalMap φ U h) =
      φ.left.appLE V V' h ≫
        (pullback.snd f S'.hom).appLE V' (box f S' U V') (box_le_preimage U V')) r
  simp only [Scheme.Hom.appLE_comp_appLE, (isPullback_totalMap φ).w]

/-- The sections over a product of affine opens commute with change of base. -/
theorem isBaseChangeMap_pullbackSection [E.IsQuasicoherent] (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (h : V' ≤ φ.left ⁻¹ᵁ V) :
    (φ.left.appLE V V' h).hom.IsBaseChangeMap (pullbackSectionHom (U := U) φ E h) :=
  CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box φ hU hV hV' h).flip
    (Scheme.Modules.isBaseChangeMap_pullbackSection (totalMap f φ) E (isAffineOpen_box hU hV)
      (isAffineOpen_box hU hV') (box_le_preimage_totalMap φ U h))

/-- The functions on the products of an affine open with two affine opens of the base form a
pushout of rings. -/
theorem isPushout_box_res {W : S.left.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (h : W ≤ V) :
    IsPushout ((pullback.snd f S.hom).appLE V (box f S U V) (box_le_preimage U V))
      (S.left.presheaf.map (homOfLE h).op)
      ((Total f S).presheaf.map (homOfLE (box_mono (f := f) (S := S) (U' := U) le_rfl h)).op)
      ((pullback.snd f S.hom).appLE W (box f S U W) (box_le_preimage U W)) := by
  have e := isPushout_box (f := f) (𝟙 S) hU hV hW (show W ≤ (𝟙 S : S ⟶ S).left ⁻¹ᵁ V from h)
  have htm : totalMap f (𝟙 S) = 𝟙 _ := pullback.hom_ext (by simp [totalMap]) (by simp [totalMap])
  simp only [Over.id_left, Scheme.Modules.id_appLE] at e
  convert e using 1
  simp only [htm, Scheme.Modules.id_appLE]

/-- The sections over a product of affine opens commute with restriction of the base. -/
theorem isBaseChangeMap_resSec [E.IsQuasicoherent] {W : S.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) :
    (resFun h).IsBaseChangeMap (resSec E (box_mono (f := f) (S := S) (U' := U) le_rfl h)) :=
  CommRingCat.isBaseChangeMap_comp_of_isPushout (isPushout_box_res hU hV hW h).flip
    (Scheme.Modules.isBaseChangeMap_res E (isAffineOpen_box hU hV) (isAffineOpen_box hU hW)
      (box_mono le_rfl h))

end DetCohomology

end AlgebraicGeometry
