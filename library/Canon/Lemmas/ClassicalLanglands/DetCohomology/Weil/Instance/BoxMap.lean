import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Instance.Hom
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.BaseChange

/-!
# Maps of sections on boxes from maps of modules and pullbacks

A map of modules, followed by restriction to a smaller open of the base, and a map out of a
pullback give maps of sections on boxes; these commute with products and wedges when the maps of
modules do.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BoxMap.ofHom`,
  `AlgebraicGeometry.DetCohomology.BoxMap.ofPullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open ClassicalLanglands.CurveBridge ClassicalLanglands.Picard

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))}

theorem boxFun_id {V W : S.left.Opens} (h : W ≤ V) (U : X.Opens)
    (b : Γ(Total f S, box f S U V)) :
    boxFun (f := f) (𝟙 S) h U b =
      (Total f S).presheaf.map (homOfLE (box_mono (f := f) (S := S) (U' := U) le_rfl h)).op b := by
  have htm : totalMap f (𝟙 S) = 𝟙 _ := pullback.hom_ext (by simp [totalMap]) (by simp [totalMap])
  simp only [boxFun, htm, Scheme.Modules.id_appLE]

section OfHom

variable {M M' : (Total f S).Modules} (e : M ⟶ M') [IsIso e] [M.IsQuasicoherent]
  {V W : S.left.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)

/-- A map of modules followed by restriction of the base, as a map of sections on boxes. -/
def BoxMap.ofHom : BoxMap (𝟙 S) (show W ≤ (𝟙 S : S ⟶ S).left ⁻¹ᵁ V from h) M M' where
  toHom U := AddMonoidHom.mk'
    (fun m => e.app (box f S U W) (resSec M (box_mono le_rfl h) m))
    fun x y => by simp only [map_add]
  res hU m := by
    show e.app _ (resSec M _ (resSec M _ m)) = resSec M' _ (e.app _ (resSec M _ m))
    rw [← app_resSec, resSec_resSec, resSec_resSec]
  isBaseChange U hU :=
    (Scheme.Modules.isBaseChangeMap_res M (isAffineOpen_box hU hV) (isAffineOpen_box hU hW)
      (box_mono le_rfl h)).of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _)
      (fun b => boxFun_id h U b) (AddEquiv.refl _)
      (AddEquiv.ofBijective (e.app (box f S U W)).hom
        (ConcreteCategory.bijective_of_isIso (e.app (box f S U W))))
      (fun _ _ => rfl) (fun s y => Hom.app_smul e s y) (fun _ => rfl)

end OfHom

section OfPullback

variable {φ : S' ⟶ S} {M : (Total f S).Modules} {M' : (Total f S').Modules}
  (e : (Scheme.Modules.pullback (totalMap f φ)).obj M ⟶ M') [IsIso e] [M.IsQuasicoherent]
  {V : S.left.Opens} {V' : S'.left.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
  (h : V' ≤ φ.left ⁻¹ᵁ V)

/-- A map out of a pullback, as a map of sections on boxes. -/
def BoxMap.ofPullback : BoxMap φ h M M' where
  toHom U := AddMonoidHom.mk' (fun m => e.app (box f S' U V') (pullbackSectionHom φ M h m))
    fun x y => by simp only [map_add]
  res hU m := by
    show e.app _ (pullbackSectionHom φ M h (resSec M _ m)) = _
    rw [← pullbackSectionHom_resSec φ M hU h, app_resSec]
    rfl
  isBaseChange U hU :=
    (Scheme.Modules.isBaseChangeMap_pullbackSection (totalMap f φ) M (isAffineOpen_box hU hV)
      (isAffineOpen_box hU hV') (box_le_preimage_totalMap φ U h)).of_addEquiv
      (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) (AddEquiv.refl _)
      (AddEquiv.ofBijective (e.app (box f S' U V')).hom
        (ConcreteCategory.bijective_of_isIso (e.app (box f S' U V'))))
      (fun _ _ => rfl) (fun s y => Hom.app_smul e s y) (fun _ => rfl)

end OfPullback

section Products

variable {M N : (Total f S).Modules} {r : ℕ}

/-- Restricting a product of sections. -/
theorem resSec_tmul {A B : (Total f S).Opens} (h : B ≤ A) (m : Γ(M, A)) (n : Γ(N, A)) :
    resSec (tensorObj M N) h (tmul m n) = tmul (resSec M h m) (resSec N h n) :=
  res_tmul h m n

/-- Restricting a wedge of sections. -/
theorem resSec_wedge {A B : (Total f S).Opens} (h : B ≤ A) (v : Fin r → Γ(M, A)) :
    resSec (Scheme.Modules.det M r) h (wedge (exteriorPower.ιMulti _ r v)) =
      wedge (exteriorPower.ιMulti _ r fun i => resSec M h (v i)) :=
  res_wedge_ιMulti h v

variable {φ : S' ⟶ S} {U : X.Opens} {V : S.left.Opens} {V' : S'.left.Opens}
  (h : V' ≤ φ.left ⁻¹ᵁ V)

/-- Pulling back a product of sections. -/
theorem tensorPullback_app_pullbackSectionHom (m : Γ(M, box f S U V)) (n : Γ(N, box f S U V)) :
    (tensorPullback (totalMap f φ) M N).app (box f S' U V')
        (pullbackSectionHom φ (tensorObj M N) h (tmul m n)) =
      tmul (pullbackSectionHom φ M h m) (pullbackSectionHom φ N h n) := by
  show (tensorPullback (totalMap f φ) M N).app _
    (resSec _ (box_le_preimage_totalMap φ U h) (pullbackSec (totalMap f φ) _ _ (tmul m n))) = _
  rw [app_resSec, tensorPullback_app_tmul, resSec_tmul]
  rfl

/-- Pulling back a wedge of sections. -/
theorem detPullback_app_pullbackSectionHom (v : Fin r → Γ(M, box f S U V)) :
    (detPullback (totalMap f φ) M r).app (box f S' U V')
        (pullbackSectionHom φ (Scheme.Modules.det M r) h (wedge (exteriorPower.ιMulti _ r v))) =
      wedge (exteriorPower.ιMulti _ r fun i => pullbackSectionHom φ M h (v i)) := by
  show (detPullback (totalMap f φ) M r).app _ (resSec _ (box_le_preimage_totalMap φ U h)
    (pullbackSec (totalMap f φ) _ _ (wedge (exteriorPower.ιMulti _ r v)))) = _
  rw [app_resSec, detPullback_app_wedge, resSec_wedge]
  rfl

end Products

end AlgebraicGeometry.DetCohomology
