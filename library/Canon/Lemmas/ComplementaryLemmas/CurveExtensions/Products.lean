import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.Coefficients
import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.LocalMaps
import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.RepresentationTheory.GeometricLanglands.Laumon

/-!
# Extensions of a pulled back line bundle

Let `P` and `N` be modules on a scheme `C` over a field and let `T` be a scheme over the field. An
extension of the pullback of `P` to `C × T` by the pullback of `P ⊗ N` is an extension of a line
bundle `M` by `M ⊗ N'`, where `M` and `N'` are the pullbacks of `P` and `N`.

## Main definitions

* `ComplementaryLemmas.CurveExtensions.productInclusion`: the inclusion of `M ⊗ N'`.

## Main results

* `ComplementaryLemmas.CurveExtensions.productInclusion_shortExact`
* `ComplementaryLemmas.CurveExtensions.productInclusion_tmul_smul`
* `ComplementaryLemmas.CurveExtensions.eq_of_forall_tmul_pullbackSec`
* `ComplementaryLemmas.CurveExtensions.apply_eq_of_forall_pullbackSec`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Laumon
open AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas.CurveExtensions

variable {k : Type u} [Field k] {C T : Over (Spec (CommRingCat.of k))} {P N : C.left.Modules}

/-- A section of a module is determined by its products with the sections of the pullback of a line
bundle that are pulled back. -/
theorem eq_of_forall_tmul_pullbackSec (hP : P.IsInvertible) {U : C.left.Opens}
    {F : (family C.hom T).Modules} {n n' : Γ(F, pullback.fst C.hom T.hom ⁻¹ᵁ U)}
    (h : ∀ (W : C.left.Opens) (hW : W ≤ U) (m : Γ(P, W)),
      tmul (pullbackSec (pullback.fst C.hom T.hom) P W m)
          (sectionRes F ((pullback.fst C.hom T.hom).preimage_mono hW) n) =
        tmul (pullbackSec (pullback.fst C.hom T.hom) P W m)
          (sectionRes F ((pullback.fst C.hom T.hom).preimage_mono hW) n')) : n = n' := by
  let g := pullback.fst C.hom T.hom
  refine eq_of_locally_eq fun z hz ↦ ?_
  obtain ⟨V, hzV, e, he⟩ := hP.exists_isGenerator (g z)
  refine ⟨g ⁻¹ᵁ (V ⊓ U), g.preimage_mono inf_le_right, ⟨hzV, hz⟩, ?_⟩
  have he' := (he.res (inf_le_left : V ⊓ U ≤ V)).pullbackSection g hP.isQuasicoherent
  rw [show pullbackSectionHom g P _ _ = pullbackSec g P (V ⊓ U) _ from res_self _] at he'
  exact he'.tmul_injective (h _ inf_le_right _)

/-- Maps from the pullback of a line bundle that agree at the pulled back sections are equal. -/
theorem apply_eq_of_forall_pullbackSec (hP : P.IsInvertible) {U V : C.left.Opens}
    {F : (family C.hom T).Modules}
    {s : localHoms (family.const C.hom T P) F (pullback.fst C.hom T.hom ⁻¹ᵁ U)}
    {s' : localHoms (family.const C.hom T P) F (pullback.fst C.hom T.hom ⁻¹ᵁ V)}
    (h : ∀ (W : C.left.Opens) (hU : W ≤ U) (hV : W ≤ V) (m : Γ(P, W)),
      s.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hU⟩ (pullbackSec _ _ W m) =
        s'.1 ⟨_, (pullback.fst C.hom T.hom).preimage_mono hV⟩ (pullbackSec _ _ W m))
    {W : (family C.hom T).Opens} (hU : W ≤ pullback.fst C.hom T.hom ⁻¹ᵁ U)
    (hV : W ≤ pullback.fst C.hom T.hom ⁻¹ᵁ V) (t : Γ(family.const C.hom T P, W)) :
    s.1 ⟨W, hU⟩ t = s'.1 ⟨W, hV⟩ t := by
  let g := pullback.fst C.hom T.hom
  refine eq_of_locally_eq fun z hz ↦ ?_
  obtain ⟨A, hzA, e, he⟩ := hP.exists_isGenerator (g z)
  let B := A ⊓ (U ⊓ V)
  have hBU : B ≤ U := inf_le_right.trans inf_le_left
  have hBV : B ≤ V := inf_le_right.trans inf_le_right
  have he' := (he.res (inf_le_left : B ≤ A)).pullbackSection g hP.isQuasicoherent
  rw [show pullbackSectionHom g P _ _ = pullbackSec g P B _ from res_self _] at he'
  refine ⟨W ⊓ g ⁻¹ᵁ B, inf_le_left, ⟨hz, hzA, hU hz, hV hz⟩, ?_⟩
  obtain ⟨a, ha⟩ := (he' (W ⊓ g ⁻¹ᵁ B) inf_le_right).2 (sectionRes _ inf_le_left t)
  rw [s.2 W _ hU inf_le_left, s'.2 W _ hV inf_le_left, ← ha]
  refine (LinearMap.map_smul _ _ _).trans (Eq.trans ?_ (LinearMap.map_smul _ _ _).symm)
  refine congrArg (a • ·) ((s.2 (g ⁻¹ᵁ B) _ (g.preimage_mono hBU) inf_le_right _).symm.trans ?_)
  exact (congrArg _ (h B hBU hBV _)).trans (s'.2 (g ⁻¹ᵁ B) _ (g.preimage_mono hBV) inf_le_right _)

variable {E : (family C.hom T).Modules} {ι : family.const C.hom T (tensorObj P N) ⟶ E}
  {π : E ⟶ family.const C.hom T P} [IsIso (tensorPullback (pullback.fst C.hom T.hom) P N)]

variable (ι) in
/-- The inclusion of the pullback of `P ⊗ N` in an extension, on the product of the pullbacks. -/
def productInclusion : tensorObj (family.const C.hom T P) (family.const C.hom T N) ⟶ E :=
  inv (tensorPullback (pullback.fst C.hom T.hom) P N) ≫ ι

variable (ι) in
/-- The value at the product of two pulled back sections. -/
theorem productInclusion_tmul {W : C.left.Opens} (m : Γ(P, W)) (c : Γ(N, W)) :
    (productInclusion ι).app _ (tmul (pullbackSec (pullback.fst C.hom T.hom) P W m)
      (pullbackSec (pullback.fst C.hom T.hom) N W c)) =
      ι.app _ (pullbackSec (pullback.fst C.hom T.hom) _ W (tmul m c)) := by
  rw [← tensorPullback_app_tmul]
  have : tensorPullback (pullback.fst C.hom T.hom) P N ≫ productInclusion ι = ι := by
    simp [productInclusion]
  exact congrArg (fun f : family.const C.hom T (tensorObj P N) ⟶ E ↦
    f.app _ (pullbackSec (pullback.fst C.hom T.hom) _ W (tmul m c))) this

/-- The composition with the projection is zero. -/
theorem productInclusion_comp (w : ι ≫ π = 0) : productInclusion ι ≫ π = 0 := by
  rw [productInclusion, Category.assoc, w, comp_zero]

/-- The extension of the pullback of `P` by the product of the pullbacks is exact. -/
theorem productInclusion_shortExact {w : ι ≫ π = 0} (hE : (ShortComplex.mk ι π w).ShortExact) :
    (ShortComplex.mk (productInclusion ι) π (productInclusion_comp w)).ShortExact := by
  refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk ι π w) (ShortComplex.isoMk
    (asIso (tensorPullback (pullback.fst C.hom T.hom) P N)) (Iso.refl _) (Iso.refl _) ?_ ?_) hE
  · simp [productInclusion]
  · simp

variable (ι) in
/-- The product of a pulled back section with the restriction of a pulled back section with a
coefficient. -/
theorem productInclusion_tmul_smul {U W : C.left.Opens} (h : W ≤ U) (r : Γ(T.left, ⊤))
    (m : Γ(P, W)) (c : Γ(N, U)) :
    (productInclusion ι).app _ (tmul (pullbackSec (pullback.fst C.hom T.hom) P W m)
      (sectionRes (family.const C.hom T N) ((pullback.fst C.hom T.hom).preimage_mono h)
        (constantsOn C T U r • pullbackSec (pullback.fst C.hom T.hom) N U c))) =
      constantsOn C T W r •
        ι.app _ (pullbackSec (pullback.fst C.hom T.hom) _ W (tmul m (sectionRes N h c))) := by
  rw [sectionRes_smul_pullbackSec h, tmul_smul_right, Hom.app_smul, productInclusion_tmul]

end ComplementaryLemmas.CurveExtensions

end
