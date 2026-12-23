import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Sections with coefficients in the functions of an affine scheme

Let `C` be a scheme and `T` an affine scheme over a field `k`, and let `M` be a quasi-coherent
module on `C`. Over the part of `C × T` above an affine open of `C` the sections of the pullback of
`M` are the sections of `M` over the open with coefficients in the functions on `T`. So they are
sums of pulled back sections with functions on `T` as coefficients, and a linear functional of the
functions on `T` gives a map back to the sections of `M`.

## Main results

* `ComplementaryLemmas.CurveExtensions.isBaseChangeMap_pullbackSec`
* `ComplementaryLemmas.CurveExtensions.exists_sum_smul_pullbackSec`
* `ComplementaryLemmas.CurveExtensions.exists_functionals`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules (pullbackSec res_pullbackSec resRing sectionRes
  sectionRes_smul)

namespace ComplementaryLemmas.CurveExtensions

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k]

/-- The numbers as functions on an open of a scheme over `k`. -/
def numbersOn (Z : Over (Spec (CommRingCat.of k))) (W : Z.left.Opens) : k →+* Γ(Z.left, W) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ Z.hom.appLE ⊤ W le_top).hom

variable (C T : Over (Spec (CommRingCat.of k)))

/-- The functions on `T` as functions on the part of `C × T` above an open of `C`. -/
abbrev constantsOn (W : C.left.Opens) :
    Γ(T.left, ⊤) →+* Γ(pullback C.hom T.hom, pullback.fst C.hom T.hom ⁻¹ᵁ W) :=
  ((pullback.snd C.hom T.hom).appLE ⊤ (pullback.fst C.hom T.hom ⁻¹ᵁ W) le_top).hom

/-- The projection `C × T ⟶ C` is affine if `T` is affine. -/
theorem isAffineHom_fst [IsAffine T.left] : IsAffineHom (pullback.fst C.hom T.hom) :=
  MorphismProperty.pullback_fst _ _ inferInstance

variable {C T}

/-- Numbers restrict to numbers. -/
theorem resRing_numbersOn {U W : C.left.Opens} (h : W ≤ U) (b : k) :
    resRing h (numbersOn C U b) = numbersOn C W b :=
  ConcreteCategory.congr_hom (C.hom.appLE_map le_top (homOfLE h).op)
    ((Scheme.ΓSpecIso (.of k)).inv b)

/-- Constants restrict to constants. -/
theorem resRing_constantsOn {U W : C.left.Opens} (h : W ≤ U) (a : Γ(T.left, ⊤)) :
    resRing ((pullback.fst C.hom T.hom).preimage_mono h) (constantsOn C T U a) =
      constantsOn C T W a :=
  ConcreteCategory.congr_hom ((pullback.snd C.hom T.hom).appLE_map le_top
    (homOfLE ((pullback.fst C.hom T.hom).preimage_mono h)).op) a

/-- The restriction of a pulled back section with a coefficient. -/
theorem sectionRes_smul_pullbackSec {M : C.left.Modules} {U W : C.left.Opens} (h : W ≤ U)
    (a : Γ(T.left, ⊤)) (m : Γ(M, U)) :
    sectionRes ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M)
        ((pullback.fst C.hom T.hom).preimage_mono h)
        (constantsOn C T U a • pullbackSec (pullback.fst C.hom T.hom) M U m) =
      constantsOn C T W a •
        pullbackSec (pullback.fst C.hom T.hom) M W (sectionRes M h m) := by
  rw [sectionRes_smul, resRing_constantsOn h, res_pullbackSec _ _ h]

/-- The restriction of a sum of pulled back sections with coefficients. -/
theorem sectionRes_sum_smul {M : C.left.Modules} {U W : C.left.Opens} (h : W ≤ U) {q : ℕ}
    (a : Fin q → Γ(T.left, ⊤)) (m : Fin q → Γ(M, U)) :
    sectionRes ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M)
        ((pullback.fst C.hom T.hom).preimage_mono h)
        (∑ j, constantsOn C T U (a j) • pullbackSec (pullback.fst C.hom T.hom) M U (m j)) =
      ∑ j, constantsOn C T W (a j) •
        pullbackSec (pullback.fst C.hom T.hom) M W (sectionRes M h (m j)) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ sectionRes_smul_pullbackSec h _ _)

variable [IsAffine T.left] {M : C.left.Modules} [M.IsQuasicoherent] {W : C.left.Opens}
  (hW : IsAffineOpen W)

include hW

/-- **The sections of the pullback** above an affine open are the sections of `M` with coefficients
in the functions on `T`. -/
theorem isBaseChangeMap_pullbackSec :
    letI : Module k Γ(M, W) := Module.compHom _ (numbersOn C W)
    letI : Module Γ(T.left, ⊤) Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W) := Module.compHom _ (constantsOn C T W)
    (numbersOn T ⊤).IsBaseChangeMap (pullbackSec (pullback.fst C.hom T.hom) M W) := by
  let g := pullback.fst C.hom T.hom
  let q := pullback.snd C.hom T.hom
  have := isAffineHom_fst C T
  have hW' : IsAffineOpen (g ⁻¹ᵁ W) := hW.preimage g
  have sq : IsPullback q g T.hom C.hom := (IsPullback.of_hasPullback C.hom T.hom).flip
  have hp := (isIso_pushoutSection_iff sq (US := ⊤) (UX := ⊤) (UT := W) le_top le_top
    (top_inf_eq _).symm).1 (isIso_pushoutSection_of_isAffineOpen sq le_top le_top
      (top_inf_eq _).symm (isAffineOpen_top _) hW (isAffineOpen_top _))
  have h₁ := CommRingCat.isBaseChangeMap_comp_of_isPushout hp
    (Scheme.Modules.isBaseChangeMap_pullbackSection g M hW hW' le_rfl)
  let _ : Module Γ(Spec (.of k), ⊤) Γ(M, W) := Module.compHom _ (C.hom.appLE ⊤ W le_top).hom
  let _ : Module k Γ(M, W) := Module.compHom _ (numbersOn C W)
  let _ : Module Γ(T.left, ⊤) Γ((Scheme.Modules.pullback g).obj M, g ⁻¹ᵁ W) :=
    Module.compHom _ (constantsOn C T W)
  let ε := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  have e (r : Γ(Spec (.of k), ⊤)) : ε.symm (ε r) = r := ε.symm_apply_apply r
  exact h₁.of_addEquiv ε (RingEquiv.refl _)
    (fun r ↦ congrArg (T.hom.appLE ⊤ ⊤ _).hom (e r)) (AddEquiv.refl _) (AddEquiv.refl _)
    (fun r x ↦ congrArg (fun a ↦ (C.hom.appLE ⊤ W le_top).hom a • x) (e r).symm)
    (fun s y ↦ rfl) fun x ↦ (Scheme.Modules.res_self _).symm

/-- Numbers move from a coefficient to a section. -/
theorem constantsOn_numbersOn_smul (b : k) (m : Γ(M, W)) :
    constantsOn C T W (numbersOn T ⊤ b) • pullbackSec (pullback.fst C.hom T.hom) M W m =
      pullbackSec (pullback.fst C.hom T.hom) M W (numbersOn C W b • m) := by
  let _ : Module k Γ(M, W) := Module.compHom _ (numbersOn C W)
  let _ : Module Γ(T.left, ⊤) Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W) := Module.compHom _ (constantsOn C T W)
  exact ((isBaseChangeMap_pullbackSec (T := T) (M := M) hW).map_smul b m).symm

/-- A section of the pullback above an affine open is a sum of pulled back sections with functions
on `T` as coefficients. -/
theorem exists_sum_smul_pullbackSec
    (n : Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W)) :
    ∃ (r : ℕ) (a : Fin r → Γ(T.left, ⊤)) (m : Fin r → Γ(M, W)),
      ∑ j, constantsOn C T W (a j) • pullbackSec (pullback.fst C.hom T.hom) M W (m j) = n := by
  have h := isBaseChangeMap_pullbackSec (T := T) (M := M) hW
  let _ : Module k Γ(M, W) := Module.compHom _ (numbersOn C W)
  let _ : Module Γ(T.left, ⊤) Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W) := Module.compHom _ (constantsOn C T W)
  obtain ⟨r, a, m, e⟩ := Submodule.mem_span_set'.1 (h.span_range.ge (Submodule.mem_top (x := n)))
  choose m' hm using fun j ↦ (m j).2
  refine ⟨r, a, m', e ▸ Finset.sum_congr rfl fun j _ ↦ ?_⟩
  rw [hm]
  rfl

/-- A linear functional of the functions on `T` gives a map from the sections of the pullback above
an affine open to the sections of `M`. -/
theorem exists_functional (l : Γ(T.left, ⊤) →+ k) (hl : ∀ b a, l (numbersOn T ⊤ b * a) = b * l a) :
    ∃ f : Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W) →+ Γ(M, W), ∀ a m,
        f (constantsOn C T W a • pullbackSec (pullback.fst C.hom T.hom) M W m) =
          numbersOn C W (l a) • m := by
  have h := isBaseChangeMap_pullbackSec (T := T) (M := M) hW
  let N := Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
      pullback.fst C.hom T.hom ⁻¹ᵁ W)
  let _ : Module k Γ(M, W) := Module.compHom _ (numbersOn C W)
  let _ : Module Γ(T.left, ⊤) N := Module.compHom _ (constantsOn C T W)
  let _ : Algebra k Γ(T.left, ⊤) := (numbersOn T ⊤).toAlgebra
  let _ : Module k N := Module.compHom N (numbersOn T ⊤)
  have : IsScalarTower k Γ(T.left, ⊤) N := .of_algebraMap_smul fun _ _ ↦ rfl
  let u : Γ(M, W) →ₗ[k] N :=
    { toFun := pullbackSec (pullback.fst C.hom T.hom) M W
      map_add' := map_add _
      map_smul' := h.map_smul }
  let E := (RingHom.IsBaseChangeMap.isBaseChange rfl u (fun _ ↦ rfl) h).equiv
  let l' : Γ(T.left, ⊤) →ₗ[k] k := { l with map_smul' := hl }
  let f := (TensorProduct.lid k Γ(M, W)).toLinearMap ∘ₗ l'.rTensor Γ(M, W)
  refine ⟨f.toAddMonoidHom.comp E.symm.toLinearMap.toAddMonoidHom, fun a m ↦ ?_⟩
  have e : E.symm (a • u m) = a ⊗ₜ m := by
    rw [LinearEquiv.symm_apply_eq, IsBaseChange.equiv_tmul]
  exact congrArg f e

omit hW

variable (M) in
/-- The maps to the sections of `M` given by a linear functional commute with restriction. -/
theorem exists_functionals (l : Γ(T.left, ⊤) →+ k)
    (hl : ∀ b a, l (numbersOn T ⊤ b * a) = b * l a) :
    ∃ f : ∀ W : C.left.affineOpens, Γ((Scheme.Modules.pullback (pullback.fst C.hom T.hom)).obj M,
        pullback.fst C.hom T.hom ⁻¹ᵁ W.1) →+ Γ(M, W.1),
      (∀ W a m, f W (constantsOn C T W.1 a • pullbackSec (pullback.fst C.hom T.hom) M W.1 m) =
        numbersOn C W.1 (l a) • m) ∧
      ∀ (W W' : C.left.affineOpens) (h : W'.1 ≤ W.1) n, sectionRes M h (f W n) =
        f W' (sectionRes _ ((pullback.fst C.hom T.hom).preimage_mono h) n) := by
  choose f hf using fun W : C.left.affineOpens ↦ exists_functional (T := T) (M := M) W.2 l hl
  refine ⟨f, hf, fun W W' h n ↦ ?_⟩
  obtain ⟨r, a, m, rfl⟩ := exists_sum_smul_pullbackSec W.2 n
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hf, sectionRes_smul, resRing_numbersOn, sectionRes_smul_pullbackSec, hf]

end ComplementaryLemmas.CurveExtensions

end
