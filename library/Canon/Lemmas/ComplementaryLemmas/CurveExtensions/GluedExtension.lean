import Canon.Lemmas.ComplementaryLemmas.CurveExtensions.LocalMaps
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.Pushforward
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterExtension

/-!
# Extensions of a line bundle given by a section on an overlap

Let `M` be a line bundle on a scheme with a cover by two opens, and let `c` be a section of a module
`N` on the overlap. There is an extension of `M` by `M ⊗ N` with sections over the two opens that
differ by the product with `c`. For `M = O` it is the extension by a Čech cocycle, and tensoring
with a line bundle is exact.

## Main results

* `ComplementaryLemmas.CurveExtensions.shortExact_tensorMap`
* `ComplementaryLemmas.CurveExtensions.exists_extension`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open AlgebraicGeometry.Scheme.Modules

namespace ComplementaryLemmas.CurveExtensions

variable {X : Scheme.{u}} {M N F : X.Modules}

/-- The product with the section zero. -/
theorem tmul_zero_right {U : X.Opens} (m : Γ(M, U)) : tmul m (0 : Γ(N, U)) = 0 := by
  rw [← sub_self (0 : Γ(N, U)), tmul_sub_right, sub_self]

/-- Near every point a section of the product with a line bundle is the product with a generator. -/
theorem exists_eq_tmul (hM : M.IsInvertible) {U : X.Opens} (z : Γ(tensorObj M F, U)) {x : X}
    (hx : x ∈ U) : ∃ (V : X.Opens) (hV : V ≤ U) (_ : x ∈ V) (l : Γ(M, V)) (n : Γ(F, V)),
      IsGenerator M l ∧ tmul l n = sectionRes _ hV z := by
  let P : Presheaves X := MonoidalCategory.tensorObj (C := Presheaves X) M.val F.val
  obtain ⟨V, hxV, l, hl⟩ := hM.exists_isGenerator x
  obtain ⟨W, j, ⟨p, hp⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
    (sectionRes (tensorObj M F) (inf_le_right : V ⊓ U ≤ U) z) x ⟨hxV, hx⟩
  have hl' := hl.res (j.le.trans inf_le_left)
  obtain ⟨n, hn⟩ := TensorProduct.exists_eq_tmul_of_surjective (N := Γ(F, W)) (hl' W le_rfl).2 p
  rw [show M.res le_rfl _ = _ from res_self _] at hn
  refine ⟨W, j.le.trans inf_le_right, hxW, _, n, hl', ?_⟩
  refine (congrArg ((toSheafify P).app (op W)) hn.symm).trans ?_
  refine (ClassicalLanglands.CurveBridge.toSheafify_app_eq P W p).trans (hp.trans ?_)
  exact sectionRes_sectionRes _ _ j.le z

variable {S : ShortComplex X.Modules}

/-- The product with a line bundle keeps exact sequences exact. -/
theorem shortExact_tensorMap (hM : M.IsInvertible) (hS : S.ShortExact)
    (w : tensorMap (𝟙 M) S.f ≫ tensorMap (𝟙 M) S.g = 0) :
    (ShortComplex.mk (tensorMap (𝟙 M) S.f) (tensorMap (𝟙 M) S.g) w).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have e {A B : X.Modules} (φ : A ⟶ B) {V : X.Opens} (l : Γ(M, V)) (n : Γ(A, V)) :
      (tensorMap (𝟙 M) φ).app V (tmul l n) = tmul l (φ.app V n) :=
    ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) φ l n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · refine exact_of_locally_exact _ fun U z hz x hx ↦ ?_
    obtain ⟨V, hV, hxV, l, n, hl, hn⟩ := exists_eq_tmul hM z hx
    have h₁ : tmul l (S.g.app V n) = 0 := by
      rw [← e, hn, app_sectionRes]
      exact (congrArg _ hz).trans (map_zero _)
    obtain ⟨r, hr⟩ := exists_app_eq_of_exact hS.exact V n
      (hl.tmul_injective (h₁.trans (tmul_zero_right l).symm))
    exact ⟨V, hV, hxV, tmul l r, (e S.f l r).trans ((congrArg (tmul l) hr).trans hn)⟩
  · refine Preadditive.mono_of_cancel_zero _ fun {Q} ψ hψ ↦ hom_ext _ _ fun U ↦ ?_
    ext q
    refine eq_of_locally_eq fun x hx ↦ ?_
    obtain ⟨V, hV, hxV, l, n, hl, hn⟩ := exists_eq_tmul hM (ψ.app U q) hx
    have h₁ : tmul l (S.f.app V n) = 0 := by
      rw [← e, hn, app_sectionRes]
      exact (congrArg _ congr(($hψ).app U q)).trans (map_zero _)
    have h₂ := app_injective_of_mono S.f V
      ((hl.tmul_injective (h₁.trans (tmul_zero_right l).symm)).trans (map_zero _).symm)
    refine ⟨V, hV, hxV, hn.symm.trans ?_⟩
    rw [h₂, tmul_zero_right]
    exact (map_zero _).symm
  · refine epi_of_locally_surjective _ fun U z x hx ↦ ?_
    obtain ⟨V, hV, hxV, l, n, hl, hn⟩ := exists_eq_tmul hM z hx
    obtain ⟨W, hW, hxW, r, hr⟩ := exists_app_eq_res_of_epi S.g n x hxV
    refine ⟨W, hW.trans hV, hxW, tmul (sectionRes M hW l) r, (e S.g _ r).trans ?_⟩
    rw [hr]
    exact (res_tmul hW l n).symm.trans ((congrArg _ hn).trans (sectionRes_sectionRes _ _ _ _))

/-- **Every section of `N` on an overlap is the difference of sections of an extension** of the line
bundle `M` by `M ⊗ N`. -/
theorem exists_extension (hM : M.IsInvertible) {A B : X.Opens} (hAB : A ⊔ B = ⊤)
    (c : Γ(N, A ⊓ B)) :
    ∃ (E : X.Modules) (ι : tensorObj M N ⟶ E) (π : E ⟶ M) (w : ι ≫ π = 0)
      (s : localHoms M E A) (s' : localHoms M E B), (ShortComplex.mk ι π w).ShortExact ∧
        (∀ V t, π.app V.1 (s.1 V t) = t) ∧ (∀ V t, π.app V.1 (s'.1 V t) = t) ∧
        ∀ (W : X.Opens) (hA : W ≤ A) (hB : W ≤ B) (t : Γ(M, W)),
          s.1 ⟨W, hA⟩ t - s'.1 ⟨W, hB⟩ t = ι.app W (tmul t (sectionRes N (le_inf hA hB) c)) := by
  let E₀ := cocycleExtension N A B c
  let ι₀ : N ⟶ E₀ := cocycleExtensionι N A B c
  let π₀ : E₀ ⟶ structureModule X := cocycleExtensionπ N A B c
  have hS : (ShortComplex.mk ι₀ π₀ (cocycleExtensionι_π N A B c)).ShortExact :=
    cocycleExtension_shortExact N c hAB
  let u : tensorObj M (structureModule X) ≅ M := tensorSwap M _ ≪≫ tensorUnitIso M
  let a : Γ(E₀, A) := (⟨(0, sectionRes N (le_refl (A ⊓ B)) c, 1), by
    change sectionRes N _ _ - sectionRes N _ 0 = resRing _ 1 • _
    rw [map_zero, sub_zero, map_one, one_smul, sectionRes_sectionRes]⟩ : cocycleSections N A B c A)
  let b : Γ(E₀, B) := (⟨(-sectionRes N (inf_comm B A).le c, 0, 1), by
    change sectionRes N _ 0 - sectionRes N _ _ = resRing _ 1 • _
    rw [map_zero, zero_sub, map_neg, neg_neg, map_one, one_smul, sectionRes_sectionRes]⟩ :
      cocycleSections N A B c B)
  have hab {W : X.Opens} (hA : W ≤ A) (hB : W ≤ B) :
      sectionRes E₀ hA a - sectionRes E₀ hB b = ι₀.app W (sectionRes N (le_inf hA hB) c) := by
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change sectionRes N _ 0 - sectionRes N _ (-sectionRes N _ c) =
        sectionRes N _ (sectionRes N _ c)
      rw [map_zero, map_neg, zero_sub, neg_neg, sectionRes_sectionRes, sectionRes_sectionRes]
    · change sectionRes N _ (sectionRes N _ c) - sectionRes N _ 0 =
        sectionRes N _ (sectionRes N _ c)
      rw [map_zero, sub_zero, sectionRes_sectionRes, sectionRes_sectionRes]
    · change resRing _ 1 - resRing _ 1 = 0
      rw [map_one, map_one, sub_self]
  have w₀ : tensorMap (𝟙 M) ι₀ ≫ tensorMap (𝟙 M) π₀ = 0 := tensorObj_hom_ext fun U m n ↦ by
    have e := ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) π₀ m (ι₀.app U n)
    refine (congrArg ((tensorMap (𝟙 M) π₀).app U)
      (ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) ι₀ m n)).trans (e.trans ?_)
    exact tmul_zero_right m
  have hS' := shortExact_tensorMap hM hS w₀
  have hu {V : X.Opens} (t : Γ(M, V)) (z : Γ(E₀, V)) (hz : π₀.app V z = (1 : Γ(X, V))) :
      (tensorMap (𝟙 M) π₀ ≫ u.hom).app V (tmul t z) = t := by
    refine (congrArg (u.hom.app V)
      (ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) π₀ t z)).trans ?_
    rw [hz]
    refine (congrArg ((tensorUnitHom M).app V) (tensorSwapHom_tmul _ _)).trans ?_
    exact (tensorUnitHom_tmul _ _).trans (one_smul _ _)
  refine ⟨tensorObj M E₀, tensorMap (𝟙 M) ι₀, tensorMap (𝟙 M) π₀ ≫ u.hom, ?_, tmulMap (𝟙 _) a,
    tmulMap (𝟙 _) b, ?_, fun V t ↦ hu t _ (map_one (resRing V.2)),
    fun V t ↦ hu t _ (map_one (resRing V.2)),
    fun W hA hB t ↦ ?_⟩
  · rw [← Category.assoc, w₀, zero_comp]
  · exact ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk _ _ w₀)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) u (by simp) (by simp)) hS'
  · refine (tmul_sub_right t (sectionRes E₀ hA a) (sectionRes E₀ hB b)).symm.trans ?_
    rw [hab]
    exact (ClassicalLanglands.CurveBridge.tensorMap_app_tmul (𝟙 M) ι₀ t _).symm

end ComplementaryLemmas.CurveExtensions

end
