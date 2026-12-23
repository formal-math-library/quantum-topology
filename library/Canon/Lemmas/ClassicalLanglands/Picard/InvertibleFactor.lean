import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Factors of trivial tensor products

If the tensor product of a line bundle with a module is trivial, then the module is a line bundle.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsInvertible.of_tensorObj_iso_unit`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TensorProduct

noncomputable section

/-- In a tensor product with a free module of rank one every element is a product with the
generator. -/
theorem TensorProduct.exists_eq_tmul_of_surjective {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {m : M}
    (hm : Function.Surjective fun r : R => r • m) (t : M ⊗[R] N) : ∃ n, t = m ⊗ₜ n := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul m' n =>
    obtain ⟨r, rfl⟩ := hm m'
    exact ⟨r • n, by rw [TensorProduct.smul_tmul]⟩
  | add a b ha hb =>
    obtain ⟨n, rfl⟩ := ha
    obtain ⟨n', rfl⟩ := hb
    exact ⟨n + n', by rw [TensorProduct.tmul_add]⟩

/-- The product with the generator of a free module of rank one is injective. -/
theorem TensorProduct.tmul_injective_of_bijective {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {m : M}
    (hm : Function.Bijective fun r : R => r • m) :
    Function.Injective fun n : N => (m ⊗ₜ[R] n : M ⊗[R] N) := by
  let e : R ≃ₗ[R] M := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R M m) hm
  refine fun n n' h => ?_
  have he : e.symm m = 1 := e.symm_apply_eq.2 (one_smul R m).symm
  have h' := congrArg (fun t => TensorProduct.lid R N
    (TensorProduct.congr e.symm (LinearEquiv.refl R N) t)) h
  simpa [he] using h'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L I : X.Modules}

/-- The product with a generator of a line bundle is injective. -/
theorem IsGenerator.tmul_injective {U : X.Opens} {l : Γ(L, U)} (hl : IsGenerator L l) :
    Function.Injective fun n : Γ(I, U) => tmul l n := by
  intro n n' h
  let P : Presheaves X := MonoidalCategory.tensorObj (C := Presheaves X) L.val I.val
  have h₁ : (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app (op U)
      (l ⊗ₜ[Γ(X, U)] n) = (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf).app
        (op U) (l ⊗ₜ[Γ(X, U)] n') :=
    (ClassicalLanglands.CurveBridge.toSheafify_app_eq P U _).symm.trans
      (h.trans (ClassicalLanglands.CurveBridge.toSheafify_app_eq P U _))
  have hcov := Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf) _ _ h₁
  refine TopCat.Presheaf.section_ext ⟨I.presheaf, I.isSheaf⟩ U _ _ fun x hx => ?_
  obtain ⟨W, j, hW, hxW⟩ := hcov x hx
  have h₂ : (L.res j.le l ⊗ₜ[Γ(X, W)] I.res j.le n : Γ(L, W) ⊗[Γ(X, W)] Γ(I, W)) =
      L.res j.le l ⊗ₜ[Γ(X, W)] I.res j.le n' :=
    (presheaf_map_tmul L.val I.val j.le l n).symm.trans
      (hW.trans (presheaf_map_tmul L.val I.val j.le l n'))
  have h₃ := TensorProduct.tmul_injective_of_bijective (hl W j.le) h₂
  exact (TopCat.Presheaf.germ_res_apply I.presheaf (homOfLE j.le) x hxW n).symm.trans
    ((congrArg (I.presheaf.germ W x hxW) h₃).trans
      (TopCat.Presheaf.germ_res_apply I.presheaf (homOfLE j.le) x hxW n'))

/-- **A module whose tensor product with a line bundle is trivial is a line bundle.** -/
theorem IsInvertible.of_tensorObj_iso_unit (hL : L.IsInvertible)
    (e : tensorObj L I ≅ SheafOfModules.unit X.ringCatSheaf) : I.IsInvertible := by
  let P : Presheaves X := MonoidalCategory.tensorObj (C := Presheaves X) L.val I.val
  have hz := isGenerator_of_iso_unit e
  let z : Γ(tensorObj L I, ⊤) := e.inv.app ⊤ (1 : Γ(X, ⊤))
  refine isInvertible_of_isGenerator fun x => ?_
  obtain ⟨U, hx, l, hl⟩ := hL.exists_isGenerator x
  obtain ⟨W, j, ⟨p, hp⟩, hxW⟩ := Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf)
    ((tensorObj L I).res le_top z : Γ(tensorObj L I, U)) x hx
  have hl' := hl.res j.le
  obtain ⟨s, hs⟩ := TensorProduct.exists_eq_tmul_of_surjective (N := Γ(I, W)) (hl W j.le).2 p
  have hsz : tmul (L.res j.le l) s = (tensorObj L I).res le_top z := by
    refine (congrArg ((toSheafify P).app (op W)) hs.symm).trans ?_
    refine (ClassicalLanglands.CurveBridge.toSheafify_app_eq P W p).trans (hp.trans ?_)
    exact res_res le_top j.le z
  have key {V : X.Opens} (hV : V ≤ W) (a : Γ(X, V)) : a • (tensorObj L I).res le_top z =
      tmul (L.res hV (L.res j.le l)) (a • I.res hV s) := by
    rw [tmul_smul_right]
    refine congrArg (a • ·) ((res_res le_top hV z).symm.trans ?_)
    exact (congrArg ((tensorObj L I).res hV) hsz.symm).trans (res_tmul hV _ _)
  refine ⟨W, hxW, s, fun V hV => ⟨fun a b hab => (hz V le_top).1 ?_, fun y => ?_⟩⟩
  · exact (key hV a).trans ((congrArg (tmul _) hab).trans (key hV b).symm)
  · obtain ⟨a, ha⟩ := (hz V le_top).2 (tmul (L.res hV (L.res j.le l)) y)
    exact ⟨a, (hl'.res hV).tmul_injective ((key hV a).symm.trans ha)⟩

end AlgebraicGeometry.Scheme.Modules
