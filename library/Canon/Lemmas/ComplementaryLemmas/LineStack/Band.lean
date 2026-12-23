import Canon.Lemmas.ComplementaryLemmas.LineStack.Trivial

/-!
# Automorphisms of invertible modules
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory

namespace ComplementaryLemmas.LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} (L : LineStack F 𝒪) {Y T : C}

/-- An isomorphism of sections comes from an isomorphism. -/
theorem exists_iso_map {x y : F.obj ⟨op T⟩} (e : L.S x ≅ L.S y) :
    ∃ α : x ≅ y, ∀ m, (L.sec T).map α.hom m = e.hom m := by
  obtain ⟨φ, hφ⟩ := L.exists_map e
  have : IsIso φ := (L.isGroupoid T).all_isIso φ
  exact ⟨asIso φ, ConcreteCategory.congr_hom hφ⟩

/-- Modules with generators are isomorphic. -/
theorem nonempty_iso_of_isGenerator {x y : F.obj ⟨op T⟩} {e : L.S x} {e' : L.S y}
    (he : L.IsGenerator e) (he' : L.IsGenerator e') : Nonempty (x ≅ y) :=
  let l := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (𝒪.obj (op T)) _ e) he
  let l' := LinearEquiv.ofBijective (LinearMap.toSpanSingleton (𝒪.obj (op T)) _ e') he'
  ⟨(L.exists_iso_map (l.symm.trans l').toModuleIso).choose⟩

theorem aut_ext {x : F.obj ⟨op T⟩} {α β : Aut x}
    (h : ∀ m, (L.sec T).map α.hom m = (L.sec T).map β.hom m) : α = β :=
  have := L.faithful T
  Iso.ext ((L.sec T).map_injective (ModuleCat.hom_ext (LinearMap.ext h)))

/-- An automorphism is the multiplication with a unique invertible function. -/
theorem existsUnique_unit {x : F.obj ⟨op T⟩} (α : Aut x) :
    ∃! a : (𝒪.obj (op T))ˣ, ∀ m, (L.sec T).map α.hom m = (a : 𝒪.obj (op T)) • m := by
  have := L.invertible x
  have h1 (m : L.S x) : (L.sec T).map α.inv ((L.sec T).map α.hom m) = m :=
    (L.map_comp_apply _ _ _).symm.trans ((congrArg (fun g => (L.sec T).map g m)
      α.hom_inv_id).trans (ConcreteCategory.congr_hom ((L.sec T).map_id _) m))
  obtain ⟨c, hc⟩ := (Module.Invertible.toModuleEnd_bijective (𝒪.obj (op T)) (L.S x)).2
    ((L.sec T).map α.hom).hom
  obtain ⟨d, hd⟩ := (Module.Invertible.toModuleEnd_bijective (𝒪.obj (op T)) (L.S x)).2
    ((L.sec T).map α.inv).hom
  have hc' (m : L.S x) : c • m = (L.sec T).map α.hom m := LinearMap.congr_fun hc m
  have hd' (m : L.S x) : d • m = (L.sec T).map α.inv m := LinearMap.congr_fun hd m
  have hdc : d * c = 1 := eq_of_smul_eq_smul (α := L.S x) fun m => by
    rw [mul_smul, one_smul, hd', hc', h1]
  exact ⟨⟨c, d, (mul_comm _ _).trans hdc, hdc⟩, fun m => (hc' m).symm, fun a ha =>
    Units.ext (eq_of_smul_eq_smul (α := L.S x) fun m => (ha m).symm.trans (hc' m).symm)⟩

/-- Multiplication with an invertible function is an automorphism. -/
theorem exists_aut (x : F.obj ⟨op T⟩) (a : (𝒪.obj (op T))ˣ) :
    ∃ α : Aut x, ∀ m, (L.sec T).map α.hom m = (a : 𝒪.obj (op T)) • m :=
  L.exists_iso_map (LinearEquiv.smulOfUnit a).toModuleIso

/-- The automorphisms of an invertible module are the invertible functions. -/
def band (T : C) (x : F.obj ⟨op T⟩) : (𝒪.obj (op T))ˣ ≃* Aut x where
  toFun a := (L.exists_aut x a).choose
  invFun α := (L.existsUnique_unit α).choose
  left_inv a := ((L.existsUnique_unit _).choose_spec.2 a (L.exists_aut x a).choose_spec).symm
  right_inv α := L.aut_ext fun m => ((L.exists_aut x _).choose_spec m).trans
    ((L.existsUnique_unit α).choose_spec.1 m).symm
  map_mul' a b := L.aut_ext fun m => by
    rw [(L.exists_aut x (a * b)).choose_spec]
    refine Eq.trans ?_ (L.map_comp_apply _ _ m).symm
    rw [(L.exists_aut x b).choose_spec, (L.exists_aut x a).choose_spec, Units.val_mul, mul_smul]

theorem band_apply (x : F.obj ⟨op T⟩) (a : (𝒪.obj (op T))ˣ) (m : L.S x) :
    (L.sec T).map (L.band T x a).hom m = (a : 𝒪.obj (op T)) • m := (L.exists_aut x a).choose_spec m

end ComplementaryLemmas.LineStack
