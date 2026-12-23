import Canon.AlgebraicGeometry.Stack.BunG.HiggsHodge.Dolbeault
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback

/-!
# Inverse images of Higgs sheaves

The relation `IsInverseImage` between sheaves with a Higgs field on two schemes contains the
identity, is closed under composition of maps, and depends on the inverse image only up to
isomorphism.

## Main results

* `ComplementaryLemmas.HiggsInverseImage.isInverseImage_id`: a Higgs sheaf is its own inverse image along
  the identity.
* `ComplementaryLemmas.HiggsInverseImage.isInverseImage_comp`: an inverse image of an inverse image is an
  inverse image along the composite.
* `ComplementaryLemmas.HiggsInverseImage.isInverseImage_of_iso`: what is isomorphic to an inverse image is
  one.
* `ComplementaryLemmas.HiggsInverseImage.isPullback_id`, `ComplementaryLemmas.HiggsInverseImage.isPullback_comp`:
  the same for families of Higgs bundles.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Opposite MonoidalCategory TensorProduct
open PresheafOfModules.DifferentialsConstruction (relativeDifferentials')

noncomputable section

namespace ComplementaryLemmas.HiggsInverseImage

variable {Y Y' Y'' : Scheme.{u}} {S : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ : S ⟶ Y.presheaf}
  {S' : Y'.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ' : S' ⟶ Y'.presheaf}
  {S'' : Y''.Opensᵒᵖ ⥤ CommRingCat.{u}} {φ'' : S'' ⟶ Y''.presheaf}

/-- The inverse image of a section, under an isomorphism of the inverse image with a sheaf. -/
theorem homEquiv_app (g : Y' ⟶ Y) {E : Y.Modules} {E' : Y'.Modules}
    (i : (Modules.pullback g).obj E ⟶ E') {U : Y.Opens} (e : Γ(E, U)) :
    ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _ i).app U e =
      i.app (g ⁻¹ᵁ U) (Modules.pullbackSectionHom g E le_rfl e) := by
  rw [Adjunction.homEquiv_unit]
  exact congrArg (i.app (g ⁻¹ᵁ U))
    (ConcreteCategory.congr_hom (((Modules.pullback g).obj E).presheaf.map_id _) _).symm

/-- A Higgs sheaf is its own inverse image along the identity. -/
theorem isInverseImage_id {E : Y.Modules}
    (θ : E ⟶ (Modules.twist (relativeDifferentials' φ)).obj E) :
    IsInverseImage φ φ (𝟙 Y) θ θ := by
  refine ⟨(Modules.pullbackId Y).app E, fun {U n} e₀ e f h => ?_⟩
  have ha (e : Γ(E, U)) : ((Modules.pullbackPushforwardAdjunction (𝟙 Y)).homEquiv _ _
      ((Modules.pullbackId Y).app E).hom).app U e = e := by
    refine (homEquiv_app _ _ e).trans ((Modules.pullbackId_hom_pullbackSection E le_rfl e).trans ?_)
    exact ConcreteCategory.congr_hom (E.presheaf.map_id _) _
  refine (congrArg (θ.app U) (ha e₀)).trans (h.trans ?_)
  exact congrArg₂ (sumTensorD φ E) (funext fun j => (ha (e j)).symm) (funext fun j =>
    (ConcreteCategory.congr_hom (Scheme.Hom.id_app U) (f j)).symm)

/-- The inverse image of a section along a composite. -/
theorem exists_iso_comp (g : Y' ⟶ Y) (g' : Y'' ⟶ Y') {E : Y.Modules} {E' : Y'.Modules}
    {E'' : Y''.Modules} (i : (Modules.pullback g).obj E ≅ E')
    (i' : (Modules.pullback g').obj E' ≅ E'') :
    ∃ j : (Modules.pullback (g' ≫ g)).obj E ≅ E'', ∀ {U : Y.Opens} {U' : Y'.Opens} {V : Y''.Opens}
      (h : U' ≤ g ⁻¹ᵁ U) (h' : V ≤ g' ⁻¹ᵁ U') (h'' : V ≤ (g' ≫ g) ⁻¹ᵁ U) (e : Γ(E, U)),
      j.hom.app V (Modules.pullbackSectionHom (g' ≫ g) E h'' e) =
        i'.hom.app V (Modules.pullbackSectionHom g' E' h'
          (i.hom.app U' (Modules.pullbackSectionHom g E h e))) := by
  obtain ⟨α, hα⟩ := Modules.exists_pullback_iso_of_comp (rfl : g' ≫ g = g' ≫ g) E
  refine ⟨α.symm ≪≫ (Modules.pullback g').mapIso i ≪≫ i', fun {U U' V} h h' h'' e => ?_⟩
  rw [← Modules.pullbackSection_naturality, ← hα h h' h'']
  have h1 (x : Γ((Modules.pullback g').obj ((Modules.pullback g).obj E), V)) :
      α.inv.app V (α.hom.app V x) = x :=
    congrArg (fun f => f.app V x) α.hom_inv_id
  exact congrArg (fun x => i'.hom.app V (((Modules.pullback g').map i.hom).app V x)) (h1 _)

/-- An inverse image of an inverse image is an inverse image along the composite. -/
theorem isInverseImage_comp {g : Y' ⟶ Y} {g' : Y'' ⟶ Y'} {E : Y.Modules}
    {θ : E ⟶ (Modules.twist (relativeDifferentials' φ)).obj E} {E' : Y'.Modules}
    {θ' : E' ⟶ (Modules.twist (relativeDifferentials' φ')).obj E'} {E'' : Y''.Modules}
    {θ'' : E'' ⟶ (Modules.twist (relativeDifferentials' φ'')).obj E''}
    (h : IsInverseImage φ φ' g θ θ') (h' : IsInverseImage φ' φ'' g' θ' θ'') :
    IsInverseImage φ φ'' (g' ≫ g) θ θ'' := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨i', hi'⟩ := h'
  obtain ⟨j, hj⟩ := exists_iso_comp g g' i i'
  refine ⟨j, fun {U n} e₀ e f h => ?_⟩
  have ha (e : Γ(E, U)) :
      ((Modules.pullbackPushforwardAdjunction (g' ≫ g)).homEquiv _ _ j.hom).app U e =
        ((Modules.pullbackPushforwardAdjunction g').homEquiv _ _ i'.hom).app (g ⁻¹ᵁ U)
          (((Modules.pullbackPushforwardAdjunction g).homEquiv _ _ i.hom).app U e) := by
    rw [homEquiv_app, homEquiv_app, homEquiv_app]
    exact hj le_rfl le_rfl le_rfl e
  refine (congrArg (θ''.app _) (ha e₀)).trans ((hi' _ _ _ (hi e₀ e f h)).trans ?_)
  exact congrArg₂ (sumTensorD φ'' E'') (funext fun j => (ha (e j)).symm) (funext fun j =>
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_app g' g U) (f j)).symm)

/-- Maps of sheaves act on the sections `∑ e_i ⊗ d f_i` through the `e_i`. -/
theorem map_sumTensorD {E F : Y.Modules} (a : E ⟶ F) {U : Y.Opens} {n : ℕ} (e : Fin n → Γ(E, U))
    (f : Fin n → Γ(Y, U)) :
    ((Modules.twist (relativeDifferentials' φ)).map a).app U (sumTensorD φ E e f) =
      sumTensorD φ F (fun i => a.app U (e i)) f := by
  let C := PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)
  let Q : C := relativeDifferentials' φ
  let adj := @PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _ (𝟙 Y.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _
  let E' : C := E.val
  let F' : C := F.val
  let a' : E' ⟶ F' := a.val
  let b := whiskerRight (C := C) a' Q
  let x : (tensorObj (C := C) E' Q).obj (op U) :=
    ∑ i, e i ⊗ₜ[Γ(Y, U)] CommRingCat.KaehlerDifferential.d (f := φ.app (op U)) (f i)
  have h := congrArg (fun h => h.app (op U) x) (adj.unit.naturality b)
  have hx : b.app (op U) x = ∑ i, a.app U (e i) ⊗ₜ[Γ(Y, U)]
      CommRingCat.KaehlerDifferential.d (f := φ.app (op U)) (f i) :=
    map_sum (b.app (op U)).hom _ _
  exact h.symm.trans
    (congrArg ((adj.unit.app (tensorObj (C := C) F' Q)).app (op U)) hx)

/-- A Higgs sheaf that is isomorphic to an inverse image is an inverse image. -/
theorem isInverseImage_of_iso {g : Y' ⟶ Y} {E : Y.Modules}
    {θ : E ⟶ (Modules.twist (relativeDifferentials' φ)).obj E} {E' F : Y'.Modules}
    {θ' : E' ⟶ (Modules.twist (relativeDifferentials' φ')).obj E'}
    {θF : F ⟶ (Modules.twist (relativeDifferentials' φ')).obj F}
    (h : IsInverseImage φ φ' g θ θ') (k : E' ≅ F)
    (hk : θ' ≫ (Modules.twist (relativeDifferentials' φ')).map k.hom = k.hom ≫ θF) :
    IsInverseImage φ φ' g θ θF := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i ≪≫ k, fun {U n} e₀ e f h => ?_⟩
  have ha (e : Γ(E, U)) : ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      (i ≪≫ k).hom).app U e = k.hom.app (g ⁻¹ᵁ U)
        (((Modules.pullbackPushforwardAdjunction g).homEquiv _ _ i.hom).app U e) := by
    rw [homEquiv_app, homEquiv_app]
    rfl
  have hk' {V : Y'.Opens} (x : Γ(E', V)) : θF.app V (k.hom.app V x) =
      ((Modules.twist (relativeDifferentials' φ')).map k.hom).app V (θ'.app V x) :=
    congrArg (fun f => f.app V x) hk.symm
  refine (congrArg (θF.app _) (ha e₀)).trans ((hk' _).trans ((congrArg _ (hi e₀ e f h)).trans
    ((map_sumTensorD k.hom _ _).trans ?_)))
  exact congrArg (sumTensorD φ' F · _) (funext fun j => (ha (e j)).symm)

variable {X : Scheme.{u}} {H : X.HilbertPolynomialData} {n : ℕ}
  {T T' T'' : Over (Spec (.of H.baseField))}

/-- A family of Higgs bundles is its own inverse image along the identity of the base. -/
theorem isPullback_id (E : HiggsFamily H n T) : E.IsPullback (𝟙 T) E := by
  rw [HiggsFamily.IsPullback, CategoryTheory.Functor.map_id]
  exact isInverseImage_id E.field

/-- Inverse images of families of Higgs bundles compose. -/
theorem isPullback_comp {E : HiggsFamily H n T} {E' : HiggsFamily H n T'}
    {E'' : HiggsFamily H n T''} {h : T' ⟶ T} {h' : T'' ⟶ T'} (hE : E'.IsPullback h E)
    (hE' : E''.IsPullback h' E') : E''.IsPullback (h' ≫ h) E := by
  rw [HiggsFamily.IsPullback, Functor.map_comp]
  exact isInverseImage_comp hE hE'

end ComplementaryLemmas.HiggsInverseImage
