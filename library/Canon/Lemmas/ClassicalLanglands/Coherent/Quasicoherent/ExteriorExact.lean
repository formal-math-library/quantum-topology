import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorProduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.RingTheory.Flat.Basic

/-!
# Exactness of exterior products

Exactness of a complex of quasi-coherent modules may be checked on one affine cover. Over an
affine base the exterior product with a quasi-coherent module flat over the base is exact; over a
field this is no condition.

## Main results

* `Scheme.Modules.exact_of_exact_affineSections_cover`
* `Scheme.Modules.preservesHomology_exteriorLeft`, `Scheme.Modules.preservesHomology_exteriorRight`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S P : Scheme.{u}}

/-- The category of quasi-coherent modules on an affine open with no non-zero sections is trivial
there. -/
lemma subsingleton_sections_of_le (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) [Subsingleton Γ(M, U)] :
    Subsingleton Γ(M, V) := by
  have hbc := isBaseChangeMap_pullbackSection (𝟙 X) M hU hV (show V ≤ 𝟙 X ⁻¹ᵁ U from h)
  have hb := bijective_pullbackSection_of_isOpenImmersion (𝟙 X) M
    (show V ≤ 𝟙 X ⁻¹ᵁ V from le_rfl) (by simp)
  have htop := hbc.span_range
  have hr : Set.range (pullbackSectionHom (𝟙 X) M (show V ≤ 𝟙 X ⁻¹ᵁ U from h)) ⊆ {0} := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact rfl
  have hbot : (⊤ : Submodule Γ(X, V) Γ((pullback (𝟙 X)).obj M, V)) ≤ ⊥ :=
    htop.ge.trans (Submodule.span_le.2 hr)
  refine ⟨fun x y ↦ hb.1 ?_⟩
  exact ((Submodule.mem_bot _).1 (hbot Submodule.mem_top)).trans
    ((Submodule.mem_bot _).1 (hbot Submodule.mem_top)).symm

/-- Exactness of quasi-coherent modules may be checked on the members of one affine cover. -/
theorem exact_of_exact_affineSections_cover {ι : Type*} (U : ι → X.Opens)
    (hUa : ∀ i, IsAffineOpen (U i)) (hU : ⨆ i, U i = ⊤)
    {T : ShortComplex (qcProp X).FullSubcategory}
    (h : ∀ i, (T.map (affineSections (U i))).Exact) : T.Exact := by
  refine exact_of_exact_affineSections U hU fun W hW ⟨i, hWi⟩ ↦ ?_
  have : (affineSections (U i)).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun _ hS ↦ exact_affineSections (hUa i) hS
  have : (affineSections W).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun _ hS ↦ exact_affineSections hW hS
  have h₁ : IsZero ((affineSections (U i)).obj T.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).1 (h i)).of_iso
      (T.mapHomologyIso (affineSections (U i))).symm
  have hs : Subsingleton Γ(T.homology.obj, U i) :=
    AddCommGrpCat.subsingleton_of_isZero h₁
  have : Subsingleton ((affineSections W).obj T.homology) :=
    subsingleton_sections_of_le T.homology.obj (hUa i) hW hWi
  exact (ShortComplex.exact_iff_isZero_homology _).2
    ((AddCommGrpCat.isZero_of_subsingleton ((affineSections W).obj T.homology)).of_iso
      (T.mapHomologyIso (affineSections W)))

variable (p : P ⟶ X) (q : P ⟶ Y)

/-- The exterior product with a fixed quasi-coherent module on the right. -/
def exteriorLeft (N : (qcProp Y).FullSubcategory) :
    (qcProp X).FullSubcategory ⥤ (qcProp P).FullSubcategory :=
  (qcProp P).lift ((qcProp X).ι ⋙ pullback p ⋙ (tensorFunctor P).flip.obj ((pullback q).obj N.obj))
    fun M ↦
      @isQuasicoherent_tensorObj _ ((pullback p).obj M.obj) ((pullback q).obj N.obj)
        (isQuasicoherent_pullback_obj p M.obj) (isQuasicoherent_pullback_obj q N.obj)

/-- The exterior product with a fixed quasi-coherent module on the left. -/
def exteriorRight (M : (qcProp X).FullSubcategory) :
    (qcProp Y).FullSubcategory ⥤ (qcProp P).FullSubcategory :=
  (qcProp P).lift ((qcProp Y).ι ⋙ pullback q ⋙ (tensorFunctor P).obj ((pullback p).obj M.obj))
    fun N ↦
      @isQuasicoherent_tensorObj _ ((pullback p).obj M.obj) ((pullback q).obj N.obj)
        (isQuasicoherent_pullback_obj p M.obj) (isQuasicoherent_pullback_obj q N.obj)

instance (N : (qcProp Y).FullSubcategory) : (exteriorLeft p q N).PreservesZeroMorphisms where
  map_zero M M' := InducedCategory.hom_ext <| by
    refine tensor_hom_ext fun U m n ↦ ?_
    refine (tensorMap_tensorProductSection _ _ U m n).trans ?_
    have : (pullback p).Additive := (pullbackPushforwardAdjunction p).left_adjoint_additive
    change tensorProductSection _ _ U (((pullback p).map (0 : M.obj ⟶ M'.obj)).app U m ⊗ₜ _) = _
    rw [(pullback p).map_zero]
    exact (congrArg _ (zero_tmul _ _)).trans (map_zero _)

instance (M : (qcProp X).FullSubcategory) : (exteriorRight p q M).PreservesZeroMorphisms where
  map_zero N N' := InducedCategory.hom_ext <| by
    refine tensor_hom_ext fun U m n ↦ ?_
    refine (tensorMap_tensorProductSection _ _ U m n).trans ?_
    have : (pullback q).Additive := (pullbackPushforwardAdjunction q).left_adjoint_additive
    change tensorProductSection _ _ U (_ ⊗ₜ ((pullback q).map (0 : N.obj ⟶ N'.obj)).app U n) = _
    rw [(pullback q).map_zero]
    exact (congrArg _ (tmul_zero _ _)).trans (map_zero _)

variable {p q}

/-- A tensor product of maps of exterior products on a product of sections. -/
lemma tensorMap_exteriorSection {M M' : X.Modules} {N N' : Y.Modules} (φ : M ⟶ M') (ψ : N ⟶ N')
    {U : X.Opens} {V : Y.Opens} {D : P.Opens} (hp : D ≤ p ⁻¹ᵁ U) (hq : D ≤ q ⁻¹ᵁ V)
    (m : Γ(M, U)) (n : Γ(N, V)) :
    (tensorMap ((pullback p).map φ) ((pullback q).map ψ)).app D
        (exteriorSection p q M N hp hq m n) =
      exteriorSection p q M' N' hp hq (φ.app U m) (ψ.app V n) := by
  refine (tensorMap_tensorProductSection _ _ D _ _).trans ?_
  rw [pullbackSection_naturality, pullbackSection_naturality]
  rfl

variable {a : X ⟶ S} {b : Y ⟶ S}

/-- The products of affine opens cover a fibre product. -/
lemma iSup_inf_preimage_affineOpens :
    ⨆ i : X.affineOpens × Y.affineOpens, p ⁻¹ᵁ i.1.1 ⊓ q ⁻¹ᵁ i.2.1 = ⊤ := by
  refine top_le_iff.1 fun x _ ↦ ?_
  obtain ⟨U, hU⟩ := Opens.mem_iSup.1 ((iSup_affineOpens_eq_top X).ge (Opens.mem_top (p x)))
  obtain ⟨V, hV⟩ := Opens.mem_iSup.1 ((iSup_affineOpens_eq_top Y).ge (Opens.mem_top (q x)))
  exact Opens.mem_iSup.2 ⟨(U, V), hU, hV⟩

/-- Over an affine base, exterior product with a module flat over the base is exact. -/
theorem preservesHomology_exteriorLeft [IsAffine S] (H : IsPullback p q a b)
    (N : (qcProp Y).FullSubcategory)
    (hN : ∀ V : Y.Opens, IsAffineOpen V →
      letI := Module.compHom Γ(N.obj, V) (b.appLE ⊤ V le_top).hom
      Module.Flat Γ(S, ⊤) Γ(N.obj, V)) :
    (exteriorLeft p q N).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun T hT ↦ ?_
  refine exact_of_exact_affineSections_cover
    (fun i : X.affineOpens × Y.affineOpens ↦ p ⁻¹ᵁ i.1.1 ⊓ q ⁻¹ᵁ i.2.1)
    (fun i ↦ isAffineOpen_inf_preimage_of_isPullback H i.1.2 i.2.2 (isAffineOpen_top S) le_top
      le_top) iSup_inf_preimage_affineOpens fun i ↦ ?_
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := i
  let A := a.appLE ⊤ U le_top
  let := Module.compHom Γ(N.obj, V) (b.appLE ⊤ V le_top).hom
  let := Module.compHom Γ(T.X₁.obj, U) A.hom
  let := Module.compHom Γ(T.X₂.obj, U) A.hom
  let := Module.compHom Γ(T.X₃.obj, U) A.hom
  have := hN V hV
  obtain ⟨e₁, he₁⟩ := exists_addEquiv_exteriorTensor T.X₁.obj N.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  obtain ⟨e₂, he₂⟩ := exists_addEquiv_exteriorTensor T.X₂.obj N.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  obtain ⟨e₃, he₃⟩ := exists_addEquiv_exteriorTensor T.X₃.obj N.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  let f : Γ(T.X₁.obj, U) →ₗ[Γ(S, ⊤)] Γ(T.X₂.obj, U) :=
    { toFun := T.f.hom.app U, map_add' := map_add _, map_smul' := fun r x ↦ Hom.app_smul _ (A r) x }
  let g : Γ(T.X₂.obj, U) →ₗ[Γ(S, ⊤)] Γ(T.X₃.obj, U) :=
    { toFun := T.g.hom.app U, map_add' := map_add _, map_smul' := fun r x ↦ Hom.app_smul _ (A r) x }
  have hfg : Function.Exact f g := fun x ↦
    ⟨fun hx ↦ (ShortComplex.ab_exact_iff _).1 (exact_affineSections hU hT) x hx, by
      rintro ⟨y, rfl⟩
      exact congr(($((congrArg InducedCategory.Hom.hom T.zero))).app U y)⟩
  have hex := Module.Flat.rTensor_exact Γ(N.obj, V) hfg
  let D := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V
  have key : ∀ (M M' : (qcProp X).FullSubcategory) (φ : M ⟶ M'),
      letI := Module.compHom Γ(M.obj, U) A.hom
      letI := Module.compHom Γ(M'.obj, U) A.hom
      ∀ (l : Γ(M.obj, U) →ₗ[Γ(S, ⊤)] Γ(M'.obj, U)) (_ : ∀ x, l x = φ.hom.app U x)
        (e : Γ(M.obj, U) ⊗[Γ(S, ⊤)] Γ(N.obj, V) ≃+ Γ(exteriorTensor p q M.obj N.obj, D))
        (_ : ∀ m n, e (m ⊗ₜ n) = exteriorSection p q M.obj N.obj inf_le_left inf_le_right m n)
        (e' : Γ(M'.obj, U) ⊗[Γ(S, ⊤)] Γ(N.obj, V) ≃+ Γ(exteriorTensor p q M'.obj N.obj, D))
        (_ : ∀ m n, e' (m ⊗ₜ n) = exteriorSection p q M'.obj N.obj inf_le_left inf_le_right m n)
        (t : Γ(M.obj, U) ⊗[Γ(S, ⊤)] Γ(N.obj, V)),
        ((exteriorLeft p q N).map φ).hom.app D (e t) = e' (l.rTensor _ t) := by
    intro M M' φ l hl e he e' he' t
    induction t with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (map_zero e').symm
    | tmul m n =>
      rw [LinearMap.rTensor_tmul, he, he', hl]
      change (tensorMap ((pullback p).map φ.hom) (𝟙 _)).app D _ = _
      rw [← (pullback q).map_id N.obj]
      exact tensorMap_exteriorSection φ.hom (𝟙 _) _ _ m n
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine (ShortComplex.ab_exact_iff _).2 fun x hx ↦ ?_
  obtain ⟨t, rfl⟩ := e₂.surjective x
  have h₀ : g.rTensor _ t = 0 := e₃.injective <| by
    rw [map_zero]
    exact (key T.X₂ T.X₃ T.g g (fun _ ↦ rfl) e₂ he₂ e₃ he₃ t).symm.trans hx
  obtain ⟨s, rfl⟩ := (hex t).1 h₀
  exact ⟨e₁ s, key T.X₁ T.X₂ T.f f (fun _ ↦ rfl) e₁ he₁ e₂ he₂ s⟩

/-- Over an affine base, exterior product with a module flat over the base is exact in the second
variable. -/
theorem preservesHomology_exteriorRight [IsAffine S] (H : IsPullback p q a b)
    (M : (qcProp X).FullSubcategory)
    (hM : ∀ U : X.Opens, IsAffineOpen U →
      letI := Module.compHom Γ(M.obj, U) (a.appLE ⊤ U le_top).hom
      Module.Flat Γ(S, ⊤) Γ(M.obj, U)) :
    (exteriorRight p q M).PreservesHomology := by
  refine Functor.preservesHomology_of_map_exact _ fun T hT ↦ ?_
  refine exact_of_exact_affineSections_cover
    (fun i : X.affineOpens × Y.affineOpens ↦ p ⁻¹ᵁ i.1.1 ⊓ q ⁻¹ᵁ i.2.1)
    (fun i ↦ isAffineOpen_inf_preimage_of_isPullback H i.1.2 i.2.2 (isAffineOpen_top S) le_top
      le_top) iSup_inf_preimage_affineOpens fun i ↦ ?_
  obtain ⟨⟨U, hU⟩, ⟨V, hV⟩⟩ := i
  let B := b.appLE ⊤ V le_top
  let := Module.compHom Γ(M.obj, U) (a.appLE ⊤ U le_top).hom
  let := Module.compHom Γ(T.X₁.obj, V) B.hom
  let := Module.compHom Γ(T.X₂.obj, V) B.hom
  let := Module.compHom Γ(T.X₃.obj, V) B.hom
  have := hM U hU
  obtain ⟨e₁, he₁⟩ := exists_addEquiv_exteriorTensor M.obj T.X₁.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  obtain ⟨e₂, he₂⟩ := exists_addEquiv_exteriorTensor M.obj T.X₂.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  obtain ⟨e₃, he₃⟩ := exists_addEquiv_exteriorTensor M.obj T.X₃.obj H hU hV (isAffineOpen_top S)
    le_top le_top
  let f : Γ(T.X₁.obj, V) →ₗ[Γ(S, ⊤)] Γ(T.X₂.obj, V) :=
    { toFun := T.f.hom.app V, map_add' := map_add _, map_smul' := fun r x ↦ Hom.app_smul _ (B r) x }
  let g : Γ(T.X₂.obj, V) →ₗ[Γ(S, ⊤)] Γ(T.X₃.obj, V) :=
    { toFun := T.g.hom.app V, map_add' := map_add _, map_smul' := fun r x ↦ Hom.app_smul _ (B r) x }
  have hfg : Function.Exact f g := fun x ↦
    ⟨fun hx ↦ (ShortComplex.ab_exact_iff _).1 (exact_affineSections hV hT) x hx, by
      rintro ⟨y, rfl⟩
      exact congr(($((congrArg InducedCategory.Hom.hom T.zero))).app V y)⟩
  have hex := Module.Flat.lTensor_exact Γ(M.obj, U) hfg
  let D := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V
  have key : ∀ (N N' : (qcProp Y).FullSubcategory) (ψ : N ⟶ N'),
      letI := Module.compHom Γ(N.obj, V) B.hom
      letI := Module.compHom Γ(N'.obj, V) B.hom
      ∀ (l : Γ(N.obj, V) →ₗ[Γ(S, ⊤)] Γ(N'.obj, V)) (_ : ∀ x, l x = ψ.hom.app V x)
        (e : Γ(M.obj, U) ⊗[Γ(S, ⊤)] Γ(N.obj, V) ≃+ Γ(exteriorTensor p q M.obj N.obj, D))
        (_ : ∀ m n, e (m ⊗ₜ n) = exteriorSection p q M.obj N.obj inf_le_left inf_le_right m n)
        (e' : Γ(M.obj, U) ⊗[Γ(S, ⊤)] Γ(N'.obj, V) ≃+ Γ(exteriorTensor p q M.obj N'.obj, D))
        (_ : ∀ m n, e' (m ⊗ₜ n) = exteriorSection p q M.obj N'.obj inf_le_left inf_le_right m n)
        (t : Γ(M.obj, U) ⊗[Γ(S, ⊤)] Γ(N.obj, V)),
        ((exteriorRight p q M).map ψ).hom.app D (e t) = e' (l.lTensor _ t) := by
    intro N N' ψ l hl e he e' he' t
    induction t with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      exact (map_zero e').symm
    | tmul m n =>
      rw [LinearMap.lTensor_tmul, he, he', hl]
      change (tensorMap (𝟙 _) ((pullback q).map ψ.hom)).app D _ = _
      rw [← (pullback p).map_id M.obj]
      exact tensorMap_exteriorSection (𝟙 _) ψ.hom _ _ m n
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine (ShortComplex.ab_exact_iff _).2 fun x hx ↦ ?_
  obtain ⟨t, rfl⟩ := e₂.surjective x
  have h₀ : g.lTensor _ t = 0 := e₃.injective <| by
    rw [map_zero]
    exact (key T.X₂ T.X₃ T.g g (fun _ ↦ rfl) e₂ he₂ e₃ he₃ t).symm.trans hx
  obtain ⟨s, rfl⟩ := (hex t).1 h₀
  exact ⟨e₁ s, key T.X₁ T.X₂ T.f f (fun _ ↦ rfl) e₁ he₁ e₂ he₂ s⟩

/-- Over a base with a field as its functions exterior products are exact in the first
variable. -/
theorem preservesHomology_exteriorLeft_of_isField [IsAffine S] (hS : IsField Γ(S, ⊤))
    (H : IsPullback p q a b) (N : (qcProp Y).FullSubcategory) :
    (exteriorLeft p q N).PreservesHomology := by
  let := hS.toField
  exact preservesHomology_exteriorLeft H N fun _ _ ↦ inferInstance

/-- Over a base with a field as its functions exterior products are exact in the second
variable. -/
theorem preservesHomology_exteriorRight_of_isField [IsAffine S] (hS : IsField Γ(S, ⊤))
    (H : IsPullback p q a b) (M : (qcProp X).FullSubcategory) :
    (exteriorRight p q M).PreservesHomology := by
  let := hS.toField
  exact preservesHomology_exteriorRight H M fun _ _ ↦ inferInstance

end AlgebraicGeometry.Scheme.Modules
