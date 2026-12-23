/-
Representability of the diagonal of a stack, tested on affine schemes.
-/
import Canon.Lemmas.AlgebraicGeometry.StackCriterion.Isoms

/-!
# The diagonal of a stack, tested on affine schemes

The diagonal of a stack has a property `P` local at the target as soon as, for two objects over an
affine scheme, some pair of maps to them is universal among pairs from objects over affine schemes
and has `P`.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace CategoryTheory.Functor.StackCriterion

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}

set_option linter.overlappingInstances false in
/-- A pair universal among the pairs from objects over affine schemes whose maps to the base factor
through an open subscheme represents the maps of restrictions over that subscheme. -/
theorem representableBy_of_universalPair [p.IsStackInGroupoids (Scheme.etaleTopology.over B)]
    [p.IsFiberedInGroupoids] {a b c : 𝒳} {h : p.obj a = p.obj b} {φ : c ⟶ a} {ψ : c ⟶ b}
    (hc : p.map φ ≫ eqToHom h = p.map ψ) {U : Scheme.{u}} (j : U ⟶ (p.obj a).left)
    [IsOpenImmersion j] (q : (p.obj c).left ⟶ U) (hq : q ≫ j = (p.map φ).left)
    (hu : ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b), IsAffine (p.obj c').left →
      (∃ r, r ≫ j = (p.map φ').left) → p.map φ' ≫ eqToHom h = p.map ψ' →
        ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ') :
    Nonempty (((Over.map j).op ⋙ isomPresheaf p a b h).RepresentableBy (Over.mk q)) := by
  let v₀ : testBase (p.obj a) ((Over.map j).obj (Over.mk q)) ⟶ p.obj c :=
    Over.homMk (𝟙 _) (by simp [hq])
  have hv₀ : v₀ ≫ p.map φ = testMap _ _ := Over.OverMorphism.ext (by simp [v₀, testMap, hq])
  refine RepresentableLocal.representableBy_of_affine
    ((Over.map j).op_comp_isSheaf_of_types (Scheme.zariskiTopology.over U)
      (Scheme.zariskiTopology.over (p.obj a).left)
      ⟨_, (isSheaf_iff_isSheaf_of_type _ _).mpr (isSheaf_isomPresheaf a b h)⟩)
    (pairSection hc v₀ hv₀) fun Y hY ↦ ?_
  have hbij := pairSection_bijective hc ((Over.map j).obj Y) fun φ' ψ' e₁ e₂ ↦ by
    refine hu _ φ' ψ' ?_
      ⟨(eqToHom (restrict_obj p a _)).left ≫ Y.hom, by rw [e₁]; simp [testMap]; rfl⟩ e₂
    have : IsAffine (testBase (p.obj a) ((Over.map j).obj Y)).left := hY
    exact .of_isIso (eqToHom (restrict_obj p a (testMap _ ((Over.map j).obj Y)))).left
  let e : (Y ⟶ Over.mk q) ≃
      {v : testBase (p.obj a) ((Over.map j).obj Y) ⟶ p.obj c // v ≫ p.map φ = testMap _ _} :=
    { toFun g := ⟨testHom _ ((Over.map j).map g) ≫ v₀, by rw [Category.assoc, hv₀]; simp⟩
      invFun v := Over.homMk v.1.left <| by
        have := congrArg (fun t ↦ t.left) v.2
        simp only [testMap, Over.comp_left, Over.homMk_left, ← hq] at this
        refine (cancel_mono j).mp ?_
        simpa using this
      left_inv g := Over.OverMorphism.ext (by simp [v₀, testHom])
      right_inv v := Subtype.ext (Over.OverMorphism.ext (by simp [v₀, testHom])) }
  convert hbij.comp e.bijective using 1
  funext g
  exact isomPresheaf_map_pairSection hc _ _ _

/-- A representation of the maps of restrictions gives a universal pair. -/
theorem exists_universalPair_of_representableBy [p.IsFiberedInGroupoids] {a b : 𝒳}
    (h : p.obj a = p.obj b) {V : Over (p.obj a).left}
    (r : (isomPresheaf p a b h).RepresentableBy V) (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] (hV : P V.hom) :
    ∃ (c : 𝒳) (φ : c ⟶ a) (ψ : c ⟶ b), p.map φ ≫ eqToHom h = p.map ψ ∧ P (p.map φ).left ∧
      ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b), p.map φ' ≫ eqToHom h = p.map ψ' →
        ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ' := by
  let s : (isomPresheaf p a b h).obj (op V) := r.homEquiv (𝟙 V)
  refine ⟨testObj a V, restrictMap p a _, s.1, by rw [s.2, map_restrictMap, Category.assoc],
    ?_, fun c' φ' ψ' e ↦ ?_⟩
  · rw [map_restrictMap, Over.comp_left]
    exact (P.cancel_left_of_respectsIso _ _).mpr hV
  let Y : Over (p.obj a).left := Over.mk (p.map φ').left
  let i : p.obj c' ⟶ testBase (p.obj a) Y := Over.homMk (𝟙 _) (by simp [Y])
  have hi : i ≫ testMap _ Y = p.map φ' :=
    Over.OverMorphism.ext (by simp [i, testMap, Y])
  let ν : c' ⟶ testObj a Y := toRestrict φ' i hi
  have : IsIso i :=
    ⟨Over.homMk (𝟙 _) (by simp [Y]), Over.OverMorphism.ext (by simp [i]),
      Over.OverMorphism.ext (by simp [i])⟩
  have : IsIso (p.map ν) := by
    rw [map_toRestrict]
    infer_instance
  have := isIso_of_isIso_map (p := p) ν
  have hνr : ν ≫ restrictMap p a _ = φ' := toRestrict_comp _ _ _
  let t : (isomPresheaf p a b h).obj (op Y) := ⟨CategoryTheory.inv ν ≫ ψ', by
    rw [← cancel_epi (p.map ν), ← Functor.map_comp, IsIso.hom_inv_id_assoc, ← e, ← hνr,
      Functor.map_comp, map_restrictMap]
    simp⟩
  let g : Y ⟶ V := r.homEquiv.symm t
  have hg : testObjMap a g ≫ s.1 = CategoryTheory.inv ν ≫ ψ' :=
    congrArg Subtype.val ((r.homEquiv_eq g).symm.trans (r.homEquiv.apply_symm_apply t))
  refine ⟨ν ≫ testObjMap a g, ⟨by simp [hνr], by simp [hg]⟩, fun χ ⟨h₁, h₂⟩ ↦ ?_⟩
  let g' : Y ⟶ V :=
    Over.homMk ((p.map χ).left ≫ (eqToHom (restrict_obj p a (testMap _ V))).left) <| by
      have := congrArg (fun t ↦ (p.map t).left) h₁
      rw [Functor.map_comp, map_restrictMap, Over.comp_left, Over.comp_left] at this
      exact (Category.assoc _ _ _).trans this
  have hχ : χ = ν ≫ testObjMap a g' := by
    refine restrict_hom_ext ?_ (by simp [h₁, hνr])
    rw [Functor.map_comp, map_toRestrict, map_testObjMap]
    have : i ≫ testHom _ g' = p.map χ ≫ eqToHom (restrict_obj p a (testMap _ V)) :=
      Over.OverMorphism.ext (by simp [i, testHom, g'])
    simp [reassoc_of% this]
  rw [hχ]
  refine congrArg (fun g ↦ ν ≫ testObjMap a g) (r.homEquiv.injective ?_)
  rw [r.homEquiv.apply_symm_apply, r.homEquiv_eq]
  refine Subtype.ext ?_
  change testObjMap a g' ≫ s.1 = CategoryTheory.inv ν ≫ ψ'
  rw [← cancel_epi ν, ← Category.assoc, ← hχ, h₂, IsIso.hom_inv_id_assoc]

/-- The diagonal has the property `P`, local at the target, if two objects over one affine scheme
have a pair of maps to them with `P` that is universal among pairs from objects over affine
schemes. -/
theorem hasSchematicDiagonal_of_affine [p.IsStackInGroupoids (Scheme.etaleTopology.over B)]
    (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (H : ∀ (a b : 𝒳) (h : p.obj a = p.obj b), IsAffine (p.obj a).left →
      ∃ (c : 𝒳) (φ : c ⟶ a) (ψ : c ⟶ b), p.map φ ≫ eqToHom h = p.map ψ ∧ P (p.map φ).left ∧
        ∀ (c' : 𝒳) (φ' : c' ⟶ a) (ψ' : c' ⟶ b), IsAffine (p.obj c').left →
          p.map φ' ≫ eqToHom h = p.map ψ' → ∃! χ : c' ⟶ c, χ ≫ φ = φ' ∧ χ ≫ ψ = ψ') :
    p.HasSchematicDiagonal P := by
  have := IsStackInGroupoids.toIsFiberedInGroupoids (p := p) (J := Scheme.etaleTopology.over B)
  intro a b h
  let 𝒰 := (p.obj a).left.affineCover
  have hloc (i : 𝒰.I₀) : ∃ W : Over (𝒰.X i),
      Nonempty (((Over.map (𝒰.f i)).op ⋙ isomPresheaf p a b h).RepresentableBy W) ∧ P W.hom := by
    let Y : Over (p.obj a).left := Over.mk (𝒰.f i)
    let bᵢ := restrict p b (testMap _ Y ≫ eqToHom h)
    have hᵢ : p.obj (testObj a Y) = p.obj bᵢ :=
      (restrict_obj p a _).trans (restrict_obj p b _).symm
    obtain ⟨c, φ, ψ, hc, hP, hu⟩ := H _ bᵢ hᵢ <|
      have : IsAffine (testBase (p.obj a) Y).left := inferInstanceAs (IsAffine (𝒰.X i))
      .of_isIso (eqToHom (restrict_obj p a (testMap _ Y))).left
    let q : (p.obj c).left ⟶ 𝒰.X i := (p.map φ).left ≫ (eqToHom (restrict_obj p a _)).left
    refine ⟨Over.mk q, representableBy_of_universalPair (φ := φ ≫ restrictMap p a _)
      (ψ := ψ ≫ restrictMap p b _) ?_ (𝒰.f i) q ?_ fun c' φ' ψ' hc' ⟨r, hr⟩ e ↦ ?_, ?_⟩
    · simp [← hc, Category.assoc]
    · rw [Functor.map_comp, map_restrictMap, Over.comp_left, Over.comp_left]
      exact Category.assoc _ _ _
    · have hr' : r ≫ 𝒰.f i ≫ (p.obj a).hom = (p.obj c').hom := by
        rw [reassoc_of% hr, Over.w]
      let r' : p.obj c' ⟶ testBase (p.obj a) Y := Over.homMk r hr'
      have hr₁ : r' ≫ testMap _ Y = p.map φ' := Over.OverMorphism.ext hr
      let φ₁ : c' ⟶ testObj a Y := toRestrict φ' r' hr₁
      let ψ₁ : c' ⟶ bᵢ := toRestrict ψ' r' (by rw [← e, ← hr₁, Category.assoc])
      obtain ⟨χ, ⟨h₁, h₂⟩, huniq⟩ := hu c' φ₁ ψ₁ hc' (by simp [φ₁, ψ₁])
      refine ⟨χ, ⟨by simp [reassoc_of% h₁, φ₁], by simp [reassoc_of% h₂, ψ₁]⟩,
        fun χ' ⟨e₁, e₂⟩ ↦ huniq χ' ?_⟩
      have h₁' : χ' ≫ φ = φ₁ := by
        refine restrict_hom_ext (Over.OverMorphism.ext ?_) (by simpa [φ₁] using e₁)
        rw [← cancel_mono ((eqToHom (restrict_obj p a (testMap _ Y))).left), ← cancel_mono (𝒰.f i)]
        have := congrArg (fun t ↦ (p.map t).left) e₁
        rw [Functor.map_comp, Functor.map_comp, map_restrictMap] at this
        rw [Over.comp_left, Over.comp_left, Over.comp_left] at this
        rw [Functor.map_comp, map_toRestrict, Over.comp_left, Over.comp_left]
        have hid : (eqToHom (restrict_obj p a (testMap _ Y)).symm).left ≫
            (eqToHom (restrict_obj p a (testMap _ Y))).left = 𝟙 _ := by
          rw [← Over.comp_left, eqToHom_trans, eqToHom_refl, Over.id_left]
        simp only [Category.assoc, reassoc_of% hid]
        exact this.trans hr.symm
      refine ⟨h₁', restrict_hom_ext ?_ (by simpa [ψ₁] using e₂)⟩
      rw [Functor.map_comp, ← hc, ← Category.assoc, ← Functor.map_comp, h₁']
      simp [φ₁, ψ₁]
    · exact (P.cancel_right_of_respectsIso _ _).mpr hP
  choose W e hW using hloc
  obtain ⟨V, ⟨r⟩, hV⟩ := RepresentableLocal.exists_representableBy_of_openCover _
    (isSheaf_isomPresheaf a b h) 𝒰 W (fun i ↦ (e i).some) P hW
  exact exists_universalPair_of_representableBy h r P hV

end CategoryTheory.Functor.StackCriterion
