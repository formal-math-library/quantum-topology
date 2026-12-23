import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseFamily
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearPresentation

/-!
# Presentations over families of locally presentable linear categories

Let `P₀ i` be a small family of locally presentable linear categories with functors
`j i : 𝒦₀ i ⥤ P₀ i` whose nerves are fully faithful, and let `ρ i : 𝒦₀ i ⥤ 𝒦` be functors to a
small category.  The presheaves on `𝒦` which restrict along every `ρ i` to values of the nerve of
`j i` form a locally presentable linear category.

We also record that cocontinuous linear functors out of a locally presentable category, and the
transformations between them, are determined on a small dense subcategory.
-/

open CategoryTheory Limits Opposite

namespace FactorizationHomology.Bridge

universe v u u'

/-- A locally presentable category is cocomplete. -/
theorem hasColimitsOfSize_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{v} C] : HasColimitsOfSize.{v, v} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} C
  infer_instance

/-- A cocontinuous functor between locally presentable categories is a left adjoint. -/
theorem isLeftAdjoint_of_preservesColimits {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{v} C] {L : Type u'} [Category.{v} L] [IsLocallyPresentable.{v} L]
    (A : C ⥤ L) [PreservesColimitsOfSize.{v, v} A] : A.IsLeftAdjoint := by
  have := hasColimitsOfSize_of_isLocallyPresentable C
  have := hasColimitsOfSize_of_isLocallyPresentable L
  obtain ⟨κ, _, _, ℬ, _, g, _, _, _, -⟩ := Canon.exists_dense_generator C
  exact Canon.isLeftAdjoint_of_isDense g A

variable (k : Type v) [CommRing k]

/-- A presentation over a family: a locally presentable linear category with a functor from `𝒦`
whose nerve is fully faithful, with image the presheaves which restrict along each `ρ i` to
presheaves in the image of the nerve of `j i`. -/
theorem exists_linearPresentation_family {I : Type v} {P₀ : I → Type u}
    [∀ i, Category.{v} (P₀ i)] [∀ i, Preadditive (P₀ i)] [∀ i, Linear k (P₀ i)]
    [∀ i, IsLocallyPresentable.{v} (P₀ i)] {𝒦₀ : I → Type v} [∀ i, SmallCategory (𝒦₀ i)]
    {𝒦 : Type v} [SmallCategory 𝒦] (j : ∀ i, 𝒦₀ i ⥤ P₀ i)
    [∀ i, (Canon.linearNerve k (j i)).Full] [∀ i, (Canon.linearNerve k (j i)).Faithful]
    (ρ : ∀ i, 𝒦₀ i ⥤ 𝒦) :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : IsLocallyPresentable.{v} P) (y : 𝒦 ⥤ P),
      (Canon.linearNerve k y).Full ∧ (Canon.linearNerve k y).Faithful ∧
        ∀ X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k, (Canon.linearNerve k y).essImage X ↔
          ∀ i, (Canon.linearNerve k (j i)).essImage ((ρ i).op ⋙ X) := by
  have hK₀ (i : I) := Canon.isLocallyPresentable_moduleCatPresheaf k (𝒦₀ i)
  have := Canon.isLocallyPresentable_moduleCatPresheaf k 𝒦
  have hC (i : I) := hasColimitsOfSize_of_isLocallyPresentable (P₀ i)
  have hR (i : I) := Canon.isRightAdjoint_linearNerve k (j i)
  let adj (i : I) := Adjunction.ofIsRightAdjoint (Canon.linearNerve k (j i))
  have hunits (i : I) : ∃ (ι : Type v) (Z : ι → (𝒦₀ i)ᵒᵖ ⥤ ModuleCat.{v} k), ∀ G,
      (∀ l, Function.Bijective (fun g : (Canon.linearNerve k (j i)).obj
          ((Canon.linearNerve k (j i)).leftAdjoint.obj (Z l)) ⟶ G ↦
            (adj i).unit.app (Z l) ≫ g)) →
        IsIso ((adj i).unit.app G) := by
    obtain ⟨κ₀, _, _⟩ :=
      IsLocallyPresentable.exists_cardinal.{v} ((𝒦₀ i)ᵒᵖ ⥤ ModuleCat.{v} k)
    obtain ⟨c, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (P₀ i)
    obtain ⟨κ, _, hκ, hj⟩ := Canon.exists_common_cardinal (j i).obj κ₀
    have := IsCardinalLocallyPresentable.of_le ((𝒦₀ i)ᵒᵖ ⥤ ModuleCat.{v} k) hκ
    have := Canon.isCardinalAccessible_linearNerve k (j i) κ hj
    exact Canon.exists_small_units_of_isCardinalAccessible (adj i) κ
  choose ι Z hZ using hunits
  let T (i : I) := (ρ i).op.lanAdjunction (ModuleCat.{v} k)
  let W : MorphismProperty (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) :=
    MorphismProperty.ofHoms fun p : Σ i, ι i ↦
      (ρ p.1).op.lan.map ((adj p.1).unit.app (Z p.1 p.2))
  have hW (X : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k) :
      W.isLocal X ↔ ∀ i, (Canon.linearNerve k (j i)).essImage ((ρ i).op ⋙ X) := by
    have hT (i : I) (l : ι i) :
        Function.Bijective (fun g ↦ (ρ i).op.lan.map ((adj i).unit.app (Z i l)) ≫ g :
            ((ρ i).op.lan.obj _ ⟶ X) → _) ↔
          Function.Bijective
            (fun g : _ ⟶ (ρ i).op ⋙ X ↦ (adj i).unit.app (Z i l) ≫ g) := by
      rw [← ((T i).homEquiv _ X).comp_bijective,
        ← Function.Bijective.of_comp_iff _ ((T i).homEquiv _ X).symm.bijective]
      refine iff_of_eq (congrArg _ (funext fun g ↦ ?_))
      exact ((T i).homEquiv_naturality_left _ _).trans
        (congrArg _ (((T i).homEquiv _ X).apply_symm_apply g))
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have hl (l : ι i) :
          W ((ρ i).op.lan.map ((adj i).unit.app (Z i l))) :=
        MorphismProperty.ofHoms.mk (Sigma.mk i l)
      have := hZ i ((ρ i).op ⋙ X) fun l ↦ (hT i l).1 (h _ (hl l))
      exact ⟨_, ⟨(asIso ((adj i).unit.app ((ρ i).op ⋙ X))).symm⟩⟩
    · rintro _ _ _ ⟨⟨i, l⟩⟩
      refine (hT i l).2 ?_
      obtain ⟨p, ⟨e⟩⟩ := h i
      obtain ⟨hinj, hsur⟩ := Canon.precomp_unit_bijective (adj i) (Z i l) p
      refine ⟨fun g g' h' ↦ (cancel_mono e.inv).1 (hinj ?_), fun f ↦ ?_⟩
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.inv) h').trans (Category.assoc _ _ _))
      · obtain ⟨g, hg⟩ := hsur (f ≫ e.inv)
        exact ⟨g ≫ e.hom, (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) hg).trans (by simp))⟩
  obtain ⟨κ₁, _, _⟩ := IsLocallyPresentable.exists_cardinal.{v} (𝒦ᵒᵖ ⥤ ModuleCat.{v} k)
  let src : (Σ i, ι i) → (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) := fun p ↦ (ρ p.1).op.lan.obj (Z p.1 p.2)
  let tgt : (Σ i, ι i) → (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) := fun p ↦ (ρ p.1).op.lan.obj
    ((Canon.linearNerve k (j p.1)).obj ((Canon.linearNerve k (j p.1)).leftAdjoint.obj (Z p.1 p.2)))
  obtain ⟨κ₂, _, hκ₂, h₂⟩ := Canon.exists_common_cardinal (Sum.elim src tgt) κ₁
  have := IsCardinalLocallyPresentable.of_le (𝒦ᵒᵖ ⥤ ModuleCat.{v} k) hκ₂
  have hW₂ : ∀ ⦃X Y : 𝒦ᵒᵖ ⥤ ModuleCat.{v} k⦄ (f : X ⟶ Y), W f →
      IsCardinalPresentable X κ₂ ∧ IsCardinalPresentable Y κ₂ := by
    rintro _ _ _ ⟨p⟩
    exact ⟨h₂ (.inl p), h₂ (.inr p)⟩
  have hLP := W.isLocallyPresentable_isLocal κ₂ hW₂
  have := W.isRightAdjoint_ι_isLocal κ₂ hW₂
  let r := Adjunction.ofIsRightAdjoint W.isLocal.ι
  let y : 𝒦 ⥤ W.isLocal.FullSubcategory :=
    Canon.linearRepresentable k ⋙ W.isLocal.ι.leftAdjoint
  let e : Canon.linearNerve k y ≅ W.isLocal.ι := NatIso.ofComponents (fun X ↦
    NatIso.ofComponents (fun x ↦ LinearEquiv.toModuleIso
      { (r.homEquiv ((Canon.linearRepresentable k).obj x.unop) X).trans
          Canon.linearRepresentableHomEquiv with
        map_add' := fun f g ↦ by
          simp [r.homEquiv_unit, Canon.linearRepresentableHomEquiv]
          rfl
        map_smul' := fun a f ↦ by
          simp [r.homEquiv_unit, Canon.linearRepresentableHomEquiv]
          rfl })
      fun {x x'} a ↦ by
        ext f
        exact (congrArg Canon.linearRepresentableHomEquiv (r.homEquiv_naturality_left _ f)).trans
          (Canon.linearRepresentableHomEquiv_map_comp a.unop _))
    fun {X X'} g ↦ by
      ext x f
      exact (congrArg Canon.linearRepresentableHomEquiv (r.homEquiv_naturality_right f g)).trans
        (Canon.linearRepresentableHomEquiv_comp _ _)
  refine ⟨W.isLocal.FullSubcategory, inferInstance, inferInstance, inferInstance,
    ⟨κ₂, inferInstance, hLP⟩, y, Functor.Full.of_iso e.symm,
    Functor.Faithful.of_iso e.symm, fun X ↦ ?_⟩
  rw [Functor.essImage_eq_of_natIso e]
  exact Iff.trans ⟨fun ⟨p, ⟨i⟩⟩ ↦ W.isLocal.prop_of_iso i p.property,
    fun h ↦ ⟨⟨_, h⟩, ⟨Iso.refl _⟩⟩⟩ (hW _)

variable {k}

section Restriction

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [IsLocallyPresentable.{v} C]
  {L : Type u'} [Category.{v} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{v} L]

variable {𝒦 : Type v} [SmallCategory 𝒦] (inc : 𝒦 ⥤ C) [(Canon.linearNerve k inc).Full]
  [(Canon.linearNerve k inc).Faithful]

variable (k) in
/-- Transformations out of a cocontinuous linear functor agree when they agree on a subcategory
whose nerve is fully faithful. -/
theorem natTrans_ext_of_restriction {A A' : C ⥤ L} [PreservesColimitsOfSize.{v, v} A] [A.Additive]
    [A.Linear k] [A'.Additive] [A'.Linear k] {α β : A ⟶ A'}
    (h : ∀ x, α.app (inc.obj x) = β.app (inc.obj x)) : α = β := by
  have := isLeftAdjoint_of_preservesColimits A
  exact (Canon.whiskerLeft_bijective_of_linearNerve (k := k) (y := inc) A').1
    (NatTrans.ext (funext h))

variable (k) in
/-- An isomorphism of the restrictions of two cocontinuous linear functors extends. -/
theorem exists_iso_of_restriction {A A' : C ⥤ L} [PreservesColimitsOfSize.{v, v} A] [A.Additive]
    [A.Linear k] [PreservesColimitsOfSize.{v, v} A'] [A'.Additive] [A'.Linear k]
    (e : inc ⋙ A ≅ inc ⋙ A') :
    ∃ ε : A ≅ A', ∀ x, ε.hom.app (inc.obj x) = e.hom.app x := by
  have := isLeftAdjoint_of_preservesColimits A
  have := isLeftAdjoint_of_preservesColimits A'
  obtain ⟨η, hη⟩ := (Canon.whiskerLeft_bijective_of_linearNerve (k := k) (y := inc) A').2 e.hom
  obtain ⟨θ, hθ⟩ := (Canon.whiskerLeft_bijective_of_linearNerve (k := k) (y := inc) A).2 e.inv
  have hη' (x : 𝒦) : η.app (inc.obj x) = e.hom.app x := congr_app hη x
  have hθ' (x : 𝒦) : θ.app (inc.obj x) = e.inv.app x := congr_app hθ x
  refine ⟨⟨η, θ, natTrans_ext_of_restriction k inc fun x ↦ ?_,
    natTrans_ext_of_restriction k inc fun x ↦ ?_⟩, hη'⟩
  · simp [hη', hθ']
  · simp [hη', hθ']

omit [(Canon.linearNerve k inc).Full] [(Canon.linearNerve k inc).Faithful] in
variable (k) in
/-- The nerve of the restriction of a cocontinuous linear functor takes values in the image of the
nerve of the subcategory. -/
theorem essImage_linearNerve_of_iso {A : C ⥤ L} [PreservesColimitsOfSize.{v, v} A] [A.Additive]
    [A.Linear k] {Φ : 𝒦 ⥤ L} (e : inc ⋙ A ≅ Φ) (l : L) :
    (Canon.linearNerve k inc).essImage ((Canon.linearNerve k Φ).obj l) := by
  have := isLeftAdjoint_of_preservesColimits A
  let adj := Adjunction.ofIsLeftAdjoint A
  refine ⟨A.rightAdjoint.obj l, ⟨NatIso.ofComponents (fun x ↦ LinearEquiv.toModuleIso
    { toFun := fun f : inc.obj x.unop ⟶ A.rightAdjoint.obj l ↦
        e.inv.app x.unop ≫ (adj.homEquiv _ _).symm f
      invFun := fun f : Φ.obj x.unop ⟶ l ↦ adj.homEquiv _ _ (e.hom.app x.unop ≫ f)
      left_inv := fun f ↦ by simp
      right_inv := fun f ↦ by simp
      map_add' := fun f g ↦ by
        rw [← Preadditive.comp_add]
        refine congrArg _ ((adj.homEquiv _ _).injective ?_)
        rw [Canon.adjunction_homEquiv_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
      map_smul' := fun a f ↦ by
        rw [RingHom.id_apply, ← Linear.comp_smul]
        refine congrArg _ ((adj.homEquiv _ _).injective ?_)
        rw [Canon.adjunction_homEquiv_smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply] })
    fun {x x'} a ↦ by
      ext (f : inc.obj x.unop ⟶ A.rightAdjoint.obj l)
      change e.inv.app x'.unop ≫ (adj.homEquiv _ _).symm (inc.map a.unop ≫ f) =
        Φ.map a.unop ≫ e.inv.app x.unop ≫ (adj.homEquiv _ _).symm f
      rw [adj.homEquiv_naturality_left_symm, e.inv.naturality_assoc]
      rfl⟩⟩

end Restriction

end FactorizationHomology.Bridge
