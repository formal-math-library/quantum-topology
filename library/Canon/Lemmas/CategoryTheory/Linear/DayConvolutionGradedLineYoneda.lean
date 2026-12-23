/-
The Yoneda embedding of the graded lines into their presheaves is a braided monoidal functor.
-/
import Canon.Lemmas.CategoryTheory.Linear.DayConvolutionGradedLineUnit
import Canon.Lemmas.CategoryTheory.Linear.YonedaTensor

/-!
# The Yoneda embedding of the graded lines is braided monoidal

The tensor product of the presheaves represented by two graded lines is the presheaf represented
by their tensor product, through the map that the tensor product of morphisms induces on the Day
convolution, and the unit is represented by the unit line. With these isomorphisms the Yoneda
embedding is a braided monoidal functor for the twisted exchange of graded modules.
-/

universe w

namespace CategoryTheory.Linear.GradedLine

open Opposite MonoidalCategory Limits GradedObject.Monoidal
open scoped ExternalProduct

variable {k : Type w} [CommRing k] (q : kˣ)

/-- The tensor product of the presheaves represented by two graded lines is the presheaf
represented by their tensor product. -/
noncomputable def yonedaTensorIso (X Y : GradedLine q) :
    (yonedaModule k (GradedLine q)).obj X ⊗ (yonedaModule k (GradedLine q)).obj Y ≅
      (yonedaModule k (GradedLine q)).obj (X ⊗ Y) :=
  (dayConvolution q _ _).iso (yonedaDayConvolution X Y)

/-- On the images of the universal map, the isomorphism of the tensor product of two
representable presheaves with the representable presheaf is the tensor product of morphisms. -/
theorem dayUnit_yonedaTensorIso_hom (X Y a b : GradedLine q) :
    (dayUnit q ((yonedaModule k (GradedLine q)).obj X)
        ((yonedaModule k (GradedLine q)).obj Y)).app (op a, op b) ≫
        (yonedaTensorIso q X Y).hom.hom.app (op (a ⊗ b)) =
      (yonedaTensor X Y).app (op a, op b) :=
  congrArg (fun γ => γ.app (op a, op b))
    (DayConvolution.unit_iso_hom (dayConvolution q _ _) (yonedaDayConvolution X Y))

/-- The isomorphism of the tensor product of two representable presheaves with the representable
presheaf is natural in the two lines. -/
theorem yonedaTensorIso_hom_natural {X X' Y Y' : GradedLine q} (f : X ⟶ X') (g : Y ⟶ Y') :
    ((yonedaModule k (GradedLine q)).map f ⊗ₘ (yonedaModule k (GradedLine q)).map g) ≫
        (yonedaTensorIso q X' Y').hom =
      (yonedaTensorIso q X Y).hom ≫ (yonedaModule k (GradedLine q)).map (f ⊗ₘ g) := by
  refine hom_ext_dayUnit fun a b => ?_
  have h1 := dayUnit_tensorHom q ((yonedaModule k (GradedLine q)).map f)
    ((yonedaModule k (GradedLine q)).map g) a b
  have h2 := dayUnit_yonedaTensorIso_hom q X' Y' a b
  have h3 := dayUnit_yonedaTensorIso_hom q X Y a b
  have h4 := yonedaTensor_natural (k := k) f g a b
  calc _ = ((dayUnit q _ _).app (op a, op b) ≫
          ((yonedaModule k (GradedLine q)).map f ⊗ₘ
            (yonedaModule k (GradedLine q)).map g).hom.app (op (a ⊗ b))) ≫
          (yonedaTensorIso q X' Y').hom.hom.app (op (a ⊗ b)) := (Category.assoc _ _ _).symm
    _ = _ := by rw [h1, Category.assoc, h2, h4, ← h3, Category.assoc]; rfl

/-- The tensor product of a morphism of presheaves with a presheaf on the right, on the images of
the universal map. -/
theorem dayUnit_whiskerRight {F F' : LeftModule k (GradedLine q)} (f : F ⟶ F')
    (G : LeftModule k (GradedLine q)) (X Y : GradedLine q) :
    (dayUnit q F G).app (op X, op Y) ≫ (f ▷ G).hom.app (op (X ⊗ Y)) =
      f.hom.app (op X) ▷ G.obj.obj (op Y) ≫ (dayUnit q F' G).app (op X, op Y) := by
  have h := dayUnit_tensorHom q f (𝟙 G) X Y
  rw [tensorHom_id] at h
  exact h.trans (congrArg (· ≫ (dayUnit q F' G).app (op X, op Y)) (tensorHom_id _ _))

/-- The tensor product of a presheaf on the left with a morphism of presheaves, on the images of
the universal map. -/
theorem dayUnit_whiskerLeft (F : LeftModule k (GradedLine q)) {G G' : LeftModule k (GradedLine q)}
    (g : G ⟶ G') (X Y : GradedLine q) :
    (dayUnit q F G).app (op X, op Y) ≫ (F ◁ g).hom.app (op (X ⊗ Y)) =
      F.obj.obj (op X) ◁ g.hom.app (op Y) ≫ (dayUnit q F G').app (op X, op Y) := by
  have h := dayUnit_tensorHom q (𝟙 F) g X Y
  rw [id_tensorHom] at h
  exact h.trans (congrArg (· ≫ (dayUnit q F G').app (op X, op Y)) (id_tensorHom _ _))

/-- The isomorphisms of the tensor products of representable presheaves with the representable
presheaves are compatible with the associators. -/
theorem yonedaTensorIso_associativity (X Y Z : GradedLine q) :
    (yonedaTensorIso q X Y).hom ▷ (yonedaModule k (GradedLine q)).obj Z ≫
        (yonedaTensorIso q (X ⊗ Y) Z).hom ≫ (yonedaModule k (GradedLine q)).map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ (yonedaModule k (GradedLine q)).obj X ◁ (yonedaTensorIso q Y Z).hom ≫
        (yonedaTensorIso q X (Y ⊗ Z)).hom := by
  refine hom_ext_dayUnit₃ fun a b c => ?_
  have h1 := dayUnit_whiskerRight q (yonedaTensorIso q X Y).hom
    ((yonedaModule k (GradedLine q)).obj Z) (a ⊗ b) c
  have h2 := dayUnit_yonedaTensorIso_hom q (X ⊗ Y) Z (a ⊗ b) c
  have h3 := dayUnit_yonedaTensorIso_hom q X Y a b
  have h4 := yonedaTensor_associator (k := k) X Y Z a b c
  have h5 := dayUnit_associator q ((yonedaModule k (GradedLine q)).obj X)
    ((yonedaModule k (GradedLine q)).obj Y) ((yonedaModule k (GradedLine q)).obj Z) a b c
  have h6 := dayUnit_whiskerLeft q ((yonedaModule k (GradedLine q)).obj X)
    (yonedaTensorIso q Y Z).hom a (b ⊗ c)
  have h7 := dayUnit_yonedaTensorIso_hom q X (Y ⊗ Z) a (b ⊗ c)
  have h8 := dayUnit_yonedaTensorIso_hom q Y Z b c
  have h9 := ((yonedaModule k (GradedLine q)).obj X ◁ (yonedaTensorIso q Y Z).hom ≫
    (yonedaTensorIso q X (Y ⊗ Z)).hom).hom.naturality (α_ a b c).hom.op
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at h9 ⊢
  rw [reassoc_of% h1, reassoc_of% h2, ← comp_whiskerRight_assoc, h3, h4, reassoc_of% h5, h9,
    Category.assoc, reassoc_of% h6, reassoc_of% h7, ← whiskerLeft_comp_assoc, h8]

/-- The unit of the presheaves on the graded lines is the presheaf represented by the unit
line. -/
noncomputable def yonedaUnitIso :
    𝟙_ (LeftModule k (GradedLine q)) ≅
      (yonedaModule k (GradedLine q)).obj (𝟙_ (GradedLine q)) where
  hom := (existsUnique_dayUnitElement_desc q _ yonedaUnit).exists.choose
  inv := yonedaModuleDesc _ ((dayUnitElement q).hom (1 : k))
  hom_inv_id := by
    refine (existsUnique_dayUnitElement_desc q _ (dayUnitElement q)).unique ?_ (Category.comp_id _)
    have h := (existsUnique_dayUnitElement_desc q _ yonedaUnit).exists.choose_spec
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    rw [reassoc_of% h]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change ((yonedaModuleDesc _ ((dayUnitElement q).hom (1 : k))).hom.app
      (op (𝟙_ (GradedLine q)))).hom ((1 : k) • 𝟙 (𝟙_ (GradedLine q))) = _
    rw [one_smul, yonedaModuleDesc_app_id]
  inv_hom_id := by
    refine yonedaModule_hom_ext ?_
    have h := (existsUnique_dayUnitElement_desc q _ yonedaUnit).exists.choose_spec
    have h' := congrArg (fun γ => γ.hom (1 : k)) h
    change ((existsUnique_dayUnitElement_desc q _ yonedaUnit).exists.choose.hom.app
      (op (𝟙_ (GradedLine q)))).hom (((yonedaModuleDesc _ ((dayUnitElement q).hom (1 : k))).hom.app
        (op (𝟙_ (GradedLine q)))).hom (𝟙 (𝟙_ (GradedLine q)))) = 𝟙 (𝟙_ (GradedLine q))
    rw [yonedaModuleDesc_app_id]
    exact h'.trans (one_smul k _)

/-- The isomorphism of the unit with the presheaf represented by the unit line sends the
universal element to the identity of the unit line. -/
theorem dayUnitElement_yonedaUnitIso_hom :
    dayUnitElement q ≫ (yonedaUnitIso q).hom.hom.app (op (𝟙_ (GradedLine q))) = yonedaUnit :=
  (existsUnique_dayUnitElement_desc q _ yonedaUnit).exists.choose_spec

variable {q} in
/-- Two morphisms out of the tensor product of the unit and a presheaf on the graded lines are
equal when they agree on the images of the universal element and the universal map. -/
theorem hom_ext_dayUnit_unit_left {F H : LeftModule k (GradedLine q)}
    {φ ψ : 𝟙_ (LeftModule k (GradedLine q)) ⊗ F ⟶ H}
    (h : ∀ X : GradedLine q,
      dayUnitElement q ▷ F.obj.obj (op X) ≫
          (dayUnit q (𝟙_ (LeftModule k (GradedLine q))) F).app (op (𝟙_ (GradedLine q)), op X) ≫
          φ.hom.app (op (𝟙_ (GradedLine q) ⊗ X)) =
        dayUnitElement q ▷ F.obj.obj (op X) ≫
          (dayUnit q (𝟙_ (LeftModule k (GradedLine q))) F).app (op (𝟙_ (GradedLine q)), op X) ≫
          ψ.hom.app (op (𝟙_ (GradedLine q) ⊗ X))) : φ = ψ := by
  have key : ∀ (χ : 𝟙_ (LeftModule k (GradedLine q)) ⊗ F ⟶ H) (X : GradedLine q),
      dayUnitElement q ▷ F.obj.obj (op X) ≫
          (dayUnit q (𝟙_ (LeftModule k (GradedLine q))) F).app (op (𝟙_ (GradedLine q)), op X) ≫
          χ.hom.app (op (𝟙_ (GradedLine q) ⊗ X)) =
        (λ_ (F.obj.obj (op X))).hom ≫ ((λ_ F).inv ≫ χ).hom.app (op X) ≫
          H.obj.map (λ_ X).hom.op := by
    intro χ X
    have h0 := dayUnit_leftUnitor q F X
    have h1 := ((λ_ F).inv ≫ χ).hom.naturality (λ_ X).hom.op
    have e : (λ_ F).hom.hom.app (op (𝟙_ (GradedLine q) ⊗ X)) ≫
        ((λ_ F).inv ≫ χ).hom.app (op (𝟙_ (GradedLine q) ⊗ X)) =
        χ.hom.app (op (𝟙_ (GradedLine q) ⊗ X)) := by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_assoc]
    rw [← h1, ← reassoc_of% h0, e]
  rw [← cancel_epi (λ_ F).inv]
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  have h2 := (key φ a.unop).symm.trans ((h a.unop).trans (key ψ a.unop))
  rw [cancel_epi] at h2
  exact (cancel_mono _).1 h2

/-- The isomorphisms of the Yoneda embedding of the graded lines are compatible with the left
unitors. -/
theorem yonedaTensorIso_left_unitality (X : GradedLine q) :
    (λ_ ((yonedaModule k (GradedLine q)).obj X)).hom =
      (yonedaUnitIso q).hom ▷ (yonedaModule k (GradedLine q)).obj X ≫
        (yonedaTensorIso q (𝟙_ (GradedLine q)) X).hom ≫
        (yonedaModule k (GradedLine q)).map (λ_ X).hom := by
  refine hom_ext_dayUnit_unit_left fun a => ?_
  have h0 := dayUnit_leftUnitor q ((yonedaModule k (GradedLine q)).obj X) a
  have h1 := dayUnit_whiskerRight q (yonedaUnitIso q).hom
    ((yonedaModule k (GradedLine q)).obj X) (𝟙_ (GradedLine q)) a
  have h2 := dayUnit_yonedaTensorIso_hom q (𝟙_ (GradedLine q)) X (𝟙_ (GradedLine q)) a
  have h3 := dayUnitElement_yonedaUnitIso_hom q
  have h4 := yonedaTensor_leftUnitor (k := k) X a
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [h0, reassoc_of% h1, reassoc_of% h2, ← comp_whiskerRight_assoc, h3, h4]

variable {q} in
/-- Two morphisms out of the tensor product of a presheaf on the graded lines and the unit are
equal when they agree on the images of the universal element and the universal map. -/
theorem hom_ext_dayUnit_unit_right {F H : LeftModule k (GradedLine q)}
    {φ ψ : F ⊗ 𝟙_ (LeftModule k (GradedLine q)) ⟶ H}
    (h : ∀ X : GradedLine q,
      F.obj.obj (op X) ◁ dayUnitElement q ≫
          (dayUnit q F (𝟙_ (LeftModule k (GradedLine q)))).app (op X, op (𝟙_ (GradedLine q))) ≫
          φ.hom.app (op (X ⊗ 𝟙_ (GradedLine q))) =
        F.obj.obj (op X) ◁ dayUnitElement q ≫
          (dayUnit q F (𝟙_ (LeftModule k (GradedLine q)))).app (op X, op (𝟙_ (GradedLine q))) ≫
          ψ.hom.app (op (X ⊗ 𝟙_ (GradedLine q)))) : φ = ψ := by
  have key : ∀ (χ : F ⊗ 𝟙_ (LeftModule k (GradedLine q)) ⟶ H) (X : GradedLine q),
      F.obj.obj (op X) ◁ dayUnitElement q ≫
          (dayUnit q F (𝟙_ (LeftModule k (GradedLine q)))).app (op X, op (𝟙_ (GradedLine q))) ≫
          χ.hom.app (op (X ⊗ 𝟙_ (GradedLine q))) =
        (ρ_ (F.obj.obj (op X))).hom ≫ ((ρ_ F).inv ≫ χ).hom.app (op X) ≫
          H.obj.map (ρ_ X).hom.op := by
    intro χ X
    have h0 := dayUnit_rightUnitor q F X
    have h1 := ((ρ_ F).inv ≫ χ).hom.naturality (ρ_ X).hom.op
    have e : (ρ_ F).hom.hom.app (op (X ⊗ 𝟙_ (GradedLine q))) ≫
        ((ρ_ F).inv ≫ χ).hom.app (op (X ⊗ 𝟙_ (GradedLine q))) =
        χ.hom.app (op (X ⊗ 𝟙_ (GradedLine q))) := by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_assoc]
    rw [← h1, ← reassoc_of% h0, e]
  rw [← cancel_epi (ρ_ F).inv]
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun a => ?_))
  have h2 := (key φ a.unop).symm.trans ((h a.unop).trans (key ψ a.unop))
  rw [cancel_epi] at h2
  exact (cancel_mono _).1 h2

/-- The isomorphisms of the Yoneda embedding of the graded lines are compatible with the right
unitors. -/
theorem yonedaTensorIso_right_unitality (X : GradedLine q) :
    (ρ_ ((yonedaModule k (GradedLine q)).obj X)).hom =
      (yonedaModule k (GradedLine q)).obj X ◁ (yonedaUnitIso q).hom ≫
        (yonedaTensorIso q X (𝟙_ (GradedLine q))).hom ≫
        (yonedaModule k (GradedLine q)).map (ρ_ X).hom := by
  refine hom_ext_dayUnit_unit_right fun a => ?_
  have h0 := dayUnit_rightUnitor q ((yonedaModule k (GradedLine q)).obj X) a
  have h1 := dayUnit_whiskerLeft q ((yonedaModule k (GradedLine q)).obj X)
    (yonedaUnitIso q).hom a (𝟙_ (GradedLine q))
  have h2 := dayUnit_yonedaTensorIso_hom q X (𝟙_ (GradedLine q)) a (𝟙_ (GradedLine q))
  have h3 := dayUnitElement_yonedaUnitIso_hom q
  have h4 := yonedaTensor_rightUnitor (k := k) X a
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [h0, reassoc_of% h1, reassoc_of% h2, ← whiskerLeft_comp_assoc, h3, h4]

/-- The Yoneda embedding of the graded lines is monoidal. -/
noncomputable def yonedaCoreMonoidal : (yonedaModule k (GradedLine q)).CoreMonoidal where
  εIso := yonedaUnitIso q
  μIso := yonedaTensorIso q
  μIso_hom_natural_left {X Y} f X' := by
    have h := yonedaTensorIso_hom_natural q f (𝟙 X')
    rwa [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
  μIso_hom_natural_right {X Y} X' f := by
    have h := yonedaTensorIso_hom_natural q (𝟙 X') f
    rwa [CategoryTheory.Functor.map_id, id_tensorHom, id_tensorHom] at h
  associativity := yonedaTensorIso_associativity q
  left_unitality := yonedaTensorIso_left_unitality q
  right_unitality := yonedaTensorIso_right_unitality q

/-- The Yoneda embedding of the graded lines is a braided monoidal functor. -/
theorem nonempty_braided_yonedaModule : Nonempty (yonedaModule k (GradedLine q)).Braided :=
  letI := (yonedaCoreMonoidal q).toMonoidal
  ⟨{ braided := fun X Y => by
      change (yonedaTensorIso q X Y).hom ≫ (yonedaModule k (GradedLine q)).map (β_ X Y).hom =
        (β_ _ _).hom ≫ (yonedaTensorIso q Y X).hom
      refine hom_ext_dayUnit fun a b => ?_
      have h1 := dayUnit_yonedaTensorIso_hom q X Y a b
      have h2 := yonedaTensor_braiding (k := k) X Y a b
      have h3 := dayUnit_braiding q ((yonedaModule k (GradedLine q)).obj X)
        ((yonedaModule k (GradedLine q)).obj Y) a b
      have h4 := (yonedaTensorIso q Y X).hom.hom.naturality (β_ a b).hom.op
      have h5 := dayUnit_yonedaTensorIso_hom q Y X b a
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
      rw [reassoc_of% h1, h2, reassoc_of% h3, h4, reassoc_of% h5] }⟩

end CategoryTheory.Linear.GradedLine
