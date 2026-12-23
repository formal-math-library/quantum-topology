import Canon.CategoryTheory.Monoidal.Center.Lagrangian

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory

open MonoidalCategory

attribute [local instance] endofunctorMonoidalCategory

namespace MonoidalCategory.EndofunctorAction

variable {k : Type w} [CommRing k] {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C]

/-- The order of composition in an action, as a natural isomorphism of endofunctors:
`F(V ⊗ W) ≅ F(W) ⋙ F(V)`, that is `F(V ⊗ W)(X) ≅ F(V)(F(W)(X))`, or `(V ⊗ W) ⊗ X ≅ V ⊗ (W ⊗ X)`
in the notation `V ⊗ X = F(V)(X)`. It is the inverse of the tensorator of `F`, read in
`(C ⥤ C)ᴹᵒᵖ`, whose tensor product `F ⊗ G` is `G ⋙ F`, the printed composition `F ∘ G`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, p. 34.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
def actTensorIso (A : EndofunctorAction k M C) (V W : M) :
    A.act (V ⊗ W) ≅ A.act W ⋙ A.act V :=
  (Functor.Monoidal.μIso A.toFunctor V W).unmop.symm

/-- The component of `actTensorIso` at `X` is the associator `(V ⊗ W) ⊙ X ≅ V ⊙ (W ⊙ X)` of the
action `A.toMonoidalLeftAction`: the dictionary `F(V ⊗ W)(X) ≅ F(V)(F(W)(X))`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, p. 34.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem actTensorIso_app (A : EndofunctorAction k M C) (V W : M) (X : C) :
    (letI := A.toMonoidalLeftAction
    (A.actTensorIso V W).app X = MonoidalLeftAction.actionAssocIso V W X) :=
  rfl

/-- The natural isomorphism `F(V ⊗ W) ≅ F(W) ⋙ F(V)` is natural in `V` and `W`: for
`f : V ⟶ V'` and `g : W ⟶ W'`, `F(f ⊗ g)` against the horizontal composite of `F(g)` and `F(f)`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, p. 34.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem actTensorIso_hom_naturality (A : EndofunctorAction k M C) {V V' W W' : M} (f : V ⟶ V')
    (g : W ⟶ W') (X : C) :
    (A.toFunctor.map (f ⊗ₘ g)).unmop.app X ≫ (A.actTensorIso V' W').hom.app X =
      (A.actTensorIso V W).hom.app X ≫ (A.toFunctor.map f).unmop.app ((A.act W).obj X) ≫
        (A.act V').map ((A.toFunctor.map g).unmop.app X) := by
  have e := congrArg (fun t => t.unmop.app X) (Functor.OplaxMonoidal.δ_natural A.toFunctor f g)
  dsimp at e
  simpa [actTensorIso] using e.symm

variable (k C) in
/-- The additive `k`-linear endofunctors of `C`, as a property of the objects of `(C ⥤ C)ᴹᵒᵖ`:
DGNO's `End(C)` of `k`-linear functors `C → C`, with Mathlib's `F ⊗ G = F ⋙ G` reversed to the
printed composition by `ᴹᵒᵖ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §4.1.1, p. 34.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
def linearEndofunctors : ObjectProperty (C ⥤ C)ᴹᵒᵖ :=
  fun F => F.unmop.Additive ∧ F.unmop.Linear k

/-- The additive `k`-linear endofunctors contain the identity and are closed under composition:
they form a full monoidal subcategory of `(C ⥤ C)ᴹᵒᵖ`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
scoped instance linearEndofunctors_isMonoidal : (linearEndofunctors k C).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (𝟭 C).Additive, inferInstanceAs ((𝟭 C).Linear k)⟩
  prop_tensor F G hF hG := by
    obtain ⟨_, _⟩ := hF
    obtain ⟨_, _⟩ := hG
    exact ⟨inferInstanceAs (G.unmop ⋙ F.unmop).Additive,
      inferInstanceAs ((G.unmop ⋙ F.unmop).Linear k)⟩

/-- The lift of a monoidal functor `F : M ⥤ D` through a full monoidal subcategory `P` of `D`
that holds its values is monoidal, with the structure isomorphisms of `F`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
@[implicit_reducible]
def liftMonoidal {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (P : ObjectProperty D)
    [P.IsMonoidal] (F : M ⥤ D) [F.Monoidal] (hF : ∀ V, P (F.obj V)) :
    (P.lift F hF).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso V W := P.isoMk (Functor.Monoidal.μIso F V W)
      μIso_hom_natural_left f V := by ext; simp
      μIso_hom_natural_right V f := by ext; simp
      associativity U V W := by ext; simp
      left_unitality V := by ext; simp
      right_unitality V := by ext; simp }

section liftMonoidal

variable {D : Type u₃} [Category.{v₃} D] [MonoidalCategory D] (P : ObjectProperty D)
  [P.IsMonoidal] (F : M ⥤ D) [F.Monoidal] (hF : ∀ V, P (F.obj V))

/-- The unit morphism of the lifted monoidal functor is that of `F`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem liftMonoidal_ε_hom :
    (letI := liftMonoidal P F hF; (Functor.LaxMonoidal.ε (P.lift F hF)).hom) =
      Functor.LaxMonoidal.ε F :=
  rfl

/-- The tensorator of the lifted monoidal functor is that of `F`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem liftMonoidal_μ_hom (V W : M) :
    (letI := liftMonoidal P F hF; (Functor.LaxMonoidal.μ (P.lift F hF) V W).hom) =
      Functor.LaxMonoidal.μ F V W :=
  rfl

/-- The inverse unit morphism of the lifted monoidal functor is that of `F`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem liftMonoidal_η_hom :
    (letI := liftMonoidal P F hF; (Functor.OplaxMonoidal.η (P.lift F hF)).hom) =
      Functor.OplaxMonoidal.η F :=
  rfl

/-- The inverse tensorator of the lifted monoidal functor is that of `F`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem liftMonoidal_δ_hom (V W : M) :
    (letI := liftMonoidal P F hF; (Functor.OplaxMonoidal.δ (P.lift F hF) V W).hom) =
      Functor.OplaxMonoidal.δ F V W :=
  rfl

/-- The inverse unit morphism of the inclusion of a full monoidal subcategory is the identity.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem ι_η_eq_id : Functor.OplaxMonoidal.η P.ι = 𝟙 _ :=
  rfl

end liftMonoidal

/-- Actions of `M` on `C` are the monoidal functors from `M` into the full monoidal subcategory
of `(C ⥤ C)ᴹᵒᵖ` on the additive `k`-linear endofunctors (DGNO's `End(C)`, its tensor product the
printed composition `F ∘ G`, Mathlib's `G ⋙ F`): an action goes to the lift of its functor
(`ObjectProperty.lift`), a monoidal functor `G` to the action `G ⋙ ι`. The `k`-linearity of the
action on morphisms is not part of this correspondence but the further property
`EndofunctorAction.IsLinear`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
def equivMonoidalFunctor :
    EndofunctorAction k M C ≃
      Σ G : M ⥤ (linearEndofunctors k C).FullSubcategory, G.Monoidal where
  toFun A := ⟨(linearEndofunctors k C).lift A.toFunctor (fun V => ⟨A.additive V, A.linear V⟩),
    liftMonoidal _ _ _⟩
  invFun G :=
    letI := G.2
    { toFunctor := G.1 ⋙ (linearEndofunctors k C).ι
      additive V := (G.1.obj V).property.1
      linear V := (G.1.obj V).property.2 }
  left_inv A := by
    cases A
    dsimp only
    congr 1
    ext <;> simp <;> first | rfl | (erw [ι_η_eq_id, Category.comp_id]; rfl)
  right_inv G := by
    obtain ⟨G, m⟩ := G
    dsimp only
    congr 1
    ext
    · refine (liftMonoidal_ε_hom _ _ _).trans ?_
      simp
      rfl
    · refine (liftMonoidal_μ_hom _ _ _ _ _).trans ?_
      simp
      rfl
    · refine (liftMonoidal_η_hom _ _ _).trans ?_
      simp [ι_η_eq_id]
      rfl
    · refine (liftMonoidal_δ_hom _ _ _ _ _).trans ?_
      simp
      rfl

/-- The correspondence sends an action to the lift of its functor `F : M ⥤ (C ⥤ C)ᴹᵒᵖ` into the
additive `k`-linear endofunctors (`ObjectProperty.lift`), and back by `ι`: `G ⋙ ι`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem equivMonoidalFunctor_fst_comp_ι (A : EndofunctorAction k M C) :
    (equivMonoidalFunctor A).1 ⋙ (linearEndofunctors k C).ι = A.toFunctor ∧
      (equivMonoidalFunctor.symm (equivMonoidalFunctor A)).toFunctor = A.toFunctor :=
  ⟨rfl, rfl⟩

/-- The inverse correspondence composes a monoidal functor `G` into the additive `k`-linear
endofunctors with the inclusion `ι` into `(C ⥤ C)ᴹᵒᵖ`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem equivMonoidalFunctor_symm_toFunctor
    (G : Σ G : M ⥤ (linearEndofunctors k C).FullSubcategory, G.Monoidal) :
    (equivMonoidalFunctor.symm G).toFunctor = G.1 ⋙ (linearEndofunctors k C).ι :=
  rfl

/-- The pointwise additive group structure on the morphisms of `Dᴹᵒᵖ`, carried from those of `D`
along `unmop`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
@[implicit_reducible]
def mopPreadditive (D : Type u₃) [Category.{v₃} D] [Preadditive D] : Preadditive Dᴹᵒᵖ where
  homGroup _ _ := Equiv.addCommGroup
    { toFun := Quiver.Hom.unmop, invFun := Quiver.Hom.mop, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  add_comp _ _ _ _ _ _ := Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ _ _ _)

attribute [local instance] mopPreadditive

/-- The pointwise `k`-module structure on the morphisms of `Dᴹᵒᵖ`, carried from those of `D`
along `unmop`.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
@[implicit_reducible]
def mopLinear (D : Type u₃) [Category.{v₃} D] [Preadditive D] [Linear k D] :
    Linear k Dᴹᵒᵖ where
  homModule _ _ := Equiv.module k
    { toFun := Quiver.Hom.unmop, invFun := Quiver.Hom.mop, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  smul_comp _ _ _ _ _ _ := Quiver.Hom.unmop_inj (Linear.smul_comp _ _ _ _ _ _)
  comp_smul _ _ _ _ _ _ := Quiver.Hom.unmop_inj (Linear.comp_smul _ _ _ _ _ _)

attribute [local instance] mopLinear

/-- `IsLinear` is additivity and `k`-linearity of `F : M ⥤ (C ⥤ C)ᴹᵒᵖ` for the pointwise
structure on the natural transformations of `C ⥤ C`, carried to `(C ⥤ C)ᴹᵒᵖ` along `unmop`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, Definition 4.1.
Catalogue: qt-def-monoidal-category-acting-on-a-category. -/
theorem isLinear_iff_additive_linear [Preadditive M] [Linear k M] (A : EndofunctorAction k M C) :
    A.IsLinear ↔ A.toFunctor.Additive ∧ A.toFunctor.Linear k := by
  constructor
  · intro hA
    have hadd : A.toFunctor.Additive := ⟨fun {V W} f g => by
      apply Quiver.Hom.unmop_inj
      ext X
      show _ = ((A.toFunctor.map f).unmop + (A.toFunctor.map g).unmop).app X
      rw [NatTrans.app_add]
      simpa only [one_smul] using hA (1 : k) f g X⟩
    refine ⟨hadd, ⟨fun {V W} f r => ?_⟩⟩
    apply Quiver.Hom.unmop_inj
    ext X
    show _ = (r • (A.toFunctor.map f).unmop).app X
    rw [NatTrans.app_smul]
    have h0 : (A.toFunctor.map (0 : V ⟶ W)).unmop.app X = 0 := by
      rw [Functor.map_zero]
      rfl
    have h := hA r f 0 X
    simpa only [add_zero, h0] using h
  · rintro ⟨h₁, h₂⟩ V W a f g X
    rw [h₁.map_add, h₂.map_smul]
    rfl

end MonoidalCategory.EndofunctorAction

end CategoryTheory
