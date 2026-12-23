import Canon.AlgebraicGeometry.RanSpace.Basic
import Canon.AlgebraicGeometry.RanSpace.Crystal.BaseChange
import Mathlib.CategoryTheory.Grothendieck

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Opposite MonoidalCategory

noncomputable section

namespace CategoryTheory

variable {J : Type u₁} [Category.{v₁} J] (F : J ⥤ Cat.{v₂, u₂})

/-- A lax section of `F : J ⥤ Cat` (an object of its lax limit): objects `c_j ∈ F(j)`
and maps `F(φ)(c_j) → c_{j'}`, unital and compatible with composition.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
structure LaxSection where
  /-- The object `c_j`. -/
  obj (j : J) : F.obj j
  /-- The map `F(φ)(c_j) → c_{j'}`. -/
  map {j j' : J} (φ : j ⟶ j') : (F.map φ).toFunctor.obj (obj j) ⟶ obj j'
  map_id (j : J) :
    map (𝟙 j) = eqToHom (by simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj])
  map_comp {j j' j'' : J} (φ : j ⟶ j') (ψ : j' ⟶ j'') :
    map (φ ≫ ψ) =
      eqToHom (by simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
        (F.map ψ).toFunctor.map (map φ) ≫ map ψ

variable {F} in
/-- A morphism of lax sections, maps `c_j → c'_j` commuting with the transitions.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
@[ext]
structure LaxSection.Hom (s s' : LaxSection F) where
  /-- The component at `j`. -/
  app (j : J) : s.obj j ⟶ s'.obj j
  naturality {j j' : J} (φ : j ⟶ j') :
    s.map φ ≫ app j' = (F.map φ).toFunctor.map (app j) ≫ s'.map φ

/-- The lax limit of `F`, the category of lax sections.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
instance instCategoryLaxSection : Category (LaxSection F) where
  Hom := LaxSection.Hom
  id s := ⟨fun _ => 𝟙 _, fun _ => by
    simp only [Category.comp_id, Functor.map_id, Category.id_comp]⟩
  comp f g := ⟨fun j => f.app j ≫ g.app j, fun φ => by
    rw [Functor.map_comp, Category.assoc, ← g.naturality, reassoc_of% f.naturality]⟩
  id_comp f := LaxSection.Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := LaxSection.Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := LaxSection.Hom.ext (funext fun _ => Category.assoc _ _ _)

variable {F} in
/-- Two lax sections with the same objects and the same transition maps are equal.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
theorem LaxSection.ext_of_heq {s s' : LaxSection F} (hobj : s.obj = s'.obj)
    (hmap : ∀ ⦃j j' : J⦄ (φ : j ⟶ j'), HEq (s.map φ) (s'.map φ)) : s = s' := by
  cases s; cases s'; cases hobj
  congr
  funext j j' φ
  exact eq_of_heq (hmap φ)

variable {F} in
/-- The transition maps of a lax section along equal arrows agree.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
theorem LaxSection.map_heq (s : LaxSection F) {j j' : J} {φ ψ : j ⟶ j'} (h : φ = ψ) :
    HEq (s.map φ) (s.map ψ) := by
  subst h; rfl

/-- Strict sections (the limit), all transition maps invertible.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
def LaxSection.isStrict : ObjectProperty (LaxSection F) :=
  fun s => ∀ ⦃j j' : J⦄ (φ : j ⟶ j'), IsIso (s.map φ)

/-- Restriction of lax sections along `G : I ⥤ J`, `c ↦ (i ↦ c_{G i})`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
def LaxSection.pullback {I : Type u} [Category.{v} I] (G : I ⥤ J) :
    LaxSection F ⥤ LaxSection (G ⋙ F) where
  obj s :=
    { obj i := s.obj (G.obj i)
      map φ := s.map (G.map φ)
      map_id i := by
        have key : ∀ (ψ : G.obj i ⟶ G.obj i) (h : ψ = 𝟙 _),
            s.map ψ = eqToHom (by
              subst h; simp only [Functor.map_id, Cat.Hom.id_toFunctor, Functor.id_obj]) := by
          intro ψ h; subst h; exact s.map_id _
        exact key _ (G.map_id i)
      map_comp {i i' i''} φ ψ := by
        have key : ∀ (χ : G.obj i ⟶ G.obj i'') (h : χ = G.map φ ≫ G.map ψ),
            s.map χ = eqToHom (by
                subst h; simp only [Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj]) ≫
              (F.map (G.map ψ)).toFunctor.map (s.map (G.map φ)) ≫ s.map (G.map ψ) := by
          intro χ h; subst h; exact s.map_comp _ _
        exact key _ (G.map_comp φ ψ) }
  map τ := ⟨fun i => τ.app (G.obj i), fun φ => τ.naturality (G.map φ)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end CategoryTheory

/-- `∫f : ∫Y₁ → ∫Y₂` preserves the arrows with invertible fibre.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
theorem ComplementaryLemmas.isIso_map_fiber {𝒜 : Type u} [Category.{v} 𝒜] {Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}
    (f : Y₁ ⟶ Y₂) {i j : Grothendieck Y₁} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    IsIso ((Grothendieck.map f).map φ).fiber := by
  exact ((Cat.Hom.toNatIso (eqToIso (f.naturality φ.base).symm)).app _ ≪≫
    (f.app _).toFunctor.mapIso (@asIso _ _ _ _ φ.fiber hφ)).isIso_hom

namespace AlgebraicGeometry

open ComplementaryLemmas ComplementaryLemmas.ModuleAction MonoidalLeftAction

variable {𝒜 : Type u} [Category.{v} 𝒜] (D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂})
  {Y Y₁ Y₂ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}

section Crystal

variable [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- A *crystal of categories* `C` on a categorical prestack `Y`. Each point `y ∈ Y(S)` has a
category `C(S, y)` on which `D-mod(S)` acts. An arrow `y₁ → y₂` of `Y(S)` gives a `D-mod(S)`-linear
functor `C(S, y₁) → C(S, y₂)`, which need not be an equivalence. For `f : S' → S` the category over
`S'` is the tensor product `C(S', f^*y) = D-mod(S') ⊗_{D-mod(S)} C(S, y)`. Both kinds of functors
are the `C(φ)` for arrows `φ` of the category `∫Y` of all pairs `(S, y)`.

The source has DG categories and composition up to coherent homotopy. Here the `C(S, y)` are
ordinary cocomplete categories, and `C` is a strict functor on `∫Y`. In place of `D-mod(S)` stands a
monoidal category `D(S)`, such as that of the left D-modules or the quasi-coherent sheaves on `S`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.1, C.2.10.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
structure CrystalOfCategories (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}) where
  /-- `(S, y) ↦ C(S, y)`. -/
  cat : Grothendieck Y ⥤ Cat.{v₂, u₂}
  /-- The `D-mod(S)`-module structure of `C(S, y)`: a monoidal left action of `D-mod(S)`. -/
  act (i : Grothendieck Y) : MonoidalLeftAction (D.obj i.base) (cat.obj i)
  /-- `φ^! M · C(φ)(c) ≅ C(φ)(M · c)`. -/
  actMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    (D.map φ.base).toFunctor.prod (cat.map φ).toFunctor ⋙ leftActionFunctor (act j) ≅
      leftActionFunctor (act i) ⋙ (cat.map φ).toFunctor
  /-- `C(S, y)` has colimits, and the action preserves them in each variable. -/
  isCocomplete (i : Grothendieck Y) : IsCocomplete (act i)
  /-- `C(φ)` preserves colimits, and `actMap φ` respects the unit and tensor product of
  `D-mod(S)`. -/
  isLinear {i j : Grothendieck Y} (φ : i ⟶ j) :
    IsLinear (D.map φ.base).toFunctor (act i) (act j) (cat.map φ).toFunctor (actMap φ)
  /-- `actMap (φ ≫ ψ)` is composed of `actMap ψ` and `actMap φ`. -/
  actMap_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) (M : D.obj i.base) (c : cat.obj i) :
    (lineator (actMap (φ ≫ ψ)) M c).hom = eqToHom (by
        rw [cat.map_comp, Grothendieck.comp_base, D.map_comp]; rfl) ≫
      (lineator (actMap ψ) ((D.map φ.base).toFunctor.obj M) ((cat.map φ).toFunctor.obj c)).hom ≫
        (cat.map ψ).toFunctor.map (lineator (actMap φ) M c).hom ≫ eqToHom (by
          rw [cat.map_comp]; rfl)
  /-- `C(S', f^*y)` is the base change of `C(S, y)` along `f^! : D-mod(S) → D-mod(S')`. -/
  isBaseChange {i j : Grothendieck Y} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    IsBaseChange (D.map φ.base).toFunctor (act i) (act j) (cat.map φ).toFunctor (actMap φ)

variable {D} in
/-- A functor `C → C'` of crystals of categories: `D-mod(S)`-linear functors
`C(S, y) → C'(S, y)` that commute with the transitions `C(φ)` and `C'(φ)` up to given isomorphisms,
compatible with the composition of arrows of `∫Y` and with the actions.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.6.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
structure CrystalOfCategories.Hom (C C' : CrystalOfCategories D Y) where
  /-- The functor `C(S, y) → C'(S, y)`. -/
  app (i : Grothendieck Y) : C.cat.obj i ⥤ C'.cat.obj i
  /-- The functor commutes with the actions of `D-mod(S)`. -/
  appAct (i : Grothendieck Y) :
    (𝟭 (D.obj i.base)).prod (app i) ⋙ leftActionFunctor (C'.act i) ≅
      leftActionFunctor (C.act i) ⋙ app i
  /-- The functors commute with the transitions. -/
  nat {i j : Grothendieck Y} (φ : i ⟶ j) :
    (C.cat.map φ).toFunctor ⋙ app j ≅ app i ⋙ (C'.cat.map φ).toFunctor
  isLinear (i : Grothendieck Y) :
    IsLinear (𝟭 (D.obj i.base)) (C.act i) (C'.act i) (app i) (appAct i)
  nat_comp {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) (c : C.cat.obj i) :
    (nat (φ ≫ ψ)).hom.app c = eqToHom (by rw [C.cat.map_comp]; rfl) ≫
      (nat ψ).hom.app ((C.cat.map φ).toFunctor.obj c) ≫
        (C'.cat.map ψ).toFunctor.map ((nat φ).hom.app c) ≫ eqToHom (by rw [C'.cat.map_comp]; rfl)
  isLinearMap {i j : Grothendieck Y} (φ : i ⟶ j) :
    IsLinearMap (G := (D.map φ.base).toFunctor) (compLineator (C.actMap φ) (appAct j))
      (compLineator (appAct i) (C'.actMap φ)) (nat φ).hom

variable {D} in
/-- Functors of crystals with the same components are equal.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.Hom.ext_of_heq {C C' : CrystalOfCategories D Y} {τ τ' : Hom C C'}
    (happ : τ.app = τ'.app) (hact : ∀ i, HEq (τ.appAct i) (τ'.appAct i))
    (hnat : ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j), HEq (τ.nat φ) (τ'.nat φ)) : τ = τ' := by
  obtain ⟨app, appAct, nat, _, _, _⟩ := τ
  obtain ⟨app', appAct', nat', _, _, _⟩ := τ'
  cases happ
  obtain rfl : appAct = appAct' := funext fun i => eq_of_heq (hact i)
  congr
  funext i j φ
  exact eq_of_heq (hnat φ)

/-- Identities and composition of functors of crystals.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
instance instCategoryStructCrystalOfCategories : CategoryStruct (CrystalOfCategories D Y) where
  Hom := CrystalOfCategories.Hom
  id C :=
    { app i := 𝟭 _
      appAct i := Iso.refl _
      nat φ := Iso.refl _
      isLinear i := isLinear_id (C.act i)
      nat_comp φ ψ c := by
        change 𝟙 _ = eqToHom _ ≫ 𝟙 _ ≫ (C.cat.map ψ).toFunctor.map (𝟙 _) ≫ eqToHom _
        rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, eqToHom_trans,
          eqToHom_refl]
      isLinearMap {i j} φ M c := by
        let _ := C.act i
        let _ := C.act j
        change (D.map φ.base).toFunctor.obj M ⊴ₗ 𝟙 _ ≫ (lineator (C.actMap φ) M c).hom ≫
            (C.cat.map φ).toFunctor.map (𝟙 _) = (𝟙 _ ≫ (lineator (C.actMap φ) M c).hom) ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id, actionHomRight_id, Category.comp_id, Category.comp_id] }
  comp {C C' C''} f g :=
    { app i := f.app i ⋙ g.app i
      appAct i := compLineator (G := 𝟭 _) (G' := 𝟭 _) (f.appAct i) (g.appAct i)
      nat {i j} φ := Functor.isoWhiskerRight (f.nat φ) (g.app j) ≪≫
        Functor.isoWhiskerLeft (f.app i) (g.nat φ)
      isLinear i := (f.isLinear i).comp (g.isLinear i)
      nat_comp {i j k} φ ψ c := by
        have h1 : (g.app k).map ((C'.cat.map ψ).toFunctor.map ((f.nat φ).hom.app c)) ≫
            (g.nat ψ).hom.app ((C'.cat.map φ).toFunctor.obj ((f.app i).obj c)) =
          (g.nat ψ).hom.app ((f.app j).obj ((C.cat.map φ).toFunctor.obj c)) ≫
            (C''.cat.map ψ).toFunctor.map ((g.app j).map ((f.nat φ).hom.app c)) :=
          (g.nat ψ).hom.naturality ((f.nat φ).hom.app c)
        change (g.app k).map ((f.nat (φ ≫ ψ)).hom.app c) ≫
            (g.nat (φ ≫ ψ)).hom.app ((f.app i).obj c) =
          eqToHom _ ≫ ((g.app k).map ((f.nat ψ).hom.app ((C.cat.map φ).toFunctor.obj c)) ≫
            (g.nat ψ).hom.app ((f.app j).obj ((C.cat.map φ).toFunctor.obj c))) ≫
              (C''.cat.map ψ).toFunctor.map ((g.app j).map ((f.nat φ).hom.app c) ≫
                (g.nat φ).hom.app ((f.app i).obj c)) ≫ eqToHom _
        rw [f.nat_comp, g.nat_comp]
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, reassoc_of% h1]
      isLinearMap {i j} φ M c := by
        let _ := C.act i
        let _ := C'.act i
        let _ := C'.act j
        let _ := C''.act i
        let _ := C''.act j
        let N := (D.map φ.base).toFunctor.obj M
        let c₁ := (C.cat.map φ).toFunctor.obj c
        have hf : N ⊴ₗ (f.nat φ).hom.app c ≫ (lineator (C'.actMap φ) M ((f.app i).obj c)).hom ≫
            (C'.cat.map φ).toFunctor.map (lineator (f.appAct i) M c).hom =
          ((lineator (f.appAct j) N c₁).hom ≫ (f.app j).map (lineator (C.actMap φ) M c).hom) ≫
            (f.nat φ).hom.app (M ⊙ₗ c) := f.isLinearMap φ M c
        have hg : N ⊴ₗ (g.nat φ).hom.app ((f.app i).obj c) ≫
            (lineator (C''.actMap φ) M ((g.app i).obj ((f.app i).obj c))).hom ≫
              (C''.cat.map φ).toFunctor.map (lineator (g.appAct i) M ((f.app i).obj c)).hom =
          ((lineator (g.appAct j) N ((C'.cat.map φ).toFunctor.obj ((f.app i).obj c))).hom ≫
            (g.app j).map (lineator (C'.actMap φ) M ((f.app i).obj c)).hom) ≫
              (g.nat φ).hom.app (M ⊙ₗ (f.app i).obj c) := g.isLinearMap φ M ((f.app i).obj c)
        have h1 : N ⊴ₗ (g.app j).map ((f.nat φ).hom.app c) ≫
            (lineator (g.appAct j) N ((C'.cat.map φ).toFunctor.obj ((f.app i).obj c))).hom =
          (lineator (g.appAct j) N ((f.app j).obj c₁)).hom ≫
            (g.app j).map (N ⊴ₗ (f.nat φ).hom.app c) := lineator_naturality_right (g.appAct j) _ _
        have h2 : (g.app j).map ((C'.cat.map φ).toFunctor.map (lineator (f.appAct i) M c).hom) ≫
            (g.nat φ).hom.app ((f.app i).obj (M ⊙ₗ c)) =
          (g.nat φ).hom.app (M ⊙ₗ (f.app i).obj c) ≫
            (C''.cat.map φ).toFunctor.map ((g.app i).map (lineator (f.appAct i) M c).hom) :=
          (g.nat φ).hom.naturality _
        have h3 := congrArg (g.app j).map hf
        change N ⊴ₗ ((g.app j).map ((f.nat φ).hom.app c) ≫ (g.nat φ).hom.app ((f.app i).obj c)) ≫
            (lineator (C''.actMap φ) M ((g.app i).obj ((f.app i).obj c))).hom ≫
              (C''.cat.map φ).toFunctor.map ((lineator (g.appAct i) M ((f.app i).obj c)).hom ≫
                (g.app i).map (lineator (f.appAct i) M c).hom) =
          (((lineator (g.appAct j) N ((f.app j).obj c₁)).hom ≫
            (g.app j).map (lineator (f.appAct j) N c₁).hom) ≫
              (g.app j).map ((f.app j).map (lineator (C.actMap φ) M c).hom)) ≫
            (g.app j).map ((f.nat φ).hom.app (M ⊙ₗ c)) ≫ (g.nat φ).hom.app ((f.app i).obj (M ⊙ₗ c))
        rw [actionHomRight_comp, Functor.map_comp, Category.assoc, reassoc_of% hg, ← h2,
          reassoc_of% h1]
        simp only [Functor.map_comp, Category.assoc] at h3 ⊢
        rw [reassoc_of% h3] }

/-- The category `CrystCat(Y)` of crystals of categories and (strict) functors between
them. The source's transformations between such functors, which make it a 2-category, are left out.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
instance instCategoryCrystalOfCategories : Category (CrystalOfCategories D Y) where
  id_comp {C C'} f := CrystalOfCategories.Hom.ext_of_heq rfl
    (fun i => heq_of_eq (Iso.ext (NatTrans.ext (funext fun X =>
      (congrArg ((f.appAct i).hom.app X ≫ ·) ((f.app i).map_id _)).trans (Category.comp_id _)))))
    fun i j φ => heq_of_eq (Iso.ext (NatTrans.ext (funext fun c => by
      change (f.app j).map (𝟙 _) ≫ (f.nat φ).hom.app c = _
      rw [CategoryTheory.Functor.map_id, Category.id_comp])))
  comp_id f := CrystalOfCategories.Hom.ext_of_heq rfl
    (fun _ => heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ => Category.id_comp _))))
    fun _ _ _ => heq_of_eq (Iso.ext (NatTrans.ext (funext fun _ => Category.comp_id _)))
  assoc {_ _ _ _} f g h := CrystalOfCategories.Hom.ext_of_heq rfl
    (fun i => heq_of_eq (Iso.ext (NatTrans.ext (funext fun X => by
      change (h.appAct i).hom.app (X.1, (g.app i).obj ((f.app i).obj X.2)) ≫ (h.app i).map
        ((g.appAct i).hom.app (X.1, (f.app i).obj X.2) ≫ (g.app i).map ((f.appAct i).hom.app X)) =
        ((h.appAct i).hom.app (X.1, (g.app i).obj ((f.app i).obj X.2)) ≫ (h.app i).map
          ((g.appAct i).hom.app (X.1, (f.app i).obj X.2))) ≫
            (h.app i).map ((g.app i).map ((f.appAct i).hom.app X))
      rw [Functor.map_comp, Category.assoc]))))
    fun i j φ => heq_of_eq (Iso.ext (NatTrans.ext (funext fun c => by
      change (h.app j).map ((g.app j).map ((f.nat φ).hom.app c) ≫
        (g.nat φ).hom.app ((f.app i).obj c)) ≫ (h.nat φ).hom.app ((g.app i).obj ((f.app i).obj c)) =
        (h.app j).map ((g.app j).map ((f.nat φ).hom.app c)) ≫
          (h.app j).map ((g.nat φ).hom.app ((f.app i).obj c)) ≫
            (h.nat φ).hom.app ((g.app i).obj ((f.app i).obj c))
      rw [Functor.map_comp, Category.assoc])))

variable {D} in
/-- Two crystals with the same categories, actions and linearity isomorphisms are equal.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.ext_of_heq {C C' : CrystalOfCategories D Y} (hcat : C.cat = C'.cat)
    (hact : ∀ i, HEq (C.act i) (C'.act i))
    (hactMap : ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j), HEq (C.actMap φ) (C'.actMap φ)) :
    C = C' := by
  obtain ⟨cat, act, actMap, _, _, _, _⟩ := C
  obtain ⟨cat', act', actMap', _, _, _, _⟩ := C'
  cases hcat
  obtain rfl : act = act' := funext fun i => eq_of_heq (hact i)
  congr
  funext i j φ
  exact eq_of_heq (hactMap φ)

variable {D} in
/-- The linearity isomorphisms of a crystal along equal arrows agree.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.actMap_heq (C : CrystalOfCategories D Y) {i j : Grothendieck Y}
    {φ ψ : i ⟶ j} (h : φ = ψ) : HEq (C.actMap φ) (C.actMap ψ) := by
  subst h; rfl

variable {D} in
/-- The isomorphisms by which a functor of crystals commutes with the transitions along
equal arrows agree.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.Hom.nat_heq {C C' : CrystalOfCategories D Y} (τ : C ⟶ C')
    {i j : Grothendieck Y} {φ ψ : i ⟶ j} (h : φ = ψ) : HEq (τ.nat φ) (τ.nat ψ) := by
  subst h; rfl

variable {D} in
/-- Functors of crystals between equal crystals with the same components are equal.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.Hom.hext {C₁ C₁' C₂ C₂' : CrystalOfCategories D Y}
    (h : C₁ = C₂) (h' : C₁' = C₂') (τ₁ : C₁ ⟶ C₁') (τ₂ : C₂ ⟶ C₂')
    (happ : ∀ i, HEq (τ₁.app i) (τ₂.app i)) (hact : ∀ i, HEq (τ₁.appAct i) (τ₂.appAct i))
    (hnat : ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j), HEq (τ₁.nat φ) (τ₂.nat φ)) : HEq τ₁ τ₂ := by
  subst h h'
  exact heq_of_eq (ext_of_heq (funext fun i => eq_of_heq (happ i)) hact hnat)

variable {D} in
/-- `actMap` along an arrow `χ` equal to a composite.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.actMap_eq (C : CrystalOfCategories D Y) {i j k : Grothendieck Y}
    (φ : i ⟶ j) (ψ : j ⟶ k) (χ : i ⟶ k) (h : χ = φ ≫ ψ) (M : D.obj i.base) (c : C.cat.obj i) :
    (lineator (C.actMap χ) M c).hom = eqToHom (by
        rw [h, C.cat.map_comp, Grothendieck.comp_base, D.map_comp]; rfl) ≫
      (lineator (C.actMap ψ) ((D.map φ.base).toFunctor.obj M)
        ((C.cat.map φ).toFunctor.obj c)).hom ≫
          (C.cat.map ψ).toFunctor.map (lineator (C.actMap φ) M c).hom ≫ eqToHom (by
            rw [h, C.cat.map_comp]; rfl) := by
  subst h
  exact C.actMap_comp φ ψ M c

variable {D} in
/-- `nat` along an arrow `χ` equal to a composite.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
theorem CrystalOfCategories.Hom.nat_eq {C C' : CrystalOfCategories D Y} (τ : Hom C C')
    {i j k : Grothendieck Y} (φ : i ⟶ j) (ψ : j ⟶ k) (χ : i ⟶ k) (h : χ = φ ≫ ψ)
    (c : C.cat.obj i) :
    (τ.nat χ).hom.app c = eqToHom (by rw [h, C.cat.map_comp]; rfl) ≫
      (τ.nat ψ).hom.app ((C.cat.map φ).toFunctor.obj c) ≫
        (C'.cat.map ψ).toFunctor.map ((τ.nat φ).hom.app c) ≫
          eqToHom (by rw [h, C'.cat.map_comp]; rfl) := by
  subst h
  exact τ.nat_comp φ ψ c

/-- The unit crystal `D_Y`: `C(S, y) = D-mod(S)`, acting on itself by the tensor product, the
transitions the `!`-pullbacks, linear by their monoidal structure.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.10.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
def CrystalOfCategories.unit [IsCocompletePresheaf D] (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}) :
    CrystalOfCategories D Y where
  cat := Grothendieck.forget Y ⋙ D
  act i := selfLeftAction (D.obj i.base)
  actMap φ := unitLineator (D.map φ.base).toFunctor
  isCocomplete i := IsCocompletePresheaf.isCocomplete i.base
  isLinear φ := isLinear_unitLineator _ (IsCocompletePresheaf.preservesColimits φ.base)
  actMap_comp φ ψ M c := IsCocompletePresheaf.μ_comp φ.base ψ.base M c
  isBaseChange {_ j} φ _ := isBaseChange_unitLineator (D.map φ.base).toFunctor
    (IsCocompletePresheaf.preservesColimits φ.base) (IsCocompletePresheaf.isCocomplete j.base)

/-- The pullback `f^* : CrystCat(Y₂) → CrystCat(Y₁)` along `f : Y₁ → Y₂`:
`(f^* C)(S, y) = C(S, f(y))` with the same `D-mod(S)`-action.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.17, unnumbered.
Catalogue: rt-con-pullback-crystals-categories-along-map-categorical-prestacks. -/
def CrystalOfCategories.pullback (f : Y₁ ⟶ Y₂) :
    CrystalOfCategories D Y₂ ⥤ CrystalOfCategories D Y₁ where
  obj C :=
    { cat := Grothendieck.map f ⋙ C.cat
      act i := C.act ((Grothendieck.map f).obj i)
      actMap φ := C.actMap ((Grothendieck.map f).map φ)
      isCocomplete i := C.isCocomplete ((Grothendieck.map f).obj i)
      isLinear φ := C.isLinear ((Grothendieck.map f).map φ)
      actMap_comp φ ψ M c := C.actMap_eq _ _ _ ((Grothendieck.map f).map_comp φ ψ) M c
      isBaseChange φ hφ := C.isBaseChange ((Grothendieck.map f).map φ) (isIso_map_fiber f φ hφ) }
  map τ :=
    { app i := τ.app ((Grothendieck.map f).obj i)
      appAct i := τ.appAct ((Grothendieck.map f).obj i)
      nat φ := τ.nat ((Grothendieck.map f).map φ)
      isLinear i := τ.isLinear ((Grothendieck.map f).obj i)
      nat_comp φ ψ c := τ.nat_eq _ _ _ ((Grothendieck.map f).map_comp φ ψ) c
      isLinearMap φ := τ.isLinearMap ((Grothendieck.map f).map φ) }
  map_id _ := rfl
  map_comp _ _ := rfl

end Crystal

/-- `(∫ 𝟙)(φ) = φ` on arrows of `∫Y`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
theorem grothendieckMap_id_map {i j : Grothendieck Y} (φ : i ⟶ j) :
    (Grothendieck.map (𝟙 Y)).map φ = φ := by
  rw [Functor.congr_hom (Grothendieck.map_id_eq (F := Y)) φ]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- `(∫ (f ≫ g))(φ) = (∫ g)((∫ f)(φ))` on arrows of `∫Y₁`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
theorem grothendieckMap_comp_map {Y₃ : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃)
    {i j : Grothendieck Y₁} (φ : i ⟶ j) :
    (Grothendieck.map (f ≫ g)).map φ = (Grothendieck.map g).map ((Grothendieck.map f).map φ) := by
  rw [Functor.congr_hom (Grothendieck.map_comp_eq f g) φ]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable (F : Grothendieck Y ⥤ Cat.{v₂, u₂})

/-- The lax sections strict along pure pullbacks (arrows of `∫Y` with invertible fibre).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
def laxSections : ObjectProperty (LaxSection F) :=
  fun s => ∀ ⦃i j : Grothendieck Y⦄ (φ : i ⟶ j), IsIso φ.fiber → IsIso (s.map φ)

/-- `Γ_lax(Y, C)` for `C(−) = F`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
abbrev LaxGlobalSections : Type _ := (laxSections F).FullSubcategory

/-- `Γ_strict(Y, C)` for `C(−) = F`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
abbrev StrictGlobalSections : Type _ := (LaxSection.isStrict F).FullSubcategory

/-- `f^! : Γ_lax(Y₂, C) → Γ_lax(Y₁, f^* C)`, `(f^! c)_{(S, y)} = c_{(S, f(y))}` (C.7).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
def LaxGlobalSections.pullback (f : Y₁ ⟶ Y₂) (F : Grothendieck Y₂ ⥤ Cat.{v₂, u₂}) :
    LaxGlobalSections F ⥤ LaxGlobalSections (Grothendieck.map f ⋙ F) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LaxSection.pullback F (Grothendieck.map f))
    fun s _ _ φ hφ => s.property ((Grothendieck.map f).map φ) (isIso_map_fiber f φ hφ)

/-- `f^! : Γ_strict(Y₂, C) → Γ_strict(Y₁, f^* C)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.2.18.
Catalogue: rt-con-pullback-functor-global-sections-crystal-categories. -/
def StrictGlobalSections.pullback (f : Y₁ ⟶ Y₂) (F : Grothendieck Y₂ ⥤ Cat.{v₂, u₂}) :
    StrictGlobalSections F ⥤ StrictGlobalSections (Grothendieck.map f ⋙ F) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ LaxSection.pullback F (Grothendieck.map f))
    fun s _ _ φ => s.property ((Grothendieck.map f).map φ)

/-- `D-mod(Y)`: an object is a family of `F_{S,y} ∈ D-mod(S)` for `y ∈ Y(S)`, with a map
`F_{S,y₁} → F_{S,y₂}`, which need not be invertible, for every arrow `y₁ → y₂` of `Y(S)` and an
isomorphism `f^! F_{S,y} ≅ F_{S',f^*y}` for every `f : S' → S`. So `D-mod(Y) = Γ_lax(Y, D)`; the
families all of whose maps are invertible are `D-mod(Y)_strict = Γ_strict(Y, D)`.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.1.9.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
abbrev DMod (Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}) : Type _ := LaxGlobalSections (Grothendieck.forget Y ⋙ D)

/-- Morphisms of sections (in a full subcategory `P` of lax sections) between equal
sections with the same components are equal.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
theorem LaxSection.hom_hext {P : ObjectProperty (LaxSection F)}
    {s₁ s₁' s₂ s₂' : P.FullSubcategory} (h : s₁ = s₂) (h' : s₁' = s₂') (τ₁ : s₁ ⟶ s₁')
    (τ₂ : s₂ ⟶ s₂')
    (happ : ∀ i, HEq (τ₁.hom.app i) (τ₂.hom.app i)) : HEq τ₁ τ₂ := by
  subst h h'
  exact heq_of_eq (ObjectProperty.hom_ext _
    (LaxSection.Hom.ext (funext fun i => eq_of_heq (happ i))))

/-- `D-mod(−)` on `CatPreStk`, `Y ↦ D-mod(Y)`, `f ↦ f^!`, a strict functor.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
def dmodFunctor : (𝒜ᵒᵖ ⥤ Cat.{v₁, u₁})ᵒᵖ ⥤ Cat where
  obj Y := Cat.of (DMod D Y.unop)
  map f := (LaxGlobalSections.pullback f.unop (Grothendieck.forget _ ⋙ D)).toCatHom
  map_id Y := Cat.ext <| by
    have hobj : ∀ s : DMod D Y.unop,
        (LaxGlobalSections.pullback (𝟙 Y.unop) (Grothendieck.forget Y.unop ⋙ D)).obj s = s :=
      fun s => ObjectProperty.FullSubcategory.ext <| LaxSection.ext_of_heq
        (F := Grothendieck.forget Y.unop ⋙ D)
        (s := ((LaxGlobalSections.pullback (𝟙 Y.unop) (Grothendieck.forget Y.unop ⋙ D)).obj
          s).obj)
        (s' := s.obj) rfl fun _ _ φ => (s.obj.map_heq (grothendieckMap_id_map φ) :)
    exact Functor.hext hobj fun s s' τ =>
      LaxSection.hom_hext (F := Grothendieck.forget Y.unop ⋙ D) (hobj s) (hobj s') _ τ
        fun _ => HEq.rfl
  map_comp {Y₃ Y₂ Y₁} g f := Cat.ext <| by
    have hobj : ∀ s : DMod D Y₃.unop,
        (LaxGlobalSections.pullback (f.unop ≫ g.unop) (Grothendieck.forget Y₃.unop ⋙ D)).obj s =
          (LaxGlobalSections.pullback f.unop (Grothendieck.forget Y₂.unop ⋙ D)).obj
            ((LaxGlobalSections.pullback g.unop (Grothendieck.forget Y₃.unop ⋙ D)).obj s) :=
      fun s => ObjectProperty.FullSubcategory.ext <| LaxSection.ext_of_heq
        (F := Grothendieck.forget Y₁.unop ⋙ D)
        (s := ((LaxGlobalSections.pullback (f.unop ≫ g.unop)
          (Grothendieck.forget Y₃.unop ⋙ D)).obj s).obj)
        (s' := ((LaxGlobalSections.pullback f.unop (Grothendieck.forget Y₂.unop ⋙ D)).obj
          ((LaxGlobalSections.pullback g.unop (Grothendieck.forget Y₃.unop ⋙ D)).obj s)).obj)
        rfl fun _ _ φ => (s.obj.map_heq (grothendieckMap_comp_map f.unop g.unop φ) :)
    exact Functor.hext hobj fun s s' τ =>
      LaxSection.hom_hext (F := Grothendieck.forget Y₁.unop ⋙ D) (hobj s) (hobj s') _ _
        fun _ => HEq.rfl

section Crystal

variable [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
  [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- `CrystCat(−)` on `CatPreStk`, `Y ↦ CrystCat(Y)`, `f ↦ f^*`, a strict functor.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §C.4.5.
Catalogue: rt-def-d-mod-crystcat-functors-pseudo-proper-categorical-prestacks. -/
def crystCatFunctor : (𝒜ᵒᵖ ⥤ Cat.{v₁, u₁})ᵒᵖ ⥤ Cat where
  obj Y := Cat.of (CrystalOfCategories D Y.unop)
  map f := (CrystalOfCategories.pullback D f.unop).toCatHom
  map_id Y := Cat.ext <| by
    have hobj : ∀ C : CrystalOfCategories D Y.unop,
        (CrystalOfCategories.pullback D (𝟙 Y.unop)).obj C = C :=
      fun C => CrystalOfCategories.ext_of_heq
        (C := (CrystalOfCategories.pullback D (𝟙 Y.unop)).obj C) (C' := C)
        (by change Grothendieck.map (𝟙 Y.unop) ⋙ C.cat = C.cat
            rw [Grothendieck.map_id_eq, Functor.id_comp])
        (fun _ => HEq.rfl) fun _ _ φ => (C.actMap_heq (grothendieckMap_id_map φ) :)
    exact Functor.hext hobj fun C C' τ =>
      CrystalOfCategories.Hom.hext (hobj C) (hobj C') _ τ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
        fun _ _ φ => τ.nat_heq (grothendieckMap_id_map φ)
  map_comp {Y₃ Y₂ Y₁} g f := Cat.ext <| by
    have hobj : ∀ C : CrystalOfCategories D Y₃.unop,
        (CrystalOfCategories.pullback D (f.unop ≫ g.unop)).obj C =
          (CrystalOfCategories.pullback D f.unop).obj
            ((CrystalOfCategories.pullback D g.unop).obj C) :=
      fun C => CrystalOfCategories.ext_of_heq
        (C := (CrystalOfCategories.pullback D (f.unop ≫ g.unop)).obj C)
        (C' := (CrystalOfCategories.pullback D f.unop).obj
          ((CrystalOfCategories.pullback D g.unop).obj C))
        (by change Grothendieck.map (f.unop ≫ g.unop) ⋙ C.cat =
              Grothendieck.map f.unop ⋙ Grothendieck.map g.unop ⋙ C.cat
            rw [Grothendieck.map_comp_eq, Functor.assoc])
        (fun _ => HEq.rfl) fun _ _ φ => (C.actMap_heq (grothendieckMap_comp_map f.unop g.unop φ) :)
    exact Functor.hext hobj fun C C' τ =>
      CrystalOfCategories.Hom.hext (hobj C) (hobj C') _ _ (fun _ => HEq.rfl) (fun _ => HEq.rfl)
        fun _ _ φ => τ.nat_heq (grothendieckMap_comp_map f.unop g.unop φ)

end Crystal

/-- `F_x = F∫ ∘ x_! : C^loc_x → C^glob`, `x_!` the `!`-pushforward, left adjoint of the
restriction `x^! : C^loc_Ran → C^loc_x`, and `F∫ : C^loc_Ran → C^glob` the integrated functor.
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §11.1.6.
Catalogue: rt-con-fiber-functor-f-x-point-x-ran. -/
def fiberFunctor {𝒞x 𝒞 𝒢 : Type*} [Category 𝒞x] [Category 𝒞] [Category 𝒢] (xShriek : 𝒞 ⥤ 𝒞x)
    [xShriek.IsRightAdjoint] (integrated : 𝒞 ⥤ 𝒢) : 𝒞x ⥤ 𝒢 :=
  xShriek.leftAdjoint ⋙ integrated

/-- `C^loc_x = Γ_lax(pt, x^* C^loc)` and `F_x`, for `x : pt → Ran` (any `x : Z → Y`: `F∫_Z`).
See more: Gaitsgory et al., Proof of GLC II: Kac–Moody localization and the FLE, §11.1.6.
Catalogue: rt-con-fiber-functor-f-x-point-x-ran. -/
def CrystalOfCategories.fiberFunctorAt [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)]
    [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal] {𝒱 : Type*} [Category 𝒱]
    {Z : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}} (x : Z ⟶ Y)
    (C : CrystalOfCategories D Y) [(LaxGlobalSections.pullback x C.cat).IsRightAdjoint]
    (integrated : LaxGlobalSections C.cat ⥤ 𝒱) :
    LaxGlobalSections (Grothendieck.map x ⋙ C.cat) ⥤ 𝒱 :=
  (LaxGlobalSections.pullback x C.cat).leftAdjoint ⋙ integrated

end AlgebraicGeometry

namespace AlgebraicGeometry.Prestack

variable {X B : Scheme.{u}}

/-- `pr_small : Ran⊆ → Ran`, `(x₁ ⊆ x₂) ↦ x₁` (source of the arrow of `Ran^untl`).
See more: Gaitsgory et al., Proof of GLC IV: ambidexterity, §B.3.2, unnumbered.
Catalogue: rt-con-prestack-ran-nested-pairs-ran-points-source-target-maps. -/
def ranSubsetSmall (p : X ⟶ B) : (ranSubset p).toFunctor ⟶ ran p :=
  (ranSubset p).ι ≫ CartesianMonoidalCategory.fst _ _

/-- `pr_big : Ran⊆ → Ran`, `(x₁ ⊆ x₂) ↦ x₂` (target of the arrow of `Ran^untl`).
See more: Gaitsgory et al., Proof of GLC IV: ambidexterity, §B.3.2, unnumbered.
Catalogue: rt-con-prestack-ran-nested-pairs-ran-points-source-target-maps. -/
def ranSubsetBig (p : X ⟶ B) : (ranSubset p).toFunctor ⟶ ran p :=
  (ranSubset p).ι ≫ CartesianMonoidalCategory.snd _ _

end AlgebraicGeometry.Prestack
