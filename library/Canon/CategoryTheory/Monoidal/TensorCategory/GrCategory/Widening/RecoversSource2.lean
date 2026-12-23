import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory.Sanity

namespace GrCategorySanity
open CategoryTheory MonoidalCategory groupCohomology

section FrenkelForm

variable {G : Type} [Group G] {C : Type} [Category C]

/-- The functor `F_g : C ⥤ C` underlying the autoequivalence `T_g` of an action.

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
abbrev actionFunctor (T : CategoryAction G C) (g : G) : C ⥤ C :=
  MonoidalOpposite.unmop (T.functor.obj ⟨g⟩).of.obj

/-- The natural transformation of functors `C ⥤ C` underlying a morphism of `Aut(C)`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
abbrev autNatTrans {X Y : Autoequivalences C} (f : X ⟶ Y) :
    MonoidalOpposite.unmop X.of.obj ⟶ MonoidalOpposite.unmop Y.of.obj :=
  f.iso.hom.hom.unmop

/-- Frenkel's `i_{g,h} : F_{gh} ≅ F_g ∘ F_h`, read off an action: the inverse of `γ_{g,h}`, in
Frenkel's direction (from `F_{gh}` to the composite, which applies `F_h` first).

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
def frenkelIso (T : CategoryAction G C) (g h : G) :
    actionFunctor T (g * h) ≅ actionFunctor T h ⋙ actionFunctor T g :=
  Iso.unmop (C := C ⥤ C)
    ((ObjectProperty.ι _).mapIso (Functor.Monoidal.μIso T.functor ⟨g⟩ ⟨h⟩).symm.hom.iso)

/-- `F_1 ≅ 𝟭`, read off an action (an isomorphism, not Frenkel's equality `F_1 = 𝟭`).

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
def frenkelUnitIso (T : CategoryAction G C) : actionFunctor T 1 ≅ 𝟭 C :=
  Iso.unmop (C := C ⥤ C)
    ((ObjectProperty.ι _).mapIso (Functor.Monoidal.εIso T.functor).symm.hom.iso)

/-- `autNatTrans` sends composition in `Aut(C)` to vertical composition.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
theorem autNatTrans_comp {X Y Z : Autoequivalences C} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    autNatTrans (f ≫ f') = autNatTrans f ≫ autNatTrans f' := rfl

omit [Group G] in
/-- A functor `Cat(G) ⥤ Aut(C)` sends the identification `X = Y` in `Cat(G)` to the
identification of the functors.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
theorem autNatTrans_map_eqToHom (Φ : Discrete G ⥤ Autoequivalences C) {X Y : Discrete G}
    (p : X = Y) : autNatTrans (Φ.map (eqToHom p)) = eqToHom (by rw [p]) := by
  subst p
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  rfl

/-- Under the source's hypotheses (a group `G` acting on a category `C`), the isomorphisms
`i_{g,h} = frenkelIso T g h` of a `CategoryAction` satisfy Frenkel's condition
`i_{h,k} i_{g,hk} = i_{g,h} i_{gh,k}` as maps `F_{ghk} → F_g ∘ F_h ∘ F_k`, at every object `c`
(the identification `F_{g(hk)} = F_{(gh)k}` written out).
See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
theorem frenkel_cocycle (T : CategoryAction G C) (g h k : G) (c : C) :
    (frenkelIso T g (h * k)).hom.app c ≫
        (actionFunctor T g).map ((frenkelIso T h k).hom.app c) =
      eqToHom (by rw [mul_assoc]) ≫ (frenkelIso T (g * h) k).hom.app c ≫
        (frenkelIso T g h).hom.app ((actionFunctor T k).obj c) := by
  have key := congrArg (fun f => (autNatTrans f).app c)
    (Functor.OplaxMonoidal.associativity T.functor ⟨g⟩ ⟨h⟩ ⟨k⟩)
  simp only [autNatTrans_comp, NatTrans.comp_app] at key
  have hα : (α_ (⟨g⟩ : Discrete G) ⟨h⟩ ⟨k⟩).hom = eqToHom (Discrete.ext (mul_assoc g h k)) :=
    Subsingleton.elim _ _
  rw [hα, autNatTrans_map_eqToHom, eqToHom_app] at key
  change (frenkelIso T (g * h) k).hom.app c ≫
      (frenkelIso T g h).hom.app ((actionFunctor T k).obj c) ≫ 𝟙 _ =
    eqToHom _ ≫ (frenkelIso T g (h * k)).hom.app c ≫
      (actionFunctor T g).map ((frenkelIso T h k).hom.app c) at key
  rw [Category.comp_id] at key
  rw [key, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Under the source's hypotheses (a group `G` acting on a category `C`), a `CategoryAction`
gives Frenkel's form of an action in his direction: functors `F_g`, with `F_{g⁻¹}`
quasi-inverse to `F_g`, isomorphisms `i_{g,h} : F_{gh} → F_g ∘ F_h` (here `F_h ⋙ F_g`)
satisfying `i_{h,k} i_{g,hk} = i_{g,h} i_{gh,k}`, and `F_1 ≅ 𝟭`. Frenkel's strict unit
`F_1 = 𝟭` is not recovered, and no such recovery is claimed: `exists_actionFunctor_one_ne`
shows that it fails for some action; it holds only up to the isomorphism given here.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.frenkel_form (T : CategoryAction G C) :
    Nonempty (actionFunctor T 1 ≅ 𝟭 C) ∧
    (∀ g : G, Nonempty (actionFunctor T g ⋙ actionFunctor T g⁻¹ ≅ 𝟭 C) ∧
      Nonempty (actionFunctor T g⁻¹ ⋙ actionFunctor T g ≅ 𝟭 C)) ∧
    ∃ i : ∀ g h : G, actionFunctor T (g * h) ≅ actionFunctor T h ⋙ actionFunctor T g,
      ∀ (g h k : G) (c : C), (i g (h * k)).hom.app c ≫
          (actionFunctor T g).map ((i h k).hom.app c) =
        eqToHom (by rw [mul_assoc]) ≫ (i (g * h) k).hom.app c ≫
          (i g h).hom.app ((actionFunctor T k).obj c) :=
  ⟨⟨frenkelUnitIso T⟩, fun g =>
    ⟨⟨(frenkelIso T g⁻¹ g).symm ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ frenkelUnitIso T⟩,
      ⟨(frenkelIso T g g⁻¹).symm ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ frenkelUnitIso T⟩⟩,
    frenkelIso T, frenkel_cocycle T⟩

/-- Morphisms of `Aut(Codiscrete Bool)` are unique.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
instance subsingleton_codiscrete_hom (F F' : Autoequivalences (Codiscrete Bool)) :
    Subsingleton (F ⟶ F') :=
  ⟨fun _ _ => Core.hom_ext (ObjectProperty.hom_ext _
    (MonoidalOpposite.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))))⟩

/-- The swap `true ↔ false`, as an autoequivalence of the codiscrete category on `Bool` (an
autoequivalence isomorphic, but not equal, to the identity).

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
def codiscreteSwap : Autoequivalences (Codiscrete Bool) :=
  ⟨⟨MonoidalOpposite.mop (Codiscrete.functorOfFun not),
    inferInstanceAs (CategoryTheory.Equivalence.mk (Codiscrete.functorOfFun not)
      (Codiscrete.functorOfFun not) Codiscrete.natIso Codiscrete.natIso).functor.IsEquivalence⟩⟩

/-- Any two autoequivalences of `Codiscrete Bool` are isomorphic in `Aut(Codiscrete Bool)`.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
def codiscreteIso (F F' : Autoequivalences (Codiscrete Bool)) : F ≅ F' :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso Codiscrete.natIso))

/-- The constant functor `Cat(G) ⥤ Aut(Codiscrete Bool)` at the swap is monoidal.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
def swapCoreMonoidal (G : Type) [Group G] :
    ((Functor.const (Discrete G)).obj codiscreteSwap).CoreMonoidal where
  εIso := codiscreteIso _ _
  μIso _ _ := codiscreteIso _ _
  μIso_hom_natural_left _ _ := Subsingleton.elim _ _
  μIso_hom_natural_right _ _ := Subsingleton.elim _ _
  associativity _ _ _ := Subsingleton.elim _ _
  left_unitality _ := Subsingleton.elim _ _
  right_unitality _ := Subsingleton.elim _ _

/-- For every group `G` there is a `CategoryAction` whose `F_1` is not the identity functor
(the constant action at the swap of `Codiscrete Bool`, which is isomorphic to the identity):
Frenkel's strict unit `F_1 = 𝟭` does not follow from the notion, which gives back his
form only with `F_1 ≅ 𝟭` (`CategoryAction.frenkel_form`).
See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
theorem exists_actionFunctor_one_ne (G : Type) [Group G] :
    ∃ T : CategoryAction G (Codiscrete Bool), actionFunctor T 1 ≠ 𝟭 (Codiscrete Bool) :=
  ⟨{ functor := (Functor.const (Discrete G)).obj codiscreteSwap
     monoidal := (swapCoreMonoidal G).toMonoidal }, fun h => by
    have := congrArg (fun F : Codiscrete Bool ⥤ Codiscrete Bool => (F.obj ⟨true⟩).as) h
    exact Bool.false_ne_true this⟩

/-- The isomorphism of `Aut(C)` with a given underlying isomorphism of functors.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
def autIsoMk {X Y : Autoequivalences C}
    (e : MonoidalOpposite.unmop X.of.obj ≅ MonoidalOpposite.unmop Y.of.obj) : X ≅ Y :=
  Core.isoMk (ObjectProperty.isoMk _ ((mopFunctor _).mapIso e))

/-- Frenkel's functor `F_g`, with `F_{g⁻¹}` as a quasi-inverse, as an object of `Aut(C)`.

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
noncomputable def frenkelAut (F : G → C ⥤ C)
    (hq : ∀ g, Nonempty (F g ⋙ F g⁻¹ ≅ 𝟭 C) ∧ Nonempty (F g⁻¹ ⋙ F g ≅ 𝟭 C)) (g : G) :
    Autoequivalences C :=
  ⟨⟨MonoidalOpposite.mop (F g),
    inferInstanceAs (CategoryTheory.Equivalence.mk (F g) (F g⁻¹) (hq g).1.some.symm
      (hq g).2.some).functor.IsEquivalence⟩⟩

omit [Group G] in
/-- The components of a family of isomorphisms, indexed by `G`, agree along an equality of
indices up to the identifications of their ends.

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
theorem iso_app_congr {P Q : G → C ⥤ C} (e : ∀ a, P a ≅ Q a) {a b : G} (p : a = b) (c : C) :
    (e a).hom.app c = eqToHom (by rw [p]) ≫ (e b).hom.app c ≫ eqToHom (by rw [p]) := by
  subst p
  simp

/-- Frenkel's unit `𝟭 ≅ F_1`, built from `i_{1,1}` and `F_1 = 𝟭`.

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
def frenkelEps (F : G → C ⥤ C) (h1 : F 1 = 𝟭 C) (i : ∀ g h : G, F (g * h) ≅ F h ⋙ F g) :
    𝟭 C ≅ F 1 :=
  eqToIso (by rw [one_mul, h1]) ≪≫ i 1 1 ≪≫ Functor.isoWhiskerRight (eqToIso h1) (F 1) ≪≫
    Functor.leftUnitor (F 1)

/-- The action of `G` on `C` given by Frenkel's data: functors `F_g` with `F_1 = 𝟭` and
`F_{g⁻¹}` quasi-inverse to `F_g`, isomorphisms `i_{g,h} : F_{gh} ≅ F_g ∘ F_h` with
`i_{h,k} i_{g,hk} = i_{g,h} i_{gh,k}`; `γ_{g,h}` is `i_{g,h}⁻¹`, and the unit is built from
`i_{1,1}` (Frenkel prints no condition on `i_{1,g}`, `i_{g,1}`: the cocycle condition forces
the unit axioms).

See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
Catalogue: qt-def-group-action-on-a-category. -/
noncomputable def actionOfFrenkel (F : G → C ⥤ C) (h1 : F 1 = 𝟭 C)
    (hq : ∀ g, Nonempty (F g ⋙ F g⁻¹ ≅ 𝟭 C) ∧ Nonempty (F g⁻¹ ⋙ F g ≅ 𝟭 C))
    (i : ∀ g h : G, F (g * h) ≅ F h ⋙ F g)
    (hi : ∀ (g h k : G) (c : C), (i g (h * k)).hom.app c ≫ (F g).map ((i h k).hom.app c) =
      eqToHom (by rw [mul_assoc]) ≫ (i (g * h) k).hom.app c ≫
        (i g h).hom.app ((F k).obj c)) :
    CategoryAction G C where
  functor := Discrete.functor (frenkelAut F hq)
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := autIsoMk (frenkelEps F h1 i)
      μIso := fun X Y => autIsoMk (i X.as Y.as).symm
      μIso_hom_natural_left := by
        rintro ⟨g⟩ ⟨g'⟩ f ⟨h⟩
        obtain rfl : g = g' := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp only [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp,
          Category.comp_id]
      μIso_hom_natural_right := by
        rintro ⟨g⟩ ⟨g'⟩ ⟨h⟩ f
        obtain rfl : g = g' := Discrete.eq_of_hom f
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        simp only [CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
      associativity := by
        rintro ⟨g⟩ ⟨h⟩ ⟨k⟩
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply MonoidalOpposite.hom_ext
        ext c
        have hα : (α_ (⟨g⟩ : Discrete G) ⟨h⟩ ⟨k⟩).hom =
            eqToHom (Discrete.ext (mul_assoc g h k)) := Subsingleton.elim _ _
        rw [hα]
        change (i g h).inv.app ((F k).obj c) ≫ (i (g * h) k).inv.app c ≫
            (autNatTrans ((Discrete.functor (frenkelAut F hq)).map
              (eqToHom (Discrete.ext (mul_assoc g h k))))).app c =
          𝟙 _ ≫ (F g).map ((i h k).inv.app c) ≫ (i g (h * k)).inv.app c
        rw [autNatTrans_map_eqToHom, eqToHom_app]
        have hiso := congrArg Iso.inv
          (Iso.ext (by simpa using hi g h k c) :
            ((i g (h * k)).app c ≪≫ (F g).mapIso ((i h k).app c)) =
              (eqToIso (by rw [mul_assoc]) ≪≫ (i (g * h) k).app c ≪≫
                (i g h).app ((F k).obj c)))
        simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, eqToIso.inv,
          Category.assoc] at hiso
        rw [Category.id_comp, hiso]
        rfl
      left_unitality := by
        rintro ⟨k⟩
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply MonoidalOpposite.hom_ext
        ext c
        have hl : (λ_ (⟨k⟩ : Discrete G)).hom = eqToHom (Discrete.ext (one_mul k)) :=
          Subsingleton.elim _ _
        rw [hl]
        change 𝟙 _ = (frenkelEps F h1 i).hom.app ((F k).obj c) ≫ (i 1 k).inv.app c ≫
          (autNatTrans ((Discrete.functor (frenkelAut F hq)).map
            (eqToHom (Discrete.ext (one_mul k))))).app c
        rw [autNatTrans_map_eqToHom, eqToHom_app]
        have key : (i 1 1).hom.app ((F k).obj c) = (i (1 * 1) k).inv.app c ≫
            eqToHom (by rw [mul_assoc]) ≫ (i 1 (1 * k)).hom.app c ≫
              (F 1).map ((i 1 k).hom.app c) := by
          rw [hi 1 1 k c]
          simp
        have e₁ := iso_app_congr (P := fun a => F (1 * a)) (Q := fun a => F a ⋙ F 1)
          (fun a => i 1 a) (one_mul k) c
        have e₂ := iso_app_congr (P := fun a => F k ⋙ F a) (Q := fun a => F (a * k))
          (fun a => (i a k).symm) (one_mul 1) c
        simp only [Iso.symm_hom] at e₁ e₂
        simp only [frenkelEps, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
          Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, eqToHom_map,
          Functor.leftUnitor_hom_app, Category.assoc, key]
        rw [e₁, e₂, Functor.congr_hom h1 ((i 1 k).hom.app c)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_app_assoc]
        simp
        erw [Iso.hom_inv_id_app_assoc]
        exact (eqToHom_refl _ rfl).symm.trans (eqToHom_trans _ _).symm
      right_unitality := by
        rintro ⟨g⟩
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        apply MonoidalOpposite.hom_ext
        ext c
        have hρ : (ρ_ (⟨g⟩ : Discrete G)).hom = eqToHom (Discrete.ext (mul_one g)) :=
          Subsingleton.elim _ _
        rw [hρ]
        change 𝟙 _ = (F g).map ((frenkelEps F h1 i).hom.app c) ≫ (i g 1).inv.app c ≫
          (autNatTrans ((Discrete.functor (frenkelAut F hq)).map
            (eqToHom (Discrete.ext (mul_one g))))).app c
        rw [autNatTrans_map_eqToHom, eqToHom_app]
        have key : (F g).map ((i 1 1).hom.app c) = (i g (1 * 1)).inv.app c ≫
            eqToHom (by rw [mul_assoc]) ≫ (i (g * 1) 1).hom.app c ≫
              (i g 1).hom.app ((F 1).obj c) := by
          rw [← hi g 1 1 c]
          simp
        have e₁ := iso_app_congr (P := fun a => F a ⋙ F g) (Q := fun a => F (g * a))
          (fun a => (i g a).symm) (one_mul 1) c
        have e₂ := iso_app_congr (P := fun a => F (a * 1)) (Q := fun a => F 1 ⋙ F a)
          (fun a => i a 1) (mul_one g) c
        simp only [Iso.symm_hom] at e₁ e₂
        simp only [frenkelEps, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
          Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, eqToHom_map,
          Functor.leftUnitor_hom_app, Category.assoc, Functor.map_comp, key]
        have e₃ : ∀ {X Y : C} (p : X = Y), (i g 1).hom.app X =
            eqToHom (by rw [p]) ≫ (i g 1).hom.app Y ≫ eqToHom (by rw [p]) := by
          rintro _ _ rfl
          simp
        rw [e₁, e₂, e₃ (Functor.congr_obj h1 c)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_app_assoc]
        simp
        erw [Iso.hom_inv_id_app_assoc]
        exact (eqToHom_refl _ rfl).symm.trans (eqToHom_trans _ _).symm }

/-- Under Frenkel's hypotheses (functors `F_g` on `C` with `F_1` the identity functor and
`F_{g⁻¹}` quasi-inverse to `F_g`; isomorphisms `i_{g,h} : F_{gh} → F_g ∘ F_h` with
`i_{h,k} i_{g,hk} = i_{g,h} i_{gh,k}`), `actionOfFrenkel` is a `CategoryAction` whose functors
are the `F_g` and whose isomorphisms `frenkelIso` are the `i_{g,h}`: every action in Frenkel's
sense, for `G : Type` and `C : Type`, is one in the entry's sense, with the same data; other
universes are not shown here.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.3, unnumbered, prose, pdf p. 39.
See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Definition 2.7.1, pdf p. 52.
Catalogue: qt-def-group-action-on-a-category. -/
theorem CategoryAction.frenkel_gives_back (F : G → C ⥤ C) (h1 : F 1 = 𝟭 C)
    (hq : ∀ g, Nonempty (F g ⋙ F g⁻¹ ≅ 𝟭 C) ∧ Nonempty (F g⁻¹ ⋙ F g ≅ 𝟭 C))
    (i : ∀ g h : G, F (g * h) ≅ F h ⋙ F g)
    (hi : ∀ (g h k : G) (c : C), (i g (h * k)).hom.app c ≫ (F g).map ((i h k).hom.app c) =
      eqToHom (by rw [mul_assoc]) ≫ (i (g * h) k).hom.app c ≫
        (i g h).hom.app ((F k).obj c)) :
    (∀ g : G, actionFunctor (actionOfFrenkel F h1 hq i hi) g = F g) ∧
      ∀ g h : G, frenkelIso (actionOfFrenkel F h1 hq i hi) g h = i g h :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

end FrenkelForm

end GrCategorySanity
