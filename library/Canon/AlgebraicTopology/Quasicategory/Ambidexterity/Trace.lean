import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.Semiadditive

universe u

open CategoryTheory Bicategory Limits Simplicial

namespace SSet

/-- The hom-categories of the homotopy 2-category `QCat`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.7.
Catalogue: ht-not-categorical-trace-of-an-endofunctor-arising-from-an-adjoint. -/
local instance homCategoryQCatTrace (a b : QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

namespace BaseChangeData

variable {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q] (D : BaseChangeData q)

/-- The functor `[X/Y] = f_! ∘ f^* : C_y ⟶ C_y` of an edge `f : x ⟶ y` of the base.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.7.
Catalogue: ht-not-categorical-trace-of-an-endofunctor-arising-from-an-adjoint. -/
noncomputable def relTensor {x y : X _⦋0⦌} (f : Edge x y) : fiberQCat q y ⟶ fiberQCat q y :=
  (D.adj f).pull ≫ (D.adj f).push

/-- The *trace form* `TrFm_f : [X/Y] ∘ [X/Y] ⟶ id` of a weakly ambidextrous edge `f`:
`(f_! f^*)(f_! f^*) ≃ f_! (f^* f_!) f^* ⟶ f_! f^* ⟶ id`, by `ν_f` and then the counit `φ_f` of
`f_! ⊣ f^*`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.7.
Catalogue: ht-not-categorical-trace-of-an-endofunctor-arising-from-an-adjoint. -/
noncomputable def traceForm {x y : X _⦋0⦌} (f : Edge x y) (hf : D.IsWeaklyAmbidextrous f) :
    ((D.adj f).pull ≫ (D.adj f).push) ≫ (D.adj f).pull ≫ (D.adj f).push ⟶ 𝟙 _ :=
  (α_ _ _ _).hom ≫
    (D.adj f).pull ◁ ((α_ _ _ _).inv ≫ D.nu f hf ▷ (D.adj f).push ≫ (λ_ _).hom) ≫
    (D.adj f).adj.counit

/-- For a 2-simplex `τ : f ∘ g = h`, the comparison `h_! h^* ≅ f_! (g_! g^*) f^*`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.9.
Catalogue: ht-not-the-functor-x-of-tensoring-with-a-kan-complex-and-the-map-al. -/
noncomputable def relTensorCompIso {x' x y : X _⦋0⦌} {g : Edge x' x} {f : Edge x y}
    {h : Edge x' y} (τ : Edge.CompStruct g f h) :
    (D.adj h).pull ≫ (D.adj h).push ≅
      (D.adj f).pull ≫ ((D.adj g).pull ≫ (D.adj g).push) ≫ (D.adj f).push :=
  whiskerRightIso (D.comp τ) _ ≪≫ whiskerLeftIso _ (D.pushComp τ).symm ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _).symm

/-- The map `α_g : [Y] ⟶ [X]` of `g : Y ⟶ X` over `f : X ⟶ *`, `h = f ∘ g`: the counit `φ_g` of
`g_! ⊣ g^*` on `[Y] = h_! h^* ≃ f_! g_! g^* f^* ⟶ f_! f^* = [X]`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.9.
Catalogue: ht-not-the-functor-x-of-tensoring-with-a-kan-complex-and-the-map-al. -/
noncomputable def relTensorMap {x' x y : X _⦋0⦌} {g : Edge x' x} {f : Edge x y} {h : Edge x' y}
    (τ : Edge.CompStruct g f h) :
    (D.adj h).pull ≫ (D.adj h).push ⟶ (D.adj f).pull ≫ (D.adj f).push :=
  (D.relTensorCompIso τ).hom ≫
    (D.adj f).pull ◁ ((D.adj g).adj.counit ▷ (D.adj f).push ≫ (λ_ _).hom)

/-- `[*] ≃ id`, for the identity edge of `y`: `id^* ≅ id` and its conjugate `id_! ≅ id`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.17.
Catalogue: ht-not-evaluating-a-natural-transformation-x-id-at-a-basepoint-beta. -/
noncomputable def relTensorIdIso (y : X _⦋0⦌) :
    (D.adj (.id y)).pull ≫ (D.adj (.id y)).push ≅ 𝟙 _ :=
  whiskerRightIso (D.pullId y) _ ≪≫ λ_ _ ≪≫
    (conjugateIsoEquiv (Adjunction.id _) (D.adj (.id y)).adj).symm (D.pullId y).symm

/-- *Evaluation at a basepoint* `β(e) : id ⟶ id` of `β : [X] = f_! f^* ⟶ id` at `e : * ⟶ X`
(`τ : f ∘ e = id`): `id ≃ f_! e_! e^* f^* ⟶ f_! f^* ⟶ id`, by the counit `φ_e` and then `β`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.17.
Catalogue: ht-not-evaluating-a-natural-transformation-x-id-at-a-basepoint-beta. -/
noncomputable def evalAt {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (β : (D.adj f).pull ≫ (D.adj f).push ⟶ 𝟙 _) (τ : Edge.CompStruct e f (.id y)) :
    𝟙 (fiberQCat q y) ⟶ 𝟙 _ :=
  (D.relTensorIdIso y).inv ≫ D.relTensorMap τ ≫ β

end BaseChangeData

/-- The *trace at a basepoint* `Tr_e : [X] ⟶ id` of an ambidextrous `e : * ⟶ X`
(`τ : f ∘ e = id`): `[X] = f_! f^* ⟶ f_! e_! e^* f^* ≃ id`, by `μ_e`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.11.
Catalogue: ht-not-the-trace-at-a-basepoint-tr-e. -/
noncomputable def BaseChange.traceAt {C X : SSet.{u}} {q : C ⟶ X} [InnerFibration q]
    (D : BaseChange q) {x y : X _⦋0⦌} {e : Edge y x} {f : Edge x y}
    (τ : Edge.CompStruct e f (.id y)) (he : D.IsAmbidextrous e) :
    (D.adj f).pull ≫ (D.adj f).push ⟶ 𝟙 _ :=
  (D.adj f).pull ◁ ((λ_ _).inv ≫ D.mu e he ▷ (D.adj f).push) ≫ (D.relTensorCompIso τ).inv ≫
    (D.relTensorIdIso y).hom

/-- A *projection* `X ⟶ *` in `S`: an edge `src ⟶ t` of `SSet.kanComplexNerve` whose source
is a Kan complex isomorphic to `X` and whose target `t` is terminal.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.9.
Catalogue: ht-not-the-functor-x-of-tensoring-with-a-kan-complex-and-the-map-al. -/
structure SpaceProjection (X : SSet.{u}) (t : kanComplexNerve.{u} _⦋0⦌) where
  /-- The vertex of `S` standing for `X`. -/
  src : kanComplexNerve.{u} _⦋0⦌
  iso : kanComplexNerveObj src ≅ X
  isTerminal : IsTerminal (kanComplexNerveObj t)
  /-- The edge `f : X ⟶ *`. -/
  edge : Edge src t

namespace SpaceProjection

variable {LS : SSet.{u + 1}} {q : LS ⟶ kanComplexNerve.{u}} [InnerFibration q] (D : BaseChange q)
  {X : SSet.{u}} {t : kanComplexNerve.{u} _⦋0⦌} (p : SpaceProjection X t)

/-- The functor `[X] = f_! f^* : C ⟶ C` of *tensoring with a Kan complex* `X`, `f : X ⟶ *`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.9.
Catalogue: ht-not-the-functor-x-of-tensoring-with-a-kan-complex-and-the-map-al. -/
noncomputable def tensor : fiberQCat q t ⟶ fiberQCat q t :=
  D.relTensor p.edge

/-- The trace form `TrFm_X : [X] ∘ [X] ⟶ id_C` of a weakly `C`-ambidextrous Kan complex `X`:
the trace form `TrFm_f` of the projection `f : X ⟶ *`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.9.
Catalogue: ht-not-the-functor-x-of-tensoring-with-a-kan-complex-and-the-map-al. -/
noncomputable def traceForm (hX : IsWeaklyAmbidextrousSpace D X) :
    ((D.adj p.edge).pull ≫ (D.adj p.edge).push) ≫ (D.adj p.edge).pull ≫ (D.adj p.edge).push ⟶
      𝟙 _ :=
  D.traceForm p.edge (hX.2 ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge)

/-- The *categorical Euler characteristic* `dim(X) : id_C ⟶ id_C` of a `C`-ambidextrous Kan
complex `X`: `id_C ⟶ [X] ∘ [X] ⟶ id_C`, by the coevaluation `c` and then `TrFm_X`. Here `c` is
the unit of the adjunction `[X] ⊣ [X]` composed of `f^* ⊣ f_!` (counit `ν_f`) and `f_! ⊣ f^*`.
See more: Hopkins–Lurie, Ambidexterity in K(n)-local stable homotopy theory, Notation 5.1.15.
Catalogue: ht-not-categorical-euler-characteristic-of-an-ambidextrous-space. -/
noncomputable def eulerChar (hX : IsAmbidextrousSpace D X) : 𝟙 (fiberQCat q t) ⟶ 𝟙 _ :=
  ((hX.choose_spec ⟨p.iso⟩ ⟨p.isTerminal⟩ p.edge).choose.comp (D.adj p.edge).adj).unit ≫
    p.traceForm D hX.choose

end SpaceProjection

end SSet
