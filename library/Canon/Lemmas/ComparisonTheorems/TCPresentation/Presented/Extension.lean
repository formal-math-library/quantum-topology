/-
The right exact functor that extends a model of a linear sketch.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Presented.Generated
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Extension of models

For a model `T` of a linear sketch in a finitely cocomplete linear category `E`, every object `X`
of the generated category has an object of `E` that corepresents the maps from `X` to the
presheaves of maps out of `T`.  This gives a right exact linear functor on the generated category
that extends `T`.

* `ComparisonTheorems.TCPresentation.LinSketch.extension`: the functor.
* `ComparisonTheorems.TCPresentation.LinSketch.inclExtensionIso`: it extends `T`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

noncomputable section

namespace ComparisonTheorems.TCPresentation.LinSketch

variable {k : Type u} [CommRing k] {P : Type u} [SmallCategory P] {S : LinSketch k P}
  {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E]

/-- The presheaves of maps out of a model, as a functor into the presheaves that satisfy the
sketch. -/
def homFunctor {T : P ⥤ E} (hT : S.IsModel T) : E ⥤ S.SatCat :=
  S.sat.lift (homPresheaf k T) ((isModel_iff T).1 hT)

instance additive_homFunctor {T : P ⥤ E} (hT : S.IsModel T) : (homFunctor hT).Additive :=
  ⟨fun {_ _} f g => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Preadditive.comp_add _ _ _ x f g⟩

instance linear_homFunctor {T : P ⥤ E} (hT : S.IsModel T) : (homFunctor hT).Linear k :=
  ⟨fun {_ _} f r => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => Linear.comp_smul _ _ _ x r f⟩

/-- Maps out of generators with given values compose with maps of presheaves. -/
theorem genEquiv_symm_comp {p : P} {H H' : S.SatCat} (x : H.obj.obj (op p)) (h : H ⟶ H') :
    genEquiv.symm (h.hom.app (op p) x) = genEquiv.symm x ≫ h := by
  rw [Equiv.symm_apply_eq, genEquiv_comp, Equiv.apply_symm_apply]

/-- The maps from a generator to the presheaves of maps are corepresented by the value of `T`. -/
def genCorepresentableBy {T : P ⥤ E} (hT : S.IsModel T) (p : P) :
    (homFunctor hT ⋙ coyoneda.obj (op (S.gen p))).CorepresentableBy (T.obj p) where
  homEquiv {e} := (genEquiv (p := p) (H := (homFunctor hT).obj e)).symm
  homEquiv_comp {e _} g f :=
    genEquiv_symm_comp (H := (homFunctor hT).obj e) f ((homFunctor hT).map g)

variable [HasFiniteColimits E] {T : P ⥤ E} (hT : S.IsModel T)

/-- Maps from generated presheaves to the presheaves of maps are corepresentable. -/
theorem generated_le_leftAdjointObjIsDefined :
    S.generated ≤ (homFunctor hT).leftAdjointObjIsDefined := by
  have := S.hasColimits_satCat
  have : (homFunctor hT).leftAdjointObjIsDefined.IsClosedUnderIsomorphisms := ⟨fun e h => by
    obtain ⟨X, ⟨r⟩⟩ := h.has_corepresentation
    exact (r.ofIso (Functor.isoWhiskerLeft _ (coyoneda.mapIso e.symm.op))).isCorepresentable⟩
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ⟨?_⟩) ?_
  · rintro X ⟨c⟩
    have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 this
    have : HasColimitsOfShape J E := inferInstance
    exact (homFunctor hT).leftAdjointObjIsDefined_of_isColimit c.isColimit c.prop_diag_obj
  · rintro _ ⟨p⟩
    exact (genCorepresentableBy hT p).isCorepresentable

/-- The right exact functor that extends `T` to the generated category. -/
def extension : S.Generated ⥤ E :=
  ObjectProperty.ιOfLE (generated_le_leftAdjointObjIsDefined hT) ⋙
    (homFunctor hT).partialLeftAdjoint

/-- Maps out of the extension are maps of presheaves. -/
def extensionEquiv {p : S.Generated} {e : E} :
    ((extension hT).obj p ⟶ e) ≃ (p.obj ⟶ (homFunctor hT).obj e) :=
  (homFunctor hT).partialLeftAdjointHomEquiv

/-- Maps out of the extension are natural in the target. -/
theorem extensionEquiv_comp {p : S.Generated} {e e' : E}
    (x : (extension hT).obj p ⟶ e) (g : e ⟶ e') :
    extensionEquiv hT (x ≫ g) = extensionEquiv hT x ≫ (homFunctor hT).map g :=
  (homFunctor hT).partialLeftAdjointHomEquiv_comp x g

/-- Maps out of the extension are natural in the source. -/
theorem extensionEquiv_map_comp {p q : S.Generated} (f : p ⟶ q) {e : E}
    (x : (extension hT).obj q ⟶ e) :
    extensionEquiv hT ((extension hT).map f ≫ x) = f.hom ≫ extensionEquiv hT x :=
  (homFunctor hT).partialLeftAdjointHomEquiv_map_comp _ x

/-- Maps out of the extension add. -/
theorem extensionEquiv_add {p : S.Generated} {e : E} (x y : (extension hT).obj p ⟶ e) :
    extensionEquiv hT (x + y) = extensionEquiv hT x + extensionEquiv hT y := by
  rw [← Category.id_comp (x + y), extensionEquiv_comp, Functor.map_add, Preadditive.comp_add,
    ← extensionEquiv_comp, ← extensionEquiv_comp, Category.id_comp, Category.id_comp]

/-- Maps out of the extension scale. -/
theorem extensionEquiv_smul {p : S.Generated} {e : E} (r : k) (x : (extension hT).obj p ⟶ e) :
    extensionEquiv hT (r • x) = r • extensionEquiv hT x := by
  rw [← Category.id_comp (r • x), extensionEquiv_comp, Functor.map_smul, Linear.comp_smul,
    ← extensionEquiv_comp, Category.id_comp]

instance additive_extension : (extension hT).Additive :=
  ⟨fun {p q} f g => (extensionEquiv hT).injective <| by
    rw [← Category.comp_id ((extension hT).map (f + g)), extensionEquiv_map_comp,
      extensionEquiv_add, ← Category.comp_id ((extension hT).map f), extensionEquiv_map_comp,
      ← Category.comp_id ((extension hT).map g), extensionEquiv_map_comp]
    exact Preadditive.add_comp _ _ _ _ _ _⟩

instance linear_extension : (extension hT).Linear k :=
  ⟨fun {p q} f r => (extensionEquiv hT).injective <| by
    rw [← Category.comp_id ((extension hT).map (r • f)), extensionEquiv_map_comp,
      extensionEquiv_smul, ← Category.comp_id ((extension hT).map f), extensionEquiv_map_comp]
    exact Linear.smul_comp _ _ _ _ _ _⟩

variable (S) in
/-- The inclusion of the generated category preserves finite colimits. -/
theorem preservesFiniteColimits_generated_ι : PreservesFiniteColimits S.generated.ι :=
  ⟨fun J _ _ => by
    have := S.hasColimits_satCat
    have : HasColimitsOfSize.{0, 0} S.SatCat := hasColimitsOfSizeShrink.{0, 0} _
    have := S.isClosedUnderColimitsOfShape_generated J
    infer_instance⟩

instance preservesFiniteColimits_extension : PreservesFiniteColimits (extension hT) := by
  have := S.preservesFiniteColimits_generated_ι
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hι : IsColimit (S.generated.ι.mapCocone c) := isColimitOfPreserves _ hc
  refine IsColimit.ofExistsUnique fun s => ?_
  let s' : Cocone (D ⋙ S.generated.ι) :=
    { pt := (homFunctor hT).obj s.pt
      ι :=
        { app := fun j => extensionEquiv hT (s.ι.app j)
          naturality := fun i j f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact (extensionEquiv_map_comp hT (D.map f) (s.ι.app j)).symm.trans
              (congrArg _ (s.w f)) } }
  refine ⟨(extensionEquiv hT).symm (hι.desc s'), fun j => ?_, fun m hm => ?_⟩
  · apply (extensionEquiv hT).injective
    refine (extensionEquiv_map_comp hT (c.ι.app j) _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hι.fac s' j
  · rw [Equiv.eq_symm_apply]
    refine hι.hom_ext fun j => Eq.trans ?_ (hι.fac s' j).symm
    exact (extensionEquiv_map_comp hT (c.ι.app j) m).symm.trans
      (congrArg _ (hm j))

/-- Maps out of the value of the extension at a generator are maps out of the value of `T`. -/
def inclExtensionEquiv {p : P} {e : E} :
    ((extension hT).obj (S.incl.obj p) ⟶ e) ≃ (T.obj p ⟶ e) :=
  (extensionEquiv hT).trans genEquiv

/-- Maps out of the value at a generator are natural in the target. -/
theorem inclExtensionEquiv_comp {p : P} {e e' : E}
    (x : (extension hT).obj (S.incl.obj p) ⟶ e) (g : e ⟶ e') :
    inclExtensionEquiv hT (x ≫ g) = inclExtensionEquiv hT x ≫ g := by
  change genEquiv (extensionEquiv hT (x ≫ g)) = _
  rw [extensionEquiv_comp]
  exact genEquiv_comp _ _

/-- Maps out of the value at a generator are natural in the generator. -/
theorem inclExtensionEquiv_map_comp {p q : P} (f : p ⟶ q) {e : E}
    (x : (extension hT).obj (S.incl.obj q) ⟶ e) :
    inclExtensionEquiv hT ((extension hT).map (S.incl.map f) ≫ x) =
      T.map f ≫ inclExtensionEquiv hT x := by
  change genEquiv (extensionEquiv hT ((extension hT).map (S.incl.map f) ≫ x)) = _
  rw [extensionEquiv_map_comp]
  exact genEquiv_genMap_comp f _

/-- The value of the extension at a generator is the value of `T`. -/
def inclExtensionIsoApp (p : P) : (extension hT).obj (S.incl.obj p) ≅ T.obj p where
  hom := (inclExtensionEquiv hT).symm (𝟙 _)
  inv := inclExtensionEquiv hT (𝟙 _)
  hom_inv_id := (inclExtensionEquiv hT).injective <| by
    rw [inclExtensionEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← inclExtensionEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The extension extends `T`. -/
def inclExtensionIso : S.incl ⋙ extension hT ≅ T :=
  NatIso.ofComponents (inclExtensionIsoApp hT) fun {p q} f =>
    (inclExtensionEquiv hT).injective <| by
      change inclExtensionEquiv hT ((extension hT).map (S.incl.map f) ≫
        (inclExtensionEquiv hT).symm (𝟙 _)) =
          inclExtensionEquiv hT ((inclExtensionEquiv hT).symm (𝟙 _) ≫ T.map f)
      rw [inclExtensionEquiv_map_comp, inclExtensionEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, Category.comp_id, Category.id_comp]

end ComparisonTheorems.TCPresentation.LinSketch

end
