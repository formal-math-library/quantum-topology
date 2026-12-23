/-
The right exact functor that extends a bilinear one along the box.
-/
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Generated
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.HomPresheaf
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Extension along the box

For a finitely cocomplete linear category `E` and a functor of two variables `T` whose presheaves
of maps are bi-left-exact, every generated presheaf `p` has an object corepresenting
`e ↦ (p ⟶ (T - - ⟶ e))`.  This gives a right exact linear functor on the generated category
whose value on a box is the value of `T`.

* `FieldTheoryResults.TVRT.generated_le_leftAdjointObjIsDefined`: corepresentability.
* `FieldTheoryResults.TVRT.extension`, `FieldTheoryResults.TVRT.extensionEquiv`: the functor and its universal
  property.
* `FieldTheoryResults.TVRT.boxExtensionIso`: it extends `T`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

noncomputable section

namespace FieldTheoryResults.TVRT

variable {k : Type u} [Field k] {A B : Type u} [SmallCategory A] [SmallCategory B]
  [Preadditive A] [Linear k A] [HasFiniteColimits A]
  [Preadditive B] [Linear k B] [HasFiniteColimits B]
  {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]
  (T : A ⥤ B ⥤ E) (hT : ∀ e, IsBilex ((homPresheaf k T).obj e))

omit [HasFiniteColimits E] [Linear k E] [Preadditive E] [Category.{u} E] in
/-- Maps out of generators with given values compose with maps of presheaves. -/
theorem genEquiv_symm_comp {p : A × B} {H H' : BilexCat k A B} (x : H.obj.obj (op p))
    (h : H ⟶ H') : genEquiv.symm (h.hom.app (op p) x) = genEquiv.symm x ≫ h := by
  rw [Equiv.symm_apply_eq, genEquiv_comp, Equiv.apply_symm_apply]

/-- The maps from a generator to the presheaves of maps are corepresented by the value of `T`. -/
def genCorepresentableBy (p : A × B) :
    (homFunctor T hT ⋙ coyoneda.obj (op (gen p))).CorepresentableBy ((T.obj p.1).obj p.2) where
  homEquiv {e} := (genEquiv (p := p) (H := (homFunctor T hT).obj e)).symm
  homEquiv_comp {e _} g f := by
    show genEquiv.symm (((homFunctor T hT).map g).hom.app (op p) f) = _
    exact genEquiv_symm_comp (H := (homFunctor T hT).obj e) f ((homFunctor T hT).map g)

/-- Maps from generated presheaves to the presheaves of maps are corepresentable. -/
theorem generated_le_leftAdjointObjIsDefined :
    generated k A B ≤ (homFunctor T hT).leftAdjointObjIsDefined := by
  have := hasColimits_bilexCat k A B
  have : (homFunctor T hT).leftAdjointObjIsDefined.IsClosedUnderIsomorphisms := ⟨fun e h => by
    obtain ⟨X, ⟨r⟩⟩ := h.has_corepresentation
    exact (r.ofIso (Functor.isoWhiskerLeft _ (coyoneda.mapIso e.symm.op))).isCorepresentable⟩
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ⟨?_⟩) ?_
  · rintro X ⟨c⟩
    have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 this
    have : HasColimitsOfShape J E := inferInstance
    exact (homFunctor T hT).leftAdjointObjIsDefined_of_isColimit c.isColimit c.prop_diag_obj
  · rintro _ ⟨p⟩
    exact (genCorepresentableBy T hT p).isCorepresentable

/-- The right exact functor that extends `T` to the generated category. -/
def extension : Generated k A B ⥤ E :=
  ObjectProperty.ιOfLE (generated_le_leftAdjointObjIsDefined T hT) ⋙
    (homFunctor T hT).partialLeftAdjoint

/-- Maps out of the extension are maps of presheaves. -/
def extensionEquiv {p : Generated k A B} {e : E} :
    ((extension T hT).obj p ⟶ e) ≃ (p.obj ⟶ (homFunctor T hT).obj e) :=
  (homFunctor T hT).partialLeftAdjointHomEquiv

/-- Maps out of the extension are natural in the target. -/
theorem extensionEquiv_comp {p : Generated k A B} {e e' : E}
    (x : (extension T hT).obj p ⟶ e) (g : e ⟶ e') :
    extensionEquiv T hT (x ≫ g) = extensionEquiv T hT x ≫ (homFunctor T hT).map g :=
  (homFunctor T hT).partialLeftAdjointHomEquiv_comp x g

/-- Maps out of the extension are natural in the source. -/
theorem extensionEquiv_map_comp {p q : Generated k A B} (f : p ⟶ q) {e : E}
    (x : (extension T hT).obj q ⟶ e) :
    extensionEquiv T hT ((extension T hT).map f ≫ x) = f.hom ≫ extensionEquiv T hT x :=
  (homFunctor T hT).partialLeftAdjointHomEquiv_map_comp _ x

/-- Maps out of the extension add. -/
theorem extensionEquiv_add {p : Generated k A B} {e : E}
    (x y : (extension T hT).obj p ⟶ e) :
    extensionEquiv T hT (x + y) = extensionEquiv T hT x + extensionEquiv T hT y := by
  rw [← Category.id_comp (x + y), extensionEquiv_comp, Functor.map_add, Preadditive.comp_add,
    ← extensionEquiv_comp, ← extensionEquiv_comp, Category.id_comp, Category.id_comp]

/-- Maps out of the extension scale. -/
theorem extensionEquiv_smul {p : Generated k A B} {e : E} (r : k)
    (x : (extension T hT).obj p ⟶ e) :
    extensionEquiv T hT (r • x) = r • extensionEquiv T hT x := by
  rw [← Category.id_comp (r • x), extensionEquiv_comp, Functor.map_smul, Linear.comp_smul,
    ← extensionEquiv_comp, Category.id_comp]

instance additive_extension : (extension T hT).Additive :=
  ⟨fun {p q} f g => (extensionEquiv T hT).injective <| by
    rw [← Category.comp_id ((extension T hT).map (f + g)), extensionEquiv_map_comp,
      extensionEquiv_add, ← Category.comp_id ((extension T hT).map f), extensionEquiv_map_comp,
      ← Category.comp_id ((extension T hT).map g), extensionEquiv_map_comp]
    exact Preadditive.add_comp _ _ _ _ _ _⟩

instance linear_extension : (extension T hT).Linear k :=
  ⟨fun {p q} f r => (extensionEquiv T hT).injective <| by
    rw [← Category.comp_id ((extension T hT).map (r • f)), extensionEquiv_map_comp,
      extensionEquiv_smul, ← Category.comp_id ((extension T hT).map f), extensionEquiv_map_comp]
    exact Linear.smul_comp _ _ _ _ _ _⟩

/-- The inclusion of the generated category preserves finite colimits. -/
theorem preservesFiniteColimits_generated_ι :
    PreservesFiniteColimits (generated k A B).ι := ⟨fun J _ _ => by
  have := hasColimits_bilexCat k A B
  have : HasColimitsOfSize.{0, 0} (BilexCat k A B) := hasColimitsOfSizeShrink.{0, 0} _
  have := isClosedUnderColimitsOfShape_generated k A B J
  infer_instance⟩

/-- The extension preserves finite colimits. -/
theorem preservesFiniteColimits_extension : PreservesFiniteColimits (extension T hT) := by
  have := preservesFiniteColimits_generated_ι (k := k) (A := A) (B := B)
  refine ⟨fun J _ _ => ⟨fun {D} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩
  have hι : IsColimit ((generated k A B).ι.mapCocone c) := isColimitOfPreserves _ hc
  refine IsColimit.ofExistsUnique fun s => ?_
  let s' : Cocone (D ⋙ (generated k A B).ι) :=
    { pt := (homFunctor T hT).obj s.pt
      ι :=
        { app := fun j => extensionEquiv T hT (s.ι.app j)
          naturality := fun i j f => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            exact (extensionEquiv_map_comp T hT (D.map f) (s.ι.app j)).symm.trans
              (congrArg _ (s.w f)) } }
  refine ⟨(extensionEquiv T hT).symm (hι.desc s'), fun j => ?_, fun m hm => ?_⟩
  · apply (extensionEquiv T hT).injective
    refine (extensionEquiv_map_comp T hT (c.ι.app j) _).trans ?_
    rw [Equiv.apply_symm_apply]
    exact hι.fac s' j
  · rw [Equiv.eq_symm_apply]
    refine hι.hom_ext fun j => Eq.trans ?_ (hι.fac s' j).symm
    exact (extensionEquiv_map_comp T hT (c.ι.app j) m).symm.trans
      (congrArg _ (hm j))

/-- Maps out of the value of the extension at a box are maps out of the value of `T`. -/
def boxExtensionEquiv {a : A} {b : B} {e : E} :
    ((extension T hT).obj (((box k A B).obj a).obj b) ⟶ e) ≃ ((T.obj a).obj b ⟶ e) :=
  (extensionEquiv T hT).trans genEquiv

/-- Maps out of the value at a box are natural in the target. -/
theorem boxExtensionEquiv_comp {a : A} {b : B} {e e' : E}
    (x : (extension T hT).obj (((box k A B).obj a).obj b) ⟶ e) (g : e ⟶ e') :
    boxExtensionEquiv T hT (x ≫ g) = boxExtensionEquiv T hT x ≫ g := by
  change genEquiv (extensionEquiv T hT (x ≫ g)) = _
  rw [extensionEquiv_comp]
  exact genEquiv_comp _ _

/-- The value of the extension at a box is the value of `T`. -/
def boxExtensionIsoApp (a : A) (b : B) :
    (extension T hT).obj (((box k A B).obj a).obj b) ≅ (T.obj a).obj b where
  hom := (boxExtensionEquiv T hT).symm (𝟙 _)
  inv := boxExtensionEquiv T hT (𝟙 _)
  hom_inv_id := (boxExtensionEquiv T hT).injective <| by
    rw [boxExtensionEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← boxExtensionEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- The extension extends `T`. -/
def boxExtensionIso :
    box k A B ⋙ (Functor.whiskeringRight B _ E).obj (extension T hT) ≅ T :=
  NatIso.ofComponents
    (fun a => NatIso.ofComponents (fun b => boxExtensionIsoApp T hT a b) fun {b b'} f => by
      apply (boxExtensionEquiv T hT).injective
      change genEquiv (extensionEquiv T hT ((extension T hT).map (((box k A B).obj a).map f) ≫ _)) =
        _
      rw [extensionEquiv_map_comp]
      refine (genEquiv_genMap_comp (sndHom a f) _).trans ?_
      change ((homPresheaf k T).obj _).map (sndHom a f).op
        (boxExtensionEquiv T hT (boxExtensionIsoApp T hT a b').hom) = _
      rw [boxExtensionEquiv_comp]
      dsimp only [boxExtensionIsoApp]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp]
      exact (homPresheaf_map_snd T a f _ _).trans (Category.comp_id _))
    fun {a a'} f => by
      ext b
      apply (boxExtensionEquiv T hT).injective
      change genEquiv (extensionEquiv T hT ((extension T hT).map (((box k A B).map f).app b) ≫ _)) =
        boxExtensionEquiv T hT ((boxExtensionIsoApp T hT a b).hom ≫ (T.map f).app b)
      rw [extensionEquiv_map_comp]
      refine (genEquiv_genMap_comp (fstHom f b) _).trans ?_
      change ((homPresheaf k T).obj _).map (fstHom f b).op
        (boxExtensionEquiv T hT (boxExtensionIsoApp T hT a' b).hom) = _
      rw [boxExtensionEquiv_comp]
      dsimp only [boxExtensionIsoApp]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.id_comp]
      exact (homPresheaf_map_fst T f b _ _).trans (Category.comp_id _)

end FieldTheoryResults.TVRT

end
