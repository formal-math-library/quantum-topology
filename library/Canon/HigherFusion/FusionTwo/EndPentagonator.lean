import Canon.HigherFusion.FusionTwo.EndAssociator
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorPentagon

/-!
# The pentagonator of `End_C(M)`

The two composites of associativity transformations from `((EF)G)H` to `E(F(GH))` are isomorphic
by the unit constraints of the pseudofunctors.

## Main results

* `HigherFusion.ModuleTwoFunctor.pentagon_mem`: the comparison of the two sides of the pentagon by
  unit constraints is a module modification.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

section Plain

variable {X : Type u₁} [Bicategory.{w₁, v₁} X] (E F G H : X ⥤ᵖ X)

/-- The coherence isomorphism between a composite of trivialised 1-morphisms and `𝟙 ≫ 𝟙`. -/
theorem trivComp_pentagon {o : X} {h p : o ⟶ o} (u : h ≅ 𝟙 o) (v : p ≅ 𝟙 o) :
    whiskerRightIso (whiskerRightIso u (𝟙 o) ≪≫ λ_ (𝟙 o)) _ ≪≫
        λ_ _ ≪≫ λ_ _ ≪≫ whiskerRightIso v (𝟙 o) =
      trivComp (trivComp u (Iso.refl (𝟙 o))) (trivComp (Iso.refl (𝟙 o))
          (trivComp v (Iso.refl (𝟙 o)))) ≪≫
        (trivComp (Iso.refl (𝟙 o)) (Iso.refl (𝟙 o))).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, id_whiskerRight, Category.id_comp, Category.comp_id]
  bicategory

/-- The component of the pentagon compares the trivialisations of its two sides. -/
theorem pentagon_component_eq (a : X) :
    whiskerRightIso (whiskerRightIso (H.mapId (G.obj (F.obj (E.obj a)))) _ ≪≫ λ_ _) _ ≪≫
        λ_ _ ≪≫ λ_ _ ≪≫ whiskerRightIso (((F.comp G).comp H).mapId (E.obj a)) _ =
      trivComp
          (trivComp (trivMap H (Iso.refl (𝟙 (G.obj (F.obj (E.obj a))))))
            (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a)))))))
          (trivComp (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))
            (trivComp (trivMap ((F.comp G).comp H) (Iso.refl (𝟙 (E.obj a))))
              (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a)))))))) ≪≫
        (trivComp (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))
          (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))).symm := by
  have ho : ∀ (p : X) (K : X ⥤ᵖ X), K.mapId p = trivMap K (Iso.refl (𝟙 p)) :=
    fun p K => Iso.ext (by simp [trivMap]; exact (Category.id_comp _).symm)
  rw [ho _ H, ho _ ((F.comp G).comp H)]
  exact trivComp_pentagon _ _

/-- The comparison of the two sides of the pentagon is natural. -/
theorem pentagonTrans_natural {a b : X} (f : a ⟶ b) :
    (((E.comp F).comp G).comp H).map f ◁
        (whiskerRightIso (whiskerRightIso (H.mapId (G.obj (F.obj (E.obj b)))) _ ≪≫ λ_ _) _ ≪≫
          λ_ _ ≪≫ λ_ _ ≪≫ whiskerRightIso (((F.comp G).comp H).mapId (E.obj b)) _).hom ≫
        ((assocTrans (E.comp F) G H ≫ assocTrans E F (G.comp H)).naturality f).hom =
      ((hcompHom (assocTrans E F G) (𝟙 H) ≫ assocTrans E (F.comp G) H ≫
        hcompHom (𝟙 E) (assocTrans F G H)).naturality f).hom ≫
        (whiskerRightIso (whiskerRightIso (H.mapId (G.obj (F.obj (E.obj a)))) _ ≪≫ λ_ _) _ ≪≫
          λ_ _ ≪≫ λ_ _ ≪≫ whiskerRightIso (((F.comp G).comp H).mapId (E.obj a)) _).hom ▷
          (E.comp (F.comp (G.comp H))).map f := by
  erw [pentagon_component_eq E F G H a, pentagon_component_eq E F G H b]
  rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat,
    naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
  have hr := fun {o o' : X} (g : o ⟶ o') => IsIdSquare.refl g
  exact IsIdSquare.natural
    ((IsIdSquare.paste
      (IsIdSquare.paste (IsIdSquare.map H (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
        (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
      (IsIdSquare.paste (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)
        (IsIdSquare.paste (IsIdSquare.map ((F.comp G).comp H) (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))
          (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)))))
    (IsIdSquare.paste (n := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _)
      (n₂ := (ρ_ _ ≪≫ (λ_ _).symm)) (hr _))

/-- The component of the isomorphism of the pentagon, as a comparison of trivialisations. -/
theorem pentagonTransIso_app (a : X) :
    ((Pseudofunctor.StrongTrans.isoMk
        (fun a => whiskerRightIso (whiskerRightIso (H.mapId _) _ ≪≫ λ_ _) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫
          whiskerRightIso (((F.comp G).comp H).mapId (E.obj a)) _)
        (pentagonTrans_natural E F G H) :
      (hcompHom (assocTrans E F G) (𝟙 H) ≫ assocTrans E (F.comp G) H ≫
        hcompHom (𝟙 E) (assocTrans F G H)) ≅
        (assocTrans (E.comp F) G H ≫ assocTrans E F (G.comp H))).hom.as.app a) =
      (trivComp
          (trivComp (trivMap H (Iso.refl (𝟙 (G.obj (F.obj (E.obj a))))))
            (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a)))))))
          (trivComp (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))
            (trivComp (trivMap ((F.comp G).comp H) (Iso.refl (𝟙 (E.obj a))))
              (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a)))))))) ≪≫
        (trivComp (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))
          (Iso.refl (𝟙 (H.obj (G.obj (F.obj (E.obj a))))))).symm).hom :=
  congrArg Iso.hom (pentagon_component_eq E F G H a)

end Plain

namespace ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  (E F G H : ModuleTwoFunctor A A)

/-- The isomorphism of the pentagon commutes with the comparisons. -/
theorem pentagon_mem :
    Transformation.IsModuleModification
      (θ := (hcompTransformation
            (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) (𝟙 H) ≫
          (assocTransformation E (F.comp G) H :
            (E.comp (F.comp G)).comp H ⟶ E.comp ((F.comp G).comp H)) ≫
          hcompTransformation (𝟙 E)
            (assocTransformation F G H : (F.comp G).comp H ⟶ F.comp (G.comp H)) :
          ((E.comp F).comp G).comp H ⟶ E.comp (F.comp (G.comp H))))
      (θ' := ((assocTransformation (E.comp F) G H :
            ((E.comp F).comp G).comp H ⟶ (E.comp F).comp (G.comp H)) ≫
          (assocTransformation E F (G.comp H) :
            (E.comp F).comp (G.comp H) ⟶ E.comp (F.comp (G.comp H))) :
          ((E.comp F).comp G).comp H ⟶ E.comp (F.comp (G.comp H))))
      (Pseudofunctor.StrongTrans.isoMk
        (fun a => whiskerRightIso (whiskerRightIso (H.mapId _) _ ≪≫ λ_ _) _ ≪≫ λ_ _ ≪≫ λ_ _ ≪≫
          whiskerRightIso (((F.toPseudofunctor.comp G.toPseudofunctor).comp
            H.toPseudofunctor).mapId (E.obj a)) _)
        (pentagonTrans_natural E.toPseudofunctor F.toPseudofunctor
          G.toPseudofunctor H.toPseudofunctor)).hom := fun c m => by
  let T := A.toActionData.actLeft c
  have hid : ∀ (X : ModuleTwoFunctor A A) (n : M),
      IsChange T ((𝟙 X : X ⟶ X).comparison c n).hom (𝟙 (X.χApp c n)) (Iso.refl (𝟙 _))
        (Iso.refl (𝟙 _)) := fun X n => by
    have h := A.toActionData.changed_isChange c (Iso.refl (X.χApp c n))
    simp only [whiskerRightIso_hom, Iso.trans_hom, Iso.refl_hom, id_whiskerRight,
      Category.id_comp] at h
    exact h
  have hp₁ : IsChange T (postComparison (assocTransformation E F G) H c m).hom
      (H.χApp c (G.obj (F.obj (E.obj m))) ◁ H.map₂ (assocχIso E F G c m).hom)
      (H.map₂Iso (Iso.refl (𝟙 _)) ≪≫ H.mapId _) (H.map₂Iso (Iso.refl (𝟙 _)) ≪≫ H.mapId _) :=
    IsChange.post (T := T) H.toPseudofunctor (A.toActionData.actLeft c)
      (H.χApp c (G.obj (F.obj (E.obj m)))) (H.χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange H c (Iso.refl (𝟙 _)))
      (A.toActionData.changed_isChange c (assocχIso E F G c m))
  have hq₁ : IsChange T (preComparison (E.comp (F.comp G)) (𝟙 H : H ⟶ H) c m).hom
      (𝟙 (H.χApp c (G.obj (F.obj (E.obj m)))) ▷ H.map ((E.comp (F.comp G)).χApp c m))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := H.map ((E.comp (F.comp G)).χApp c m)) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (hid H ((E.comp (F.comp G)).obj m))
  have hp₃ : IsChange T (postComparison (𝟙 E : E ⟶ E) ((F.comp G).comp H) c m).hom
      (((F.comp G).comp H).χApp c (E.obj m) ◁ ((F.comp G).comp H).map₂ (𝟙 (E.χApp c m)))
      (((F.comp G).comp H).map₂Iso (Iso.refl (𝟙 _)) ≪≫ ((F.comp G).comp H).mapId _)
      (((F.comp G).comp H).map₂Iso (Iso.refl (𝟙 _)) ≪≫ ((F.comp G).comp H).mapId _) :=
    IsChange.post (T := T) ((F.comp G).comp H).toPseudofunctor (A.toActionData.actLeft c)
      (((F.comp G).comp H).χApp c (E.obj m))
      (((F.comp G).comp H).χNat (𝟙 c) (𝟙 _)).symm
      (χNat_isChange ((F.comp G).comp H) c (Iso.refl (𝟙 _))) (hid E m)
  have hq₃ : IsChange T (preComparison E (assocTransformation F G H) c m).hom
      ((assocχIso F G H c (E.obj m)).hom ▷ H.map (G.map (F.map (E.χApp c m))))
      (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
    IsChange.pre (T := T) (y := H.map (G.map (F.map (E.χApp c m)))) (ρ_ _ ≪≫ (λ_ _).symm)
      (IsIdSquare.refl _) (A.toActionData.changed_isChange c (assocχIso F G H c (E.obj m)))
  rw [comp_comparison_hom', comp_comparison_hom']
  have h₀ := (A.toActionData.changed_isChange c (assocχIso (E.comp F) G H c m)).comp
    (A.toActionData.changed_isChange c (assocχIso E F (G.comp H) c m))
  erw [pentagonTransIso_app, pentagonTransIso_app]
  refine IsChange.mem ?_ h₀
  erw [← pentagon_change_eq]
  let θ : (E.comp F).comp G ⟶ E.comp (F.comp G) := assocTransformation E F G
  let φ : (F.comp G).comp H ⟶ F.comp (G.comp H) := assocTransformation F G H
  let ψ : (E.comp (F.comp G)).comp H ⟶ E.comp ((F.comp G).comp H) :=
    assocTransformation E (F.comp G) H
  have hs₁ : IsChange T ((hcompTransformation θ (𝟙 H)).comparison c m).hom _ _ _ :=
    (hp₁.comp hq₁).of_eq (comp_comparison_hom' (postTransformation θ H)
      (preTransformation (E.comp (F.comp G)) (𝟙 H)) c m)
  have hs₃ : IsChange T ((hcompTransformation (𝟙 E) φ).comparison c m).hom _ _ _ :=
    (hp₃.comp hq₃).of_eq (comp_comparison_hom' (postTransformation (𝟙 E) ((F.comp G).comp H))
      (preTransformation E φ) c m)
  have hψ : IsChange T (ψ.comparison c m).hom _ _ _ :=
    A.toActionData.changed_isChange c (assocχIso E (F.comp G) H c m)
  have hs₂ : IsChange T ((ψ ≫ hcompTransformation (𝟙 E) φ).comparison c m).hom _ _ _ :=
    (hψ.comp hs₃).of_eq (comp_comparison_hom' ψ (hcompTransformation (𝟙 E) φ) c m)
  exact hs₁.comp hs₂

end ModuleTwoFunctor

end HigherFusion
