/-
The universal property of the generated category.
-/
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Extension

/-!
# The universal property of the box

A right exact linear functor `G` on the generated category is determined by its restriction
along the box: `G p` corepresents the maps from `p` to the presheaves of maps out of that
restriction.  So restriction along the box is fully faithful, and by the extension it reaches
every right exact bilinear functor.

* `FieldTheoryResults.TVRT.boxComp`: restriction along the box.
* `FieldTheoryResults.TVRT.bijective_unitMap_comp`: `G p` corepresents.
* `FieldTheoryResults.TVRT.existsUnique_natTrans`: restriction is fully faithful.
* `FieldTheoryResults.TVRT.exists_extension`: it reaches every right exact bilinear functor.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

noncomputable section

namespace FieldTheoryResults.TVRT

variable {k : Type u} [Field k] {A B : Type u} [SmallCategory A] [SmallCategory B]
  [Preadditive A] [Linear k A] [HasFiniteColimits A]
  [Preadditive B] [Linear k B] [HasFiniteColimits B]
  {E : Type w} [Category.{u} E] [Preadditive E] [Linear k E]

/-- The restriction of a functor along the box. -/
abbrev boxComp (G : Generated k A B ⥤ E) : A ⥤ B ⥤ E :=
  box k A B ⋙ (Functor.whiskeringRight B (Generated k A B) E).obj G

variable (G : Generated k A B ⥤ E) [G.Additive] [G.Linear k] [PreservesFiniteColimits G]

/-- The restriction of a right exact linear functor gives bi-left-exact presheaves. -/
theorem isBilex_boxComp (e : E) : IsBilex ((homPresheaf k (boxComp G)).obj e) := by
  have : ∀ a, ((boxComp G).obj a).Additive := fun a =>
    have := additive_box_obj (k := k) (B := B) a
    inferInstanceAs (((box k A B).obj a) ⋙ G).Additive
  have : ∀ b, ((boxComp G).flip.obj b).Additive := fun b =>
    have := additive_box_flip_obj (k := k) (A := A) b
    inferInstanceAs (((box k A B).flip.obj b) ⋙ G).Additive
  have : ∀ a, ((boxComp G).obj a).Linear k := fun a =>
    have := additive_box_obj (k := k) (B := B) a
    have := linear_box_obj (k := k) (B := B) a
    inferInstanceAs ((((box k A B).obj a) ⋙ G).Linear k)
  have : ∀ b, ((boxComp G).flip.obj b).Linear k := fun b =>
    have := additive_box_flip_obj (k := k) (A := A) b
    have := linear_box_flip_obj (k := k) (A := A) b
    inferInstanceAs ((((box k A B).flip.obj b) ⋙ G).Linear k)
  have : ∀ a, PreservesFiniteColimits ((boxComp G).obj a) := fun a =>
    have := preservesFiniteColimits_box_obj (k := k) (B := B) a
    comp_preservesFiniteColimits _ G
  have : ∀ b, PreservesFiniteColimits ((boxComp G).flip.obj b) := fun b =>
    have := preservesFiniteColimits_box_flip_obj (k := k) (A := A) b
    comp_preservesFiniteColimits ((box k A B).flip.obj b) G
  exact isBilex_homPresheaf (boxComp G) e

/-- The presheaves of maps out of the restriction. -/
abbrev boxHom : E ⥤ BilexCat k A B :=
  homFunctor (boxComp G) (isBilex_boxComp G)

/-- Restriction of values along any morphism of pairs. -/
theorem boxEquiv_map_comp {q q' : A × B} (g : q ⟶ q') {p : Generated k A B}
    (x : ((box k A B).obj q'.1).obj q'.2 ⟶ p) :
    boxEquiv (((box k A B).map g.1).app q.2 ≫ ((box k A B).obj q'.1).map g.2 ≫ x) =
      p.obj.obj.map g.op (boxEquiv x) := by
  rw [boxEquiv_map_fst_comp, boxEquiv_map_snd_comp, ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun h : q ⟶ q' => p.obj.obj.map h.op (boxEquiv x))
    (Prod.ext (Category.comp_id g.1) (Category.id_comp g.2))

/-- The unit of the corepresentation: an element of `p` is sent to the image of its map. -/
def unitMap (p : Generated k A B) : p.obj ⟶ (boxHom G).obj (G.obj p) :=
  ObjectProperty.homMk
    { app := fun q => ModuleCat.ofHom
        { toFun := fun s => G.map ((boxEquiv (a := q.unop.1) (b := q.unop.2)).symm s)
          map_add' := fun s t => by
            refine Eq.trans (congrArg G.map ?_) G.map_add
            apply boxEquiv.injective
            rw [boxEquiv_add]
            simp
          map_smul' := fun r s => by
            refine Eq.trans (congrArg G.map ?_) (G.map_smul r _)
            apply boxEquiv.injective
            rw [boxEquiv_smul]
            simp }
      naturality := fun q q' g => ModuleCat.hom_ext <| LinearMap.ext fun s => by
        refine Eq.trans ?_ (homPresheaf_map_apply (boxComp G) g.unop (G.obj p) _).symm
        refine Eq.trans ?_ ((G.map_comp _ _).trans (congrArg _ (G.map_comp _ _)))
        refine congrArg G.map (boxEquiv.injective ?_)
        rw [Equiv.apply_symm_apply, boxEquiv_map_comp, Equiv.apply_symm_apply]
        rfl }

/-- The unit is natural. -/
theorem unitMap_naturality {p q : Generated k A B} (f : p ⟶ q) :
    unitMap G p ≫ (boxHom G).map (G.map f) = f.hom ≫ unitMap G q :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun r =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => by
      refine (G.map_comp ((boxEquiv (a := r.unop.1) (b := r.unop.2)).symm s) f).symm.trans ?_
      refine congrArg G.map (boxEquiv.injective ?_)
      rw [boxEquiv_comp, Equiv.apply_symm_apply]
      exact (boxEquiv.apply_symm_apply _).symm

/-- At a box the comparison evaluates to the map itself. -/
theorem genEquiv_unitMap_comp {a : A} {b : B} {e : E}
    (x : G.obj (((box k A B).obj a).obj b) ⟶ e) :
    genEquiv (p := (a, b)) (unitMap G (((box k A B).obj a).obj b) ≫ (boxHom G).map x) = x := by
  refine (genEquiv_comp (unitMap G (((box k A B).obj a).obj b)) ((boxHom G).map x)).trans ?_
  refine Eq.trans ?_ (Category.id_comp x)
  refine congrArg (fun t => t ≫ x) ?_
  refine ((congrArg genEquiv (Category.id_comp _).symm).trans
    (genEquiv_comp (𝟙 _) (unitMap G (((box k A B).obj a).obj b)))).trans ?_
  refine Eq.trans (congrArg G.map ?_) (G.map_id _)
  exact boxEquiv.symm_apply_eq.2 rfl

/-- A right exact linear functor on the generated category corepresents the maps to the
presheaves of maps out of its restriction. -/
theorem bijective_unitMap_comp (p : Generated k A B) (e : E) :
    Function.Bijective fun x : G.obj p ⟶ e => unitMap G p ≫ (boxHom G).map x := by
  let Q : ObjectProperty (BilexCat k A B) := fun X => ∃ h : generated k A B X,
    ∀ e, Function.Bijective fun x : G.obj ⟨X, h⟩ ⟶ e => unitMap G ⟨X, h⟩ ≫ (boxHom G).map x
  suffices hQ : generated k A B ≤ Q by
    obtain ⟨_, h⟩ := hQ p.obj p.property
    exact h e
  have : (generated k A B).IsClosedUnderIsomorphisms := by
    unfold generated
    infer_instance
  have : Q.IsClosedUnderIsomorphisms := ⟨fun {X Y} i ⟨hX, h⟩ => by
    have hY : generated k A B Y := (generated k A B).prop_of_iso i hX
    refine ⟨hY, fun e => ?_⟩
    let j : (⟨X, hX⟩ : Generated k A B) ≅ ⟨Y, hY⟩ := (generated k A B).isoMk i
    have := ((Iso.homFromEquiv i).bijective.comp (h e)).comp
      (Iso.homFromEquiv (G.mapIso j).symm).bijective
    convert this using 1
    funext x
    change unitMap G ⟨Y, hY⟩ ≫ (boxHom G).map x =
      i.inv ≫ unitMap G ⟨X, hX⟩ ≫ (boxHom G).map (G.map j.hom ≫ x)
    rw [Functor.map_comp, ← Category.assoc (unitMap G ⟨X, hX⟩), unitMap_naturality]
    exact (i.inv_hom_id_assoc _).symm.trans (congrArg (i.inv ≫ ·) (Category.assoc _ _ _).symm)⟩
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ⟨?_⟩) ?_
  · rintro X ⟨c⟩
    have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
    obtain ⟨_⟩ := (Arrow.finite_iff J).1 this
    have hc : ∀ j, generated k A B (c.diag.obj j) := fun j => (c.prop_diag_obj j).1
    have : (generated k A B).IsClosedUnderColimitsOfShape J :=
      ObjectProperty.isClosedUnderColimitsOfShape_colimitsCardinalClosure _ _ J hJ
    have hX : generated k A B X := (generated k A B).prop_of_isColimit c.isColimit hc
    refine ⟨hX, fun e => ?_⟩
    let D : J ⥤ Generated k A B := (generated k A B).lift c.diag hc
    let d : Cocone D :=
      { pt := ⟨X, hX⟩
        ι :=
          { app := fun j => ObjectProperty.homMk (c.ι.app j)
            naturality := fun i j f => ObjectProperty.hom_ext _ (c.ι.naturality f) } }
    have hι : IsColimit ((generated k A B).ι.mapCocone d) := c.isColimit
    have hG : IsColimit (G.mapCocone d) :=
      isColimitOfPreserves G (isColimitOfReflects (generated k A B).ι hι)
    have key : ∀ j (x : G.obj ⟨X, hX⟩ ⟶ e),
        c.ι.app j ≫ unitMap G ⟨X, hX⟩ ≫ (boxHom G).map x =
          unitMap G (D.obj j) ≫ (boxHom G).map (G.map (d.ι.app j) ≫ x) := fun j x => by
      rw [Functor.map_comp, ← Category.assoc (unitMap G (D.obj j)), unitMap_naturality,
        Category.assoc]
      rfl
    refine ⟨fun x y hxy => hG.hom_ext fun j => ((c.prop_diag_obj j).2 e).1 ?_, fun z => ?_⟩
    · exact (key j x).symm.trans ((congrArg (c.ι.app j ≫ ·) hxy).trans (key j y))
    · choose x hx using fun j => ((c.prop_diag_obj j).2 e).2 (c.ι.app j ≫ z)
      let s : Cocone (D ⋙ G) :=
        { pt := e
          ι :=
            { app := x
              naturality := fun i j f => by
                refine Eq.trans (((c.prop_diag_obj i).2 e).1 ?_) (Category.comp_id _).symm
                refine Eq.trans ?_ ((reassoc_of% (c.w f)) z |>.trans (hx i).symm)
                change unitMap G (D.obj i) ≫ (boxHom G).map (G.map (D.map f) ≫ x j) = _
                rw [Functor.map_comp, ← Category.assoc (unitMap G (D.obj i)), unitMap_naturality,
                  Category.assoc]
                exact congrArg (c.diag.map f ≫ ·) (hx j) } }
      refine ⟨hG.desc s, c.isColimit.hom_ext fun j => ?_⟩
      refine (key j _).trans (Eq.trans ?_ (hx j))
      exact congrArg (fun t => unitMap G (D.obj j) ≫ (boxHom G).map t) (hG.fac s j)
  · rintro _ ⟨⟨a, b⟩⟩
    refine ⟨ObjectProperty.le_colimitsCardinalClosure _ _ _ (ObjectProperty.ofObj_apply gen (a, b)),
      fun e => ?_⟩
    refine ⟨fun x y hxy => (genEquiv_unitMap_comp G x).symm.trans
      ((congrArg genEquiv hxy).trans (genEquiv_unitMap_comp G y)),
      fun z => ⟨genEquiv z, genEquiv.injective (genEquiv_unitMap_comp G _)⟩⟩

/-- Maps out of `G p` are maps of presheaves. -/
def unitEquiv (p : Generated k A B) (e : E) : (G.obj p ⟶ e) ≃ (p.obj ⟶ (boxHom G).obj e) :=
  Equiv.ofBijective _ (bijective_unitMap_comp G p e)

/-- The map with a given map of presheaves. -/
theorem unitMap_comp_unitEquiv_symm (p : Generated k A B) (e : E)
    (z : p.obj ⟶ (boxHom G).obj e) :
    unitMap G p ≫ (boxHom G).map ((unitEquiv G p e).symm z) = z :=
  (unitEquiv G p e).apply_symm_apply z

variable (G' : Generated k A B ⥤ E) [G'.Additive] [G'.Linear k] [PreservesFiniteColimits G']

/-- A transformation of restrictions acts on the presheaves of maps. -/
def boxHomMap (η : boxComp G ⟶ boxComp G') (e : E) : (boxHom G').obj e ⟶ (boxHom G).obj e :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (Functor.uncurry.map η))
    ((linearYoneda k E).obj e))

/-- The action is natural. -/
theorem boxHomMap_naturality (η : boxComp G ⟶ boxComp G') {e e' : E} (g : e ⟶ e') :
    (boxHom G').map g ≫ boxHomMap G G' η e' = boxHomMap G G' η e ≫ (boxHom G).map g :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => (Category.assoc _ x g).symm

/-- A transformation of restrictions comes from exactly one transformation. -/
theorem existsUnique_natTrans (η : boxComp G ⟶ boxComp G') :
    ∃! θ : G ⟶ G', ∀ a b, θ.app (((box k A B).obj a).obj b) = (η.app a).app b := by
  let θ : G ⟶ G' :=
    { app := fun p => (unitEquiv G p (G'.obj p)).symm
        (unitMap G' p ≫ boxHomMap G G' η (G'.obj p))
      naturality := fun p q f => (unitEquiv G p (G'.obj q)).injective <| by
        change unitMap G p ≫ (boxHom G).map (_ ≫ _) = unitMap G p ≫ (boxHom G).map (_ ≫ _)
        rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, unitMap_naturality,
          Category.assoc, ← Category.assoc (unitMap G p)]
        rw [unitMap_comp_unitEquiv_symm, unitMap_comp_unitEquiv_symm]
        rw [Category.assoc, ← boxHomMap_naturality, ← Category.assoc (unitMap G' p),
          unitMap_naturality, Category.assoc] }
  refine ⟨θ, fun a b => ?_, fun θ' hθ' => ?_⟩
  · let P := ((box k A B).obj a).obj b
    have h := genEquiv_unitMap_comp G (θ.app P)
    refine h.symm.trans ((congrArg (genEquiv (p := (a, b)))
      (unitMap_comp_unitEquiv_symm G P _ _)).trans ((genEquiv_comp _ _).trans ?_))
    refine (congrArg (fun t => (boxHomMap G G' η (G'.obj P)).hom.app (op (a, b)) t) ?_).trans
      (Category.comp_id _)
    exact (congrArg (genEquiv (p := (a, b))) ((congrArg (unitMap G' P ≫ ·)
      ((boxHom G').map_id _)).trans (Category.comp_id _)).symm).trans
      (genEquiv_unitMap_comp G' (𝟙 (G'.obj P)))
  · refine NatTrans.ext (funext fun p => ((unitEquiv G p (G'.obj p)).symm_apply_eq.2 ?_).symm)
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun r =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_)))
    let y := (boxEquiv (a := r.unop.1) (b := r.unop.2) (H := p)).symm s
    change (η.app r.unop.1).app r.unop.2 ≫ G'.map y = G.map y ≫ θ'.app p
    rw [θ'.naturality, hθ']

/-- Every right exact bilinear functor is a restriction. -/
theorem exists_extension [HasFiniteColimits E] (T : A ⥤ B ⥤ E) [∀ a, (T.obj a).Additive]
    [∀ b, (T.flip.obj b).Additive] [∀ a, (T.obj a).Linear k] [∀ b, (T.flip.obj b).Linear k]
    [∀ a, PreservesFiniteColimits (T.obj a)] [∀ b, PreservesFiniteColimits (T.flip.obj b)] :
    ∃ (F : Generated k A B ⥤ E) (_ : F.Additive), F.Linear k ∧ PreservesFiniteColimits F ∧
      Nonempty (boxComp F ≅ T) :=
  ⟨extension T (isBilex_homPresheaf T), additive_extension _ _, linear_extension _ _,
    preservesFiniteColimits_extension _ _, ⟨boxExtensionIso _ _⟩⟩

end FieldTheoryResults.TVRT

end
