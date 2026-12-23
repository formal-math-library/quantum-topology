/-
Functors on filtered diagrams commute with the presentation of a diagram by its members.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.IndCompletion

/-!
# Functors on filtered diagrams and colimits

* `CategoryTheory.IndDiagram.isColimitMap`, `CategoryTheory.IndDiagram.isColimitMapRight`,
  `CategoryTheory.IndDiagram.isColimitMapLeft`: functors of one or two variables, applied to
  diagrams, preserve the colimit that presents a diagram by its members.
* `CategoryTheory.IndDiagram.isIso_of_isIso_embed`: a transformation between functors that preserve
  these colimits is an isomorphism when it is one at the objects of `M`.
-/

universe v u u₁ u₂

namespace CategoryTheory.IndDiagram

open Limits

variable {M : Type u} [Category.{v} M] {N : Type u₁} [Category.{v} N] {P : Type u₂} [Category.{v} P]

/-- A functor applied to diagrams preserves the presentation of a diagram by its members. -/
def isColimitMap (Φ : M ⥤ N) (X : IndDiagram M) : IsColimit ((map Φ).mapCocone X.cocone) where
  desc s := Hom.mk (fun j => Hom.at' (X := mapObj Φ (ofObj (X.F.obj j))) (s.ι.app j) ⟨⟨⟩⟩)
    fun {j _} u => congrArg
      (fun t => Hom.at' (X := mapObj Φ (ofObj (X.F.obj j))) t ⟨⟨⟩⟩) (s.w u)
  fac _ _ := hom_ext fun _ => (congrArg (Point.pre · _) (Φ.map_id _)).trans (Point.pre_id _)
  uniq _ _ h := hom_ext fun j =>
    ((congrArg (Point.pre · _) (Φ.map_id _)).trans (Point.pre_id _)).symm.trans
      (congrArg (fun t => Hom.at' (X := mapObj Φ (ofObj (X.F.obj j))) t ⟨⟨⟩⟩) (h j))

/-- A functor applied to the objects of `M`, as diagrams. -/
def embedCompMap (Φ : M ⥤ N) : embed ⋙ map Φ ≅ Φ ⋙ embed :=
  NatIso.ofComponents (fun m =>
    { hom := level (X := mapObj Φ (ofObj m)) (Y := ofObj (Φ.obj m)) (fun i => i)
        (fun _ => 𝟙 (Φ.obj m)) fun u => ⟨u, congrArg (· ≫ 𝟙 _) (Φ.map_id m)⟩
      inv := level (X := ofObj (Φ.obj m)) (Y := mapObj Φ (ofObj m)) (fun i => i)
        (fun _ => 𝟙 (Φ.obj m)) fun u => ⟨u, (congrArg (𝟙 _ ≫ ·) (Φ.map_id m)).symm⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Category.comp_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Category.comp_id _) })
    fun f => hom_ext fun _ =>
      congrArg Point.mk ((Category.comp_id (Φ.map f)).trans (Category.id_comp (Φ.map f)).symm)

variable (T : M ⥤ N ⥤ P)

/-- A functor of two variables applied to diagrams preserves the presentation of the second diagram
by its members. -/
def isColimitMapRight (X : IndDiagram M) (Y : IndDiagram N) :
    IsColimit (((map₂ T).obj X).mapCocone Y.cocone) where
  desc s := Hom.mk (fun i => Hom.at' (X := mapObj₂ T X (ofObj (Y.F.obj i.2))) (s.ι.app i.2)
    (i.1, ⟨⟨⟩⟩)) fun {i i'} u => by
      refine (Point.pre_pre ((T.obj (X.F.obj i'.1)).map (Y.F.map u.2))
        ((T.map (X.F.map u.1)).app (Y.F.obj i.2)) _).symm.trans ?_
      refine (congrArg (Point.pre _) (congrArg (fun t =>
        Hom.at' (X := mapObj₂ T X (ofObj (Y.F.obj i.2))) t (i'.1, ⟨⟨⟩⟩)) (s.w u.2))).trans ?_
      refine Eq.trans (congrArg (Point.pre · _) ?_)
        (Hom.pre_at' (X := mapObj₂ T X (ofObj (Y.F.obj i.2))) (s.ι.app i.2)
          (j := (i.1, ⟨⟨⟩⟩)) (j' := (i'.1, ⟨⟨⟩⟩)) (u.1, 𝟙 _))
      exact ((congrArg (_ ≫ ·) ((T.obj _).map_id _)).trans (Category.comp_id _)).symm
  fac _ _ := hom_ext fun _ =>
    (congrArg (Point.pre · _) ((T.obj _).map_id _)).trans (Point.pre_id _)
  uniq _ _ h := hom_ext fun i =>
    ((congrArg (Point.pre · _) ((T.obj _).map_id _)).trans (Point.pre_id _)).symm.trans
      (congrArg (fun t => Hom.at' (X := mapObj₂ T X (ofObj (Y.F.obj i.2))) t (i.1, ⟨⟨⟩⟩)) (h i.2))

/-- A functor of two variables applied to diagrams preserves the presentation of the first diagram
by its members. -/
def isColimitMapLeft (X : IndDiagram M) (Y : IndDiagram N) :
    IsColimit (((map₂ T).flip.obj Y).mapCocone X.cocone) where
  desc s := Hom.mk (fun i => Hom.at' (X := mapObj₂ T (ofObj (X.F.obj i.1)) Y) (s.ι.app i.1)
    (⟨⟨⟩⟩, i.2)) fun {i i'} u => by
      refine (congrArg (Point.pre · _) ((T.map (X.F.map u.1)).naturality (Y.F.map u.2)).symm).trans
        ((Point.pre_pre ((T.map (X.F.map u.1)).app (Y.F.obj i'.2))
          ((T.obj (X.F.obj i.1)).map (Y.F.map u.2)) _).symm.trans ?_)
      refine (congrArg (Point.pre _) (congrArg (fun t =>
        Hom.at' (X := mapObj₂ T (ofObj (X.F.obj i.1)) Y) t (⟨⟨⟩⟩, i'.2)) (s.w u.1))).trans ?_
      refine Eq.trans (congrArg (Point.pre · _) ?_)
        (Hom.pre_at' (X := mapObj₂ T (ofObj (X.F.obj i.1)) Y) (s.ι.app i.1)
          (j := (⟨⟨⟩⟩, i.2)) (j' := (⟨⟨⟩⟩, i'.2)) (𝟙 _, u.2))
      exact ((congrArg (· ≫ _) (NatTrans.congr_app (T.map_id _) _)).trans
        (Category.id_comp _)).symm
  fac _ _ := hom_ext fun _ =>
    (congrArg (Point.pre · _) (NatTrans.congr_app (T.map_id _) _)).trans (Point.pre_id _)
  uniq _ _ h := hom_ext fun i =>
    ((congrArg (Point.pre · _) (NatTrans.congr_app (T.map_id _) _)).trans
      (Point.pre_id _)).symm.trans
        (congrArg (fun t => Hom.at' (X := mapObj₂ T (ofObj (X.F.obj i.1)) Y) t (⟨⟨⟩⟩, i.2)) (h i.1))

/-- A functor of two variables applied to the objects of `M` and `N`, as diagrams. -/
def compEmbedIso : T ⋙ (Functor.whiskeringRight N P (IndDiagram P)).obj embed ≅
    embed ⋙ map₂ T ⋙ (Functor.whiskeringLeft N (IndDiagram N) (IndDiagram P)).obj embed :=
  NatIso.ofComponents (fun m => NatIso.ofComponents (fun n =>
    { hom := level (X := ofObj ((T.obj m).obj n)) (Y := mapObj₂ T (ofObj m) (ofObj n))
        (fun _ => (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (fun _ => 𝟙 ((T.obj m).obj n)) fun _ => ⟨𝟙 _, by simp⟩
      inv := level (X := mapObj₂ T (ofObj m) (ofObj n)) (Y := ofObj ((T.obj m).obj n))
        (fun _ => ⟨⟨⟩⟩) (fun _ => 𝟙 ((T.obj m).obj n)) fun _ => ⟨𝟙 _, by simp⟩
      hom_inv_id := hom_ext fun _ => congrArg Point.mk (Category.comp_id _)
      inv_hom_id := hom_ext fun _ => congrArg Point.mk (Category.comp_id _) })
    fun g => hom_ext fun _ => congrArg Point.mk
      ((Category.comp_id ((T.obj m).map g)).trans (Category.id_comp ((T.obj m).map g)).symm))
    fun f => NatTrans.ext <| funext fun n => hom_ext fun _ => congrArg Point.mk
      ((Category.comp_id ((T.map f).app n)).trans (Category.id_comp ((T.map f).app n)).symm)

theorem rep_compEmbedIso_inv (m : M) (n : N) : Rep (X := mapObj₂ T (ofObj m) (ofObj n))
    (Y := ofObj ((T.obj m).obj n)) (j := (⟨⟨⟩⟩, ⟨⟨⟩⟩)) (k := ⟨⟨⟩⟩)
      (((compEmbedIso T).inv.app m).app n) (𝟙 ((T.obj m).obj n)) :=
  rfl

/-- A transformation between functors that preserve the presentations of diagrams by their members
is an isomorphism when it is one at the objects of `M`. -/
theorem isIso_of_isIso_embed {L : Type*} [Category* L] {G G' : IndDiagram M ⥤ L} (γ : G ⟶ G')
    (hG : ∀ X : IndDiagram M, Nonempty (IsColimit (G.mapCocone X.cocone)))
    (hG' : ∀ X : IndDiagram M, Nonempty (IsColimit (G'.mapCocone X.cocone)))
    (h : ∀ m, IsIso (γ.app (embed.obj m))) : IsIso γ := by
  have (X : IndDiagram M) : IsIso (γ.app X) := by
    have : ∀ j, IsIso ((Functor.whiskerLeft (X.F ⋙ embed) γ).app j) := fun j => h _
    have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (X.F ⋙ embed) γ)
    let e : G.obj X ≅ G'.obj X := (hG X).some.coconePointsIsoOfNatIso (hG' X).some
      (asIso (Functor.whiskerLeft (X.F ⋙ embed) γ))
    have he : γ.app X = e.hom := (hG X).some.hom_ext fun j =>
      (γ.naturality (X.cocone.ι.app j)).trans
        (IsColimit.comp_coconePointsIsoOfNatIso_hom (hG X).some (hG' X).some
          (asIso (Functor.whiskerLeft (X.F ⋙ embed) γ)) j).symm
    exact he ▸ e.isIso_hom
  exact NatIso.isIso_of_isIso_app γ

end CategoryTheory.IndDiagram
