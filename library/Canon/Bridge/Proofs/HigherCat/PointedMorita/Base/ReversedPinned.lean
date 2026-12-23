import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Marked
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Reversed

/-!
# Pinned spaces read backwards

Permuting the vertices of every simplex identifies the pinned space of a bisimplicial space read
backwards with the pinned space read backwards, compatibly with the map forgetting marks and with
maps of bisimplicial spaces.  So a bisimplicial space isomorphic to itself read backwards has a
pinned space of the same kind.

## Main definitions and results

* `HigherCat.Bridge.pinnedReverse`, `pinnedReverse_hom_comp_pinnedι`
* `HigherCat.Bridge.pinnedReverseIso`, `pinnedReverseIso_hom_comp_pinnedι`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {Z Z' : SimplicialObject SSet.{u}} {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

section Rows

variable {A B C A' B' C' A'' B'' C'' : SimplicialObject (SimplicialObject SSet.{u})}
  {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'} {f'' : A'' ⟶ C''} {g'' : B'' ⟶ C''}
  {α α₂ : A ⟶ A'} {β β₂ : B ⟶ B'} {γ γ₂ : C ⟶ C'}

/-- Maps of homotopy fibre products compose row by row. -/
theorem hoPullbackRows.map_map (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g') {α' : A' ⟶ A''}
    {β' : B' ⟶ B''} {γ' : C' ⟶ C''} (k₁ : f' ≫ γ' = α' ≫ f'') (k₂ : g' ≫ γ' = β' ≫ g'') :
    hoPullbackRows.map α β γ h₁ h₂ ≫ hoPullbackRows.map α' β' γ' k₁ k₂ =
      hoPullbackRows.map (f := f) (g := g) (f' := f'') (g' := g'') (α ≫ α') (β ≫ β') (γ ≫ γ')
        (by rw [← Category.assoc, h₁, Category.assoc, k₁, Category.assoc])
        (by rw [← Category.assoc, h₂, Category.assoc, k₂, Category.assoc]) :=
  NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    hoPullback.map_comp _ _ _ (congrArg (fun t => (t.app a).app b) h₁)
      (congrArg (fun t => (t.app a).app b) h₂) _ _ _ (congrArg (fun t => (t.app a).app b) k₁)
      (congrArg (fun t => (t.app a).app b) k₂)))

/-- Equal maps of cospans give equal maps of homotopy fibre products. -/
theorem hoPullbackRows.map_congr (h₁ : f ≫ γ = α ≫ f') (h₂ : g ≫ γ = β ≫ g')
    (k₁ : f ≫ γ₂ = α₂ ≫ f') (k₂ : g ≫ γ₂ = β₂ ≫ g') (eα : α = α₂) (eβ : β = β₂) (eγ : γ = γ₂) :
    hoPullbackRows.map α β γ h₁ h₂ = hoPullbackRows.map α₂ β₂ γ₂ k₁ k₂ := by
  subst eα eβ eγ
  rfl

/-- The identity maps of cospans give the identity. -/
theorem hoPullbackRows.map_id :
    hoPullbackRows.map (f := f) (g := g) (𝟙 A) (𝟙 B) (𝟙 C)
      ((Category.comp_id f).trans (Category.id_comp f).symm)
      ((Category.comp_id g).trans (Category.id_comp g).symm) = 𝟙 (hoPullbackRows f g) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun _ => hoPullback.map_id _ _))

end Rows

/-- The families over the vertices, with the vertices in the opposite order. -/
noncomputable def vertexReverse (Z : SimplicialObject SSet.{u}) :
    reverseFirst.obj (vertexRows Z) ⟶ vertexRows Z where
  app a :=
    { app := fun b => vertexPower.lift a fun v => vertexPower.π a (Z.obj b) v.rev
      naturality := fun _ _ _ => rfl }
  naturality a a' φ := by
    refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun v => ?_)
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
    show (fun w => s w) ((SimplexCategory.rev.map φ.unop).toOrderHom v.rev) =
      s (φ.unop.toOrderHom v).rev
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

/-- Reversing the vertices twice changes nothing. -/
theorem vertexReverse_vertexReverse (Z : SimplicialObject SSet.{u}) (a : SimplexCategoryᵒᵖ) :
    (vertexReverse Z).app a ≫ (vertexReverse Z).app a = 𝟙 _ :=
  NatTrans.ext (funext fun b => vertexPower.hom_ext fun v => by
    show vertexPower.π a (Z.obj b) v.rev.rev = vertexPower.π a (Z.obj b) v
    rw [Fin.rev_rev])

/-- Reversing the vertices is natural. -/
theorem vertexReverse_naturality (φ : Z ⟶ Z') :
    reverseFirst.map (vertexRowsMap φ) ≫ vertexReverse Z' = vertexReverse Z ≫ vertexRowsMap φ :=
  rfl

theorem vertexLeg_vertexReverse (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    reverseFirst.map (vertexLeg Y) ≫ vertexReverse (Y _⦋0⦌) =
      𝟙 (reverseFirst.obj Y) ≫ vertexLeg (reverseFirst.obj Y) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b =>
    vertexPower.hom_ext fun v => ?_))
  show (Y.map (SimplexCategory.const ⦋0⦌ a.unop v.rev).op).app b =
    (Y.map (SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ a.unop v)).op).app b
  exact congrArg (fun θ : ⦋0⦌ ⟶ a.unop => (Y.map θ.op).app b)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))

theorem markLeg_vertexReverse (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    reverseFirst.map (markLeg Y) ≫ vertexReverse (Y _⦋0⦌) =
      vertexReverse (discreteSpace (levelPoint Y 0)) ≫ markLeg (reverseFirst.obj Y) :=
  vertexReverse_naturality _

/-- The map from the pinned space read backwards to the pinned space of the space read
backwards. -/
noncomputable def pinnedReverseHom (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    reverseFirst.obj (pinned Y) ⟶ pinned (reverseFirst.obj Y) :=
  hoPullbackRows.map (f := reverseFirst.map (vertexLeg Y)) (g := reverseFirst.map (markLeg Y))
    (𝟙 _) (vertexReverse _) (vertexReverse _) (vertexLeg_vertexReverse Y)
    (markLeg_vertexReverse Y)

instance (Y : SimplicialObject (SimplicialObject SSet.{u})) : IsIso (pinnedReverseHom Y) := by
  have : ∀ a, IsIso ((pinnedReverseHom Y).app a) := fun a => by
    have : ∀ b, IsIso (((pinnedReverseHom Y).app a).app b) := fun b => by
      have hi : ∀ W : SimplicialObject SSet.{u},
          IsIso (((vertexReverse W).app a).app b) := fun W =>
        ⟨((vertexReverse W).app a).app b,
          congrArg (fun t => t.app b) (vertexReverse_vertexReverse W a),
          congrArg (fun t => t.app b) (vertexReverse_vertexReverse W a)⟩
      have := hi (Y _⦋0⦌)
      have := hi (discreteSpace (levelPoint Y 0))
      exact hoPullback.isIso_map (𝟙 ((Y.obj a).obj b))
        (((vertexReverse (discreteSpace (levelPoint Y 0))).app a).app b)
        (((vertexReverse (Y _⦋0⦌)).app a).app b)
        (congrArg (fun t => (t.app a).app b) (vertexLeg_vertexReverse Y))
        (congrArg (fun t => (t.app a).app b) (markLeg_vertexReverse Y))
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- **The pinned space read backwards** is the pinned space of the space read backwards. -/
noncomputable def pinnedReverse (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    reverseFirst.obj (pinned Y) ≅ pinned (reverseFirst.obj Y) :=
  asIso (pinnedReverseHom Y)

/-- Reading backwards commutes with forgetting marks. -/
theorem pinnedReverse_hom_comp_pinnedι (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    (pinnedReverse Y).hom ≫ pinnedι (reverseFirst.obj Y) = reverseFirst.map (pinnedι Y) := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => ?_))
  refine (hoPullback.map_fst (𝟙 ((Y.obj _).obj b)) _ _
    (congrArg (fun t => (t.app a).app b) (vertexLeg_vertexReverse Y))
    (congrArg (fun t => (t.app a).app b) (markLeg_vertexReverse Y))).trans ?_
  exact Category.comp_id _

theorem pinnedMap_id (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    pinnedMap (𝟙 Y) = 𝟙 (pinned Y) :=
  (hoPullbackRows.map_congr _ _ _ _ rfl rfl rfl).trans hoPullbackRows.map_id

theorem pinnedMap_comp {Y'' : SimplicialObject (SimplicialObject SSet.{u})} (φ : Y ⟶ Y')
    (ψ : Y' ⟶ Y'') : pinnedMap φ ≫ pinnedMap ψ = pinnedMap (φ ≫ ψ) :=
  (hoPullbackRows.map_map _ _ _ _).trans (hoPullbackRows.map_congr _ _ _ _ rfl rfl rfl)

/-- A bisimplicial space isomorphic to itself read backwards has such a pinned space. -/
noncomputable def pinnedReverseIso (e : reverseFirst.obj Y ≅ Y) :
    reverseFirst.obj (pinned Y) ≅ pinned Y :=
  pinnedReverse Y ≪≫
    { hom := pinnedMap e.hom
      inv := pinnedMap e.inv
      hom_inv_id := by rw [pinnedMap_comp, e.hom_inv_id, pinnedMap_id]
      inv_hom_id := by rw [pinnedMap_comp, e.inv_hom_id, pinnedMap_id] }

/-- The isomorphism of pinned spaces lies over that of the spaces. -/
theorem pinnedReverseIso_hom_comp_pinnedι (e : reverseFirst.obj Y ≅ Y) :
    (pinnedReverseIso e).hom ≫ pinnedι Y = reverseFirst.map (pinnedι Y) ≫ e.hom := by
  rw [← pinnedReverse_hom_comp_pinnedι, Category.assoc]
  show ((pinnedReverse Y).hom ≫ pinnedMap e.hom) ≫ pinnedι Y = _
  rw [Category.assoc, pinnedMap_comp_pinnedι]

end HigherCat.Bridge
