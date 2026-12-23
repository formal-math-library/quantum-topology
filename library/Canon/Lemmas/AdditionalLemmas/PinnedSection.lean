import Canon.Lemmas.FurtherTheory.FusionLoops.Pinned.ChainPins

/-!
# Sections of the pinned space

A contraction of the row of objects of a bisimplicial space to its points marks the vertices of all
simplices at once.

## Main results

* `AdditionalLemmas.exists_pinned_section`: natural paths from the objects to points give a section of
  the map that forgets marks and paths.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat FurtherTheory.FusionLoops.HigherCat.Bridge

namespace AdditionalLemmas

/-- The map into a levelwise homotopy fibre product given by its components. -/
noncomputable def hoPullbackFunctorMk {J : Type*} [Category J] {T F G H : J ⥤ SSet.{u}}
    {f : F ⟶ H} {g : G ⟶ H} (a : T ⟶ F) (b : T ⟶ G) (p : T ⟶ H ⋙ ihom Δ[1])
    (h₀ : ∀ j, a.app j ≫ f.app j = p.app j ≫ pathSpace.ev _ 0)
    (h₁ : ∀ j, b.app j ≫ g.app j = p.app j ≫ pathSpace.ev _ 1) : T ⟶ hoPullbackFunctor f g where
  app j := hoPullback.mk (a.app j) (b.app j) (p.app j) (h₀ j) (h₁ j)
  naturality _ _ φ := (hoPullback.comp_mk _ _ _ _ _ _).trans ((hoPullback.mk_congr _ _
    (a.naturality φ) (b.naturality φ) (p.naturality φ)).trans
      (hoPullback.mk_map _ _ _ _ _ _ _ _ (f.naturality φ).symm (g.naturality φ).symm).symm)

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- A section over the row of objects gives a section over all rows. -/
theorem exists_pinned_section_of_row (s : (Y _⦋0⦌) ⟶ (pinned Y) _⦋0⦌)
    (hs : s ≫ (pinnedι Y).app (op ⦋0⦌) = 𝟙 _) : ∃ S : Y ⟶ pinned Y, S ≫ pinnedι Y = 𝟙 Y := by
  have hs' : ∀ b, s.app b ≫ ((pinnedι Y).app (op ⦋0⦌)).app b = 𝟙 _ := fun b =>
    congrArg (fun t => t.app b) hs
  have hop : ∀ (Y' : SimplicialObject (SimplicialObject SSet.{u})) {a a' : SimplexCategoryᵒᵖ}
      (θ : a ⟶ a') (b : SimplexCategoryᵒᵖ) (v : Fin (a'.unop.len + 1)),
      (Y'.map θ).app b ≫ vertexApp Y' a' b v = vertexApp Y' a b (θ.unop.toOrderHom v) :=
    fun Y' a a' θ b v => by
      rw [← NatTrans.comp_app, ← Y'.map_comp, ← Quiver.Hom.op_unop θ, ← op_comp,
        SimplexCategory.const_comp]
      rfl
  choose φ hφ hv using fun a b => exists_pinned_lift (Y := Y) (a := a) (b := b) (𝟙 _)
    (fun v => vertexApp Y a b v ≫ s.app b) fun v => by
      rw [Category.assoc, hs', Category.comp_id, Category.id_comp]
  refine ⟨{ app := fun a => { app := fun b => φ a b, naturality := fun b b' ψ => ?_ }
            naturality := fun a a' θ => ?_ }, ?_⟩
  · refine pinned_hom_ext ?_ fun v => ?_
    · rw [Category.assoc, hφ, Category.comp_id, Category.assoc,
        ((pinnedι Y).app a).naturality ψ, ← Category.assoc, hφ, Category.id_comp]
    · rw [Category.assoc, hv, Category.assoc, vertexApp, vertexApp, ← Category.assoc,
        (Y.map _).naturality ψ, Category.assoc, s.naturality, ((pinned Y).map _).naturality ψ,
        ← Category.assoc, ← Category.assoc, ← hv]
  · refine NatTrans.ext (funext fun b => pinned_hom_ext ?_ fun v => ?_)
    · have h := congrArg (fun t => t.app b) ((pinnedι Y).naturality θ)
      change ((Y.map θ).app b ≫ φ a' b) ≫ _ = (φ a b ≫ ((pinned Y).map θ).app b) ≫ _
      rw [Category.assoc, hφ, Category.comp_id, Category.assoc]
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ (Y.map θ).app b) (hφ a b).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (φ a b ≫ ·) h.symm)))
    · change ((Y.map θ).app b ≫ φ a' b) ≫ _ = (φ a b ≫ ((pinned Y).map θ).app b) ≫ _
      rw [Category.assoc, hv, Category.assoc, hop, hv, ← Category.assoc, hop]
  · exact NatTrans.ext (funext fun a => NatTrans.ext (funext fun b => hφ a b))

/-- Natural paths from the objects to points give a section of the map that forgets marks and
paths. -/
theorem exists_pinned_section (κ : (Y _⦋0⦌) ⟶ (Y _⦋0⦌) ⋙ ihom Δ[1])
    (τ : (Y _⦋0⦌) ⟶ discreteSpace (levelPoint Y 0))
    (h₀ : ∀ b, κ.app b ≫ pathSpace.ev _ 0 = 𝟙 _)
    (h₁ : ∀ b, κ.app b ≫ pathSpace.ev _ 1 = τ.app b ≫ (pointsMap (Y _⦋0⦌)).app b) :
    ∃ S : Y ⟶ pinned Y, S ≫ pinnedι Y = 𝟙 Y := by
  have hleg : ∀ b (v : Fin 1), ((vertexLeg Y).app (op ⦋0⦌)).app b ≫
      vertexPower.π (op ⦋0⦌) ((Y _⦋0⦌).obj b) v = 𝟙 _ := fun b v => by
    obtain rfl : v = 0 := Subsingleton.elim _ _
    change (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app b = 𝟙 _
    rw [SimplexCategory.const_eq_id, op_id, Y.map_id]
    rfl
  let β : (Y _⦋0⦌) ⟶ (vertexRows (discreteSpace (levelPoint Y 0))) _⦋0⦌ :=
    { app := fun b => vertexPower.lift _ fun _ => τ.app b
      naturality := fun b b' ψ => vertexPower.hom_ext fun v => τ.naturality ψ }
  have e₀ : ∀ b, (𝟙 (Y _⦋0⦌) : _).app b ≫ ((vertexLeg Y).app (op ⦋0⦌)).app b =
      (κ ≫ Functor.whiskerRight ((vertexLeg Y).app (op ⦋0⦌)) (ihom Δ[1])).app b ≫
        pathSpace.ev _ 0 := fun b => by
    refine Eq.trans ?_ ((congrArg (κ.app b ≫ ·) (pathSpace.map_ev _ _).symm).trans
      (Category.assoc _ _ _).symm)
    exact (congrArg (· ≫ _) (h₀ b).symm).trans (Category.assoc _ _ _)
  have e₁ : ∀ b, β.app b ≫ ((markLeg Y).app (op ⦋0⦌)).app b =
      (κ ≫ Functor.whiskerRight ((vertexLeg Y).app (op ⦋0⦌)) (ihom Δ[1])).app b ≫
        pathSpace.ev _ 1 := fun b => by
    refine Eq.trans ?_ ((congrArg (κ.app b ≫ ·) (pathSpace.map_ev _ _).symm).trans
      (Category.assoc _ _ _).symm)
    rw [← Category.assoc, h₁]
    refine vertexPower.hom_ext fun v => Eq.trans ?_ (((congrArg (_ ≫ ·) (hleg b v)).trans
      (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm)
    rfl
  exact exists_pinned_section_of_row (hoPullbackFunctorMk _ β _ e₀ e₁)
    (NatTrans.ext (funext fun b => hoPullback.mk_fst _ _ _ (e₀ b) (e₁ b)))

end AdditionalLemmas
