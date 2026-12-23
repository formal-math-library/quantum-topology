import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.StringDiagram

/-!
# Restrictions of the 1-cells and 2-cells of `Rex_k` of level diagrams

A place of a restriction of a level diagram is a place of the level diagram itself, with the same
family of categories, 1-cells and 2-cells.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.Points.Place.base`: the functor between the categories of places.
* `ComparisonTheorems.TCPresentation.Points.Place.arrows_base`,
  `ComparisonTheorems.TCPresentation.Points.Place.arrowComp_base`: the 1-cells and 2-cells.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k]

section

variable {n₀ n₁ n₂ r₀ r₁ r₂ N₀ N₁ N₂ : ℕ} {L L' : LevelData k n₀ (Fin (r₀ + 1))}
  {M M' : LevelData k n₁ (Fin (r₁ + 1))} {O O' : LevelData k n₂ (Fin (r₂ + 1))}
  {e₀ : Fin N₀ ≃ Fin n₀ × Fin r₀} {e₁ : Fin N₁ ≃ Fin n₁ × Fin r₁} {e₂ : Fin N₂ ≃ Fin n₂ × Fin r₂}
  {f : levelFamily L e₀ ⟶ levelFamily M e₁} {f' : levelFamily L' e₀ ⟶ levelFamily M' e₁}
  {g : levelFamily M e₁ ⟶ levelFamily O e₂} {g' : levelFamily M' e₁ ⟶ levelFamily O' e₂}
  {h : levelFamily L e₀ ⟶ levelFamily O e₂} {h' : levelFamily L' e₀ ⟶ levelFamily O' e₂}
  {F : LevelPoint L ⥤ LevelPoint M} {F' : LevelPoint L' ⥤ LevelPoint M'}
  {G : LevelPoint M ⥤ LevelPoint O} {G' : LevelPoint M' ⥤ LevelPoint O'}
  {H : LevelPoint L ⥤ LevelPoint O} {H' : LevelPoint L' ⥤ LevelPoint O'}
  {εf : LevelPoint.bigSpine L e₀ ⋙ f.functor ≅ F ⋙ LevelPoint.bigSpine M e₁}
  {εf' : LevelPoint.bigSpine L' e₀ ⋙ f'.functor ≅ F' ⋙ LevelPoint.bigSpine M' e₁}
  {εg : LevelPoint.bigSpine M e₁ ⋙ g.functor ≅ G ⋙ LevelPoint.bigSpine O e₂}
  {εg' : LevelPoint.bigSpine M' e₁ ⋙ g'.functor ≅ G' ⋙ LevelPoint.bigSpine O' e₂}
  {εh : LevelPoint.bigSpine L e₀ ⋙ h.functor ≅ H ⋙ LevelPoint.bigSpine O e₂}
  {εh' : LevelPoint.bigSpine L' e₀ ⋙ h'.functor ≅ H' ⋙ LevelPoint.bigSpine O' e₂}
  {c : F ⋙ G ≅ H} {c' : F' ⋙ G' ≅ H'}

/-- The 2-cells from composites of 1-cells between the families of equal level diagrams that are
read as the same isomorphisms agree. -/
theorem compCell_heq (hL : L = L') (hM : M = M') (hO : O = O') (hf : f ≍ f') (hg : g ≍ g')
    (hh : h ≍ h') (hF : F ≍ F') (hG : G ≍ G') (hH : H ≍ H') (hεf : εf ≍ εf') (hεg : εg ≍ εg')
    (hεh : εh ≍ εh') (hc : c ≍ c') (hi : f.index ≫ g.index = h.index)
    (hi' : f'.index ≫ g'.index = h'.index) :
    compCell εf εg εh c hi ≍ compCell εf' εg' εh' c' hi' := by
  subst hL hM hO
  cases eq_of_heq hf
  cases eq_of_heq hg
  cases eq_of_heq hh
  cases eq_of_heq hF
  cases eq_of_heq hG
  cases eq_of_heq hH
  cases eq_of_heq hεf
  cases eq_of_heq hεg
  cases eq_of_heq hεh
  cases eq_of_heq hc
  rfl

end

namespace Place

variable {m a m' a' : ℕ} {L M O : LevelData k m (Fin (a + 1))}

/-- The places of the restrictions of level diagrams as places of level diagrams. -/
@[simps]
def base (φ₀ : ColourMap m' m) (f₀ : Fin (a' + 1) →o Fin (a + 1)) :
    Place.{u} m' a' ⥤ Place.{u} m a where
  obj p := ⟨p.colours, p.steps, p.size, p.colourMap.comp φ₀, f₀.comp p.index, p.cells⟩
  map u := ⟨u.colourMap, u.index, u.cellMap, u.cellMap_eq_some_iff,
    congrArg (fun φ => φ.comp φ₀) u.comp_colourMap, congrArg (fun f => f₀.comp f) u.comp_index⟩

variable (φ₀ : ColourMap m' m) (f₀ : Fin (a' + 1) →o Fin (a + 1)) {p q s : Place.{u} m' a'}

/-- The restriction of a level diagram to a place. -/
theorem pullback_base (L : LevelData k m (Fin (a + 1))) (p : Place.{u} m' a') :
    (L.pullback φ₀ f₀).pullback p.colourMap p.index =
      L.pullback ((base φ₀ f₀).obj p).colourMap ((base φ₀ f₀).obj p).index :=
  rfl

/-- The functors of 1-cells of a restriction. -/
theorem arrows_base (u : p ⟶ q) :
    (LevelHom.pullbackFunctor φ₀ f₀ ⋙ arrows u : LevelHom L M ⥤ _) ≍
      (arrows ((base φ₀ f₀).map u) : LevelHom L M ⥤ _) := by
  induction u using Hom.ind with
  | _ φ f e α hα => apply HEq.refl

/-- The 1-cells of a restriction. -/
theorem arrow_base (F : LevelHom L M) (u : p ⟶ q) :
    arrow (F.pullback φ₀ f₀) u ≍ arrow F ((base φ₀ f₀).map u) := by
  induction u using Hom.ind with
  | _ φ f e α hα => apply HEq.refl

/-- The images of points of a restriction. -/
theorem move_base (F : LevelHom L M) (u : p ⟶ q) :
    move (F.pullback φ₀ f₀) u ≍ move F ((base φ₀ f₀).map u) := by
  induction u using Hom.ind with
  | _ φ f e α hα => apply HEq.refl

/-- The values of the 1-cells of a restriction on the spines of points. -/
theorem arrowIso_base (F : LevelHom L M) (u : p ⟶ q) :
    arrowIso (F.pullback φ₀ f₀) u ≍ arrowIso F ((base φ₀ f₀).map u) := by
  induction u using Hom.ind with
  | _ φ f e α hα => apply HEq.refl

variable {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (c : F.comp G ≅ H)

set_option maxHeartbeats 800000 in
/-- The isomorphisms for composites of a restriction. -/
theorem moveComp_base (u : p ⟶ q) (v : q ⟶ s) :
    moveComp (F := F.pullback φ₀ f₀) (G := G.pullback φ₀ f₀) (H := H.pullback φ₀ f₀)
      ((LevelHom.pullbackFunctor φ₀ f₀).mapIso c) (rfl : u ≫ v = _) ≍
        moveComp c (rfl : (base φ₀ f₀).map u ≫ (base φ₀ f₀).map v = _) := by
  induction u using Hom.ind with
  | _ φ f e α hα =>
  induction v using Hom.ind with
  | _ φ' f' e' α' hα' => apply HEq.refl

/-- The 2-cells of composites of a restriction. -/
theorem arrowComp_base {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s} (h : u ≫ v = uv)
    (h' : (base φ₀ f₀).map u ≫ (base φ₀ f₀).map v = (base φ₀ f₀).map uv) :
    arrowComp (F := F.pullback φ₀ f₀) (G := G.pullback φ₀ f₀) (H := H.pullback φ₀ f₀)
      ((LevelHom.pullbackFunctor φ₀ f₀).mapIso c) h ≍ arrowComp c h' := by
  subst h
  exact compCell_heq (pullback_base φ₀ f₀ L p) (pullback_base φ₀ f₀ M q) (pullback_base φ₀ f₀ O s)
    (arrow_base φ₀ f₀ F u) (arrow_base φ₀ f₀ G v) (arrow_base φ₀ f₀ H _) (move_base φ₀ f₀ F u)
    (move_base φ₀ f₀ G v) (move_base φ₀ f₀ H _) (arrowIso_base φ₀ f₀ F u) (arrowIso_base φ₀ f₀ G v)
    (arrowIso_base φ₀ f₀ H _) (moveComp_base φ₀ f₀ c u v) _ _

end Place

end ComparisonTheorems.TCPresentation.Points
