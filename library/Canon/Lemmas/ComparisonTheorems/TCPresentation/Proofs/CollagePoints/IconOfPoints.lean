import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.PointTrans
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.ShortChains

/-!
# Icons from morphisms of maps of points

The functor from the morphisms of collages and their icons to the maps of points is fully faithful:
a morphism between the maps of points of two morphisms of collages comes from exactly one icon.

## Main results

* `ComparisonTheorems.TCPresentation.PointTrans.fullyFaithfulOfHom`: the functor is fully faithful.
-/

universe w

open CategoryTheory Canon

noncomputable section

namespace ComparisonTheorems.TCPresentation.PointTrans

variable {k : Type w} [Field k] {P : Type} [Preorder P] {B B' : Collage k P}

section

variable {G G' : CollageHom B B'} (α : (ofHom B B').obj G ⟶ (ofHom B B').obj G')

/-- There is a morphism between the images of a cell that is the one of the images of points. -/
theorem exists_iconApp {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    ∃ m : (G.app i j h).obj X ⟶ (G'.app i j h).obj X,
      ∀ (e : CollagePoint (B.restrict (chainPair h))) (f : e.cell 0 1 zero_le_one ⟶ X),
        (G.app i j h).map f ≫ m =
          ((α.app (chainPair h)).app e).app 0 1 zero_le_one ≫ (G'.app i j h).map f := by
  obtain ⟨e₀, rfl⟩ := exists_cell_eq (chainPair h) X
  refine ⟨((α.app (chainPair h)).app e₀).app 0 1 zero_le_one, fun e f => ?_⟩
  obtain ⟨u, rfl⟩ := exists_app_eq e e₀ f
  exact congrArg (fun v => PointHom.app v 0 1 zero_le_one) ((α.app (chainPair h)).naturality u)

/-- The morphism between the images of a cell. -/
def iconApp {i j : P} (h : i ≤ j) (X : B.Cell i j h) :
    (G.app i j h).obj X ⟶ (G'.app i j h).obj X :=
  (exists_iconApp α h X).choose

/-- The morphism between the images of a cell is the one that every point with a morphism to the
cell gives. -/
theorem iconApp_spec {i j : P} (h : i ≤ j) (X : B.Cell i j h)
    (e : CollagePoint (B.restrict (chainPair h))) (f : e.cell 0 1 zero_le_one ⟶ X) :
    (G.app i j h).map f ≫ iconApp α h X =
      ((α.app (chainPair h)).app e).app 0 1 zero_le_one ≫ (G'.app i j h).map f :=
  (exists_iconApp α h X).choose_spec e f

/-- The morphisms between the images of cells are the cells of those between images of points. -/
theorem iconApp_cell {r : ℕ} (x : Fin (r + 1) →o P) (e : CollagePoint (B.restrict x))
    {a b : Fin (r + 1)} (h : a ≤ b) :
    ((α.app x).app e).app a b h = iconApp α (x.monotone h) (e.cell a b h) := by
  have key : ∀ (y : Fin 2 →o P) (e : CollagePoint (B.restrict y)),
      ((α.app y).app e).app 0 1 zero_le_one =
        iconApp α (y.monotone zero_le_one) (e.cell 0 1 zero_le_one) := by
    intro y e
    obtain ⟨i, j, h, rfl⟩ := exists_eq_chainPair y
    have e₁ := iconApp_spec α h _ e (𝟙 _)
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      ((G'.app i j h).map_id _)).symm.trans (e₁.symm.trans ((congrArg (· ≫ _)
        ((G.app i j h).map_id _)).trans (Category.id_comp _))))
  have e₂ := congrArg (fun v => PointHom.app v 0 1 zero_le_one) (α.restrict_comm x (chainPair h) e)
  exact (Category.comp_id _).symm.trans (e₂.trans ((Category.id_comp _).trans
    (key (x.comp (chainPair h)) ((restrictChain B x (chainPair h)).obj e))))

/-- The morphisms between the images of cells are natural. -/
theorem iconApp_naturality {i j : P} (h : i ≤ j) {X Y : B.Cell i j h} (f : X ⟶ Y) :
    (G.app i j h).map f ≫ iconApp α h Y = iconApp α h X ≫ (G'.app i j h).map f := by
  obtain ⟨e, rfl⟩ := exists_cell_eq (chainPair h) X
  exact (iconApp_spec α h Y e f).trans (congrArg (· ≫ _) (iconApp_cell α _ e zero_le_one))

/-- Compatibility with composites follows after identifying the composite. -/
theorem iconApp_mul_of_iso {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X : B.Cell i j h}
    {Y : B.Cell j l h'} {V : B.Cell i l (h.trans h')} (c : B.mul h h' X Y ≅ V)
    (hc : ((G.μ h h' X Y).hom ≫ (G.app i l _).map c.hom) ≫ iconApp α (h.trans h') V =
      B'.mulHom h h' (iconApp α h X) (iconApp α h' Y) ≫ (G'.μ h h' X Y).hom ≫
        (G'.app i l _).map c.hom) :
    (G.μ h h' X Y).hom ≫ iconApp α (h.trans h') (B.mul h h' X Y) =
      B'.mulRight h h' (iconApp α h X) ((G.app j l h').obj Y) ≫
        B'.mulLeft h h' ((G'.app i j h).obj X) (iconApp α h' Y) ≫ (G'.μ h h' X Y).hom := by
  rw [Category.assoc, iconApp_naturality, ← Category.assoc, ← Category.assoc, cancel_mono,
    Collage.mulHom, Category.assoc] at hc
  exact hc

/-- Compatibility with units follows after identifying the unit. -/
theorem iconApp_unit_of_iso {i : P} {V : B.Cell i i le_rfl} (c : B.unit i ≅ V)
    (hc : ((G.ε i).hom ≫ (G.app i i _).map c.hom) ≫ iconApp α le_rfl V =
      (G'.ε i).hom ≫ (G'.app i i _).map c.hom) :
    (G.ε i).hom ≫ iconApp α le_rfl (B.unit i) = (G'.ε i).hom := by
  rwa [Category.assoc, iconApp_naturality, ← Category.assoc, cancel_mono] at hc

/-- The icon of a morphism between the maps of points of two morphisms of collages. -/
def toIcon : G ⟶ G' where
  app i j h :=
    { app := iconApp α h
      naturality _ _ := iconApp_naturality α h }
  μ_comm h h' X Y := by
    obtain ⟨e, rfl, rfl⟩ := exists_cell_eq₂ h h' X Y
    have e₁ := ((α.app _).app e).comp_comm zero_le_one_three one_le_two_three
    rw [iconApp_cell, iconApp_cell, iconApp_cell] at e₁
    exact iconApp_mul_of_iso α h h' (e.compIso zero_le_one_three one_le_two_three) e₁
  ε_comm i := by
    obtain ⟨e⟩ := exists_point B i
    have e₁ := ((α.app _).app e).unit_comm 0
    rw [iconApp_cell] at e₁
    exact iconApp_unit_of_iso α (e.unitIso 0) e₁

end

variable (B B') in
/-- The functor from the morphisms of collages to the maps of points is fully faithful. -/
def fullyFaithfulOfHom : (ofHom B B').FullyFaithful where
  preimage α := toIcon α
  map_preimage α := Hom.ext (by
    funext r x
    ext e : 2
    exact point_hom_ext fun a b h => (iconApp_cell α x e h).symm)
  preimage_map {G G'} η := by
    refine CollageHom.Icon.ext (funext fun i => funext fun j => funext fun h => ?_)
    ext X
    obtain ⟨e, rfl⟩ := exists_cell_eq (chainPair h) X
    exact (iconApp_cell ((ofHom B B').map η) (chainPair h) e zero_le_one).symm

end ComparisonTheorems.TCPresentation.PointTrans
