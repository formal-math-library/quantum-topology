import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Places

/-!
# Points of level diagrams at places

The restriction of a level diagram to a place has its points, and a morphism of level diagrams and a
morphism of places give a functor between the categories of points.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.Place.move`: the functor.
* `ComparisonTheorems.TCPresentation.Points.Place.moveComp`, `moveId`: its compatibility with composites
  and identities.
-/

universe w v u

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a : ℕ} {L M O Q : LevelData k m (Fin (a + 1))}

namespace LevelPoint

variable {n n' n'' r r' r'' : ℕ} {φ₀ : ColourMap n m} {f₀ : Fin (r + 1) →o Fin (a + 1)}
  {φ : ColourMap n' n} {f : Fin (r' + 1) →o Fin (r + 1)} {φ' : ColourMap n'' n'}
  {f' : Fin (r'' + 1) →o Fin (r' + 1)}

/-- The restriction of the image of a point under a morphism of level diagrams. -/
def move (F : LevelHom L M) : ∀ {φ₁ : ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)},
    φ.comp φ₀ = φ₁ → f₀.comp f = f₁ →
      (LevelPoint (L.pullback φ₀ f₀) ⥤ LevelPoint (M.pullback φ₁ f₁))
  | _, _, rfl, rfl => push (F.pullback φ₀ f₀) ⋙ restrict (M.pullback φ₀ f₀) φ f

/-- The transformation that an icon gives. -/
def moveMap {F G : LevelHom L M} (η : F ⟶ G) : ∀ {φ₁ : ColourMap n' m}
    {f₁ : Fin (r' + 1) →o Fin (a + 1)} (h : φ.comp φ₀ = φ₁) (h' : f₀.comp f = f₁),
      move F h h' ⟶ move G h h'
  | _, _, rfl, rfl => Functor.whiskerRight (pushIcon ((LevelHom.pullbackFunctor φ₀ f₀).map η))
    (restrict (M.pullback φ₀ f₀) φ f)

/-- The images of points under two morphisms of level diagrams and two restrictions are those under
a composite. -/
def moveComp {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (c : F.comp G ≅ H) :
    ∀ {φ₁ : ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)} {φ₂ : ColourMap n'' m}
      {f₂ : Fin (r'' + 1) →o Fin (a + 1)} {ψ : ColourMap n'' n} {g : Fin (r'' + 1) →o Fin (r + 1)}
      (h₁ : φ.comp φ₀ = φ₁) (h₂ : f₀.comp f = f₁) (h₃ : φ'.comp φ₁ = φ₂) (h₄ : f₁.comp f' = f₂)
      (h₅ : ψ.comp φ₀ = φ₂) (h₆ : f₀.comp g = f₂), φ'.comp φ = ψ → f.comp f' = g →
        (move F h₁ h₂ ⋙ move G h₃ h₄ ≅ move H h₅ h₆)
  | _, _, _, _, _, _, rfl, rfl, rfl, rfl, _, _, rfl, rfl => Functor.isoWhiskerRight
    (pushCompIso (F.pullback φ₀ f₀) (G.pullback φ₀ f₀) ≪≫
      pushFunctor.mapIso ((LevelHom.pullbackFunctor φ₀ f₀).mapIso c))
    (restrict (O.pullback φ₀ f₀) (φ'.comp φ) (f.comp f'))

end LevelPoint

namespace Place

variable {p q s t : Place.{u} m a}

/-- A morphism of places is a restriction to subsets and indices. -/
theorem Hom.ind {motive : ∀ q : Place.{u} m a, (p ⟶ q) → Prop}
    (h : ∀ {n r N : ℕ} (φ : ColourMap n p.colours) (f : Fin (r + 1) →o Fin (p.steps + 1))
      (e : Fin N ≃ Fin n × Fin r) (α : Fin p.size → Option (Fin N))
      (hα : ∀ c c', α c = some c' ↔ Uses p.cells (φ.toFun (singleColour (e c').1))
        (f (e c').2.castSucc) (f (e c').2.succ) c),
      motive ⟨n, r, N, φ.comp p.colourMap, p.index.comp f, e⟩ ⟨φ, f, α, hα, rfl, rfl⟩)
    {q : Place.{u} m a} (u : p ⟶ q) : motive q u :=
  aux u.colourMap u.index q.cells u.cellMap u.cellMap_eq_some_iff u.comp_colourMap u.comp_index
where
  /-- The general case. -/
  aux {n r N : ℕ} (φ : ColourMap n p.colours) (f : Fin (r + 1) →o Fin (p.steps + 1))
      (e : Fin N ≃ Fin n × Fin r) (α : Fin p.size → Option (Fin N))
      (hα : ∀ c c', α c = some c' ↔ Uses p.cells (φ.toFun (singleColour (e c').1))
        (f (e c').2.castSucc) (f (e c').2.succ) c) {φ' : ColourMap n m}
      {f' : Fin (r + 1) →o Fin (a + 1)} :
      ∀ (h₁ : φ.comp p.colourMap = φ') (h₂ : p.index.comp f = f'),
        motive ⟨n, r, N, φ', f', e⟩ ⟨φ, f, α, hα, h₁, h₂⟩
    | rfl, rfl => h φ f e α hα

/-- The restriction of the image of a point under a morphism of level diagrams. -/
def move (F : LevelHom L M) (u : p ⟶ q) :
    LevelPoint (L.pullback p.colourMap p.index) ⥤ LevelPoint (M.pullback q.colourMap q.index) :=
  LevelPoint.move F u.comp_colourMap u.comp_index

/-- The transformation that an icon gives. -/
def moveMap {F G : LevelHom L M} (η : F ⟶ G) (u : p ⟶ q) : move F u ⟶ move G u :=
  LevelPoint.moveMap η u.comp_colourMap u.comp_index

/-- The images of points under two morphisms of level diagrams and two restrictions are those under
a composite. -/
def moveComp {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (c : F.comp G ≅ H) {u : p ⟶ q}
    {v : q ⟶ s} {uv : p ⟶ s} (h : u ≫ v = uv) : move F u ⋙ move G v ≅ move H uv :=
  LevelPoint.moveComp c _ _ _ _ _ _ (congrArg Hom.colourMap h) (congrArg Hom.index h)

/-- The images of points under an identity. -/
def moveId {F : LevelHom L L} (c : LevelHom.id L ≅ F) (p : Place.{u} m a) : 𝟭 _ ≅ move F (𝟙 p) :=
  LevelPoint.pushIdIso (L.pullback p.colourMap p.index) ≪≫
    LevelPoint.pushFunctor.mapIso ((LevelHom.pullbackFunctor p.colourMap p.index).mapIso c)

/-- The isomorphisms for composites are associative. -/
theorem moveComp_assoc {F : LevelHom L M} {G : LevelHom M O} {K : LevelHom O Q} {FG : LevelHom L O}
    {GK : LevelHom M Q} {FGK : LevelHom L Q} (c₁ : F.comp G ≅ FG) (c₂ : FG.comp K ≅ FGK)
    (c₃ : G.comp K ≅ GK) (c₄ : F.comp GK ≅ FGK)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ((K.hom S).app i j e).map (LevelHom.Icon.cellApp c₁.hom S e X) ≫
          LevelHom.Icon.cellApp c₂.hom S e X =
        LevelHom.Icon.cellApp c₃.hom S e (((F.hom S).app i j e).obj X) ≫
          LevelHom.Icon.cellApp c₄.hom S e X)
    {u : p ⟶ q} {v : q ⟶ s} {w : s ⟶ t} {uv : p ⟶ s} {vw : q ⟶ t} {uvw : p ⟶ t} (h₁ : u ≫ v = uv)
    (h₂ : uv ≫ w = uvw) (h₃ : v ≫ w = vw) (h₄ : u ≫ vw = uvw)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (move K w).map ((moveComp c₁ h₁).hom.app x) ≫ (moveComp c₂ h₂).hom.app x =
      (moveComp c₃ h₃).hom.app ((move F u).obj x) ≫ (moveComp c₄ h₄).hom.app x := by
  subst h₁ h₃ h₄
  induction u using Hom.ind
  induction v using Hom.ind
  induction w using Hom.ind
  refine LevelPoint.hom_ext fun S => point_hom_ext fun i j h => ?_
  refine Eq.trans ?_ ((hc _ _ _).trans ?_)
  · exact congrArg₂ (fun a b => ((K.hom _).app _ _ _).map a ≫ b)
      (Category.id_comp _) (Category.id_comp _)
  · exact (congrArg₂ (fun a b => a ≫ b) (Category.id_comp _) (Category.id_comp _)).symm

/-- The isomorphisms for composites are natural in the morphisms of level diagrams. -/
theorem moveComp_naturality {F F' : LevelHom L M} {G G' : LevelHom M O} {H H' : LevelHom L O}
    (c : F.comp G ≅ H) (c' : F'.comp G' ≅ H') (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H')
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      (((G.hom S).app i j e).map (LevelHom.Icon.cellApp f S e X) ≫
          LevelHom.Icon.cellApp g S e (((F'.hom S).app i j e).obj X)) ≫
            LevelHom.Icon.cellApp c'.hom S e X =
        LevelHom.Icon.cellApp c.hom S e X ≫ LevelHom.Icon.cellApp h S e X)
    {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s} (e : u ≫ v = uv)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    ((move G v).map ((moveMap f u).app x) ≫ (moveMap g v).app ((move F' u).obj x)) ≫
        (moveComp c' e).hom.app x = (moveComp c e).hom.app x ≫ (moveMap h uv).app x := by
  subst e
  induction u using Hom.ind
  induction v using Hom.ind
  refine LevelPoint.hom_ext fun S => point_hom_ext fun i j h => ?_
  refine Eq.trans ?_ ((hc _ _ _).trans ?_)
  · exact congrArg (_ ≫ ·) (Category.id_comp _)
  · exact (congrArg (· ≫ _) (Category.id_comp _)).symm

/-- The isomorphism for a composite with an identity on the left. -/
theorem moveComp_id_left {F : LevelHom L L} {G : LevelHom L M} (ι : LevelHom.id L ≅ F)
    (c : F.comp G ≅ G)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ((G.hom S).app i j e).map (LevelHom.Icon.cellApp ι.hom S e X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((G.hom S).app i j e).obj X))
    {u : p ⟶ q} (e : 𝟙 p ≫ u = u) (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (move G u).map ((moveId ι p).hom.app x) ≫ (moveComp c e).hom.app x = 𝟙 _ := by
  induction u using Hom.ind
  refine LevelPoint.hom_ext fun S => point_hom_ext fun i j h => ?_
  refine Eq.trans ?_ (hc _ _ _)
  exact congrArg₂ (fun a b => ((G.hom _).app _ _ _).map a ≫ b)
    (Category.id_comp _) (Category.id_comp _)

/-- The isomorphism for a composite with an identity on the right. -/
theorem moveComp_id_right {F : LevelHom L M} {G : LevelHom M M} (ι : LevelHom.id M ≅ G)
    (c : F.comp G ≅ F)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      LevelHom.Icon.cellApp ι.hom S e (((F.hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((F.hom S).app i j e).obj X))
    {u : p ⟶ q} (e : u ≫ 𝟙 q = u) (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (moveId ι q).hom.app ((move F u).obj x) ≫ (moveComp c e).hom.app x = 𝟙 _ := by
  induction u using Hom.ind
  refine LevelPoint.hom_ext fun S => point_hom_ext fun i j h => ?_
  refine Eq.trans ?_ (hc _ _ _)
  exact congrArg₂ (fun a b => a ≫ b) (Category.id_comp _) (Category.id_comp _)

end Place

end ComparisonTheorems.TCPresentation.Points
