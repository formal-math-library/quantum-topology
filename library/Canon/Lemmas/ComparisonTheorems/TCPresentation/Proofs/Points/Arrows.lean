import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Moves
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Transport

/-!
# The 1-cells of `Rex_k` of a morphism of level diagrams

A morphism of level diagrams and a morphism of places give a 1-cell between the families of
categories of the level diagrams at the places: a spine is extended to a point, the point is mapped
and restricted, and the spine of the result is taken.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.Place.family`: the family of categories.
* `ComparisonTheorems.TCPresentation.Points.Place.arrow`: the 1-cell.
* `ComparisonTheorems.TCPresentation.Points.Place.arrowIso`: its values on the spines of points.
* `ComparisonTheorems.TCPresentation.Points.Place.arrowComp`: the 2-cells of composites.
-/

universe w u

noncomputable section

open CategoryTheory Bicategory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a : ℕ} {L M O Q : LevelData k m (Fin (a + 1))}

/-- A word that is a cell of the spine gives this cell. -/
theorem Word.iso_hom_app_of_eq_atom {n r N : ℕ}
    {L : LevelData k n (Fin (r + 1))} {e : Fin N ≃ Fin n × Fin r} {c : Fin N}
    {w : Word L e (singleColour (e c).1) (e c).2.castSucc (e c).2.succ Fin.castSucc_lt_succ.le}
    (h : w = Word.atom L e c) (x : LevelPoint L) : w.iso.hom.app x = eqToHom (by rw [h]; rfl) := by
  subst h
  rfl

namespace LevelPoint

variable {n n' r r' N N' : ℕ} {φ₀ : ColourMap n m} {f₀ : Fin (r + 1) →o Fin (a + 1)}
  (e : Fin N ≃ Fin n × Fin r) (e' : Fin N' ≃ Fin n' × Fin r') {φ : ColourMap n' n}
  {f : Fin (r' + 1) →o Fin (r + 1)}

/-- The word for the cell of a restriction at a colour and a step. -/
abbrev stepWord (L : LevelData k n (Fin (r + 1))) (φ : ColourMap n' n)
    (f : Fin (r' + 1) →o Fin (r + 1)) (c : Fin N') :
    Word L e (φ.toFun (singleColour (e' c).1)) (f (e' c).2.castSucc) (f (e' c).2.succ)
      (f.monotone Fin.castSucc_lt_succ.le) :=
  words L e _ _

/-- The functor between the products of the families of two level diagrams that extends a spine to a
point, takes its image under a morphism, restricts it and takes its spine. -/
def arrowFunctor (F : LevelHom L M) : ∀ {φ₁ : ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)},
    φ.comp φ₀ = φ₁ → f₀.comp f = f₁ →
      ((levelFamily (L.pullback φ₀ f₀) e).total ⥤ (levelFamily (M.pullback φ₁ f₁) e').total)
  | _, _, rfl, rfl => Functor.pi' fun c =>
      (stepWord e e' (L.pullback φ₀ f₀) φ f c).functor ⋙ bigFunctor ((F.hom _).app _ _ _)

/-- The transformation that an icon gives. -/
def arrowMap {F G : LevelHom L M} (η : F ⟶ G) : ∀ {φ₁ : ColourMap n' m}
    {f₁ : Fin (r' + 1) →o Fin (a + 1)} (h : φ.comp φ₀ = φ₁) (h' : f₀.comp f = f₁),
      arrowFunctor e e' F h h' ⟶ arrowFunctor e e' G h h'
  | _, _, rfl, rfl =>
    { app := fun v c => (up _).map (LevelHom.Icon.cellApp η _ _
        ((down _).obj ((stepWord e e' (L.pullback φ₀ f₀) φ f c).functor.obj v)))
      naturality := fun _ _ g => funext fun c => ((η.app _).app _ _ _).naturality
        ((down _).map ((stepWord e e' (L.pullback φ₀ f₀) φ f c).functor.map g)) }

/-- The functor on the spine of a point. -/
def arrowIso (F : LevelHom L M) : ∀ {φ₁ : ColourMap n' m} {f₁ : Fin (r' + 1) →o Fin (a + 1)}
    (h : φ.comp φ₀ = φ₁) (h' : f₀.comp f = f₁),
    bigSpine (L.pullback φ₀ f₀) e ⋙ arrowFunctor e e' F h h' ≅
      move F h h' ⋙ bigSpine (M.pullback φ₁ f₁) e'
  | _, _, rfl, rfl => NatIso.ofComponents (fun x => Pi.isoMk fun c =>
      (bigFunctor ((F.hom _).app _ _ _)).mapIso
        ((stepWord e e' (L.pullback φ₀ f₀) φ f c).iso.app x)) fun g => funext fun c =>
      ((bigFunctor ((F.hom _).app _ _ _)).map_comp _ _).symm.trans
        ((congrArg (bigFunctor ((F.hom _).app _ _ _)).map
          ((stepWord e e' (L.pullback φ₀ f₀) φ f c).iso.hom.naturality g)).trans
            ((bigFunctor ((F.hom _).app _ _ _)).map_comp _ _))

end LevelPoint

namespace Place

variable (p : Place.{u} m a) {q s t : Place.{u} m a}

/-- The family of categories of the restriction of a level diagram to a place. -/
def family (L : LevelData k m (Fin (a + 1))) : RexOp.{w} k :=
  levelFamily (L.pullback p.colourMap p.index) p.cells

/-- The spine of a point of the restriction of a level diagram to a place. -/
def spine (L : LevelData k m (Fin (a + 1))) :
    LevelPoint (L.pullback p.colourMap p.index) ⥤ (p.family L).total :=
  LevelPoint.bigSpine (L.pullback p.colourMap p.index) p.cells

instance (L : LevelData k m (Fin (a + 1))) : (p.spine L).IsEquivalence :=
  inferInstanceAs (LevelPoint.bigSpine (L.pullback p.colourMap p.index) p.cells).IsEquivalence

variable {p}

/-- The functor of a morphism of level diagrams is a morphism of `Rex_k` over the map of the cells.
-/
theorem isHom_arrowFunctor (F : LevelHom L M) (u : p ⟶ q) :
    RexOp.IsHom (p.family L) (q.family M)
      (u.cellMap, LevelPoint.arrowFunctor p.cells q.cells F u.comp_colourMap u.comp_index) := by
  induction u using Hom.ind with
  | _ φ f e α hα =>
    exact fun c => ((LevelPoint.stepWord p.cells e (L.pullback p.colourMap p.index) φ f
      c).dependsOn.congr fun c' => (hα c' c).symm).comp
        (rexFunctors_bigFunctor ((F.hom _).rightExactLinear _ _ _))

/-- The 1-cell between the families of two level diagrams that extends a spine to a point, takes its
image under a morphism, restricts it and takes its spine. -/
def arrow (F : LevelHom L M) (u : p ⟶ q) : p.family L ⟶ q.family M :=
  ⟨(u.cellMap, LevelPoint.arrowFunctor p.cells q.cells F u.comp_colourMap u.comp_index),
    isHom_arrowFunctor F u⟩

/-- The 1-cells as a functor of the morphism of level diagrams. -/
def arrows (u : p ⟶ q) : LevelHom L M ⥤ (p.family L ⟶ q.family M) where
  obj F := arrow F u
  map η := ⟨LevelPoint.arrowMap p.cells q.cells η u.comp_colourMap u.comp_index, rfl⟩
  map_id F := by
    induction u using Hom.ind
    rfl
  map_comp η θ := by
    induction u using Hom.ind
    rfl

/-- The 1-cell on the spine of a point. -/
def arrowIso (F : LevelHom L M) (u : p ⟶ q) :
    p.spine L ⋙ (arrow F u).functor ≅ move F u ⋙ q.spine M :=
  LevelPoint.arrowIso p.cells q.cells F u.comp_colourMap u.comp_index

/-- The values of the 1-cells on the spines of points are natural in the morphism of level diagrams.
-/
theorem arrowIso_naturality {F G : LevelHom L M} (η : F ⟶ G) (u : p ⟶ q)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    ((arrows u).map η).natTrans.app ((p.spine L).obj x) ≫ (arrowIso G u).hom.app x =
      (arrowIso F u).hom.app x ≫ (q.spine M).map ((moveMap η u).app x) := by
  induction u using Hom.ind with
  | _ φ f e α hα =>
    exact funext fun c => (((η.app _).app _ _ _).naturality ((down _).map
      ((LevelPoint.stepWord p.cells e (L.pullback p.colourMap p.index) φ f c).iso.hom.app x))).symm

/-- The 2-cell from a composite of 1-cells that an icon from a composite gives. -/
def arrowComp {F : LevelHom L M} {G : LevelHom M O} {H : LevelHom L O} (c : F.comp G ≅ H)
    {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s} (h : u ≫ v = uv) : arrow F u ≫ arrow G v ≅ arrow H uv :=
  compCell (arrowIso F u) (arrowIso G v) (arrowIso H uv) (moveComp c h) (congrArg Hom.cellMap h)

/-- The 2-cells of composites are associative. -/
theorem arrowComp_assoc {F : LevelHom L M} {G : LevelHom M O} {K : LevelHom O Q} {FG : LevelHom L O}
    {GK : LevelHom M Q} {FGK : LevelHom L Q} (c₁ : F.comp G ≅ FG) (c₂ : FG.comp K ≅ FGK)
    (c₃ : G.comp K ≅ GK) (c₄ : F.comp GK ≅ FGK)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ((K.hom S).app i j e).map (LevelHom.Icon.cellApp c₁.hom S e X) ≫
          LevelHom.Icon.cellApp c₂.hom S e X =
        LevelHom.Icon.cellApp c₃.hom S e (((F.hom S).app i j e).obj X) ≫
          LevelHom.Icon.cellApp c₄.hom S e X)
    {u : p ⟶ q} {v : q ⟶ s} {w : s ⟶ t} {uv : p ⟶ s} {vw : q ⟶ t} {uvw : p ⟶ t} (h₁ : u ≫ v = uv)
    (h₂ : uv ≫ w = uvw) (h₃ : v ≫ w = vw) (h₄ : u ≫ vw = uvw) :
    (arrowComp c₁ h₁).hom ▷ arrow K w ≫ (arrowComp c₂ h₂).hom =
      (α_ (arrow F u) (arrow G v) (arrow K w)).hom ≫ arrow F u ◁ (arrowComp c₃ h₃).hom ≫
        (arrowComp c₄ h₄).hom :=
  compCell_assoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ (moveComp_assoc c₁ c₂ c₃ c₄ hc h₁ h₂ h₃ h₄)

/-- The 2-cells of composites are natural. -/
theorem arrowComp_naturality {F F' : LevelHom L M} {G G' : LevelHom M O} {H H' : LevelHom L O}
    (c : F.comp G ≅ H) (c' : F'.comp G' ≅ H') (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H')
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      (((G.hom S).app i j e).map (LevelHom.Icon.cellApp f S e X) ≫
          LevelHom.Icon.cellApp g S e (((F'.hom S).app i j e).obj X)) ≫
            LevelHom.Icon.cellApp c'.hom S e X =
        LevelHom.Icon.cellApp c.hom S e X ≫ LevelHom.Icon.cellApp h S e X)
    {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s} (e : u ≫ v = uv) :
    ((arrows u).map f ▷ arrow G v ≫ arrow F' u ◁ (arrows v).map g) ≫ (arrowComp c' e).hom =
      (arrowComp c e).hom ≫ (arrows uv).map h :=
  compCell_naturality (arrowIso_naturality f u) (arrowIso_naturality g v) (arrowIso_naturality h uv)
    (moveComp_naturality c c' f g h hc e)

/-- The 1-cell of identities is the identity. -/
theorem arrow_id (p : Place.{u} m a) : arrow (LevelHom.id L) (𝟙 p) = 𝟙 (p.family L) :=
  RexOp.hom_ext rfl (congrArg Functor.pi' (funext fun c =>
    congrArg (fun w => Word.functor w ⋙ bigFunctor (𝟭 _))
      (words_atom (L.pullback p.colourMap p.index) p.cells c)))

/-- The 1-cell of identities on the spines of points. -/
theorem arrowIso_id {F : LevelHom L L} (hF : LevelHom.id L = F) (p : Place.{u} m a)
    (x : LevelPoint (L.pullback p.colourMap p.index))
    (h : (arrow F (𝟙 p)).functor.obj ((p.spine L).obj x) = (p.spine L).obj x) :
    (arrowIso F (𝟙 p)).hom.app x =
      eqToHom h ≫ (p.spine L).map ((moveId (eqToIso hF) p).hom.app x) := by
  subst hF
  funext c
  refine (Word.iso_hom_app_of_eq_atom
    (words_atom (L.pullback p.colourMap p.index) p.cells c) x).trans ?_
  refine (Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) (Functor.eqToHom_proj h c).symm ?_)
  exact (Category.comp_id (𝟙 _)).symm

/-- The 1-cell of morphisms that are identities is the identity. -/
theorem arrow_of_eq_id {F : LevelHom L L} (hF : LevelHom.id L = F) {f : p ⟶ p} (hf : f = 𝟙 p) :
    arrow F f = 𝟙 (p.family L) := by
  subst hF hf
  exact arrow_id p

/-- The 2-cell of a composite with an identity on the left is the left unitor. -/
theorem arrowComp_id_left {F : LevelHom L L} (hF : LevelHom.id L = F) {G : LevelHom L M}
    (c : F.comp G ≅ G)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      ((G.hom S).app i j e).map (LevelHom.Icon.cellApp (eqToIso hF).hom S e X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((G.hom S).app i j e).obj X))
    {f : p ⟶ p} {u : p ⟶ q} (e : f ≫ u = u) (hf : f = 𝟙 p)
    (H : arrow F f ≫ arrow G u = 𝟙 _ ≫ arrow G u) :
    (arrowComp c e).hom = eqToHom H ≫ (λ_ (arrow G u)).hom := by
  subst hf
  exact compCell_id_left _ _ _ _ (arrow_of_eq_id hF rfl) (moveId (eqToIso hF) p).hom.app
    (fun x => arrowIso_id hF p x _) (moveComp_id_left _ c hc e) H

/-- The 2-cell of a composite with an identity on the right is the right unitor. -/
theorem arrowComp_id_right {F : LevelHom L M} {G : LevelHom M M} (hG : LevelHom.id M = G)
    (c : F.comp G ≅ F)
    (hc : ∀ (S : Fin m → Bool) {i j : Fin (a + 1)} (e : i ≤ j) (X : (L.collage S).Cell i j e),
      LevelHom.Icon.cellApp (eqToIso hG).hom S e (((F.hom S).app i j e).obj X) ≫
        LevelHom.Icon.cellApp c.hom S e X = 𝟙 (((F.hom S).app i j e).obj X))
    {u : p ⟶ q} {f : q ⟶ q} (e : u ≫ f = u) (hf : f = 𝟙 q)
    (H : arrow F u ≫ arrow G f = arrow F u ≫ 𝟙 _) :
    (arrowComp c e).hom = eqToHom H ≫ (ρ_ (arrow F u)).hom := by
  subst hf
  exact compCell_id_right _ _ _ _ (arrow_of_eq_id hG rfl) (moveId (eqToIso hG) q).hom.app
    (fun x => arrowIso_id hG q x _) (moveComp_id_right _ c hc e) H

end Place

end ComparisonTheorems.TCPresentation.Points
