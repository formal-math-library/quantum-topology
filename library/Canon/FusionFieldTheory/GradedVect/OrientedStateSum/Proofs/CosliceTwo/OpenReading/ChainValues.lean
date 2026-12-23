/-
The squares of the target in the edges of the levels of the two-level lax coslice.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.DecalageFunctor
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.FibrantHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.GridValue
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Adjoint

/-!
# The squares in the edges of the levels

Over a grid the vertical edge of an arrow of the undercategory is a cell of the target with one
step in each of the first two directions, whose first column starts at the unit.  Read along a
chain into the second step it is a cell with one step in the first direction over the grid itself,
naturally in the chain and the grid.  So the cells of the target with one step in the first
direction receive the products of the chains with the replacements of the arrows of the levels,
naturally in the pair of numbers of steps and in the label, and at either constant chain the map
is, up to homotopy, read at an end of the vertical edge.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.chainsTimes`: products with the chains into an interval.
* `FusionFieldTheory.CosliceTwo.exists_sideValue`: the squares of the vertical edges.
* `FusionFieldTheory.CosliceTwo.arrowCorner`, `IsCornerRead`: values read at the corners.
* `FusionFieldTheory.CosliceTwo.map_label_chainValue`: values along chains are natural in the
  label.
* `FusionFieldTheory.CosliceTwo.IsEdgeRead`: values along chains read at the vertical edges.
* `FusionFieldTheory.CosliceTwo.exists_levelsValue`: **the squares in the levels**, whose last
  side is read at the last vertex.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom levMap verEdge horEdge restrict shiftLevels
  boxLift)
open CobordismLow.Local (Index model)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The chains into the interval along the second entry. -/
def chainsInto : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1).op ⋙ yoneda.obj ⦋1⦌ ⋙ discrete

/-- The products of a diagram with the chains into the interval. -/
abbrev chainsTimes (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  chainsInto ⊗ F

variable {F G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- The constant chain at a vertex, as a map into the chains. -/
def constantChain (e : Fin 2) (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : F ⟶ chainsInto where
  app q := { app := fun _ ↦ ↾fun _ ↦ SimplexCategory.const (q.unop 1) ⦋1⦌ e }
  naturality _ _ _ := by
    ext l x
    rfl

/-- A diagram at a constant chain. -/
def atChain (e : Fin 2) (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : F ⟶ chainsTimes F :=
  lift (constantChain e F) (𝟙 F)

/-- The inclusions at constant chains are natural. -/
theorem atChain_naturality (e : Fin 2) (α : F ⟶ G) :
    atChain e F ≫ chainsInto ◁ α = α ≫ atChain e G := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  ext l x
  rfl

/-- The inclusion at a constant chain is injective. -/
instance (e : Fin 2) (F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : Mono (atChain e F) :=
  mono_of_mono_fac (CartesianMonoidalCategory.lift_snd (constantChain e F) (𝟙 F))

/-- A map out of products with chains, given chain by chain. -/
def chainsDesc (v : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G.obj q))
    (hv : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
      F.map u ≫ v q' (u.unop 1 ≫ c) = v q c ≫ G.map u) :
    chainsTimes F ⟶ G where
  app q :=
    { app := fun l ↦ ↾fun z ↦ (v q z.1).app l z.2
      naturality := fun _ _ t ↦ ConcreteCategory.hom_ext _ _ fun z ↦
        ConcreteCategory.congr_hom ((v q z.1).naturality t) z.2 }
  naturality q q' u := by
    ext l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hv u z.1) l) z.2

/-- At a constant chain the map given chain by chain is its value there. -/
theorem atChain_chainsDesc (e : Fin 2) (v : ∀ q, (q.unop 1 ⟶ ⦋1⦌) → (F.obj q ⟶ G.obj q))
    (hv : ∀ {q q' : (Fin 2 → SimplexCategory)ᵒᵖ} (u : q ⟶ q') (c : q.unop 1 ⟶ ⦋1⦌),
      F.map u ≫ v q' (u.unop 1 ≫ c) = v q c ≫ G.map u) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (atChain e F ≫ chainsDesc v hv).app q = v q (SimplexCategory.const (q.unop 1) ⦋1⦌ e) := by
  ext l x
  rfl

section Family

variable {J : Type} [SmallCategory J]

/-- The products of a family with the chains into the interval. -/
abbrev chainsFamily (G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  G ⋙ tensorLeft chainsInto

variable {F G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- A map of families on the products with the chains. -/
abbrev chainsMap (α : F ⟶ G) : chainsFamily F ⟶ chainsFamily G :=
  Functor.whiskerRight α (tensorLeft chainsInto)

/-- A family at a constant chain. -/
def atFamily (e : Fin 2) (G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) :
    G ⟶ chainsFamily G where
  app j := atChain e (G.obj j)
  naturality _ _ f := (atChain_naturality e (G.map f)).symm

/-- The projection off the chains of a family. -/
def sndFamily (G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : chainsFamily G ⟶ G where
  app _ := snd _ _
  naturality _ _ _ := CartesianMonoidalCategory.whiskerLeft_snd _ _

/-- The inclusions at constant chains are natural in the family. -/
theorem atFamily_naturality (e : Fin 2) (α : F ⟶ G) :
    atFamily e F ≫ chainsMap α = α ≫ atFamily e G :=
  NatTrans.ext (funext fun j ↦ atChain_naturality e (α.app j))

/-- The projections off the chains are natural in the family. -/
theorem sndFamily_naturality (α : F ⟶ G) : chainsMap α ≫ sndFamily G = sndFamily F ≫ α :=
  NatTrans.ext (funext fun _ ↦ CartesianMonoidalCategory.whiskerLeft_snd _ _)

/-- Products with chains preserve injective weak equivalences of families. -/
theorem exists_chainsExtension {Y : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : IsFibrantFamily Y) (i : F ⟶ G) (hi : ∀ j q, Mono ((i.app j).app q))
    (hw : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (u : chainsFamily F ⟶ Y) :
    ∃ v : chainsFamily G ⟶ Y, chainsMap i ≫ v = u :=
  hY.exists_extension (chainsMap i) (fun j q ↦ by
      have := hi j q
      change Mono (chainsInto.obj q ◁ (i.app j).app q)
      exact ⟨fun g h w ↦ CartesianMonoidalCategory.hom_ext _ _
        (by simpa using w =≫ CartesianMonoidalCategory.fst _ _)
        ((cancel_mono ((i.app j).app q)).1 (by simpa using w =≫ snd _ _))⟩)
    (fun j q ↦ (hw j q).whiskerLeft _) u

/-- A family of maps out of the products with the chains is, up to homotopy natural in the label,
the one at the last chain. -/
abbrev IsChainFree (u : chainsFamily F ⟶ G) : Prop :=
  SameFamily (sndFamily F ≫ atFamily 1 F ≫ u) u

/-- The property passes to maps out of a family over another. -/
theorem IsChainFree.precomp {F' : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {u : chainsFamily F ⟶ G} (h : IsChainFree u) (i : F' ⟶ F) :
    IsChainFree (chainsMap i ≫ u) := by
  have h' := SameFamily.comp_left (chainsMap i) h
  rw [← Category.assoc (chainsMap i), sndFamily_naturality, Category.assoc, ← Category.assoc i,
    ← atFamily_naturality, Category.assoc] at h'
  exact h'

/-- The property only depends on the class. -/
theorem IsChainFree.congr {u u' : chainsFamily F ⟶ G} (h : IsChainFree u) (e : SameFamily u u') :
    IsChainFree u' :=
  (((e.comp_left (atFamily 1 F)).comp_left (sndFamily F)).symm.trans h).trans e

/-- The property descends along levelwise weak equivalences. -/
theorem IsChainFree.of_precomp (hG : IsFibrantFamily G)
    {F' : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : F' ⟶ F}
    (hi : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) {u : chainsFamily F ⟶ G}
    (h : IsChainFree (chainsMap i ≫ u)) : IsChainFree u := by
  refine sameFamily_of_precomp hG (i := chainsMap i) (fun j q ↦ (hi j q).whiskerLeft _) ?_
  rw [← Category.assoc (chainsMap i), sndFamily_naturality, Category.assoc, ← Category.assoc i,
    ← atFamily_naturality, Category.assoc]
  exact h

/-- The property passes to maps extended along levelwise weak equivalences. -/
theorem IsChainFree.extend (hG : IsFibrantFamily G)
    {A B D M X : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {i : A ⟶ B} {d : D ⟶ M} {ρ : A ⟶ M}
    {Ψ : chainsFamily B ⟶ X} {v : chainsFamily M ⟶ X} {s : chainsFamily D ⟶ X}
    (hi : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j))
    (hd : ∀ j, Canon.IsLevelwiseWeakEquivalence (d.app j))
    (hΨ : chainsMap i ≫ Ψ = chainsMap ρ ≫ v) (hv : chainsMap d ≫ v = s) {k : X ⟶ G}
    (h : IsChainFree (s ≫ k)) : IsChainFree (Ψ ≫ k) := by
  refine IsChainFree.of_precomp hG hi ?_
  rw [← Category.assoc, hΨ, Category.assoc]
  refine IsChainFree.precomp (IsChainFree.of_precomp hG hd ?_) ρ
  rwa [← Category.assoc, hv]

/-- A class of maps on strict families is one of their replacements. -/
theorem sameFamily_atFamily {A B M N A₀ B₀ Y : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (hY : IsFibrantFamily Y) {i : A ⟶ B} {i₀ : A₀ ⟶ B₀} {a : A ⟶ A₀} {b : B ⟶ B₀}
    {ρ : A ⟶ M} {σ : A₀ ⟶ N} {μ : M ⟶ N} {Ψ : chainsFamily B ⟶ Y} {v : chainsFamily M ⟶ Y}
    {Φ : B₀ ⟶ Y} {φ : N ⟶ Y} (hi : ∀ j, Canon.IsLevelwiseWeakEquivalence (i.app j)) (e : Fin 2)
    (hΨ : chainsMap i ≫ Ψ = chainsMap ρ ≫ v) (hΦ : i₀ ≫ Φ = σ ≫ φ)
    (hb : i ≫ b = a ≫ i₀) (ha : a ≫ σ = ρ ≫ μ) (h : SameFamily (atFamily e M ≫ v) (μ ≫ φ)) :
    SameFamily (atFamily e B ≫ Ψ) (b ≫ Φ) := by
  refine sameFamily_of_precomp hY hi ?_
  rw [← Category.assoc, ← atFamily_naturality, Category.assoc, hΨ, ← Category.assoc,
    atFamily_naturality, Category.assoc, ← Category.assoc i b, hb, Category.assoc, hΦ,
    ← Category.assoc a, ha, Category.assoc]
  exact h.comp_left ρ

end Family

section Label

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r r' : SegalGamma} (f : r ⟶ r')

/-- Restriction is natural in the label. -/
theorem map_label_restrict {n a b : SimplexCategory} (g : a ⟶ n) (g' : b ⟶ n)
    (h : Codiagonal.IsBelow g g') :
    ((Codiagonal.obj C).map f).app (op (Codiagonal.lineFunctor.obj n)) ≫
        restrict C r' g g' h =
      restrict C r g g' h ≫ ((Functor.curry.obj (model C)).map f).app (op (pairIndex a b)) := by
  let v : Index.mk r (pairIndex a b) ⟶ Index.mk r' (pairIndex a b) := (f, 𝟙 _)
  let x : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
    (r, op (Codiagonal.lineFunctor.obj n))
  let x' : SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
    (r', op (Codiagonal.lineFunctor.obj n))
  let w : x ⟶ x' := (f, 𝟙 _)
  have key : boxLift r' g g' h ≫ Codiagonal.shapeMap w =
      CobordismLow.Local.corepMap v ≫ boxLift r g g' h := by
    refine (cancel_mono (CobordismLow.Local.part (Codiagonal.triangle r n)).ι).1
      ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
    change boxLift r' g g' h ≫ (CobordismLow.Local.part (Codiagonal.triangle r' n)).ι ≫
        CobordismLow.Local.corepMap (Codiagonal.planeIndex w) = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (Codiagonal.boxLift_ι g g' h)).trans ((CobordismLow.Local.corepMap_comp
        (Codiagonal.planeIndex w) (CobordismLow.Local.vertexIndex r'
          (Codiagonal.planeHom g g'))).trans (Eq.trans ?_
        ((congrArg (CobordismLow.Local.corepMap v ≫ ·) (Codiagonal.boxLift_ι g g' h)).trans
          (CobordismLow.Local.corepMap_comp _ _)).symm)))
    refine congrArg CobordismLow.Local.corepMap (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_)
    exact Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)
  change Canon.mapSpace.precomp (Codiagonal.shapeMap w) _ ≫
      Canon.mapSpace.precomp (boxLift r' g g' h) _ ≫ _ = _
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((Canon.mapSpace.precomp_comp _ _ _).symm.trans ((congrArg
      (fun t ↦ Canon.mapSpace.precomp t (model C)) key).trans
        (Canon.mapSpace.precomp_comp _ _ _)))).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (CobordismLow.Local.precomp_evalModel v)).trans
      (Category.assoc _ _ _).symm)))

/-- The maps to the replacements, naturally in the label. -/
def toModelFamily (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    C ⟶ Functor.curry.obj (model C) where
  app r := Codiagonal.toLevels C r
  naturality r r' f := NatTrans.ext (funext fun d ↦ by
    let v : Index.mk r d.unop ⟶ Index.mk r' d.unop := (f, 𝟙 _)
    have e : (Functor.uncurry.obj C).map v = (C.map f).app d := by
      change (C.map f).app d ≫ (C.obj r').map (𝟙 d) = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (congrArg (· ≫ _) e).symm.trans
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality v))

/-- The maps to the replacements are injective at every index. -/
theorem mono_toModelFamily_app (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (r : SegalGamma)
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) : Mono (((toModelFamily C).app r).app q) :=
  Codiagonal.mono_toLevels_app C r q

/-- The maps to the replacements are weak equivalences at every index. -/
theorem isWeakEquivalence_toModelFamily (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (r : SegalGamma) : Canon.IsLevelwiseWeakEquivalence ((toModelFamily C).app r) := fun q ↦
  (Bridge.isWeakEquivalence_iff _).2 (Codiagonal.isWeakEquivalence_toLevels C r q)

/-- The cells at moved indices along a map of labels. -/
theorem cellsAt_map_label (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (K : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)) {r r' : SegalGamma} (f : r ⟶ r')
    (p : Fin 2 → SimplexCategory) :
    (Codiagonal.cellsAt C K).map (X := Index.mk r p) (Y := Index.mk r' p) (f, 𝟙 _) =
      (C.map f).app (op (K.obj p)) := by
  change (C.map f).app _ ≫ (C.obj r').map (K.map (𝟙 p)).op = _
  rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, Category.comp_id]

end Label

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The décalages of the powers by grids at one place. -/
abbrev gridDecalage (p : Fin 2 → SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridPower Z ⋙ Codiagonal.decalageFunctor ⋙ (evaluation _ _).obj (m : SegalGamma) ⋙
    (evaluation _ _).obj (op p)

/-- The replacements of the décalages of the powers by grids at one place. -/
abbrev gridModel (p : Fin 2 → SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  gridPower Z ⋙ Codiagonal.decalageFunctor ⋙ modelFunctor ⋙
    (evaluation _ _).obj (CobordismLow.Local.Index.mk m p)

/-- The décalages of the powers by grids in their replacements. -/
def toGridModel (p : Fin 2 → SimplexCategory) : gridDecalage Z m p ⟶ gridModel Z m p where
  app q := (Codiagonal.toLevels (Codiagonal.decalage ((gridPower Z).obj q)) m).app (op p)
  naturality _ _ u := (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map (Codiagonal.decalageMap ((gridPower Z).map u))))
      (CobordismLow.Local.Index.mk m p)).symm

/-- A move of the place, on the replacements. -/
def gridModelMove {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridModel Z m p ⟶ gridModel Z m p' :=
  Functor.whiskerLeft (gridPower Z ⋙ Codiagonal.decalageFunctor ⋙ modelFunctor)
    ((evaluation (CobordismLow.Local.Index 2) SSet.{0}).map
      (CobordismLow.Local.vertexIndex m g))

/-- A move of the place, on the décalages. -/
def gridDecalageMove {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridDecalage Z m p ⟶ gridDecalage Z m p' :=
  Functor.whiskerLeft (gridPower Z ⋙ Codiagonal.decalageFunctor ⋙
    (evaluation _ _).obj (m : SegalGamma)) ((evaluation _ _).map g.op)

/-- Moves of places commute with the maps to the replacements. -/
theorem toGridModel_move {p p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    toGridModel Z m p ≫ gridModelMove Z m g = gridDecalageMove Z m g ≫ toGridModel Z m p' :=
  NatTrans.ext (funext fun q ↦
    ((Codiagonal.toLevels (Codiagonal.decalage ((gridPower Z).obj q)) m).naturality g.op).symm)

/-- The cell of the target under a cell of a décalage. -/
def shiftCell (p : Fin 2 → SimplexCategory) (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (gridDecalage Z m p).obj q ⟶
      (((gridPower Z).obj q).obj (m : SegalGamma)).obj (op (shiftLevels.obj p)) :=
  (hoPullbackFunctor.fst (Codiagonal.decalageLeg ((gridPower Z).obj q))
    (Codiagonal.unitLeg ((gridPower Z).obj q))).app ((m : SegalGamma), op p)

/-- The place of the values at a chain, over the indices of the cell. -/
def chainPlace {p : Fin 2 → SimplexCategory} {a : SimplexCategory}
    (s : a ⟶ shiftUp.obj (p 0)) (q : Fin 2 → SimplexCategory) (c : q 1 ⟶ p 1) :
    (stepPlace a).obj q ⟶ (appendZeroFunctor 2 1).obj (shiftLevels.obj p) := fun i ↦ match i with
  | 0 => s
  | 1 => c
  | 2 => SimplexCategory.const (q 0) ⦋0⦌ 0

/-- The place of the values at a chain, over the grid. -/
def generalPlace (a : SimplexCategory) (q : Fin 2 → SimplexCategory) :
    (stepPlace a).obj q ⟶ gridIndex.obj q := fun i ↦ match i with
  | 0 => SimplexCategory.const a ⦋0⦌ 0
  | 1 => 𝟙 (q 1)
  | 2 => 𝟙 (q 0)

variable {p : Fin 2 → SimplexCategory} {a : SimplexCategory}

/-- The value of a cell of a décalage along a chain. -/
def chainValue (s : a ⟶ shiftUp.obj (p 0)) (q : (Fin 2 → SimplexCategory)ᵒᵖ)
    (c : q.unop 1 ⟶ p 1) : (gridDecalage Z m p).obj q ⟶ (stepCells Z m a).obj q :=
  shiftCell Z m p q ≫ gridCellValue Z m (chainPlace s q.unop c) (generalPlace a q.unop)

/-- The values along chains are natural in the grid. -/
theorem map_chainValue (s : a ⟶ shiftUp.obj (p 0)) {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}
    (u : q ⟶ q') (c : q.unop 1 ⟶ p 1) :
    (gridDecalage Z m p).map u ≫ chainValue Z m s q' (u.unop 1 ≫ c) =
      chainValue Z m s q c ≫ (stepCells Z m a).map u := by
  let t : (gridPower Z).obj q ⟶ (gridPower Z).obj q' := (gridPower Z).map u
  have h : (gridDecalage Z m p).map u ≫ shiftCell Z m p q' =
      shiftCell Z m p q ≫ (t.app (m : SegalGamma)).app (op (shiftLevels.obj p)) :=
    hoPullback.map_fst _ _ _
      (NatTrans.congr_app (Codiagonal.decalageLeg_cellsOf t) ((m : SegalGamma), op p))
      (NatTrans.congr_app (Codiagonal.unitLeg_cellsOf t) ((m : SegalGamma), op p))
  have hu : (stepPlace a).map u.unop ≫ chainPlace s q.unop c =
      chainPlace s q'.unop (u.unop 1 ≫ c) := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have hw : (stepPlace a).map u.unop ≫ generalPlace a q.unop =
      generalPlace a q'.unop ≫ gridIndex.map u.unop := by
    funext i; fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  have key := (gridPower_map_gridCellValue Z m u.unop (chainPlace s q'.unop (u.unop 1 ≫ c))
    (generalPlace a q'.unop)).trans ((congrArg₂ (gridCellValue Z m) hu hw).symm.trans
      (gridCellValue_map Z m (chainPlace s q.unop c) (generalPlace a q.unop)
        ((stepPlace a).map u.unop)).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans
    ((congrArg (shiftCell Z m p q ≫ ·) key).trans (Category.assoc _ _ _).symm)))

/-- Values along chains commute with the moves of places. -/
theorem move_chainValue {p' : Fin 2 → SimplexCategory} (g : p ⟶ p') (s : a ⟶ shiftUp.obj (p 0))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ p 1) :
    (gridDecalageMove Z m g).app q ≫ chainValue Z m s q c =
      chainValue Z m (s ≫ shiftUp.map (g 0)) q (c ≫ g 1) := by
  have h : (gridDecalageMove Z m g).app q ≫ shiftCell Z m p q =
      shiftCell Z m p' q ≫
        (((gridPower Z).obj q).obj (m : SegalGamma)).map (shiftLevels.map g).op := by
    let C := (gridPower Z).obj q
    let x := CobordismLow.Local.vertexIndex m g
    have hn := (hoPullbackFunctor.fst (Codiagonal.decalageLeg C)
      (Codiagonal.unitLeg C)).naturality x
    have hid : (Codiagonal.cellsAt C shiftLevels).map x =
        (C.obj (m : SegalGamma)).map (shiftLevels.map g).op :=
      (congrArg (fun t ↦ NatTrans.app t (op (shiftLevels.obj p')) ≫
        (C.obj (m : SegalGamma)).map (shiftLevels.map g).op) (C.map_id (m : SegalGamma))).trans
          (Category.id_comp _)
    exact hn.trans (congrArg (_ ≫ ·) hid)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).trans (congrArg (shiftCell Z m p' q ≫ ·) ?_)))
  refine (map_gridCellValue Z m (shiftLevels.map g) _ _).trans (congrArg (gridCellValue Z m · _) ?_)
  funext i; fin_cases i
  · rfl
  · rfl
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)

/-- The décalages of the powers by grids at one place, over all labels. -/
abbrev gridDecalageFamily (p : Fin 2 → SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  evaluation SegalGamma (NUpleSimplicialSpace.{0} 2) ⋙
    (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op p)) ⋙
      (Functor.whiskeringLeft _ _ _).obj (gridPower Z ⋙ Codiagonal.decalageFunctor)

/-- The replacements of the décalages of the powers by grids at one place, over all labels. -/
abbrev gridModelFamily (p : Fin 2 → SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  CategoryTheory.Prod.sectL SegalGamma (op p) ⋙ evaluation (Index 2) SSet.{0} ⋙
    (Functor.whiskeringLeft _ _ _).obj (gridPower Z ⋙ Codiagonal.decalageFunctor ⋙ modelFunctor)

/-- The décalages in their replacements, over all labels. -/
def toGridModelFamily (p : Fin 2 → SimplexCategory) :
    gridDecalageFamily Z p ⟶ gridModelFamily Z p where
  app r := toGridModel Z r p
  naturality _ _ f := NatTrans.ext (funext fun q ↦ NatTrans.congr_app
    ((toModelFamily (Codiagonal.decalage ((gridPower Z).obj q))).naturality f) (op p))

/-- A move of the place, on the replacements over all labels. -/
def gridMoveFamily {p' : Fin 2 → SimplexCategory} (g : p' ⟶ p) :
    gridModelFamily Z p ⟶ gridModelFamily Z p' where
  app r := gridModelMove Z r g
  naturality _ _ f := NatTrans.ext (funext fun q ↦ by
    let M : CobordismLow.Local.Diagram 2 :=
      model (Codiagonal.decalage ((gridPower Z).obj q))
    exact (M.map_comp _ _).symm.trans ((congrArg M.map (Prod.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (M.map_comp _ _)))

/-- **The values along chains are natural in the label.** -/
theorem map_label_chainValue {r r' : SegalGamma} (f : r ⟶ r') (s : a ⟶ shiftUp.obj (p 0))
    (q : (Fin 2 → SimplexCategory)ᵒᵖ) (c : q.unop 1 ⟶ p 1) :
    ((gridDecalageFamily Z p).map f).app q ≫ chainValue Z r' s q c =
      chainValue Z r s q c ≫ ((stepFamily Z a).map f).app q := by
  let C := (gridPower Z).obj q
  have h₁ : ((Codiagonal.decalage C).map f).app (op p) ≫ shiftCell Z r' p q =
      shiftCell Z r p q ≫ (C.map f).app (op (shiftLevels.obj p)) := by
    let v : Index.mk r p ⟶ Index.mk r' p := (f, 𝟙 _)
    exact ((hoPullbackFunctor.fst (Codiagonal.decalageLeg C)
      (Codiagonal.unitLeg C)).naturality v).trans
        (congrArg (_ ≫ ·) (cellsAt_map_label C shiftLevels f p))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (shiftCell Z r p q ≫ ·)
      (map_label_gridCellValue Z f (chainPlace s q.unop c) (generalPlace a q.unop))).trans
        (Category.assoc _ _ _).symm)))

/-- The place with no steps in the first direction and a given number in the second. -/
abbrev sidePlace (b : SimplexCategory) : Fin 2 → SimplexCategory :=
  pairIndex ⦋0⦌ b

/-- The squares of the vertical edges of the décalages, chain by chain. -/
def squareValue : chainsTimes (gridDecalage Z m (sidePlace ⦋1⦌)) ⟶ stepCells Z m ⦋1⦌ :=
  chainsDesc (fun q c ↦ chainValue Z m (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) q c)
    fun u c ↦ map_chainValue Z m (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) u c

/-- The value at a vertex of the vertical edge. -/
def pointValue : gridDecalage Z m (sidePlace ⦋0⦌) ⟶ stepCells Z m ⦋1⦌ where
  app q := chainValue Z m (p := sidePlace ⦋0⦌) (𝟙 ⦋1⦌) q (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)
  naturality q q' u := by
    exact (congrArg (fun c ↦ (gridDecalage Z m (sidePlace ⦋0⦌)).map u ≫
      chainValue Z m (p := sidePlace ⦋0⦌) (𝟙 ⦋1⦌) q' c)
        (SimplexCategory.isTerminalZero.hom_ext _ _)).trans
          (map_chainValue Z m (p := sidePlace ⦋0⦌) (𝟙 ⦋1⦌) u
            (SimplexCategory.const (q.unop 1) ⦋0⦌ 0))

/-- The squares of the vertical edges, over all labels. -/
def squareFamily : chainsFamily (gridDecalageFamily Z (sidePlace ⦋1⦌)) ⟶ stepFamily Z ⦋1⦌ where
  app r := squareValue Z r
  naturality _ _ f := NatTrans.ext (funext fun q ↦ SSet.hom_ext fun l ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app
      (map_label_chainValue Z (p := sidePlace ⦋1⦌) f (𝟙 ⦋1⦌) q z.1) l) z.2)

/-- The values at the vertices of the vertical edges, over all labels. -/
def pointValueFamily : gridDecalageFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌ where
  app r := pointValue Z r
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    map_label_chainValue Z (p := sidePlace ⦋0⦌) f (𝟙 ⦋1⦌) q _)

variable {Z}

/-- **The squares of the vertical edges**, naturally in the label: at a constant chain they are,
up to homotopy, the values at that end of the edge. -/
theorem exists_sideValue (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ (v : chainsFamily (gridModelFamily Z (sidePlace ⦋1⦌)) ⟶ stepFamily Z ⦋1⦌)
      (φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌),
      chainsMap (toGridModelFamily Z (sidePlace ⦋1⦌)) ≫ v = squareFamily Z ∧
      toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z ∧
        ∀ e : Fin 2, SameFamily (atFamily e _ ≫ v)
          (gridMoveFamily Z (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) ≫ φ) := by
  have hY := isFibrantFamily_stepFamily hZ' ⦋1⦌
  have hm : ∀ p (r : SegalGamma) q, Mono (((toGridModelFamily Z p).app r).app q) := fun p r q ↦
    Codiagonal.mono_toLevels_app (Codiagonal.decalage ((gridPower Z).obj q)) r (op p)
  have hw : ∀ p (r : SegalGamma),
      Canon.IsLevelwiseWeakEquivalence ((toGridModelFamily Z p).app r) := fun p r q ↦
    (Bridge.isWeakEquivalence_iff _).2
      (Codiagonal.isWeakEquivalence_toLevels (Codiagonal.decalage ((gridPower Z).obj q)) r (op p))
  obtain ⟨v, hv⟩ := exists_chainsExtension hY (toGridModelFamily Z (sidePlace ⦋1⦌)) (hm _) (hw _)
    (squareFamily Z)
  obtain ⟨φ, hφ⟩ := hY.exists_extension (toGridModelFamily Z (sidePlace ⦋0⦌)) (hm _) (hw _)
    (pointValueFamily Z)
  refine ⟨v, φ, hv, hφ, fun e ↦ sameFamily_of_precomp hY (hw _) (SameFamily.of_eq ?_)⟩
  rw [← Category.assoc, ← atFamily_naturality, Category.assoc, hv]
  refine NatTrans.ext (funext fun r ↦ ?_)
  change atChain e _ ≫ squareValue Z r = toGridModel Z r _ ≫ gridModelMove Z r _ ≫ φ.app r
  let g := pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)
  have hφr : toGridModel Z r (sidePlace ⦋0⦌) ≫ φ.app r = pointValue Z r :=
    NatTrans.congr_app hφ r
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app r)
    (toGridModel_move Z r g)).trans ((Category.assoc _ _ _).trans
      (congrArg (gridDecalageMove Z r g ≫ ·) hφr)))).symm
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (atChain_chainsDesc e (fun q c ↦ chainValue Z r (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) q c)
    (fun u c ↦ map_chainValue Z r (p := sidePlace ⦋1⦌) (𝟙 ⦋1⦌) u c) q).trans ?_
  refine Eq.trans ?_ (move_chainValue Z r (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))
    (𝟙 ⦋1⦌) q (SimplexCategory.const (q.unop 1) ⦋0⦌ 0)).symm
  exact congrArg₂ (fun t c ↦ chainValue Z r (p := sidePlace ⦋1⦌) t q c)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

variable (Z)

/-- The cells of the levels of one length at a label. -/
abbrev levelsAt (n : SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  ((levels Z).obj (op n)).obj (m : SegalGamma)

/-- The replacements of the cells of the levels of one length at a label. -/
abbrev levelsModel (n : SimplexCategory) : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Codiagonal.levels ((levels Z).obj (op n)) m

/-- The end of an arrow of the levels. -/
def vertexModel (e : Fin 2) : levelsModel Z m ⦋1⦌ ⟶ levelsModel Z m ⦋0⦌ :=
  (Functor.curry.map (modelFunctor.map
    ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op))).app (m : SegalGamma)

/-- The vertical edges of the arrows of the undercategories over grids. -/
def sideEdge : ((byLength.obj (gridUnder Z)).flip.obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶
    gridModel Z m (sidePlace ⦋1⦌) where
  app q := verEdge (Codiagonal.decalage ((gridPower Z).obj q)) m
  naturality q q' u := by
    ext l φ
    rfl

/-- The objects of the undercategories over grids, read in the replacement. -/
def sidePoint : ((byLength.obj (gridUnder Z)).flip.obj (op ⦋0⦌)).obj (m : SegalGamma) ⟶
    gridModel Z m (sidePlace ⦋0⦌) where
  app q := restrict (Codiagonal.decalage ((gridPower Z).obj q)) m (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _)
  naturality q q' u := by
    ext l φ
    rfl

/-- The last vertex of an arrow is the end of its vertical edge. -/
theorem vertex_sidePoint :
    ((byLength.obj (gridUnder Z)).flip.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app
        (m : SegalGamma) ≫ sidePoint Z m =
      sideEdge Z m ≫ gridModelMove Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine ((Codiagonal.map_restrict (C := Codiagonal.decalage ((gridPower Z).obj q)) (r := m)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (Codiagonal.isBelow_point _ _)).trans
    ?_).trans (Codiagonal.restrict_levMap (C := Codiagonal.decalage ((gridPower Z).obj q))
      (r := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (Codiagonal.isBelow_const_last _ _)
      (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).symm
  exact Codiagonal.restrict_congr rfl ((Category.id_comp _).trans (Category.comp_id _).symm) _

/-- The corner of an arrow of the levels: the start of its vertical edge. -/
abbrev arrowCorner :
    ((levels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ gridModel Z m (sidePlace ⦋0⦌) :=
  (((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ sideEdge Z m) ≫
    gridModelMove Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))

variable {Z} in
/-- A map on the arrows of the levels is, up to homotopy, read at their corners. -/
abbrev IsCornerRead {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (C : levelsModel Z m ⦋1⦌ ⟶ Y) : Prop :=
  ∃ φ : gridModel Z m (sidePlace ⦋0⦌) ⟶ Y,
    SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C) (arrowCorner Z m ≫ φ)

/-- The replacements of the cells of the levels of one length, over all labels. -/
abbrev levelsFamily (n : SimplexCategory) :
    SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  Functor.curry.obj (model ((levels Z).obj (op n)))

/-- The ends of the arrows of the levels, over all labels. -/
abbrev vertexFamily (e : Fin 2) : levelsFamily Z ⦋1⦌ ⟶ levelsFamily Z ⦋0⦌ :=
  Functor.curry.map (modelFunctor.map
    ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op))

/-- The vertical edges of the arrows of the undercategories over grids, over all labels. -/
def sideEdgeFamily :
    (byLength.obj (gridUnder Z)).flip.obj (op ⦋1⦌) ⟶ gridModelFamily Z (sidePlace ⦋1⦌) where
  app r := sideEdge Z r
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    map_label_restrict (C := Codiagonal.decalage ((gridPower Z).obj q)) f _ _ _)

/-- The objects of the undercategories over grids in the replacement, over all labels. -/
def sidePointFamily :
    (byLength.obj (gridUnder Z)).flip.obj (op ⦋0⦌) ⟶ gridModelFamily Z (sidePlace ⦋0⦌) where
  app r := sidePoint Z r
  naturality _ _ f := NatTrans.ext (funext fun q ↦
    map_label_restrict (C := Codiagonal.decalage ((gridPower Z).obj q)) f _ _ _)

/-- A map of bisimplicial spaces commutes with the maps to their replacements. -/
theorem toLevels_modelFunctor_map {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D)
    (r : ℕ) :
    Codiagonal.toLevels C r ≫ (Functor.curry.map (modelFunctor.map α)).app (r : SegalGamma) =
      α.app (r : SegalGamma) ≫ Codiagonal.toLevels D r :=
  NatTrans.ext (funext fun q ↦ NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
    (Functor.uncurry.map α)) (((r : SegalGamma), q) : CobordismLow.Local.Index 2))

/-- The last vertex of an arrow of the levels is the end of its vertical edge. -/
theorem levels_vertex_sidePoint :
    ((levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (m : SegalGamma) ≫
        ((toUnder Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ sidePoint Z m =
      (((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ sideEdge Z m) ≫
        gridModelMove Z m (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) := by
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (NatTrans.congr_app ((toUnder Z).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (m : SegalGamma))).trans (Category.assoc _ _ _))).trans ?_
  exact (congrArg (_ ≫ ·) (vertex_sidePoint Z m)).trans (Category.assoc _ _ _).symm

/-- Values along chains on the replacements of the arrows of the levels extend values on the
replacements of their vertical edges which are the squares on the décalages. -/
abbrev IsEdgeRead (Ψ : chainsFamily (levelsFamily Z ⦋1⦌) ⟶ stepFamily Z ⦋1⦌) : Prop :=
  ∃ v, chainsMap (toGridModelFamily Z (sidePlace ⦋1⦌)) ≫ v = squareFamily Z ∧
    chainsMap (toModelFamily ((levels Z).obj (op ⦋1⦌))) ≫ Ψ =
      chainsMap ((toUnder Z).app (op ⦋1⦌) ≫ sideEdgeFamily Z) ≫ v

variable {Z}

/-- **The squares in the levels**, naturally in the label: along the chains they extend those of
the vertical edges, the last side is, up to homotopy, read at the last vertex, the first at the
corner, and the objects are valued as the points of the grids. -/
theorem exists_levelsValue (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ (Ψ : chainsFamily (levelsFamily Z ⦋1⦌) ⟶ stepFamily Z ⦋1⦌)
      (Φ : levelsFamily Z ⦋0⦌ ⟶ stepFamily Z ⦋1⦌)
      (φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌),
      toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z ∧
      toModelFamily ((levels Z).obj (op ⦋0⦌)) ≫ Φ =
        ((toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z) ≫ φ ∧
      SameFamily (atFamily 1 _ ≫ Ψ) (vertexFamily Z 1 ≫ Φ) ∧
      (∀ m : ℕ, SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫
        atChain 0 _ ≫ Ψ.app (m : SegalGamma)) (arrowCorner Z m ≫ φ.app (m : SegalGamma))) ∧
        IsEdgeRead Z Ψ ∧
        ∀ {Y : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}, IsFibrantFamily Y →
          ∀ k : stepFamily Z ⦋1⦌ ⟶ Y, IsChainFree (squareFamily Z ≫ k) →
            IsChainFree (Ψ ≫ k) := by
  have hY := isFibrantFamily_stepFamily hZ' ⦋1⦌
  obtain ⟨v, φ, hvs, hφ, hv⟩ := exists_sideValue hZ'
  let L := fun n ↦ (levels Z).obj (op n)
  have hm := fun n ↦ mono_toModelFamily_app (L n)
  have hw := fun n ↦ isWeakEquivalence_toModelFamily (L n)
  let ρ := (toUnder Z).app (op ⦋1⦌) ≫ sideEdgeFamily Z
  obtain ⟨Ψ, hΨ⟩ := exists_chainsExtension hY (toModelFamily (L ⦋1⦌)) (hm _) (hw _)
    (chainsMap ρ ≫ v)
  obtain ⟨Φ, hΦ⟩ := hY.exists_extension (toModelFamily (L ⦋0⦌)) (hm _) (hw _)
    (((toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z) ≫ φ)
  refine ⟨Ψ, Φ, φ, hφ, hΦ, sameFamily_atFamily hY (hw ⦋1⦌) 1 hΨ hΦ
    (a := (levels Z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (μ := gridMoveFamily Z (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)))
    (NatTrans.ext (funext fun r ↦ toLevels_modelFunctor_map _ r))
    (NatTrans.ext (funext fun r ↦ levels_vertex_sidePoint Z r)) (hv 1), fun m ↦ ?_,
    ⟨v, hvs, hΨ⟩, fun hY' k hk ↦ ?_⟩
  · have hr := sameFamily_app hY ((hv 0).comp_left ρ) (m : SegalGamma)
    have e : toModelFamily (L ⦋1⦌) ≫ atFamily 0 _ ≫ Ψ = ρ ≫ atFamily 0 _ ≫ v := by
      rw [← Category.assoc, ← atFamily_naturality, Category.assoc, hΨ, ← Category.assoc,
        atFamily_naturality, Category.assoc]
    exact (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (NatTrans.congr_app e (m : SegalGamma))).trans (hr.trans
        (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _).symm))
  exact IsChainFree.extend (ρ := ρ) (d := toGridModelFamily Z (sidePlace ⦋1⦌)) hY' (hw ⦋1⦌)
    (fun r q ↦ (Bridge.isWeakEquivalence_iff _).2
    (Codiagonal.isWeakEquivalence_toLevels (Codiagonal.decalage ((gridPower Z).obj q)) r
      (op (sidePlace ⦋1⦌)))) hΨ hvs hk

end FusionFieldTheory.CosliceTwo
