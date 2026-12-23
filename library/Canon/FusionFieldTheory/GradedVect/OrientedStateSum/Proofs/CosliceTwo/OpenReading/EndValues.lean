/-
The squares of the levels with their last side at one point, and the head of a line of vertices.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ChainValues
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# The ends of the squares of the levels

On the arrows of the levels whose two ends have paths to one point the squares move within their
class, naturally in the label, to squares whose last side is one point, exactly.  The cells of
the target with one step in the first direction and none in the second are essentially constant in
the third, so along a shift of the third direction by one vertex the cell and the degenerate cell
on its new first vertex are joined by a homotopy natural in the label.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.endsDomain`: arrows with both ends at one point.
* `FusionFieldTheory.CosliceTwo.endsFamily`: the same at the images of an object from the label
  zero, over all labels.
* `FusionFieldTheory.CosliceTwo.exists_endValue`: **the squares with a point as last side.**
* `FusionFieldTheory.CosliceTwo.exists_headHomotopy`: **the head of a line.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A point with no steps, as a map from the point. -/
def pointMapOf (Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (y : (Y.obj (op (zeroIndex 2))) _⦋0⦌) : 𝟙_ _ ⟶ Y where
  app q := SSet.const y ≫ Y.map (toZero q.unop).op
  naturality q q' u := by
    have h : (toZero q.unop).op ≫ u = (toZero q'.unop).op :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [← Y.map_comp, h]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.comp_const _ _))

/-- A point followed by a map is the image of the point. -/
theorem pointMapOf_comp {Y Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (y : (Y.obj (op (zeroIndex 2))) _⦋0⦌) (k : Y ⟶ Y') :
    pointMapOf Y y ≫ k = pointMapOf Y' ((k.app (op (zeroIndex 2))).app (op ⦋0⦌) y) := by
  refine NatTrans.ext (funext fun q ↦ (Category.assoc _ _ _).trans ?_)
  refine (congrArg (SSet.const y ≫ ·) (k.naturality (toZero q.unop).op)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (SSet.const_comp _ _))

/-- The images of a point at the label zero, as a map from the point. -/
def pointFamily (G : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0})
    (g : ((G.obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌) : 𝟙_ _ ⟶ G where
  app r := pointMapOf (G.obj r)
    (((G.map (SegalGamma.unitHom r)).app (op (zeroIndex 2))).app (op ⦋0⦌) g)
  naturality r r' f := by
    change 𝟙 _ ≫ pointMapOf (G.obj r') _ = pointMapOf (G.obj r) _ ≫ G.map f
    rw [Category.id_comp, pointMapOf_comp,
      SegalGamma.hom_zero_ext (SegalGamma.unitHom r') (SegalGamma.unitHom r ≫ f), G.map_comp]
    rfl

/-- Images of points at the label zero followed by a map are the images of the image. -/
theorem pointFamily_comp {G G' : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (g : ((G.obj ((0 : ℕ) : SegalGamma)).obj (op (zeroIndex 2))) _⦋0⦌) (k : G ⟶ G') :
    pointFamily G g ≫ k = pointFamily G'
      (((k.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2))).app (op ⦋0⦌) g) :=
  NatTrans.ext (funext fun r ↦ (pointMapOf_comp _ (k.app r)).trans (congrArg (pointMapOf _)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (k.naturality (SegalGamma.unitHom r)) (op (zeroIndex 2))) (op ⦋0⦌)) g)))

/-- A map which factors through a pair, followed by a map on the second factor. -/
theorem comp_lift_snd_comp {C : Type*} [Category C] [CartesianMonoidalCategory C] {E F L Y : C}
    {p : E ⟶ L ⊗ L} {a : E ⟶ F} {u v : F ⟶ L} (h : p = a ≫ lift u v) (φ : L ⟶ Y) :
    p ≫ snd L L ≫ φ = a ≫ v ≫ φ := by
  rw [h, Category.assoc, CartesianMonoidalCategory.lift_snd_assoc]

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)
  (x : ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- The two ends of an arrow. -/
abbrev bothEnds : levelsModel Z m ⦋1⦌ ⟶ levelsModel Z m ⦋0⦌ ⊗ levelsModel Z m ⦋0⦌ :=
  lift (vertexModel Z m 0) (vertexModel Z m 1)

/-- The arrows of the levels with paths from both ends to a point. -/
def endsDomain : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (bothEnds Z m) (lift (pointMapOf _ x) (pointMapOf _ x))

/-- The arrow of an arrow with ends. -/
def endsArrow : endsDomain Z m x ⟶ levelsModel Z m ⦋1⦌ :=
  hoPullbackFunctor.fst _ _

/-- The objects of the levels from the label zero. -/
abbrev labelUnit : levelsModel Z 0 ⦋0⦌ ⟶ levelsModel Z m ⦋0⦌ :=
  (levelsFamily Z ⦋0⦌).map (SegalGamma.unitHom (m : ℕ))

variable {Z}

/-- The image at a label of an object of the levels at the label zero. -/
abbrev unitObject (x₀ : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌) (m : ℕ) :
    ((levelsModel Z m ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  ((labelUnit Z m).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀

variable (x₀ : ((levelsModel Z 0 ⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌)

/-- The arrows of the levels with paths from both ends to the images of an object from the label
zero, over all labels. -/
def endsFamily : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  hoFamily (lift (vertexFamily Z 0) (vertexFamily Z 1))
    (lift (pointFamily (levelsFamily Z ⦋0⦌) x₀) (pointFamily (levelsFamily Z ⦋0⦌) x₀))

/-- The arrow of an arrow with ends, over all labels. -/
def endsArrowFamily : endsFamily x₀ ⟶ levelsFamily Z ⦋1⦌ :=
  hoFamilyFst _ _

/-- **The squares with a point as last side**, naturally in the label: the point is the value of
the object at the label zero. -/
theorem exists_endValue (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ (Ψ : chainsFamily (endsFamily x₀) ⟶ stepFamily Z ⦋1⦌)
      (Φ : levelsFamily Z ⦋0⦌ ⟶ stepFamily Z ⦋1⦌)
      (φ : gridModelFamily Z (sidePlace ⦋0⦌) ⟶ stepFamily Z ⦋1⦌),
      atFamily 1 _ ≫ Ψ = CartesianMonoidalCategory.toUnit _ ≫ pointFamily (stepFamily Z ⦋1⦌)
        (((Φ.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀) ∧
      toGridModelFamily Z (sidePlace ⦋0⦌) ≫ φ = pointValueFamily Z ∧
      toModelFamily ((levels Z).obj (op ⦋0⦌)) ≫ Φ =
        ((toUnder Z).app (op ⦋0⦌) ≫ sidePointFamily Z) ≫ φ ∧
      (∀ m : ℕ, ∃ C : levelsModel Z m ⦋1⦌ ⟶ stepCells Z m ⦋1⦌,
        SameClass (Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) m ≫ C)
          (arrowCorner Z m ≫ φ.app (m : SegalGamma)) ∧
        SameClass (atChain 0 _ ≫ Ψ.app (m : SegalGamma))
          ((endsArrowFamily x₀).app (m : SegalGamma) ≫ C)) ∧
      (∃ Ψ₀, IsEdgeRead Z Ψ₀ ∧ SameFamily (chainsMap (endsArrowFamily x₀) ≫ Ψ₀) Ψ) ∧
        ∀ {Y : SegalGamma ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}, IsFibrantFamily Y →
          ∀ k : stepFamily Z ⦋1⦌ ⟶ Y, IsChainFree (squareFamily Z ≫ k) →
            IsChainFree (Ψ ≫ k) := by
  have hY := isFibrantFamily_stepFamily hZ' ⦋1⦌
  obtain ⟨Ψ₀, Φ, φ, hφ, hΦ, h, h₀, hedge, hfree⟩ := exists_levelsValue hZ'
  let L := levelsFamily Z ⦋0⦌
  let T : L ⊗ L ⟶ stepFamily Z ⦋1⦌ := snd L L ≫ Φ
  let P : endsFamily x₀ ⟶ pathFamily (L ⊗ L) := hoFamilyPaths _ _
  let W := Functor.whiskerRight T ((Functor.whiskeringRight (Fin 2 → SimplexCategory)ᵒᵖ SSet.{0}
    SSet.{0}).obj (ihom (Δ[1] : SSet.{0})))
  let o := pointFamily (stepFamily Z ⦋1⦌)
    (((Φ.app ((0 : ℕ) : SegalGamma)).app (op (zeroIndex 2))).app (op ⦋0⦌) x₀)
  let A := endsArrowFamily x₀
  have h₁ : SameFamily (atFamily 1 _ ≫ chainsMap A ≫ Ψ₀)
      (CartesianMonoidalCategory.toUnit _ ≫ o) := by
    have hp := sameFamily_of_paths hY (P ≫ W)
    have hev : ∀ e, (P ≫ W) ≫ pathFamilyEval _ e = (P ≫ pathFamilyEval _ e) ≫ T := fun e ↦ by
      rw [Category.assoc, pathFamilyEval_naturality, Category.assoc]
    have e₀ := comp_lift_snd_comp
      (show P ≫ pathFamilyEval _ 0 = A ≫ _ from hoFamilyPaths_eval_zero _ _) Φ
    have e₁ : (P ≫ pathFamilyEval _ 1) ≫ T = CartesianMonoidalCategory.toUnit _ ≫ o := by
      refine NatTrans.ext (funext fun r ↦ ?_)
      refine (congrArg (· ≫ T.app r) (NatTrans.ext (funext fun q ↦
        (hoPullback.condition₁ _ _).symm) : (P ≫ pathFamilyEval _ 1).app r =
          hoPullbackFunctor.snd _ _ ≫ (lift (pointFamily L x₀) (pointFamily L x₀)).app r)).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (hoPullbackFunctor.snd _ _ ≫ ·)
        (NatTrans.congr_app (((CartesianMonoidalCategory.lift_snd_assoc _ _ _).trans
          (pointFamily_comp x₀ Φ))) r)).trans ?_)
      exact congrArg (fun t : (endsFamily x₀).obj r ⟶ 𝟙_ _ ↦ t ≫ o.app r)
        (CartesianMonoidalCategory.toUnit_unique _ _)
    rw [hev, hev, e₀, e₁] at hp
    rw [← Category.assoc, atFamily_naturality, Category.assoc]
    have hv : ∀ {e e' : Fin 2}, e = e' → ∀ {R : endsFamily x₀ ⟶ stepFamily Z ⦋1⦌},
        SameFamily R (A ≫ vertexFamily Z e ≫ Φ) → SameFamily R (A ≫ vertexFamily Z e' ≫ Φ) :=
      fun {_ _} h {_} hR ↦ h ▸ hR
    exact (hv (by rfl) (h.comp_left A)).trans hp
  obtain ⟨Ψ, hΨ, hc⟩ := exists_sameFamily_restrict_eq hY (atFamily 1 (endsFamily x₀))
    (fun r q ↦ inferInstanceAs (Mono ((atChain 1 _).app q))) (chainsMap A ≫ Ψ₀) h₁
  refine ⟨Ψ, Φ, φ, hΨ, hφ, hΦ, fun m ↦ ⟨atChain 0 _ ≫ Ψ₀.app (m : SegalGamma), h₀ m, ?_⟩,
    ⟨Ψ₀, hedge, hc⟩, fun hY' k hk ↦ ((hfree hY' k hk).precomp A).congr
      ((SameFamily.of_eq (Category.assoc _ _ _).symm).trans (hc.comp_right k))⟩
  have hs := sameFamily_app hY ((hc.comp_left (atFamily 0 _)).symm) (m : SegalGamma)
  refine hs.trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Ψ₀.app (m : SegalGamma))
    (atChain_naturality 0 (A.app (m : SegalGamma)))).trans (Category.assoc _ _ _))

/-- The pairs with no second steps. -/
def firstLine : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj a := pairIndex a ⦋0⦌
  map u := pairHom u (𝟙 ⦋0⦌)
  map_id a := Codiagonal.pairHom_id a ⦋0⦌
  map_comp u v := ((Codiagonal.pairHom_comp u (𝟙 _) v (𝟙 _)).trans
    (congrArg (pairHom (u ≫ v)) (Category.id_comp _))).symm

/-- A pair over the pair with the same first entry and no second steps. -/
def firstCollapse (q : Fin 2 → SimplexCategory) : q ⟶ firstLine.obj (q 0) := fun i ↦ match i with
  | 0 => 𝟙 (q 0)
  | 1 => SimplexCategory.const (q 1) ⦋0⦌ 0

/-- The line without second steps, of a family. -/
abbrev lineFamily {J : Type} [SmallCategory J]
    (G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}) : J ⥤ SimplicialObject SSet.{0} :=
  G ⋙ (Functor.whiskeringLeft _ _ _).obj firstLine.op

/-- The line without second steps of a fibrant family is fibrant. -/
theorem isFibrantFamily_lineFamily {J : Type} [SmallCategory J]
    {G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (hG : IsFibrantFamily G) :
    IsFibrantFamily (lineFamily G) := fun A B i hi hw u ↦ by
  let p := (𝟭 J).prod (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0).op
  let ε : p ⋙ Functor.uncurry.obj (lineFamily G) ⟶ Functor.uncurry.obj G :=
    { app := fun q ↦ (G.obj q.1).map (firstCollapse q.2.unop).op
      naturality := fun q q' t ↦ by
        change ((G.map t.1).app _ ≫ (G.obj q'.1).map _) ≫ _ =
          (G.obj q.1).map _ ≫ (G.map t.1).app _ ≫ (G.obj q'.1).map _
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((congrArg (_ ≫ ·)
          ((G.obj q'.1).map_comp (firstCollapse q.2.unop).op t.2)).trans
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              ((G.map t.1).naturality _).symm).trans (Category.assoc _ _ _)))))
        refine (congrArg (_ ≫ ·) ((G.obj q'.1).map_comp _ _).symm).trans
          (congrArg (_ ≫ ·) (congrArg (G.obj q'.1).map ?_))
        refine Quiver.Hom.unop_inj (funext fun j ↦ ?_)
        fin_cases j
        · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
        · exact SimplexCategory.isTerminalZero.hom_ext _ _ }
  have hm : ∀ a, Mono (i.app a) := fun a ↦ inferInstance
  have hm' : ∀ q, Mono ((Functor.whiskerLeft p i).app q) := fun q ↦ hm (p.obj q)
  obtain ⟨v, hv⟩ := hG (Functor.whiskerLeft p i)
    (NatTrans.mono_of_mono_app _) (fun q ↦ hw _) (Functor.whiskerLeft p u ≫ ε)
  let s := (𝟭 J).prod firstLine.op
  refine ⟨{ app := fun a ↦ v.app (s.obj a)
            naturality := fun a b t ↦ v.naturality (s.map t) }, NatTrans.ext (funext fun a ↦ ?_)⟩
  refine (NatTrans.congr_app hv (s.obj a)).trans ?_
  change u.app a ≫ (G.obj a.1).map (firstCollapse (firstLine.obj a.2.unop)).op = u.app a
  have h : firstCollapse (firstLine.obj a.2.unop) = 𝟙 (firstLine.obj a.2.unop) := funext fun j ↦ by
    fin_cases j
    · rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  exact (congrArg (u.app a ≫ ·) ((congrArg (fun t ↦ (G.obj a.1).map t.op) h).trans
    ((G.obj a.1).map_id _))).trans (Category.comp_id _)

/-- The cells with fixed steps in the first direction and none in the second are essentially
constant. -/
theorem isWeakEquivalence_stepCells_line (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (n a : SimplexCategory) :
    HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ stepCells Z m n).map (SimplexCategory.const a ⦋0⦌ 0).op) := by
  let k : Fin 3 → SimplexCategory := (stepPlace n).obj (firstLine.obj a)
  have hk : k (1 : Fin 3) = ⦋0⦌ := rfl
  have e : (stepPlace n).obj (firstLine.obj ⦋0⦌) =
      Canon.MultiSimplicialSpace.zeroAbove (1 : Fin 3) k :=
    funext fun j ↦ by fin_cases j <;> rfl
  have h := (Bridge.isWeakEquivalence_iff _).1
    ((hZ.isComplete m).essentiallyConstant (1 : Fin 3) k hk)
  have hu : (stepPlace n).map (firstLine.map (SimplexCategory.const a ⦋0⦌ 0)) ≫ eqToHom e =
      Canon.MultiSimplicialSpace.toZeroAbove (1 : Fin 3) k := funext fun j ↦ by
    fin_cases j
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (by simp; rfl))
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  rw [← hu, op_comp, Functor.map_comp] at h
  exact IsWeakEquivalence.of_comp_left (@isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso (Z.level m) (eqToHom e).op)) h

/-- **The head of a line**, naturally in the label: along a shift by one vertex a cell is naturally
homotopic to the degenerate cell on the new first vertex, by a homotopy constant on the cells which
are degenerate on that vertex. -/
theorem exists_headHomotopy {J : Type} [SmallCategory J]
    {G : J ⥤ (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (hG : IsFibrantFamily G)
    (hc : ∀ j a, HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ G.obj j).map (SimplexCategory.const a ⦋0⦌ 0).op)) :
    ∃ P : ∀ j, HigherCat.decalage (firstLine.op ⋙ G.obj j) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        firstLine.op ⋙ G.obj j,
      (∀ j a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ (P j).app a =
          (HigherCat.decalage.forget (firstLine.op ⋙ G.obj j)).app a) ∧
      (∀ j a, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ (P j).app a =
          (HigherCat.decalage.vertex (firstLine.op ⋙ G.obj j)).app a ≫
            (firstLine.op ⋙ G.obj j).map (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
      (∀ j (a : SimplexCategoryᵒᵖ),
          (firstLine.op ⋙ G.obj j).map
              (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ (P j).app a =
            fst _ _ ≫ (firstLine.op ⋙ G.obj j).map (SimplexCategory.const a.unop ⦋0⦌ 0).op) ∧
        ∀ {j j' : J} (f : j ⟶ j'), Functor.whiskerRight (Functor.whiskerLeft HigherCat.shiftUp.op
            (Functor.whiskerLeft firstLine.op (G.map f))) (tensorRight (Δ[1] : SSet.{0})) ≫ P j' =
          P j ≫ Functor.whiskerLeft firstLine.op (G.map f) := by
  let K := lineFamily G
  let D := K ⋙ (Functor.whiskeringLeft _ _ SSet.{0}).obj HigherCat.shiftUp.op
  let C := K ⋙ (evaluation SimplexCategoryᵒᵖ SSet.{0}).obj (op ⦋0⦌) ⋙
    Functor.const SimplexCategoryᵒᵖ
  let s : C ⟶ D :=
    { app := fun j ↦
        { app := fun a ↦ (K.obj j).map (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op
          naturality := fun a b t ↦ by
            change 𝟙 _ ≫ (K.obj j).map _ = (K.obj j).map _ ≫ (K.obj j).map _
            rw [Category.id_comp, ← Functor.map_comp]
            exact congrArg (K.obj j).map
              (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
      naturality := fun j j' f ↦ NatTrans.ext (funext fun a ↦ ((K.map f).naturality _).symm) }
  let forget : D ⟶ K :=
    { app := fun j ↦ HigherCat.decalage.forget (K.obj j)
      naturality := fun j j' f ↦ NatTrans.ext (funext fun a ↦ ((K.map f).naturality _).symm) }
  let vertex : D ⟶ K :=
    { app := fun j ↦
        { app := fun a ↦ (HigherCat.decalage.vertex (K.obj j)).app a ≫
            (K.obj j).map (SimplexCategory.const a.unop ⦋0⦌ 0).op
          naturality := fun a b t ↦ by
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
              ((HigherCat.decalage.vertex (K.obj j)).naturality t)).trans
              ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
            refine congrArg ((HigherCat.decalage.vertex (K.obj j)).app a ≫ ·) ?_
            change 𝟙 _ ≫ (K.obj j).map _ = (K.obj j).map _ ≫ (K.obj j).map _
            rw [Category.id_comp, ← Functor.map_comp]
            exact congrArg (K.obj j).map
              (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
      naturality := fun j j' f ↦ NatTrans.ext (funext fun a ↦ by
        change (K.map f).app _ ≫ (K.obj j').map _ ≫ (K.obj j').map _ =
          ((K.obj j).map _ ≫ (K.obj j).map _) ≫ (K.map f).app _
        rw [← Category.assoc, ← (K.map f).naturality, Category.assoc, ← (K.map f).naturality,
          ← Category.assoc]) }
  have hK := isFibrantFamily_lineFamily hG
  have hm : ∀ j a, Mono ((s.app j).app a) := fun j a ↦
    have : IsSplitMono ((s.app j).app a) := IsSplitMono.mk'
      ⟨(K.obj j).map (SimplexCategory.const ⦋0⦌ (shiftUp.obj a.unop) 0).op,
        ((K.obj j).map_comp _ _).symm.trans ((congrArg (K.obj j).map
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _) :
            _ = 𝟙 (op ⦋0⦌))).trans ((K.obj j).map_id _))⟩
    inferInstance
  have hfv : s ≫ forget = s ≫ vertex := by
    refine NatTrans.ext (funext fun j ↦ NatTrans.ext (funext fun a ↦ ?_))
    change (K.obj j).map _ ≫ (K.obj j).map _ =
      (K.obj j).map _ ≫ (K.obj j).map _ ≫ (K.obj j).map _
    refine ((K.obj j).map_comp _ _).symm.trans (Eq.trans ?_ (((K.obj j).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((K.obj j).map_comp _ _))))
    exact congrArg (K.obj j).map
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  obtain ⟨P, h₀, h₁, hs, hn⟩ := exists_constant_homotopy hK s hm
    (fun j a ↦ (Bridge.isWeakEquivalence_iff _).2 (hc j _)) forget vertex hfv
  refine ⟨P, h₀, h₁, fun j a ↦ (hs j a).trans (congrArg (fst _ _ ≫ ·) ?_), hn⟩
  change (K.obj j).map _ ≫ (K.obj j).map _ = _
  exact ((K.obj j).map_comp _ _).symm.trans (congrArg (K.obj j).map
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))

end FusionFieldTheory.CosliceTwo
