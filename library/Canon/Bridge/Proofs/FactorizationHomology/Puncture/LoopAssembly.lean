/-
The monodromy round a puncture as the loop of acting twice on the distinguished object.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingTwo
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LoopInput

/-!
# The monodromy as the loop of acting twice

When the surface beside two discs stands for triples in the reading of an action, attaching the
second disc reads the monodromy at the object acted on by the first label.  The loop of two
attached discs on the system of tame planes is this monodromy, up to the twists of extending twice.

## Main results

* `FactorizationHomology.Bridge.cellApp_comp_map`: the cell of the monodromy carried along a map
  into a pair.
* `TwiceData.exists_loopAt_eq_monodromy`: the loop is the monodromy.
-/

universe vA uA v u w vM uM uS vC uC

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace FactorizationHomology.Bridge

section Cell

variable {k : Type w} [CommRing k] {A M : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {hM : IsCocontinuousMultilinear k
    (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)}
  {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}
  {hΓ : ∀ {m m' : M.carrier} {a a' : A.carrier} (f : m ⟶ m') (g : a ⟶ a'),
    (f ⊙ᵣₘ g) ≫ (Γ m' a').hom = (Γ m a).hom ≫ (f ⊙ᵣₘ g)}
  {Z W : PrOp.Fam.{w} k} {g : Z ⟶ W}

/-- A cell that is read as an automorphism of the action has the components of the automorphism
along a map into a pair. -/
theorem cellApp_comp_map (h₂ : (⟨Z, W, g⟩ : Arr k) = ⟨_, _, actionHom A M hM⟩)
    (hZ : Z = pair M A) (hW : W = single M) {l : g ⟶ g}
    (hl : ∀ z₀ : (pair M A).total,
      cellApp l ((totalCast hZ.symm).obj z₀) ≫ (castBack h₂ hZ hW).hom.app z₀ =
        (castBack h₂ hZ hW).hom.app z₀ ≫
          (totalCast hW.symm).map (cellApp (actionAutomorphism A M hM Γ hΓ) z₀))
    {z : Z.total} (m : M.carrier) (a : A.carrier)
    (ψ : z ⟶ (totalCast hZ.symm).obj ((pairFunctor M A).obj (m, a))) :
    cellApp l z ≫ (Hom.functor g).map ψ ≫
        (castBack h₂ hZ hW).hom.app ((pairFunctor M A).obj (m, a)) =
      ((Hom.functor g).map ψ ≫ (castBack h₂ hZ hW).hom.app ((pairFunctor M A).obj (m, a))) ≫
        (totalCast hW.symm).map ((singleIn M).map (Γ m a).hom) := by
  rw [← Category.assoc, ← cellApp_naturality, Category.assoc, hl]
  refine (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) ?_)
  refine congrArg (totalCast hW.symm).map ?_
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

end Cell

namespace DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {X Y : {D : C // P D}}

/-- A map in one value, followed by a morphism, is the morphism of the base followed by one
map. -/
theorem lift_comp_eq {x x' : F.obj X} {y : F.obj Y} (φ : x ⟶ x')
    (m : (⟨X, x'⟩ : F.Elements) ⟶ ⟨Y, y⟩) :
    lift φ ≫ m = along (Hom.base (X := ⟨X, x'⟩) (Y := ⟨Y, y⟩) m) x ≫
      lift ((F.app _).map φ ≫ Hom.fibre (X := ⟨X, x'⟩) (Y := ⟨Y, y⟩) m) := by
  rw [lift_comp, comp_lift]
  exact congrArg (Hom.mk _) (Category.id_comp _).symm

/-- A map in one value carried by a morphism. -/
theorem lift_comp_along {x x' : F.obj X} (φ : x ⟶ x') (f : X.1 ⟶ Y.1) :
    lift φ ≫ along f x' = along f x ≫ lift ((F.app f).map φ) :=
  (lift_comp_eq φ (along f x')).trans (congrArg (along f x ≫ lift ·) (Category.comp_id _))

end DiskFunctor.Elements

open DiskFunctor DiskFunctor.Elements Mfld2Op Disk2Op
open Canon (DiscConfiguration swapFirst)

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {S S' : Surface.{w + 1} false} {χ : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'} {A M : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  (hS : SendsAttachmentsTo 𝔽 c A M) (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w + 1} false).2)
  {K : PlaneCoordinates (familiesReading 𝔽) A.carrier} (η₁ : K.one ≅ planeIn hS)
  (η₂ : K.mult 2 ≅ labelsIn hS) (hc : Surface.IsProperAtEnd c) {Q : PlaneMultiplication K}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map (smoothModel S' K.mem).system (DiscSystem.disc o)}
  {J : Canon.DiscJoining o o} {J' : DiscSystem.JoinLift φ J}
  {B : (readingElements hS h𝔽 η₁ hc).Beside (smoothModel S' K.mem) J'.join}
  {y₀ : (smoothModel S' K.mem).system.Y 0}
  (W : TwiceData Q B y₀ (readingTwoElements hS h𝔽 η₁ η₂ hc
    ((Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0)))
  {Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a}

namespace TwiceData

include W in
/-- Extending two labels is the two discs beside the empty surface, up to an isomorphism natural
in the labels. -/
theorem exists_hom_eq_along (hW : W.twice = twoPlanesHom ≫ discsHom S') :
    ∃ θ : (labelPair A.carrier ⋙ K.mult 2 ⋙ (familiesReading 𝔽).app (X := K.planesObj 2)
          (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom) ⋙
        Hom.functor (familiesReadHom 𝔽 (discsHom S')) ≅
      twoIn hS ((Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0),
      ∀ a b, W.hom a b =
        along (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom
            ((K.mult 2).obj (Fin.cons a (Fin.cons b Fin.elim0))) ≫
          along (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩) (discsHom S')
              (twoLabels K a b) ≫ lift (θ.hom.app (a, b)) := by
  let n : ∀ p : A.carrier × A.carrier, (⟨K.planesObj 2, (K.mult 2).obj ((labelPair _).obj p)⟩ :
      (familiesReading 𝔽).Elements) ⟶ ⟨⟨withTwoDisks S', trivial⟩, _⟩ := fun p =>
    along (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom
        ((K.mult 2).obj ((labelPair A.carrier).obj p)) ≫
      along (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩) (discsHom S') _
  have hn : ∀ p, IsIso (Hom.fibre (n p)) := fun p => isIso_fibre_comp' _ _
  have hex := fun p : A.carrier × A.carrier =>
    @exists_eq_comp_lift _ _ _ _ _ _ _ _ _ _ (n p) (hn p) (W.hom p.1 p.2) (W.isIso_hom p.1 p.2)
      (hW.symm.trans (W.hom_base p.1 p.2).symm)
  choose θ hθ using hex
  refine ⟨NatIso.ofComponents θ fun {p q} f => ?_,
    fun a b => (hθ (a, b)).trans (Category.assoc _ _ _)⟩
  have h := W.hom_natural p.1 p.2 f.1 f.2
  have := hn p
  refine lift_injective_comp (n p) ?_
  refine (congrArg (n p ≫ ·) (lift_comp_lift _ _).symm).trans
    (Eq.trans ?_ (congrArg (n p ≫ ·) (lift_comp_lift _ _)))
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (h.trans (congrArg (· ≫ _) (hθ p)))
  refine Eq.trans ?_ (congrArg (lift _ ≫ ·) (hθ q)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_comp_along _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_comp_along _ _)).trans
      (Category.assoc _ _ _).symm)))).symm

section Along

variable (a b : A.carrier)
  (θ : ((familiesReading 𝔽).app (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩)
      (discsHom S')).obj (twoLabels K a b) ≅
    (twoIn hS ((Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0)).obj
      (a, b))

include W in
/-- Attaching both discs after an isomorphism of the two discs beside the empty surface with the
labels, as the attached morphism followed by one map. -/
theorem twiceAttached_eq_along (hθ : W.hom a b =
      along (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom
          ((K.mult 2).obj (Fin.cons a (Fin.cons b Fin.elim0))) ≫
        along (X := ⟨twoPlanes, trivial⟩) (Y := ⟨withTwoDisks S', trivial⟩) (discsHom S')
            (twoLabels K a b) ≫ lift θ.hom) :
    W.twiceAttached a b =
      along (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom
          ((K.mult 2).obj (Fin.cons a (Fin.cons b Fin.elim0))) ≫
        attachedTwice 𝔽 c hc (twoLabels K a b) ≫
          lift (((familiesReading 𝔽).app (X := ⟨withDisk S', trivial⟩)
              (Y := ⟨single S', trivial⟩) (attachHom c hc)).map
                (((familiesReading 𝔽).app (X := ⟨withTwoDisks S', trivial⟩)
                  (Y := ⟨withDisk S', trivial⟩) (attachLeftHom c hc)).map θ.hom ≫
                    (readingTwoElements hS h𝔽 η₁ η₂ hc _).leftIso.hom.app (a, b)) ≫
            (readingElements hS h𝔽 η₁ hc).attachIso.hom.app (_ ⊙ᵣ a, b)) := by
  rw [twiceAttached, hθ, attachedTwice, alongThree_eq]
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (Eq.trans ?_
    (congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_comp_eq _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_comp_eq _ _))))

end Along

variable (j χ) in
include W in
/-- The loop of the nearer of two attached planes on the system of tame planes is the monodromy at
the object acted on by the first label, up to the twists of extending twice. -/
theorem exists_loopAt_eq_monodromy [BraidedCategory A.carrier] (hW : W.twice = twoPlanesHom ≫ discsHom S')
    (hΓ : IsPunctureMonodromyOf 𝔽 χ j c A M Γ) :
    ∀ (Pt : ∀ a : A.carrier,
          (Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0 ⊙ᵣ a ⟶
          (Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0 ⊙ᵣ a)
        (Rt : 𝟭 A.carrier ≅ 𝟭 A.carrier),
        (∀ a b, W.hom a b ≫ (readingTwoElements hS h𝔽 η₁ η₂ hc _).left a b ≫
          (readingElements hS h𝔽 η₁ hc).liftMap (Pt a) (Rt.hom.app b) = B.pushed Q y₀ a b) →
        ∀ (δ : Path ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
            (J'.join 1 (J'.join 0 y₀)))
          ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
            (J'.join 1 (J'.join 0 y₀)))),
          (∀ t i, (δ t).planes.1 i ≫ j = (Puncture.loopPlanesAt χ t).1 i) → ∀ a b,
            (Pt a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ Rt.hom.app b) ≫
                ((DiscElements.Beside.liftedIso Q B).loopAt y₀ δ a b).hom =
              (Γ ((Q.surfaceValue (surfaceEquiv hS) (smoothModel S' K.mem)).obj y₀ Fin.elim0 ⊙ᵣ a)
                  b).hom ≫ Pt a ⊵ᵣ b ≫ (_ ⊙ᵣ a) ⊴ᵣ Rt.hom.app b := by
  obtain ⟨hc', γ, hM, hΓ', l, hγ, h₂, hl₀, hl⟩ := exists_move_punctureLoop hΓ
  obtain ⟨θ, hθ⟩ := exists_hom_eq_along hS h𝔽 η₁ η₂ hc W hW
  let Ω := fun a b => ((familiesReading 𝔽).app (X := ⟨withDisk S', trivial⟩)
      (Y := ⟨single S', trivial⟩) (attachHom c hc)).mapIso
        (((familiesReading 𝔽).app (X := ⟨withTwoDisks S', trivial⟩)
          (Y := ⟨withDisk S', trivial⟩) (attachLeftHom c hc)).mapIso (θ.app (a, b)) ≪≫
            (readingTwoElements hS h𝔽 η₁ η₂ hc _).leftIso.app (a, b)) ≪≫
      (readingElements hS h𝔽 η₁ hc).attachIso.app (_ ⊙ᵣ a, b)
  have hΩ := fun a b => W.twiceAttached_eq_along hS h𝔽 η₁ η₂ hc a b (θ.app (a, b)) (hθ a b)
  intro Pt Rt htw δ hδ a b
  refine (W.loopAt_puncture hc γ hγ _ hl Ω hΩ Pt Rt htw δ hδ a b).trans (congrArg (· ≫ _) ?_)
  refine (surfaceEquiv hS).functor.map_injective ((Functor.map_preimage _ _).trans ?_)
  refine (Iso.inv_comp_eq _).2 ?_
  have hμ : ∀ p : M.carrier × A.carrier,
      (readingElements hS h𝔽 η₁ hc).attachIso.hom.app p =
        (castBack h₂ (readObj_withDisk hS) (readObj_single hS)).hom.app
          ((pairFunctor M A).obj p) := fun p =>
    (congrArg ((castBack h₂ (readObj_withDisk hS) (readObj_single hS)).hom.app _ ≫ ·)
      ((totalCast (readObj_single hS).symm).map_id _)).trans (Category.comp_id _)
  have hΩ' : (Ω a b).hom = ((familiesReading 𝔽).app (X := ⟨withDisk S', trivial⟩)
      (Y := ⟨single S', trivial⟩) (attachHom c hc)).map
        (((familiesReading 𝔽).app (X := ⟨withTwoDisks S', trivial⟩)
          (Y := ⟨withDisk S', trivial⟩) (attachLeftHom c hc)).map (θ.hom.app (a, b)) ≫
            (readingTwoElements hS h𝔽 η₁ η₂ hc _).leftIso.hom.app (a, b)) ≫
      (castBack h₂ (readObj_withDisk hS) (readObj_single hS)).hom.app
        ((pairFunctor M A).obj (_ ⊙ᵣ a, b)) :=
    congrArg (_ ≫ ·) (hμ _)
  rw [hΩ']
  refine (congrArg (· ≫ _) ((cellApp_whiskerLeft _ _ _).trans (cellApp_whiskerLeft _ _ _))).trans ?_
  exact cellApp_comp_map h₂ (readObj_withDisk hS) (readObj_single hS)
    (hl₀ (readObj_withDisk hS) (readObj_single hS) h₂) _ _ _

end TwiceData

end FactorizationHomology.Bridge

end
