/-
The loop of two attached discs, read as an automorphism of acting twice.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.AttachTwist
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LiftedLoop

/-!
# The loop of two attached discs

When a loop of two planes, attached one after the other, carries the element of two labels to
itself followed by an automorphism, the automorphism of acting twice which a loop of families with
that motion gives on the system is this automorphism, conjugated by the twists of the two labels.
The twists are those of the associativity.

## Main results

* `TwiceData.loopAt_conj`: the formula, for given twists.
-/

universe vA uA v u w vM uM uY uS

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements
open Canon (DiscConfiguration swapFirst)

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} {O : PlaneMultiplication K}
  {X₀ : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ F.obj X₀} {Φ : A ⥤ M ⥤ M}
  {Xd : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {R : RoundModel.{w, w + 1, uY} (configModel K.mem) X₀.1} {D : DiscElements K e Φ Xd}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}

namespace TwiceData

variable {B : D.Beside R L.join} {y₀ : R.system.Y 0}
  {Xt : {D : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) //
    P D}}
  {T : TwoDiscElements D ((O.surfaceValue e R).obj y₀ Fin.elim0) Xt}
  (W : TwiceData O B y₀ T)

/-- The two labels, with both discs attached. -/
abbrev twiceAttached (a b : A) :
    K.pt 2 (Fin.cons a (Fin.cons b Fin.elim0)) ⟶ PlaneMultiplication.surfacePt e
      ((Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0))) :=
  (W.hom a b ≫ T.left a b) ≫ D.attach _ b

theorem twiceAttached_base (a b : A) :
    Hom.base (W.twiceAttached a b) = W.twice ≫ T.leftBase ≫ D.attachBase :=
  (congrArg (fun f => (f ≫ T.leftBase) ≫ D.attachBase) (W.hom_base a b)).trans
    (Category.assoc _ _ _)

variable
  (Pt : ∀ a : A, (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0) ⟶
    (Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (Rt : 𝟭 A ≅ 𝟭 A)
  (htw : ∀ a b, W.hom a b ≫ T.left a b ≫ D.liftMap (Pt a) (Rt.hom.app b) = B.pushed O y₀ a b)

include htw in
/-- Extending twice and attaching is attaching both, followed by the twists. -/
theorem twiceAttached_twists (a b : A) :
    B.pushed O y₀ a b ≫ D.attach _ b = W.twiceAttached a b ≫
      Elements.lift (e.functor.map ((Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _)) := by
  refine (congrArg (· ≫ D.attach _ b) (htw a b)).symm.trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (W.hom a b ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (T.left a b ≫ ·) (D.liftMap_attach (Pt a) (Rt.hom.app b)))))).trans ?_
  simp only [twiceAttached, Category.assoc]
  rfl

include htw in
/-- The loop on the system is the automorphism that the motion gives, conjugated by the twists. -/
theorem loopAt_conj
    (ℓ : ∀ a b, (Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) ⟶
      (Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0)))
    (q : Path (W.twice ≫ T.leftBase ≫ D.attachBase) (W.twice ≫ T.leftBase ≫ D.attachBase))
    (hloop : ∀ a b, move (W.twiceAttached a b)
        (q.symm.cast (W.twiceAttached_base a b) rfl) =
      W.twiceAttached a b ≫ Elements.lift (e.functor.map (ℓ a b)))
    (γ : Path (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (hγ : (q.cast W.attach_target.symm W.attach_target.symm).Homotopic
      (γ.map (R.map 2).continuous)) (a b : A) :
    ((Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _) ≫
        ((DiscElements.Beside.liftedIso O B).loopAt y₀ γ a b).hom =
      ℓ a b ≫ (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _ := by
  set τ := (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _
  set c := DiscElements.Beside.liftedIso O B
  let n := W.twiceAttached a b
  let x : Fin 2 → A := Fin.cons a (Fin.cons b Fin.elim0)
  let X₂ := O.toSurface (y := R.system.pre (DiscConfiguration.relabel (swapFirst 0))
    (L.join 1 (L.join 0 y₀))) (X := x) (c.doubleAt y₀ a b).inv
  have : IsIso (Hom.fibre n) :=
    have := W.isIso_hom a b
    have := isIso_fibre_comp' (W.hom a b) (T.left a b)
    isIso_fibre_comp' _ _
  -- the end of acting twice: both discs attached, then the twists
  have h₂ : X₂ = n ≫ Elements.lift (e.functor.map τ) := by
    refine Eq.trans ?_ (W.twiceAttached_twists Pt Rt htw a b)
    refine (congrArg O.toSurface ?_).trans
      ((O.toSurface_cast rfl (Canon.DiscTuple.cons_swapFirst a b Fin.elim0)
        (((O.surfaceOps e R).relabelAt (swapFirst 0) (L.join 1 (L.join 0 y₀))
            (Fin.cons b (Fin.cons a Fin.elim0))).hom ≫
          (B.comparisonAt O (L.join 0 y₀) b (Fin.cons a Fin.elim0)).inv ≫
            (Φ.obj b).map (B.comparisonAt O y₀ a Fin.elim0).inv)).trans ?_)
    · simp only [c, DiscSystem.JoinLift.LiftedIso.doubleAt, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv, Category.assoc]
      rfl
    refine (congrArg (Elements.lift _ ≫ ·) ((O.toSurface_relabelAt (swapFirst 0) _ _ _).trans
      (congrArg (PlaneMultiplication.relabelHom K _ _ ≫ ·) (B.toSurface_comparisonAt_inv O
        (L.join 0 y₀) b (Fin.cons a Fin.elim0) (B.comparisonAt O y₀ a Fin.elim0).inv)))).trans ?_
    simp only [DiscElements.Beside.pushed, Category.assoc]
  -- carried round the loop
  have h₃ : move X₂ (γ.symm.map (R.map 2).continuous) =
      n ≫ Elements.lift (e.functor.map (ℓ a b ≫ τ)) := by
    refine Eq.trans ?_ (congrArg (n ≫ ·) ((lift_comp_lift _ _).trans
      (congrArg Elements.lift (e.functor.map_comp (ℓ a b) τ).symm)))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ Elements.lift (e.functor.map τ)) (hloop a b))
    refine Eq.trans ?_ (move_comp _ _ _).symm
    refine (move_congr X₂ (γ := γ.symm.map (R.map 2).continuous)
      (γ' := (q.symm.cast W.attach_target.symm W.attach_target.symm)) ?_).trans
      (move_ext h₂ _ _ fun t => (Category.comp_id _).symm)
    exact hγ.symm.symm₂
  refine e.functor.map_injective (lift_injective_comp n ?_)
  rw [← h₃, Functor.map_comp, ← lift_comp_lift, ← Category.assoc, ← h₂, ← O.toSurface_comp]
  refine Eq.trans ?_ (O.toSurface_transport γ x (c.doubleAt y₀ a b).inv)
  refine congrArg O.toSurface ?_
  simp only [DiscSystem.JoinLift.LiftedIso.loopAt, Iso.trans_hom, Iso.symm_hom,
    Iso.inv_hom_id_assoc]
  rfl

section Twists

variable [Limits.HasZeroMorphisms A] [K.one.Full] [K.one.Faithful]

end Twists

end TwiceData

end FactorizationHomology.Bridge

end
