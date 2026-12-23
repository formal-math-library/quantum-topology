/-
The monodromy round a puncture on the collar's system of tame planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LoopCells
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LoopReading
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TameLoop

/-!
# The monodromy on the system of tame planes

Two discs attached one after the other differ from the composite of the standard morphisms by a
map in the value of the surface. Carried along the loop round the puncture they are followed by
the monodromy conjugated by that map, and so the loop on the system of tame planes is this
conjugate, up to the twists of extending twice.

## Main results

* `DiskFunctor.Elements.exists_eq_comp_lift`: morphisms with the same base differ by one map.
* `FactorizationHomology.Bridge.TwiceData.loopAt_puncture`: the loop is the monodromy.
-/

universe vA uA v u w vM uM uS vC uC

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

namespace DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {Y Z : F.Elements} {X : {D : C // P D}}

/-- Morphisms with the same base and invertible fibres differ by one isomorphism. -/
theorem exists_eq_comp_lift {x y : F.obj X} (m : Y ⟶ ⟨X, x⟩) [IsIso (Hom.fibre m)]
    (n : Y ⟶ ⟨X, y⟩) [IsIso (Hom.fibre n)]
    (h : Hom.base (Y := ⟨X, x⟩) m = Hom.base (Y := ⟨X, y⟩) n) :
    ∃ ω : x ≅ y, n = m ≫ lift ω.hom := by
  obtain ⟨f, a⟩ := m
  obtain ⟨g, b⟩ := n
  dsimp only at h
  subst h
  have : IsIso a := ‹IsIso (Hom.fibre (⟨f, a⟩ : Hom Y ⟨X, x⟩))›
  have : IsIso b := ‹IsIso (Hom.fibre (⟨f, b⟩ : Hom Y ⟨X, y⟩))›
  exact ⟨asIso (inv a ≫ b), ((comp_lift _ _).trans (congrArg (Hom.mk (X := Y) (Y := ⟨X, y⟩) f)
    (IsIso.hom_inv_id_assoc a b))).symm⟩

/-- A morphism carried along a loop, preceded and followed by morphisms that stay. -/
theorem move_conj {x y : F.obj X} (ι : Y ⟶ Z) (n : Z ⟶ ⟨X, x⟩)
    {γ : Path (Hom.base (Y := ⟨X, x⟩) n) (Hom.base (Y := ⟨X, x⟩) n)} {l : x ⟶ x}
    (hn : move n γ = n ≫ lift l) (ω : x ≅ y) {m : Y ⟶ ⟨X, y⟩}
    (hm : m = ι ≫ n ≫ lift ω.hom) {g : Y.base.1 ⟶ X.1} (q : Path (Hom.base (Y := ⟨X, y⟩) m) g)
    (hq : ∀ t, q t = Hom.base ι ≫ γ t) :
    move m q = m ≫ lift (ω.inv ≫ l ≫ ω.hom) := by
  have h₁ : move m q = ι ≫ move n γ ≫ lift ω.hom := by
    rw [move_comp, comp_move]
    exact move_ext hm _ _ fun t => (hq t).trans
      (congrArg (Hom.base ι ≫ ·) (Category.comp_id _).symm)
  rw [h₁, hn, hm]
  simp only [Category.assoc, lift_comp_lift, Iso.hom_inv_id_assoc]

end DiskFunctor.Elements

open PrTensor PrTensor.PrOp.Fam DiskFunctor DiskFunctor.Elements Mfld2Op Disk2Op
open Canon (DiscConfiguration swapFirst)

variable {k : Type w} [CommRing k] {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
  {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates (familiesReading 𝔽) A} {O : PlaneMultiplication K}
  {S S' : Surface.{w + 1} false} {χ : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{w + 1} false ⟶ S'}
  {M : Type uM} [Category.{vM} M] {e : M ≌ (familiesReading 𝔽).obj ⟨single S', trivial⟩}
  {Φ : A ⥤ M ⥤ M} {D : DiscElements K e Φ ⟨withDisk S', trivial⟩}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map (smoothModel S' K.mem).system (DiscSystem.disc o)}
  {J : Canon.DiscJoining o o} {L : DiscSystem.JoinLift φ J}
  {B : D.Beside (smoothModel S' K.mem) L.join} {y₀ : (smoothModel S' K.mem).system.Y 0}
  {T : TwoDiscElements D ((O.surfaceValue e (smoothModel S' K.mem)).obj y₀ Fin.elim0)
    ⟨withTwoDisks S', trivial⟩}
  (W : TwiceData O B y₀ T)

/-- Two labels, as labels of the two planes. -/
abbrev twoLabels (K : PlaneCoordinates (familiesReading 𝔽) A) (a b : A) :
    (familiesReading 𝔽).obj ⟨twoPlanes, trivial⟩ :=
  ((familiesReading 𝔽).app (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom).obj
    ((K.mult 2).obj (Fin.cons a (Fin.cons b Fin.elim0)))

namespace TwiceData

/-- The loop of the nearer of two attached planes is the monodromy, conjugated by the comparison of
attaching twice with the standard composite, and up to the twists of extending twice. -/
theorem loopAt_puncture (hc : Surface.IsProperAtEnd c)
    (γ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
      (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc))
    (hγ : ∀ t, γ t ≫ singleHom j = twoNearLoop χ t)
    (l : attachedTwiceHom 𝔽 c hc ⟶ attachedTwiceHom 𝔽 c hc)
    (hl : ∀ x : (familiesReading 𝔽).obj ⟨twoPlanes, trivial⟩,
      move (attachedTwice 𝔽 c hc x) (g := discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
          γ.symm =
        attachedTwice 𝔽 c hc x ≫ lift (X := ⟨single S', trivial⟩) (cellApp l x))
    (ω : ∀ a b, (Hom.functor (attachedTwiceHom 𝔽 c hc)).obj (twoLabels K a b) ≅
      e.functor.obj ((Φ.obj b).obj ((Φ.obj a).obj
        ((O.surfaceValue e (smoothModel S' K.mem)).obj y₀ Fin.elim0))))
    (hω : ∀ a b, W.twiceAttached a b =
      along (X := K.planesObj 2) (Y := ⟨twoPlanes, trivial⟩) twoPlanesHom
          ((K.mult 2).obj (Fin.cons a (Fin.cons b Fin.elim0))) ≫
        attachedTwice 𝔽 c hc (twoLabels K a b) ≫ lift (ω a b).hom)
    (Pt : ∀ a : A, (Φ.obj a).obj ((O.surfaceValue e (smoothModel S' K.mem)).obj y₀ Fin.elim0) ⟶
      (Φ.obj a).obj ((O.surfaceValue e (smoothModel S' K.mem)).obj y₀ Fin.elim0))
    (Rt : 𝟭 A ≅ 𝟭 A)
    (htw : ∀ a b, W.hom a b ≫ T.left a b ≫ D.liftMap (Pt a) (Rt.hom.app b) = B.pushed O y₀ a b)
    (δ : Path ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀)))
      ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀))))
    (hδ : ∀ t i, (δ t).planes.1 i ≫ j = (Puncture.loopPlanesAt χ t).1 i) (a b : A) :
    ((Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _) ≫
        ((DiscElements.Beside.liftedIso O B).loopAt y₀ δ a b).hom =
      e.functor.preimage ((ω a b).inv ≫ cellApp l (twoLabels K a b) ≫ (ω a b).hom) ≫
        (Φ.obj b).map (Pt a) ≫ (Φ.map (Rt.hom.app b)).app _ := by
  have hb : W.twice ≫ T.leftBase ≫ D.attachBase =
      twoPlanesHom ≫ discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc :=
    (W.twiceAttached_base a b).symm.trans ((congrArg Hom.base (hω a b)).trans
      (congrArg (twoPlanesHom ≫ ·) (Category.comp_id _)))
  let q : Path (W.twice ≫ T.leftBase ≫ D.attachBase) (W.twice ≫ T.leftBase ≫ D.attachBase) :=
    (pathPrecomp (fullPart IsFamily.{w}).continuous_comp twoPlanesHom γ rfl rfl).cast hb hb
  refine W.loopAt_conj Pt Rt htw
    (fun a b => e.functor.preimage ((ω a b).inv ≫ cellApp l (twoLabels K a b) ≫ (ω a b).hom)) q
    (fun a b => ?_) δ ?_ a b
  · rw [Functor.map_preimage]
    refine move_conj _ _ (hl _) (ω a b) (hω a b) _ ?_
    exact fun t => rfl
  · refine (congrArg₂ Path.Homotopic rfl (Path.ext (funext fun t => ?_))).mp
      (Path.Homotopic.refl _)
    exact (Puncture.toHom_of_comp (hδ t) (hγ t)).symm

end TwiceData

end FactorizationHomology.Bridge

end
