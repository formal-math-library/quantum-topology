import Canon.HigherFusion.Condensation.Proofs.Presheaves.SliceNerve

/-!
# The simplices of chains of slices are natural in the base

A map of bases induces maps of slices over it. Two chains of maps of slices which commute with
these have corresponding simplices.

## Main definitions

* `HigherFusion.Condensation.sliceMapTo h e`: the map of slices induced by `h`.

## Main results

* `HigherFusion.Condensation.app_chainSimplex`: naturality of the simplices of chains.
* `HigherFusion.Condensation.app_sliceNerveMap`: naturality of the map from the nerve of slices.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B B' : MultiSimplicialSpace.{u} (n + 1)} (h : B ⟶ B')

/-- A map of presheaves commutes with the action of the operators. -/
theorem act_app {K K' : MultiSimplex (n + 1)} {m : SimplexCategoryᵒᵖ} (g : K' ⟶ K)
    (u : (B.obj (op K)).obj m) :
    act B' g ((h.app (op K)).app m u) = (h.app (op K')).app m (act B g u) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality g.op) m) u).symm

/-- A map of presheaves carries degenerate simplices to degenerate simplices. -/
theorem app_degenerateAt {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    {y' : (B'.obj (op fun _ => ⦋0⦌)) _⦋0⦌} (e : (h.app _).app _ y = y')
    (c : (MultiSimplex (n + 1))ᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    (h.app c).app m (degenerateAt B y c m) = degenerateAt B' y' c m := by
  subst e
  refine (NatTrans.naturality_apply (h.app c) _ _).trans (congrArg _ ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality _) (op ⦋0⦌)) y

/-- The map of slices induced by a map of bases. -/
def sliceMapTo {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌} {y' : (B'.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    (e : (h.app _).app _ y = y') : slice B y ⟶ slice B' y' where
  app k :=
    { app := fun m => ↾fun σ => ⟨(h.app (shiftFirst.op.obj k)).app m σ.1, fun c g hg =>
        (act_app h g σ.1).trans ((congrArg _ (σ.2 c g hg)).trans (app_degenerateAt h e _ m))⟩
      naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun σ =>
        Subtype.ext (NatTrans.naturality_apply (h.app (shiftFirst.op.obj k)) θ σ.1) }
  naturality k k' f := by
    ext m σ
    exact Subtype.ext ((act_app h (shiftFirst.map f.unop) σ.1).symm)

/-- The map of slices lies over the map of bases. -/
theorem sliceMapTo_sliceProj {y : (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
    {y' : (B'.obj (op fun _ => ⦋0⦌)) _⦋0⦌} (e : (h.app _).app _ y = y') :
    sliceMapTo h e ≫ sliceProj B' y' = sliceProj B y ≫ h :=
  NatTrans.ext (funext fun k => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
    act_app h (frontFirst k.unop) σ.1)

variable {ι ι' : Type u} {y : ι → (B.obj (op fun _ => ⦋0⦌)) _⦋0⦌}
  {y' : ι' → (B'.obj (op fun _ => ⦋0⦌)) _⦋0⦌} {k : (MultiSimplex n)ᵒᵖ} {l : SimplexCategoryᵒᵖ}

/-- **The simplices of chains are natural in the base.** If two chains of maps of slices commute,
step by step, with the maps of slices induced by `h`, their simplices correspond under `h`. -/
theorem app_chainSimplex : ∀ (a : ℕ)
    (s : ComposableArrows (LevelCat (FamilyOver (slices y)) k l) a)
    (s' : ComposableArrows (LevelCat (FamilyOver (slices y')) k l) a)
    (e : ∀ i, (h.app _).app _ (y (s.obj i)) = y' (s'.obj i)),
    (∀ i : Fin a, underlyingMap (s.map (homOfLE (Fin.castSucc_le_succ i))) ≫
        sliceMapTo h (e i.succ) = (sliceMapTo h (e i.castSucc) ▷ _) ≫
          underlyingMap (s'.map (homOfLE (Fin.castSucc_le_succ i)))) →
    (h.app _).app l (chainSimplex B k l a s).1 = (chainSimplex B' k l a s').1 := by
  intro a
  induction a with
  | zero =>
    intro s s' e _
    exact app_degenerateAt h (e _) _ l
  | succ a ih =>
    intro s s' e H
    let θ := (inclFront (Nat.le_succ a)).toOrderHom.monotone.functor
    let x := extend (chainSimplex B k l a (s.whiskerLeft θ)).1
      (chainSimplex B k l a (s.whiskerLeft θ)).2
    have hx : ((sliceMapTo h (e (Fin.last a).castSucc)).app _).app l x =
        extend (chainSimplex B' k l a (s'.whiskerLeft θ)).1
          (chainSimplex B' k l a (s'.whiskerLeft θ)).2 := by
      refine Subtype.ext ((act_app h _ _).symm.trans ?_)
      exact congrArg (act B' (collapseTop _))
        (ih (s.whiskerLeft θ) (s'.whiskerLeft θ) (fun i => e _) fun i => H i.castSucc)
    refine (act_app h (consShift a k) _).symm.trans (congrArg (act B' (consShift a k)) ?_)
    refine (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (H (Fin.last a)) (op (consIndex a k))) l)
        ((x, shapePoint a k l) : ((slice B (y _)).obj (op (consIndex a k))).obj l ×
          (((levelShape.{u} n).obj (k.unop, l.unop)).obj (op (consIndex a k))).obj l))).trans ?_
    exact congrArg (fun t => (applyHom (s'.map (homOfLE (Fin.castSucc_le_succ (Fin.last a)))) t).1)
      hx

/-- **The map from the nerve of slices is natural in the base.** -/
theorem app_sliceNerveMap (K : (MultiSimplex (n + 1))ᵒᵖ)
    (s : ((enrichedNerve (n := n) (FamilyOver (slices y))).obj K).obj l)
    (s' : ((enrichedNerve (n := n) (FamilyOver (slices y'))).obj K).obj l)
    (e : ∀ i, (h.app _).app _ (y (s.obj i)) = y' (s'.obj i))
    (H : ∀ i : Fin (K.unop 0).len, underlyingMap (s.map (homOfLE (Fin.castSucc_le_succ i))) ≫
        sliceMapTo h (e i.succ) = (sliceMapTo h (e i.castSucc) ▷ _) ≫
          underlyingMap (s'.map (homOfLE (Fin.castSucc_le_succ i)))) :
    (h.app K).app l (((sliceNerveMap B y).app K).app l s) =
      ((sliceNerveMap B' y').app K).app l s' :=
  (act_app h (relabelIndex K) _).symm.trans
    (congrArg (act B' (relabelIndex K)) (app_chainSimplex h _ s s' e H))

end HigherFusion.Condensation
