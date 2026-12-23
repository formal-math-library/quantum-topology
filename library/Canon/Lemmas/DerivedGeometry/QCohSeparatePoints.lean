import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf

/-!
# Sheaves tell different points apart

A sheaf may be changed at some of the points by an isomorphism of modules: every set of points of
a prestack is the preimage of one of the two points of a contractible space, on which there is a
sheaf with two different, isomorphic modules.  So two maps of prestacks that differ at a dg point
over the ground ring have different pullbacks of sheaves, and restriction to a part on which they
agree is not injective.

## Main results

* `DerivedGeometry.Prestack.exists_underlyingPullback_ne`: different pullbacks;
* `DerivedGeometry.Prestack.not_injective_underlyingPullback`: restriction is not injective.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace DerivedGeometry.Prestack

open TwistedSheaf

/-- A simplex of the space with two connected vertices is determined by its vertices. -/
theorem interval_ext {n : ℕ} {F G : ComposableArrows (Codiscrete (ULift.{1} Bool)) n}
    (h : ∀ j, F.obj j = G.obj j) : F = G :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := Unit) _ _

/-- A set of vertices as a map to the space with two connected vertices. -/
def vertexBit (K : SSet.{1}) (c : K _⦋0⦌ → Bool) : K ⟶ Interval where
  app n := ↾fun x => ({ obj := fun j => ⟨⟨c (K.map (SimplexCategory.const ⦋0⦌ n.unop j).op x)⟩⟩
                        map := fun _ => ()
                        map_id := fun _ => rfl
                        map_comp := fun _ _ => rfl } : Fin (n.unop.len + 1) ⥤ _)
  naturality _ m θ := ConcreteCategory.hom_ext _ _ fun x =>
    interval_ext (n := m.unop.len) (F := show Fin (m.unop.len + 1) ⥤ _ from _)
      (G := show Fin (m.unop.len + 1) ⥤ _ from _) fun j =>
        congrArg (fun y => (⟨⟨c y⟩⟩ : Codiscrete (ULift.{1} Bool)))
          (Functor.map_comp_apply K θ (SimplexCategory.const ⦋0⦌ m.unop j).op x).symm

/-- A vertex goes to its bit. -/
theorem vertexBit_app (K : SSet.{1}) (c : K _⦋0⦌ → Bool) (v : K _⦋0⦌) :
    (vertexBit K c).app _ v = bit (c v) := by
  refine interval_ext fun j => ?_
  refine congrArg (fun y => (⟨⟨c y⟩⟩ : Codiscrete (ULift.{1} Bool))) ?_
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact (congrArg (fun f : ⦋0⦌ ⟶ ⦋0⦌ => K.map f.op v) SimplexCategory.const_eq_id).trans
    (Functor.map_id_apply K _ v)

/-- The map to the prestack with two connected points that a set of points gives. -/
def toTwoPoints (Y : Prestack ℚ) (c : Y.points _⦋0⦌ → Bool) : Y ⟶ twoPoints :=
  ObjectProperty.homMk (Over.homMk (lift Y.proj (vertexBit Y.points c)) (lift_fst _ _))

/-- The image of a point in the prestack with two connected points. -/
theorem toTwoPoints_app (Y : Prestack ℚ) (c : Y.points _⦋0⦌ → Bool) (y : Y.points _⦋0⦌) :
    (Hom.points (toTwoPoints Y c)).app _ y = (Y.proj.app _ y, bit (c y)) :=
  Prod.ext rfl (vertexBit_app _ c y)

/-- The image of a point under the map at one of the two points. -/
theorem atBit_app (b : Bool) (A : (point ℚ).points _⦋0⦌) :
    (Hom.points (atBit b)).app _ A = (A, bit b) :=
  Prod.ext rfl (SSet.const_app_vertex (bit b) A)

/-- The image of a dg point over the ground ring. -/
theorem dgPointsMap_toTwoPoints (Y : Prestack ℚ) (c : Y.points _⦋0⦌ → Bool)
    (y : (dgPoints Y : SSet.{1}) _⦋0⦌)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex (groundSemifree ℚ)) :
    (dgPointsMap (toTwoPoints Y c)).app _ y =
      (dgPointsMap (atBit (c y.1.1))).app _ (groundPoint ℚ) := by
  have hy' : y.1.2 = algebraVertex (groundSemifree ℚ) := hy
  have h₁ : Y.proj.app _ y.1.1 = (toAnimated ℚ).app _ (algebraVertex (groundSemifree ℚ)) :=
    (show Y.proj.app _ y.1.1 = (toAnimated ℚ).app _ y.1.2 from y.2).trans
      (congrArg (fun z => (toAnimated ℚ).app (op ⦋0⦌) z) hy')
  exact Subtype.ext (Prod.ext ((toTwoPoints_app Y c y.1.1).trans
    ((congrArg (·, bit (c y.1.1)) h₁).trans (atBit_app _ _).symm)) hy')

/-- **Maps that differ at a dg point over the ground ring have different pullbacks.** -/
theorem exists_underlyingPullback_ne {T Y : Prestack ℚ} (p q : T ⟶ Y)
    (t : (dgPoints T : SSet.{1}) _⦋0⦌)
    (ht : (dgPoints.algebra T).app _ t = algebraVertex (groundSemifree ℚ))
    (h : (Hom.points p).app _ t.1.1 ≠ (Hom.points q).app _ t.1.1) :
    ∃ s : (QCoh Y : SSet.{1}) _⦋0⦌,
      (underlyingPullback p).app _ s ≠ (underlyingPullback q).app _ s := by
  classical
  obtain ⟨s, hs⟩ := exists_twistedSheaf_values
  let c : Y.points _⦋0⦌ → Bool := fun y => decide (y = (Hom.points p).app _ t.1.1)
  have value : ∀ r : T ⟶ Y,
      (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
          (dgPoints.algebra T ▷ InfinityCat.NFin.{1}) t).app _
            ((pullback r).app _ ((pullback (toTwoPoints Y c)).app _ s.1)) =
        (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
          (dgPoints.algebra (point ℚ) ▷ InfinityCat.NFin.{1}) (groundPoint ℚ)).app _
            ((pullback (atBit (c ((Hom.points r).app _ t.1.1)))).app _ s.1) := by
    intro r
    have h₁ := coCartesianSectionsEval_pullback r t ((pullback (toTwoPoints Y c)).app _ s.1)
    have h₂ := coCartesianSectionsEval_pullback (toTwoPoints Y c) ((dgPointsMap r).app _ t) s.1
    rw [dgPointsMap_toTwoPoints Y c ((dgPointsMap r).app _ t) ht] at h₂
    exact h₁.trans (h₂.trans (coCartesianSectionsEval_pullback _ (groundPoint ℚ) s.1).symm)
  have hp : c ((Hom.points p).app _ t.1.1) = true := decide_eq_true rfl
  have hq : c ((Hom.points q).app _ t.1.1) = false := decide_eq_false h.symm
  refine ⟨(underlyingPullback (toTwoPoints Y c)).app _ s, fun e => hs ?_⟩
  have hv := value p
  have hw := value q
  rw [hp] at hv
  rw [hq] at hw
  exact hv.symm.trans ((congrArg (fun z => (InfinityCat.coCartesianSectionsEval (moduleFamilyProj ℚ)
    (dgPoints.algebra T ▷ InfinityCat.NFin.{1}) t).app (op ⦋0⦌) z)
      (congrArg Subtype.val e)).trans hw)

/-- **Restriction to a part on which two different maps agree is not injective.** -/
theorem not_injective_underlyingPullback {D T Y : Prestack ℚ} (d : D ⟶ T) {p q : T ⟶ Y}
    (hd : d ≫ p = d ≫ q) (t : (dgPoints T : SSet.{1}) _⦋0⦌)
    (ht : (dgPoints.algebra T).app _ t = algebraVertex (groundSemifree ℚ))
    (h : (Hom.points p).app _ t.1.1 ≠ (Hom.points q).app _ t.1.1) :
    ¬ Function.Injective ((underlyingPullback d).app (op ⦋0⦌)) := fun hi => by
  obtain ⟨s, hs⟩ := exists_underlyingPullback_ne p q t ht h
  have e : underlyingPullback p ≫ underlyingPullback d =
      underlyingPullback q ≫ underlyingPullback d := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, hd]
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) s
  exact hs (hi e')

end DerivedGeometry.Prestack

end
