/-
States on a closed curve as 2-morphisms with constant paths.
-/
import Canon.Lemmas.CircleCore.Fillings.TwoHom
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates

/-!
# Strict states as 2-morphisms

States on a closed curve are cells with strictly prescribed faces, and 2-morphisms are cells with
paths at their faces. There is exactly one way to read states as 2-morphisms with constant paths,
and in an injectively fibrant target it is an equivalence of categories.

## Main results

* `AdditionalLemmas.Discs.strict_eq`: two strict ways to read cells as 2-morphisms are equal.
* `AdditionalLemmas.Discs.exists_isStrict_toTwoHom`: the standard way is strict.
* `AdditionalLemmas.Discs.isEquivalence_map_of_isStrict`: strict ways are equivalences of categories.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift comp_lift)
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.Discs

variable {n : ℕ}

/-- An object can be read off from its degenerate images. -/
theorem eq_of_objPoint_app {X : NUpleSimplicialSpace.{u} (n + 1)} {x y : X.Obj} {k l} {t t'}
    (h : ((X.objPoint x).app k).app l t = ((X.objPoint y).app k).app l t') : x = y := by
  let K := (consFunctor n).obj (⦋0⦌, k.unop)
  let v : zeroIndex (n + 1) ⟶ K := fun i => SimplexCategory.const ⦋0⦌ (K i) 0
  have key (z : X.Obj) (t) : (X.map v.op).app (op ⦋0⦌) (((X.obj (op K)).map
      (SimplexCategory.const ⦋0⦌ l.unop 0).op) (((X.objPoint z).app k).app l t)) = z := by
    have h₁ : (toZero K).op ≫ v.op = 𝟙 (op (zeroIndex (n + 1))) :=
      Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
    have h₂ := congrArg (fun t => (X.map t).app (op ⦋0⦌) z) h₁
    rw [X.map_comp, X.map_id] at h₂
    refine Eq.trans (congrArg _ ?_) h₂
    refine (NatTrans.naturality_apply ((X.objPoint z).app k)
      (SimplexCategory.const ⦋0⦌ l.unop 0).op t).symm.trans ?_
    exact (congrArg (fun φ => (X.obj (op K)).map φ.op ((X.map (toZero K).op).app (op ⦋0⦌) z))
      (Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _))).trans
        (congrArg (fun φ => φ ((X.map (toZero K).op).app (op ⦋0⦌) z)) ((X.obj (op K)).map_id _))
  rw [← key x t, h, key]

section Arrows

variable {X : NUpleSimplicialSpace.{u} (n + 1)} {k : (Fin n → SimplexCategory)ᵒᵖ} {W : SSet.{u}}
  {a : W ⟶ (X.curry _⦋1⦌).obj k}

/-- The cells of a strict map to arrows determine the ends of the arrows. -/
theorem IsStrict.ends_eq {x y x' y' : X.Obj} {s : W ⟶ (X.homSpace x y).obj k}
    {s' : W ⟶ (X.homSpace x' y').obj k} (h : IsStrict s a) (h' : IsStrict s' a) {l} (w : W.obj l) :
    x = x' ∧ y = y' := by
  obtain ⟨b, hb, -⟩ := h
  obtain ⟨b', hb', -⟩ := h'
  have e := congrArg (fun t => t.app l w) (hb.symm.trans hb')
  exact ⟨eq_of_objPoint_app (congrArg Prod.fst e), eq_of_objPoint_app (congrArg Prod.snd e)⟩

/-- A strict map to arrows is determined by its cells. -/
theorem IsStrict.eq {x y : X.Obj} {s s' : W ⟶ (X.homSpace x y).obj k} (h : IsStrict s a)
    (h' : IsStrict s' a) : s = s' := by
  obtain ⟨b, hb, rfl⟩ := h
  obtain ⟨b', hb', rfl⟩ := h'
  exact hoPullback.lift_congr _ rfl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

end Arrows

/-- Strict maps restrict. -/
theorem IsStrict.precomp {V W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {s : W ⟶ hoPullback f g}
    {a : W ⟶ X} (h : IsStrict s a) (t : V ⟶ W) : IsStrict (t ≫ s) (t ≫ a) := by
  obtain ⟨b, w, rfl⟩ := h
  exact ⟨_, _, hoPullback.comp_lift w t⟩

/-- Functors keep strict maps to arrows. -/
theorem IsStrict.map {X Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) {x y : X.Obj} {k}
    {W : SSet.{u}} {a : W ⟶ (X.curry _⦋1⦌).obj k} {s : W ⟶ (X.homSpace x y).obj k}
    (h : IsStrict s a) :
    IsStrict (s ≫ (homSpaceMap φ x y).app k) (a ≫ ((curryMap φ).app (op ⦋1⦌)).app k) := by
  obtain ⟨b, w, rfl⟩ := h
  have hf : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) = (curryMap φ).app (op ⦋1⦌) ≫
          lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by ext : 1 <;> simp
  have hg : lift (X.objPoint x) (X.objPoint y) ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ x)) (Y.objPoint (objMap φ y)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact ⟨_, _, hoPullback.lift_map w _ _ _ (congrArg (fun t => t.app k) hf)
    (congrArg (fun t => t.app k) hg)⟩

/-- Cells with constant ends give a strict map to arrows. -/
theorem isStrict_toHomSpace {X : NUpleSimplicialSpace.{u} (n + 1)} {W : NUpleSimplicialSpace.{u} n}
    {x y : X.Obj} (a : W ⟶ X.curry _⦋1⦌)
    (h₀ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = toPoint W ≫ X.objPoint x)
    (h₁ : a ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = toPoint W ≫ X.objPoint y) (k) :
    IsStrict ((toHomSpace a h₀ h₁).app k) (a.app k) := by
  have h : a ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
        toPoint W ≫ lift (X.objPoint x) (X.objPoint y) := by rw [comp_lift, comp_lift, h₀, h₁]
  exact ⟨(toPoint W).app k, congrArg (fun t => t.app k) h, rfl⟩

/-- **There is at most one strict way to read cells as 2-morphisms**: what holds for one of them
holds for every other one. -/
theorem strict_induction {X : NUpleSimplicialSpace.{u} (n + 2)} {W : NUpleSimplicialSpace.{u} n}
    (T : W.Obj) (i : ∀ k, W.obj k ⟶ (X.curry _⦋1⦌).obj (op ((consFunctor n).obj (⦋1⦌, k.unop))))
    {motive : ∀ {u v : X.Obj} {g h : (X.homSpace u v).Obj},
      (W ⟶ (X.homSpace u v).homSpace g h) → Prop}
    {u v u' v' : X.Obj} {g h : (X.homSpace u v).Obj} {g' h' : (X.homSpace u' v').Obj}
    {s : W ⟶ (X.homSpace u v).homSpace g h} {s' : W ⟶ (X.homSpace u' v').homSpace g' h'}
    (hs : ∀ k, ∃ a : W.obj k ⟶ ((X.homSpace u v).curry _⦋1⦌).obj k,
      IsStrict (s.app k) a ∧ IsStrict a (i k))
    (hs' : ∀ k, ∃ a : W.obj k ⟶ ((X.homSpace u' v').curry _⦋1⦌).obj k,
      IsStrict (s'.app k) a ∧ IsStrict a (i k)) (H : motive s') : motive s := by
  obtain ⟨a, ha, hi⟩ := hs (op (zeroIndex n))
  obtain ⟨a', ha', hi'⟩ := hs' (op (zeroIndex n))
  obtain ⟨rfl, rfl⟩ := IsStrict.ends_eq (X := X) hi hi' (l := op ⦋0⦌) T
  obtain rfl := IsStrict.eq (X := X) hi hi'
  obtain ⟨rfl, rfl⟩ := IsStrict.ends_eq (X := X.homSpace u v) ha ha' (l := op ⦋0⦌) T
  have : s = s' := NatTrans.ext (funext fun k => by
    obtain ⟨a, ha, hi⟩ := hs k
    obtain ⟨a', ha', hi'⟩ := hs' k
    obtain rfl := IsStrict.eq (X := X) hi hi'
    exact IsStrict.eq (X := X.homSpace u v) ha ha')
  exact this ▸ H

/-- Two strict ways to read cells as 2-morphisms are equal. -/
theorem strict_eq {X : NUpleSimplicialSpace.{u} (n + 2)} {W : NUpleSimplicialSpace.{u} n}
    (T : W.Obj) (i : ∀ k, W.obj k ⟶ (X.curry _⦋1⦌).obj (op ((consFunctor n).obj (⦋1⦌, k.unop))))
    {u v u' v' : X.Obj} {g h : (X.homSpace u v).Obj} {g' h' : (X.homSpace u' v').Obj}
    {s : W ⟶ (X.homSpace u v).homSpace g h} {s' : W ⟶ (X.homSpace u' v').homSpace g' h'}
    (hs : ∀ k, ∃ a : W.obj k ⟶ ((X.homSpace u v).curry _⦋1⦌).obj k,
      IsStrict (s.app k) a ∧ IsStrict a (i k))
    (hs' : ∀ k, ∃ a : W.obj k ⟶ ((X.homSpace u' v').curry _⦋1⦌).obj k,
      IsStrict (s'.app k) a ∧ IsStrict a (i k)) : u = u' ∧ g ≍ g' ∧ h ≍ h' ∧ s ≍ s' :=
  strict_induction T i (motive := fun {u _ g h} s => u = u' ∧ g ≍ g' ∧ h ≍ h' ∧ s ≍ s') hs hs'
    ⟨rfl, .rfl, .rfl, .rfl⟩

section States

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m : SegalGamma}
  (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)

/-- The arrows with the unit at both ends, as endomorphisms of the unit, have constant paths. -/
theorem isStrict_loopCellsToHom (k) :
    IsStrict ((loopCellsToHom (m := m) hR e).app k) ((loopCellsι R m).app k) := by
  unfold loopCellsToHom
  exact isStrict_toHomSpace _ _ _ k

/-- The states on a closed curve as 2-morphisms have constant paths. -/
theorem exists_isStrict_toTwoHom (c : (loopCells R m).Obj) (k) :
    ∃ a, IsStrict ((Fillings.toTwoHom hR e c).app k) a ∧ IsStrict a (SSet.Subcomplex.ι _) := by
  refine ⟨_, (isStrict_toHomSpace _ _ _ k).map (loopCellsToHom hR e), ?_⟩
  exact (isStrict_loopCellsToHom hR e _).precomp (Fillings.toLoops.app k)

/-- The map of fillings that changes nothing keeps the cells. -/
theorem fillingsMap_id_comp_ι {a : ℕ} {s s' : ((grids R).obj (m, op ⦋1⦌, op ⦋a⦌)).Obj}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0 ≫ 𝟙 _ = SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)
    (h : SimplexCategory.δ (0 : Fin (a + 2)) ≫ 𝟙 _ = 𝟙 _ ≫ SimplexCategory.δ (0 : Fin (a + 2)))
    (hs : objMap (gridsMap (𝟙 m) (𝟙 _) (𝟙 _)) s = s') (k) :
    (Fillings.map (𝟙 m) h₀ h hs).app k ≫ SSet.Subcomplex.ι _ = SSet.Subcomplex.ι _ := by
  ext l T
  exact congrArg (fun t => (t.app k).app l T.1) ((grids R).map_id _)

/-- The same for the states on the value of a closed curve. -/
theorem exists_isStrict_fillToTwoHom {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {f : A ⟶ R}
    (p : (loopCells A m).Obj) (k) : ∃ a, IsStrict ((Fill.toTwoHom (f := f) hR e p).app k) a ∧
      IsStrict a (SSet.Subcomplex.ι _) := by
  obtain ⟨a, h, h'⟩ := exists_isStrict_toTwoHom hR e (objMap (loopCellsMap f) p) k
  refine ⟨_, h.precomp _, ?_⟩
  have h'' := h'.precomp ((Fillings.map (𝟙 m) (β := 𝟙 _) (β' := 𝟙 _) (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((congrArg (fun t => objMap t _) ((grids R).map_id _)).trans
      (objMap_gridsHom_curve f p))).app k)
  exact (congrArg (IsStrict _) (fillingsMap_id_comp_ι _ _ _ k)).mp h''

end States

/-- **Strict states are 2-morphisms**: a strict way to read the states on a closed curve as
2-morphisms is an equivalence of categories. -/
theorem isEquivalence_map_of_isStrict {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} 3} {m : SegalGamma}
    (hR : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L)) (e : (R.obj (0 : ℕ)).Obj)
    (hR' : IsInjectivelyFibrant (Functor.uncurry.obj R)) (hS : IsNFoldSegal (R.obj m))
    {z : ((grids R).obj (m, op ⦋1⦌, op ⦋0⦌)).Obj} {c : (loopCells R m).Obj} (hz : z = curve c.1)
    (T : (Fillings z).Obj) {u v : (R.obj m).Obj} {g h : ((R.obj m).homSpace u v).Obj}
    (s : Fillings z ⟶ ((R.obj m).homSpace u v).homSpace g h)
    (hs : ∀ k, ∃ a : (Fillings z).obj k ⟶ (((R.obj m).homSpace u v).curry _⦋1⦌).obj k,
      IsStrict (s.app k) a ∧ IsStrict a (SSet.Subcomplex.ι _)) :
    (hoCat.map s).IsEquivalence := by
  subst hz
  exact strict_induction T (fun k => SSet.Subcomplex.ι _)
    (motive := fun {u v g h} s => (hoCat.map s).IsEquivalence) hs
      (exists_isStrict_toTwoHom hR e c) (CircleCore.isEquivalence_toTwoHom hR e hR' hS c)

end AdditionalLemmas.Discs

end
