/-
Paths between arrows with prescribed ends.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.TensorCat.TC.Presentation

/-!
# Arrows in one component are the ends of an arrow of paths

Two arrows of a fold space whose edges lie in one component are the exact ends of one arrow of
the space of paths: the paths at their ends are moved along a path of edges by homotopy lifting.

* `HigherFusion.exists_pathUple_arrow`: the arrow of paths.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.modelCategoryQuillen
open HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory.Core

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- An arrow is an edge with two paths. -/
theorem exists_pathPoint_of_arrow {x y : X.Obj} (f : (X.homSpace x y).Obj) :
    ∃ (p q : Δ[1] ⟶ X.zeroSlice _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p =
        SSet.const (edgeSource X.zeroSlice (objMap (homSpaceArrow X x y) f)))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const (X.objZero x))
      (hq₀ : intervalVertex 0 ≫ q =
        SSet.const (edgeTarget X.zeroSlice (objMap (homSpaceArrow X x y) f)))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const (X.objZero y)),
      SSet.yonedaEquiv.symm (f : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌) =
        mapSpace.pathPoint X.zeroSlice (objMap (homSpaceArrow X x y) f) p q hp₀ hp₁ hq₀ hq₁ := by
  obtain ⟨e, p, q, hp₀, hp₁, hq₀, hq₁, he⟩ := mapSpace.exists_eq_pathPoint X.zeroSlice
    (SSet.yonedaEquiv.symm (f : (mapSpace X.zeroSlice (X.objZero x) (X.objZero y)) _⦋0⦌))
  have ha : objMap (homSpaceArrow X x y) f = e :=
    (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌))
      ((SSet.yonedaEquiv.apply_symm_apply f).symm.trans (congrArg SSet.yonedaEquiv he))).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const e)))
  subst ha
  exact ⟨p, q, hp₀, hp₁, hq₀, hq₁, he⟩

/-- A map carries an edge with two paths to the image edge with the image paths. -/
theorem pathPoint_comp_map_of_eq {S S' : SimplicialObject SSet.{u}} (φ : S ⟶ S')
    {x y : (S _⦋0⦌) _⦋0⦌} {x' y' : (S' _⦋0⦌) _⦋0⦌} {a : (S _⦋1⦌) _⦋0⦌} {p q : Δ[1] ⟶ S _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) {a' : (S' _⦋1⦌) _⦋0⦌} {p' q' : Δ[1] ⟶ S' _⦋0⦌}
    (hp₀' : intervalVertex 0 ≫ p' = SSet.const (edgeSource S' a'))
    (hp₁' : intervalVertex 1 ≫ p' = SSet.const x')
    (hq₀' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget S' a'))
    (hq₁' : intervalVertex 1 ≫ q' = SSet.const y')
    (ea : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) a = a') (ep : p ≫ φ.app (op ⦋0⦌) = p')
    (eq : q ≫ φ.app (op ⦋0⦌) = q') :
    mapSpace.pathPoint S a p q hp₀ hp₁ hq₀ hq₁ ≫
        hoPullback.map (f' := lift (S'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            (S'.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
          (g' := lift (SSet.const x') (SSet.const y'))
          (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))
          (by rw [lift_map, comp_lift, φ.naturality, φ.naturality])
          (by rw [lift_map, Category.id_comp, ← hp₁, ← hq₁, Category.assoc, Category.assoc, ep, eq,
            hp₁', hq₁']) =
      mapSpace.pathPoint S' a' p' q' hp₀' hp₁' hq₀' hq₁' := by
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ ?_ ?_ ?_)
  · exact (SSet.const_comp _ _).trans (congrArg SSet.const ea)
  · exact Category.comp_id _
  · rw [pathSpace.ofHom_map, lift_map, ep, eq]

/-- The point of `(0, …, 0)` named by a point of the first direction. -/
def zeroObjOf (X : NUpleSimplicialSpace.{u} (n + 1)) (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) : X.Obj :=
  (X.map (show zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) from
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌).op).app (op ⦋0⦌) z

/-- Naming and reading back gives the point. -/
theorem objZero_zeroObjOf (z : (X.zeroSlice _⦋0⦌) _⦋0⦌) : X.objZero (zeroObjOf X z) = z := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) z).symm.trans ?_
  rw [← op_comp]
  refine Eq.trans (congrArg (fun φ : (consFunctor n).obj (⦋0⦌, zeroIndex n) ⟶ _ =>
    (X.map φ.op).app (op ⦋0⦌) z) (funext fun i => ?_)) (by rw [op_id, X.map_id]; rfl :
      (X.map (𝟙 ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) z = z)
  induction i using Fin.cases <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- Reading the first direction determines an object. -/
theorem objZero_injective {x y : X.Obj} (h : X.objZero x = X.objZero y) : x = y := by
  have hx : ∀ w : X.Obj, zeroObjOf X (X.objZero w) = w := fun w => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌))
        w).symm.trans ?_
    rw [← op_comp]
    refine Eq.trans (congrArg (fun φ : zeroIndex (n + 1) ⟶ _ => (X.map φ.op).app (op ⦋0⦌) w)
      (hom_zeroIndex_ext _ (𝟙 (zeroIndex (n + 1))))) ?_
    rw [op_id, X.map_id]; rfl
  rw [← hx x, h, hx y]

/-- A lifted path of paths: given paths over both ends of a path, the start of their starts moves
to a path between their ends. -/
theorem exists_path_of_ends {Z : SSet.{u}} [SSet.KanComplex Z] {p p' : Δ[1] ⟶ Z}
    {s : (pathSpace Z) _⦋0⦌} {x x' : Z _⦋0⦌}
    (hs : intervalVertex 0 ≫ p = SSet.const ((pathSpace.ev Z 0).app (op ⦋0⦌) s))
    (hs' : intervalVertex 0 ≫ p' = SSet.const ((pathSpace.ev Z 1).app (op ⦋0⦌) s))
    (hx : intervalVertex 1 ≫ p = SSet.const x) (hx' : intervalVertex 1 ≫ p' = SSet.const x') :
    ∃ (l : Δ[1] ⟶ pathSpace Z) (t : (pathSpace Z) _⦋0⦌),
      intervalVertex 0 ≫ l = SSet.const s ∧ intervalVertex 1 ≫ l = SSet.const t ∧
        l ≫ pathSpace.ev Z 0 = p ∧ l ≫ pathSpace.ev Z 1 = p' ∧
          (pathSpace.ev Z 0).app (op ⦋0⦌) t = x ∧ (pathSpace.ev Z 1).app (op ⦋0⦌) t = x' := by
  have := kanComplex_tensor Z Z
  have := fibration_lift_pathSpace_ev Z
  have hδ : SSet.stdSimplex.δ (1 : Fin 2) = (intervalVertex 0 : Δ[0] ⟶ Δ[1]) :=
    SSet.stdSimplex.δ_one_eq_const
  obtain ⟨l, hl, hlp⟩ := Canon.exists_lift_edgeHom (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
    (SSet.const s) 1 (lift p p')
    (by rw [hδ, comp_lift, comp_lift, hs, hs', SSet.const_comp, SSet.const_comp])
  rw [hδ] at hl
  obtain ⟨t, ht⟩ : ∃ t, intervalVertex 1 ≫ l = SSet.const t :=
    ⟨_, eq_const_yonedaEquiv _⟩
  have h₀ : l ≫ pathSpace.ev Z 0 = p := by
    simpa using congrArg (· ≫ fst _ _) hlp
  have h₁ : l ≫ pathSpace.ev Z 1 = p' := by
    simpa using congrArg (· ≫ snd _ _) hlp
  refine ⟨l, t, hl, ht, h₀, h₁, ?_, ?_⟩
  · have := congrArg (intervalVertex 1 ≫ ·) h₀
    simp only [← Category.assoc, ht, hx, SSet.const_comp] at this
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this
  · have := congrArg (intervalVertex 1 ≫ ·) h₁
    simp only [← Category.assoc, ht, hx', SSet.const_comp] at this
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv this

/-- **Arrows in one component are ends of an arrow of paths.** -/
theorem exists_pathUple_arrow (hX : ∀ M, SSet.KanComplex (X.obj M)) {x y x' y' : X.Obj}
    (f : (X.homSpace x y).Obj) (f' : (X.homSpace x' y').Obj)
    (h : SSet.π₀.mk (objMap (homSpaceArrow X x y) f) =
      SSet.π₀.mk (objMap (homSpaceArrow X x' y') f')) :
    ∃ (γ δ : (pathUple X).Obj) (h₀ : objMap (pathUple.ev X 0) γ = x)
      (g₀ : objMap (pathUple.ev X 0) δ = y) (h₁ : objMap (pathUple.ev X 1) γ = x')
      (g₁ : objMap (pathUple.ev X 1) δ = y') (k : ((pathUple X).homSpace γ δ).Obj),
      objMap (homSpaceMapOfEq (pathUple.ev X 0) h₀ g₀) k = f ∧
        objMap (homSpaceMapOfEq (pathUple.ev X 1) h₁ g₁) k = f' := by
  have : SSet.KanComplex (X.zeroSlice _⦋1⦌) := hX _
  have : SSet.KanComplex (X.zeroSlice _⦋0⦌) := hX _
  obtain ⟨p, q, hp₀, hp₁, hq₀, hq₁, hf⟩ := exists_pathPoint_of_arrow f
  obtain ⟨p', q', hp₀', hp₁', hq₀', hq₁', hf'⟩ := exists_pathPoint_of_arrow f'
  obtain ⟨c, hc₀, hc₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
    (nonempty_edge_of_π₀_mk_eq (X.zeroSlice _⦋1⦌) h)
  let P := (pathUple X).zeroSlice
  let a : (P _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv c
  have e₀ : (pathSpace.ev (X.zeroSlice _⦋1⦌) 0).app (op ⦋0⦌) a =
      objMap (homSpaceArrow X x y) f := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hc₀).trans (SSet.yonedaEquiv_const _))
  have e₁ : (pathSpace.ev (X.zeroSlice _⦋1⦌) 1).app (op ⦋0⦌) a =
      objMap (homSpaceArrow X x' y') f' := (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hc₁).trans (SSet.yonedaEquiv_const _))
  have hnat : ∀ (i : Fin 2) (φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌),
      (pathSpace.ev (X.zeroSlice _⦋0⦌) i).app (op ⦋0⦌) ((P.map φ.op).app (op ⦋0⦌) a) =
        (X.zeroSlice.map φ.op).app (op ⦋0⦌)
          ((pathSpace.ev (X.zeroSlice _⦋1⦌) i).app (op ⦋0⦌) a) := fun i φ =>
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pathSpace.map_ev (X.zeroSlice.map φ.op) i) (op ⦋0⦌)) a
  have hs₀ := fun φ => (hnat 0 φ).trans (congrArg _ e₀)
  have hs₁ := fun φ => (hnat 1 φ).trans (congrArg _ e₁)
  obtain ⟨l, t, hl₀, hl₁, lp, lp', ht, ht'⟩ :=
    exists_path_of_ends (Z := X.zeroSlice _⦋0⦌) (s := edgeSource P a) (p := p) (p' := p')
      (hp₀.trans (congrArg SSet.const (hs₀ _).symm))
      (hp₀'.trans (congrArg SSet.const (hs₁ _).symm)) hp₁ hp₁'
  obtain ⟨m, r, hm₀, hm₁, mq, mq', hr, hr'⟩ :=
    exists_path_of_ends (Z := X.zeroSlice _⦋0⦌) (s := edgeTarget P a) (p := q) (p' := q')
      (hq₀.trans (congrArg SSet.const (hs₀ _).symm))
      (hq₀'.trans (congrArg SSet.const (hs₁ _).symm)) hq₁ hq₁'
  have hz : ∀ (i : Fin 2) (v : (P _⦋0⦌) _⦋0⦌),
      X.objZero (objMap (pathUple.ev X i) (zeroObjOf (pathUple X) v)) =
        (pathSpace.ev (X.zeroSlice _⦋0⦌) i).app (op ⦋0⦌) v := fun i v => by
    refine Eq.trans ?_ (congrArg ((pathSpace.ev (X.zeroSlice _⦋0⦌) i).app (op ⦋0⦌))
      (objZero_zeroObjOf (X := pathUple X) v))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((pathUple.ev X i).naturality
      (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) (op ⦋0⦌)) _).symm
  have γ₀ := objZero_injective ((hz 0 t).trans ht)
  have γ₁ := objZero_injective ((hz 1 t).trans ht')
  have δ₀ := objZero_injective ((hz 0 r).trans hr)
  have δ₁ := objZero_injective ((hz 1 r).trans hr')
  let k : ((pathUple X).homSpace (zeroObjOf (pathUple X) t) (zeroObjOf (pathUple X) r)).Obj :=
    SSet.yonedaEquiv (mapSpace.pathPoint P a l m hl₀
      (hl₁.trans (congrArg SSet.const (objZero_zeroObjOf (X := pathUple X) t).symm)) hm₀
      (hm₁.trans (congrArg SSet.const (objZero_zeroObjOf (X := pathUple X) r).symm)))
  refine ⟨_, _, γ₀, δ₀, γ₁, δ₁, k, ?_, ?_⟩
  · refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hf).symm.trans
      (SSet.yonedaEquiv.apply_symm_apply f))
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    exact pathPoint_comp_map_of_eq (Functor.whiskerRight (curryMap (pathUple.ev X 0))
      ((evaluation _ SSet.{u}).obj (op (zeroIndex n)))) _ _ _ _ hp₀ hp₁ hq₀ hq₁ e₀ lp mq
  · refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hf').symm.trans
      (SSet.yonedaEquiv.apply_symm_apply f'))
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    exact pathPoint_comp_map_of_eq (Functor.whiskerRight (curryMap (pathUple.ev X 1))
      ((evaluation _ SSet.{u}).obj (op (zeroIndex n)))) _ _ _ _ hp₀' hp₁' hq₀' hq₁' e₁ lp' mq'

end HigherFusion

end
