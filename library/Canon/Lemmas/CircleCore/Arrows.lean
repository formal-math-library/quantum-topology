/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Fillers.Chains
import Canon.Lemmas.CircleCore.FirstIndex
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.ObjZeroInjective
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarStates
import Canon.Lemmas.HigherFusion.Pants.FibrantLifts

/-!
# Arrows with given ends

In an injectively fibrant Segal space every morphism of the homotopy category is the class of an
arrow with the same ends, and arrows lift along trivial fibrations, with given ends.

## Main results

* `AdditionalLemmas.CircleCore.exists_hom_eq`
* `AdditionalLemmas.CircleCore.exists_chain_map_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.NUpleSimplicialSpace
open AdditionalLemmas.Discs (Chain)
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace AdditionalLemmas.CircleCore

universe u

/-- In an injectively fibrant simplicial space the ends of arrows form a Kan fibration. -/
theorem fibration_vertexPair {Z : SimplicialObject SSet.{u}} (hZ : IsInjectivelyFibrant Z) :
    Fibration (vertexPair Z) := by
  refine HigherFusion.Pants.fibration_of_faces hZ (vertexPair Z)
    (fun i : Fin 2 => (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)
    (fun i => match i with | 0 => fst _ _ | 1 => snd _ _) (fun i => ?_) (fun h => ?_) ?_
  · match i with
    | 0 => exact lift_fst _ _
    | 1 => exact lift_snd _ _
  · exact CartesianMonoidalCategory.hom_ext _ _ (h 0) (h 1)
  · intro j j' d t t' h
    obtain rfl : t = t' := Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
    obtain rfl : j = j' := congrArg (fun g => g.unop.toOrderHom 0) h
    rfl

/-- The arrows of the first direction, as those of the only one. -/
def firstArrow : (consFunctor 0).obj (⦋1⦌, zeroIndex 0) ⟶ fun _ => ⦋1⦌ :=
  Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0

section Chain

variable {X : NUpleSimplicialSpace.{0} 1}

/-- The ends of a chain of one arrow. -/
theorem map_const_firstArrow (c : Chain X 1) (i : Fin 2) :
    (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      ((X.map firstArrow.op).app _ c) = X.objZero (c.vertex i) :=
  c.edge_end i

/-- The class of a chain of one arrow. -/
theorem chain_hom (c : Chain X 1) : c.hom = hoCat.homOfEdge ((X.map firstArrow.op).app _ c)
    (map_const_firstArrow c 0) (map_const_firstArrow c 1) :=
  c.hom_eq

/-- The arrows of a space with one direction are chains. -/
theorem exists_chain (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) {x y : X.Obj}
    (hs : edgeSource X.zeroSlice e = X.objZero x) (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    ∃ (c : Chain X 1) (h₀ : c.vertex 0 = x) (h₁ : c.vertex 1 = y),
      c.hom = eqToHom (congrArg hoCat.mk h₀) ≫ hoCat.homOfEdge e hs ht ≫
        eqToHom (congrArg hoCat.mk h₁.symm) := by
  let ψ : (fun _ => ⦋1⦌) ⟶ (consFunctor 0).obj (⦋1⦌, zeroIndex 0) :=
    Fin.cases (𝟙 ⦋1⦌) fun i => i.elim0
  have hψ : firstArrow ≫ ψ = 𝟙 _ := by
    funext j
    obtain rfl := Fin.fin_one_eq_zero j
    rfl
  let c : Chain X 1 := (X.map ψ.op).app _ e
  have hc : (X.map firstArrow.op).app _ c = e := by
    have h : X.map ψ.op ≫ X.map firstArrow.op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, hψ, op_id, X.map_id]
    exact congrArg (fun t => t.app (op ⦋0⦌) e) h
  have h (i : Fin 2) {z : X.Obj}
      (hz : (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app _ e = X.objZero z) :
      c.vertex i = z := HigherBord.objZero_injective X
    ((map_const_firstArrow c i).symm.trans ((congrArg _ hc).trans hz))
  refine ⟨c, h 0 hs, h 1 ht, ?_⟩
  have h' (i : Fin 2) := (congrArg _ hc).symm.trans (map_const_firstArrow c i)
  rw [← hoCat.homOfEdge_eq_eqToHom_comp X (h 0 hs) (h 1 ht) e (h' 0) (h' 1), chain_hom]
  exact hoCat.homOfEdge_congr X hc _ _ _ _

/-- **Every morphism is the class of an arrow with the same ends.** -/
theorem exists_hom_eq (hX : IsInjectivelyFibrant X)
    (hS : IsSegalSpace X.zeroSlice) {x y : X.Obj} (φ : hoCat.mk x ⟶ hoCat.mk y) :
    ∃ (c : Chain X 1) (h₀ : c.vertex 0 = x) (h₁ : c.vertex 1 = y),
      c.hom = eqToHom (congrArg hoCat.mk h₀) ≫ φ ≫ eqToHom (congrArg hoCat.mk h₁.symm) := by
  let Z := X.zeroSlice
  have : Fibration (vertexPair Z) := fibration_vertexPair
    (isInjectivelyFibrant_flip_obj (isInjectivelyFibrant_curry hX) (op (zeroIndex 0)))
  let pt : Δ[0] ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ := lift (SSet.const (X.objZero x)) (SSet.const (X.objZero y))
  have sq := IsPullback.of_hasPullback (vertexPair Z) pt
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hS φ
  obtain ⟨d, hd⟩ := (isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀.2
    (SSet.π₀.mk a)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective d
  -- the strict arrow, and its ends
  let e := (Limits.pullback.fst (vertexPair Z) pt).app (op ⦋0⦌) v
  have he : SSet.yonedaEquiv.symm v ≫ Limits.pullback.fst (vertexPair Z) pt = SSet.const e :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans (SSet.yonedaEquiv_const e).symm))
  have w : (SSet.const e : Δ[0] ⟶ _) ≫ vertexPair Z = pt := by
    rw [← he, Category.assoc, sq.w, ← Category.assoc]
    exact (congrArg (· ≫ pt) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp pt)
  have hs : edgeSource Z e = X.objZero x := by
    have h := congrArg (fun t => SSet.yonedaEquiv (t ≫ fst _ _)) w
    simpa [pt, SSet.const_comp, SSet.yonedaEquiv_const] using h
  have ht : edgeTarget Z e = X.objZero y := by
    have h := congrArg (fun t => SSet.yonedaEquiv (t ≫ snd _ _)) w
    simpa [pt, SSet.const_comp, SSet.yonedaEquiv_const] using h
  have key : hoCat.homOfEdge e hs ht = hoCat.homMk a := by
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (Eq.trans ?_
      ((SSet.mapπ₀_mk _ _).symm.trans hd)))
    refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
    refine (Equiv.symm_apply_apply _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _))
    exact ((hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ he
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).symm
  exact key ▸ exists_chain e hs ht

/-- Maps send the class of a chain to that of its value. -/
theorem chain_hom_map {Y : NUpleSimplicialSpace.{0} 1} (p : X ⟶ Y) (c : Chain X 1) :
    (c.map p).hom = eqToHom (congrArg hoCat.mk (c.vertex_map p 0)) ≫ (hoCat.map p).map c.hom ≫
      eqToHom (congrArg hoCat.mk (c.vertex_map p 1)).symm := by
  obtain ⟨hs, ht, h⟩ := hoCat.exists_map_homOfEdge_eq p ((X.map firstArrow.op).app _ c)
    (map_const_firstArrow c 0) (map_const_firstArrow c 1)
  have e : (Y.map firstArrow.op).app _ (c.map p) =
      (p.app _).app _ ((X.map firstArrow.op).app _ c) :=
    (congrArg (fun t => t.app (op ⦋0⦌) c) (p.naturality firstArrow.op)).symm
  have h' (i : Fin 2) := (congrArg _ e).symm.trans (map_const_firstArrow (c.map p) i)
  refine Eq.trans ?_ (congrArg (fun t => eqToHom (congrArg hoCat.mk (c.vertex_map p 0)) ≫ t ≫
    eqToHom (congrArg hoCat.mk (c.vertex_map p 1)).symm) h).symm
  rw [← hoCat.homOfEdge_eq_eqToHom_comp Y (c.vertex_map p 0) (c.vertex_map p 1) _ (h' 0) (h' 1),
    chain_hom]
  exact hoCat.homOfEdge_congr Y e _ _ _ _

end Chain

section Lifts

variable {X : NUpleSimplicialSpace.{0} 1}

/-- A family of vertices, as a map from a discrete space. -/
def discreteHom {S : Type} {Z : SSet.{0}} (g : S → Z _⦋0⦌) : (Functor.const _).obj S ⟶ Z where
  app l := ↾fun s => Z.map (SimplexCategory.const l.unop ⦋0⦌ 0).op (g s)
  naturality l l' θ := ConcreteCategory.hom_ext _ _ fun s => by
    have h : (SimplexCategory.const l'.unop ⦋0⦌ 0).op =
        (SimplexCategory.const l.unop ⦋0⦌ 0).op ≫ θ :=
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    exact (congrArg (fun t => Z.map t (g s)) h).trans (Functor.map_comp_apply Z _ _ _)

theorem discreteHom_comp {S : Type} {Z Z' : SSet.{0}} (g : S → Z _⦋0⦌) (p : Z ⟶ Z') :
    discreteHom g ≫ p = discreteHom fun s => p.app _ (g s) := by
  ext l s
  exact NatTrans.naturality_apply p _ _

theorem comp_discreteHom {S S' : Type} {Z : SSet.{0}} (g : S → Z _⦋0⦌) (t : S' → S) :
    (Functor.const _).map (↾t) ≫ discreteHom g = discreteHom fun s => g (t s) :=
  rfl

/-- A discrete space has the given vertices. -/
theorem discreteHom_app {S : Type} {Z : SSet.{0}} (g : S → Z _⦋0⦌) (s : S) :
    (discreteHom g).app (op ⦋0⦌) s = g s := by
  have h : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact (congrArg (fun t => Z.map t (g s)) h).trans (Functor.map_id_apply Z _ _)

/-- The walking chain of `k` arrows. -/
def walkingChain (k : ℕ) : NUpleSimplicialSpace.{0} 1 :=
  coyoneda.obj (op (op fun _ => ⦋k⦌)) ⋙ Functor.const _

/-- A chain, as a map from the walking one. -/
def ofChain {k : ℕ} (c : Chain X k) : walkingChain k ⟶ X where
  app K := discreteHom fun φ => (X.map φ).app _ c
  naturality K K' φ := by
    refine Eq.trans ?_ (discreteHom_comp _ _).symm
    refine (comp_discreteHom _ _).trans (congrArg discreteHom (funext fun ψ => ?_))
    exact congrArg (fun t => t.app (op ⦋0⦌) c) (X.map_comp ψ φ)

/-- The vertices of the walking chain. -/
def walkingVertices (k : ℕ) : (Functor.const _).obj ((Functor.const _).obj (Fin (k + 1))) ⟶
    walkingChain k where
  app K := (Functor.const _).map (↾fun i => Quiver.Hom.op fun j => SimplexCategory.const _ ⦋k⦌ i)

instance (k : ℕ) : Mono (walkingVertices k) :=
  have (K : (Fin 1 → SimplexCategory)ᵒᵖ) : Mono ((walkingVertices k).app K) :=
    have (l : SimplexCategoryᵒᵖ) : Mono (((walkingVertices k).app K).app l) :=
      (mono_iff_injective _).2 fun _ _ h =>
        congrArg (fun t : (op fun _ => ⦋k⦌) ⟶ K => (t.unop 0).toOrderHom 0) h
    NatTrans.mono_of_mono_app _
  NatTrans.mono_of_mono_app _

/-- **Chains with given vertices and images exist** if maps with given images extend along
monomorphisms. -/
theorem exists_chain_map_eq {ι : Type} {Y : ι → NUpleSimplicialSpace.{0} 1} (p : ∀ j, X ⟶ Y j)
    {k : ℕ} (x : Fin (k + 1) → X.Obj) (y : ∀ j, Chain (Y j) k)
    (hxy : ∀ i j, objMap (p j) (x i) = (y j).vertex i)
    (h : ∀ {A B : NUpleSimplicialSpace.{0} 1} (i : A ⟶ B) [Mono i] (w : ∀ j, B ⟶ Y j) (q : A ⟶ X),
      (∀ j, q ≫ p j = i ≫ w j) → ∃ l : B ⟶ X, i ≫ l = q ∧ ∀ j, l ≫ p j = w j) :
    ∃ c : Chain X k, (∀ i, c.vertex i = x i) ∧ ∀ j, c.map (p j) = y j := by
  let q : (Functor.const _).obj ((Functor.const _).obj (Fin (k + 1))) ⟶ X :=
    { app K := discreteHom fun i => (X.map (toZero K.unop).op).app _ (x i)
      naturality K K' φ := by
        refine (Category.id_comp _).trans (Eq.trans (congrArg discreteHom (funext fun i => ?_))
          (discreteHom_comp _ _).symm)
        have e : (toZero K'.unop).op = (toZero K.unop).op ≫ φ :=
          Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)
        rw [e, X.map_comp]
        rfl }
  obtain ⟨l, hl, hl'⟩ := h (walkingVertices k) (fun j => ofChain (y j)) q fun j => by
    ext K : 2
    refine (discreteHom_comp _ _).trans (Eq.trans (congrArg discreteHom (funext fun i => ?_))
      (comp_discreteHom _ _).symm)
    have e : (Quiver.Hom.op fun j' => SimplexCategory.const (K.unop j') ⦋k⦌ i) =
        (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫ (toZero K.unop).op := rfl
    have h₁ := congrArg (fun t => t.app (op ⦋0⦌) (x i)) ((p j).naturality (toZero K.unop).op)
    have h₂ := congrArg (fun t => (((Y j).map t).app (op ⦋0⦌)) (y j)) e
    rw [(Y j).map_comp] at h₂
    exact h₁.trans ((congrArg (((Y j).map (toZero K.unop).op).app (op ⦋0⦌)) (hxy i j)).trans
      h₂.symm)
  refine ⟨(l.app (op fun _ => ⦋k⦌)).app (op ⦋0⦌) (𝟙 (op fun _ => ⦋k⦌)), fun i => ?_, fun j => ?_⟩
  · let v : (op fun _ => ⦋k⦌) ⟶ op (zeroIndex 1) :=
      Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋k⦌ i
    have h₁ := congrArg (fun t => t.app (op ⦋0⦌) (𝟙 (op fun _ => ⦋k⦌))) (l.naturality v)
    have h₂ := congrArg (fun t => (t.app (op (zeroIndex 1))).app (op ⦋0⦌) i) hl
    have h₃ : toZero (zeroIndex 1) = 𝟙 _ := hom_zeroIndex_ext _ _
    refine h₁.symm.trans ((congrArg ((l.app _).app (op ⦋0⦌)) (Category.id_comp v)).trans
      (h₂.trans ((discreteHom_app _ _).trans ?_)))
    have h₄ := congrArg (fun t => (X.map t.op).app (op ⦋0⦌) (x i)) h₃
    rw [op_id, X.map_id] at h₄
    exact h₄
  · have h₁ := congrArg (fun t => (t.app (op fun _ => ⦋k⦌)).app (op ⦋0⦌) (𝟙 (op fun _ => ⦋k⦌)))
      (hl' j)
    refine h₁.trans ((discreteHom_app _ _).trans ?_)
    exact congrArg (fun t => t.app (op ⦋0⦌) (y j)) ((Y j).map_id _)

end Lifts

end AdditionalLemmas.CircleCore

end
