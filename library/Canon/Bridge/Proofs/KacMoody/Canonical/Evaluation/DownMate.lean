/-
Evaluations of bent arrows of `B` and of their lifts to upward strands.
-/
import Canon.Bridge.Proofs.KacMoody.GradedRepresentation
import Canon.Lemmas.KacMoody.Canonical.Span.DownMate
import Canon.Lemmas.KacMoody.Spanning.Datum

/-!
# Evaluations of bent arrows

If an arrow of Rouquier's category `B`, bent to downward strands, acts by zero at a module `M`,
its lift to upward strands acts by zero on the maps from `M` into the word where it starts.

* `KacMoody.ActionBridge.eval_whisk_heq`: words on the two sides of a diagram, up to casts.
* `KacMoody.ActionBridge.comp_evalHom_upHom₂_eq_zero`: the statement.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace KacMoody.ActionBridge

open PresentedBicategory RouquierBridge
open Canon.TwoKacMoody (Action)
open Spanning (Fword Eword downHom)

universe u v w v'

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {B : Type v'}
  [Ring B] [Algebra k B] {A : Action k (ModuleCat.{v'} B) I} {α : I → X} {h : I → X →+ ℤ}
  {D : QuantumGroup.CartanDatum I} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- Words on the two sides of a diagram act by their functors, up to casts. -/
theorem eval_whisk_heq (M : ModuleCat.{v'} B) (u v : List (Letter I))
    {x y x' y' : List (Letter I)} (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') {a : X}
    {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      (wordAct (act α) v a) x y) :
    (model A h).eval M x' y' (whisk k u v m) ≍
      (model A h).wordMap u ((model A h).eval (wordObj (model A h).map v M) x y m) := by
  subst hx hy
  rw [FunctorModel.eval_whisk _ M u v hm]
  exact (eqToHom_comp_heq_iff _ _ _).2 ((comp_eqToHom_heq_iff _ _ _).2 HEq.rfl)

variable {S : (model A h).GradedLift (act α) (Gen.reg (invReg h)) (Gen.deg D h (invDeg D h))}
  (hkill : Kills S Q c) (hnat : IsNaturalOn S) (hQ0 : ∀ i, Q i i = 0)
  (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))

include hnat in
/-- **Bent arrows detect upward arrows.** If the bent arrow acts by zero at `M`, the arrow on
upward strands acts by zero after every map from `M` to the word where it starts. -/
theorem comp_evalHom_upHom₂_eq_zero (hα : ∀ i j, h i (α j) = D.cartan i j) {a b : X}
    (M : S.Modules a) (N : S.Modules b) {x y : List I}
    (hab : wordAct (act α) (Eword x) b = a)
    (f : M.module ⟶ wordObj (model A h).map (Eword x) N.module) (t : HalfHom Q x y)
    (h0 : evalHom hkill M _ _ (downHom hQ0 hQs a x y t) = 0) :
    f ≫ evalHom hkill N (Eword x) (Eword y)
      (upHom₂ (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) hQ0 hQs HasCoreRel.sub
        b x y t) = 0 := by
  obtain ⟨W, hE, hW⟩ := hnat
  obtain ⟨γ, κ, hκ⟩ := Spanning.exists_upHom₂_eq_downHom (α := α) (h := h) (c := c)
    (R := fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t) hQ0 hQs D hα x y hab
  rw [hκ, evalHom_comp, evalHom_comp]
  obtain ⟨mγ, hmγ, rfl⟩ := Hom₂.exists_mk γ
  generalize downHom (α := α)
    (R := fun lam s t => coreRel k α Q lam s t ∪ extendedRel k α h c lam s t)
    hQ0 hQs a x y t = δ at h0 ⊢
  obtain ⟨mδ, hmδ, rfl⟩ := Hom₂.exists_mk δ
  subst hab
  rw [Hom₂.whisker_mk, Hom₂.whisker_mk, evalHom_mk, evalHom_mk, subst_whisk, subst_whisk]
  rw [evalHom_mk] at h0
  have hγ' := subst_mem (h := h) (c := c) hmγ
  have hδ' := subst_mem (h := h) (c := c) hmδ
  let N' := wordObj (model A h).map (Eword x) N.module
  have hN' : W N' (wordAct (act α) (Eword x) b) := hE.wordObj_weight (hW N) (Eword x)
  -- the cups at `M`, then the map
  have nγ := hE.eval_natural (hW M) hN' f hγ'
  have nδ := hE.eval_natural (hW M) hN' f hδ'
  rw [h0, Limits.zero_comp] at nδ
  have e₁ := (conj_eqToHom_iff_heq _ _ rfl
    ((model A h).wordObj_append (Eword y ++ (Fword y).reverse) (Eword x) N.module)).2
    (eval_whisk_heq (A := A) N.module [] (Eword x)
      (x' := Eword x) (y' := Eword y ++ (Fword y).reverse ++ Eword x) (by simp) (by simp) hγ')
  have e₂ := (conj_eqToHom_iff_heq _ _
    (((model A h).wordObj_append (Eword y ++ (Fword y).reverse) (Eword x) N.module).trans
      ((model A h).wordObj_append (Eword y) (Fword y).reverse N'))
    (((model A h).wordObj_append (Eword y ++ (Fword x).reverse) (Eword x) N.module).trans
      ((model A h).wordObj_append (Eword y) (Fword x).reverse N'))).2
    (eval_whisk_heq (A := A) N.module (Eword y) (Eword x)
      (x' := Eword y ++ (Fword y).reverse ++ Eword x)
      (y' := Eword y ++ (Fword x).reverse ++ Eword x) rfl rfl hδ')
  have e₃ := (conj_eqToHom_iff_heq _ _
    ((model A h).wordObj_append (Eword y) (Fword y).reverse M.module)
    ((model A h).wordObj_append (Eword y) (Fword y).reverse N')).2
    ((model A h).wordMap_append (Eword y) (Fword y).reverse f)
  rw [e₁, e₂]
  simp only [eqToHom_refl, Category.id_comp, Category.assoc]
  have nγ' : f ≫ (model A h).eval N' [] (Eword y ++ (Fword y).reverse)
        (subst (imgUA k α h c) mγ) =
      (model A h).eval M.module [] (Eword y ++ (Fword y).reverse) (subst (imgUA k α h c) mγ) ≫
        (model A h).wordMap (Eword y ++ (Fword y).reverse) f := nγ
  show f ≫ ((model A h).eval N' [] (Eword y ++ (Fword y).reverse)
    (subst (imgUA k α h c) mγ) ≫ _) ≫ _ = 0
  erw [Category.assoc]
  refine ((Category.assoc f _ _).symm.trans (congrArg (· ≫ _) nγ')).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) Limits.comp_zero)
  rw [e₃]
  simp only [Category.assoc, eqToHom_trans_assoc]
  have z := ((model A h).wordMap_comp (Eword y) _ _).symm.trans
    ((congrArg ((model A h).wordMap (Eword y)) nδ).trans ((model A h).wordMap_zero _ _ _))
  simp [N', reassoc_of% z]

end KacMoody.ActionBridge
