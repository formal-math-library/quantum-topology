/-
Picking that keeps the first plane, and its commutation with the generators.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StructuralLaws

/-!
# Picking beside the first plane

A choice of planes extends by the first plane to a choice among one more. The generators and the
renumberings of the first planes commute with such picking, so what they do to the first planes is
seen among those planes alone.

## Main definitions

* `FactorizationHomology.Bridge.keepFirst`: a choice extended by the first plane.

## Main results

* `PlaneMultiplication.fuseTo_keepFirst`, `dropTo_keepFirst`.
* `PlaneCoordinates.lift_consIso_sel`, `lift_consIso_πTo_succ`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {q r : ℕ}

/-- A choice of planes, extended by the first plane. -/
def keepFirst (ρ : Fin q → Fin r) : Fin (q + 1) → Fin (r + 1) :=
  Fin.cons 0 fun i => (ρ i).succ

theorem keepFirst_zero (ρ : Fin q → Fin r) : keepFirst ρ 0 = 0 :=
  rfl

theorem keepFirst_succ (ρ : Fin q → Fin r) (i : Fin q) : keepFirst ρ i.succ = (ρ i).succ :=
  rfl

theorem keepFirst_injective {ρ : Fin q → Fin r} (hρ : Function.Injective ρ) :
    Function.Injective (keepFirst ρ) :=
  Fin.cons_injective_of_injective (fun ⟨_, hi⟩ => Fin.succ_ne_zero _ hi)
    ((Fin.succ_injective r).comp hρ)

namespace PlaneMultiplication

variable [MonoidalCategory A] (O : PlaneMultiplication K) {ρ : Fin q → Fin r}

/-- Two discs in the first one commute with picking among the others. -/
theorem fuseTo_keepFirst (hρ : Function.Injective ρ) {X : Fin (r + 2) → A} {Y : Fin (r + 1) → A}
    {X' : Fin (q + 2) → A} {Y' : Fin (q + 1) → A} (h : (DiscTuple.merge A r).obj X = Y)
    (h' : (DiscTuple.merge A q).obj X' = Y') (e : ∀ i, X (keepFirst (keepFirst ρ) i) = X' i)
    (e' : ∀ i, Y (keepFirst ρ i) = Y' i) :
    O.fuseTo X Y h ≫ K.sel (keepFirst ρ) (keepFirst_injective hρ) Y Y' e' =
      K.sel (keepFirst (keepFirst ρ)) (keepFirst_injective (keepFirst_injective hρ)) X X' e ≫
        O.fuseTo X' Y' h' := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [Category.assoc, K.sel_πTo, keepFirst_zero, fuseTo_πTo_zero, sel_mulAt]
    exact O.mulAt_congr _ (funext fun a => by fin_cases a <;> rfl) _ _ _ _
  · simp only [Category.assoc, K.sel_πTo, keepFirst_succ, fuseTo_πTo_succ]

/-- Forgetting the first disc commutes with picking among the others. -/
theorem dropTo_keepFirst (hρ : Function.Injective ρ) {X : Fin r → A} {Y : Fin (r + 1) → A}
    {X' : Fin q → A} {Y' : Fin (q + 1) → A} (h : (DiscTuple.addUnit A r).obj X = Y)
    (h' : (DiscTuple.addUnit A q).obj X' = Y') (e : ∀ i, X (ρ i) = X' i)
    (e' : ∀ i, Y (keepFirst ρ i) = Y' i) :
    O.dropTo X Y h ≫ K.sel (keepFirst ρ) (keepFirst_injective hρ) Y Y' e' =
      K.sel ρ hρ X X' e ≫ O.dropTo X' Y' h' := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · simp only [Category.assoc, K.sel_πTo, keepFirst_zero, dropTo_πTo_zero, sel_unitAt]
  · simp only [Category.assoc, K.sel_πTo, keepFirst_succ, dropTo_πTo_succ]

end PlaneMultiplication

/-- The entries of a tuple with a first entry, at a choice that keeps the first. -/
theorem cons_keepFirst {B : Type*} (a : B) (T : Fin r → B) (ρ : Fin q → Fin r) (T' : Fin q → B)
    (h : ∀ i, T (ρ i) = T' i) (i : Fin (q + 1)) :
    (Fin.cons a T : Fin (r + 1) → B) (keepFirst ρ i) = (Fin.cons a T' : Fin (q + 1) → B) i := by
  revert i
  exact Fin.cases rfl h

namespace PlaneCoordinates

/-- An isomorphism of the first coordinate, read there. -/
theorem lift_consIso_πTo_zero {a b : A} (f : a ≅ b) (T : Fin r → A) :
    Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso f T).hom) ≫
        K.πTo (Fin.cons b T) 0 rfl =
      K.πTo (Fin.cons a T) 0 rfl ≫ Elements.lift (K.one.map f.hom) := by
  rw [K.lift_comp_πTo, K.πTo_rfl]
  exact congrArg (fun e => K.π (Fin.cons a T) 0 ≫ Elements.lift (K.one.map e)) (Category.comp_id _)

/-- An isomorphism of the first coordinate does not change the others. -/
theorem lift_consIso_πTo_succ {a b : A} (f : a ≅ b) (T : Fin r → A) (i : Fin r) {c : A}
    (h : T i = c) :
    Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso f T).hom) ≫
        K.πTo (Fin.cons b T) i.succ h =
      K.πTo (Fin.cons a T) i.succ h := by
  subst h
  refine (K.lift_comp_πTo _ _ _).trans ?_
  refine Eq.trans ?_ (K.πTo_rfl (Fin.cons a T) i.succ).symm
  refine (congrArg (fun e => K.π (Fin.cons a T) i.succ ≫ Elements.lift (K.one.map e))
    (Category.comp_id _)).trans ?_
  refine Eq.trans ?_ (Category.comp_id _)
  rw [← lift_id, ← K.one.map_id]
  rfl

/-- An isomorphism of the first coordinate commutes with picking among the others. -/
theorem lift_consIso_sel {a b : A} (f : a ≅ b) {ρ : Fin q → Fin r} (hρ : Function.Injective ρ)
    (T : Fin r → A) (T' : Fin q → A) (h : ∀ i, T (ρ i) = T' i) :
    Elements.lift ((K.mult (r + 1)).map (DiscTuple.consIso f T).hom) ≫
        K.sel (keepFirst ρ) (keepFirst_injective hρ) (Fin.cons b T) (Fin.cons b T')
          (cons_keepFirst b T ρ T' h) =
      K.sel (keepFirst ρ) (keepFirst_injective hρ) (Fin.cons a T) (Fin.cons a T')
          (cons_keepFirst a T ρ T' h) ≫
        Elements.lift ((K.mult (q + 1)).map (DiscTuple.consIso f T').hom) := by
  refine K.hom_ext_πTo (Fin.cases ?_ fun i => ?_)
  · rw [Category.assoc, Category.assoc, K.sel_πTo, K.lift_consIso_πTo_zero]
    refine (K.lift_consIso_πTo_zero f T).trans ?_
    exact (congrArg (· ≫ _) (K.sel_πTo (keepFirst_injective hρ) (Fin.cons a T)
      (Fin.cons a T') (cons_keepFirst a T ρ T' h) 0 rfl).symm).trans (Category.assoc _ _ _)
  · rw [Category.assoc, Category.assoc, K.sel_πTo]
    refine (K.lift_consIso_πTo_succ f T (ρ i) (h i)).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (K.lift_consIso_πTo_succ f T' i rfl).symm)
    exact (K.sel_πTo (keepFirst_injective hρ) (Fin.cons a T) (Fin.cons a T')
      (cons_keepFirst a T ρ T' h) i.succ rfl).symm

end PlaneCoordinates

end FactorizationHomology.Bridge

end
