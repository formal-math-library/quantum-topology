import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Scalars along a functor commuting with shifts

Let `G` commute with shifts and carry `v` to `w`, and let a ring act on both, on `v` by all of its
endomorphisms, compatibly with `G`. If the action on `w` passes through the maps from `w` to its
shift, these maps form a module, and the maps from an object isomorphic to `w` to the image of the
shift of `v` are this module, semilinearly for the endomorphisms of the shift of `v`.

## Main results

* `CategoryTheory.exists_semilinear_of_commShift`: the statement.
-/

universe t v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

variable {P : Type u₁} {C : Type u₂} [Category.{v₁} P] [Category.{v₂} C]
  [HasShift P ℤ] [HasShift C ℤ] [Preadditive P] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor P n).Additive]

/-- **Transport of scalars along a functor commuting with shifts.** -/
theorem exists_semilinear_of_commShift (G : P ⥤ C) [G.CommShift ℤ] {v : P} {w one : C}
    (θ : G.obj v ≅ w) (i : one ≅ w) (n : ℤ) {k : Type t} [Ring k] (s : k ≃+* End v)
    (σ : k ≃+* End (v⟦n⟧)) (act : k → (w ⟶ w)) (hθ : ∀ a, G.map (s a) ≫ θ.hom = θ.hom ≫ act a)
    (hswap : ∀ a (f : w ⟶ w⟦n⟧), f ≫ (act a)⟦n⟧' = act a ≫ f)
    {W : Type*} [AddCommGroup W] [Module k W] (β : (w ⟶ w⟦n⟧) ≃+ W)
    (hβ : ∀ a f, β (act a ≫ f) = a • β f) :
    ∃ β' : (one ⟶ G.obj (v⟦n⟧)) →+ W, Function.Bijective β' ∧
      ∃ τ : k ≃+* k, ∀ c f, β' (f ≫ G.map (σ c)) = τ c • β' f := by
  let S : End v →+* End (v⟦n⟧) :=
    { (shiftFunctor P n).mapEnd v with
      map_zero' := (shiftFunctor P n).map_zero v v
      map_add' := fun f g => (shiftFunctor P n).map_add (f := f) (g := g) }
  have hS : Function.Bijective S :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor P n)).homEquiv.bijective
  let τ : k ≃+* k := σ.trans ((RingEquiv.ofBijective S hS).symm.trans s.symm)
  let b : G.obj (v⟦n⟧) ≅ w⟦n⟧ := (G.commShiftIso n).app v ≪≫ (shiftFunctor C n).mapIso θ
  let e : (one ⟶ G.obj (v⟦n⟧)) →+ (w ⟶ w⟦n⟧) :=
    (Preadditive.leftComp _ i.inv).comp (Preadditive.rightComp _ b.hom)
  refine ⟨β.toAddMonoidHom.comp e, β.bijective.comp (i.homCongr b).bijective, τ, fun c f => ?_⟩
  have hc : σ c = S (s (τ c)) :=
    ((RingEquiv.ofBijective S hS).apply_symm_apply (σ c)).symm.trans
      (congrArg S (s.apply_symm_apply _).symm)
  have key : G.map (σ c) ≫ b.hom = b.hom ≫ (act (τ c))⟦n⟧' := by
    rw [hc]
    change G.map ((shiftFunctor P n).map (s (τ c))) ≫ (G.commShiftIso n).hom.app v ≫ θ.hom⟦n⟧' =
      ((G.commShiftIso n).hom.app v ≫ θ.hom⟦n⟧' ) ≫ (act (τ c))⟦n⟧'
    refine ((G.commShiftIso n).hom.naturality_assoc (s (τ c)) _).trans ?_
    simp only [Functor.comp_map, Category.assoc]
    rw [← Functor.map_comp, hθ, Functor.map_comp]
  have he : e (f ≫ G.map (σ c)) = act (τ c) ≫ e f := by
    rw [← hswap]
    change i.inv ≫ (f ≫ G.map (σ c)) ≫ b.hom = (i.inv ≫ f ≫ b.hom) ≫ (act (τ c))⟦n⟧'
    rw [Category.assoc, key, Category.assoc, Category.assoc]
  change β (e (f ≫ G.map (σ c))) = τ c • β (e f)
  rw [he, hβ]

end CategoryTheory

end
