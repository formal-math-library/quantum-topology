import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction

/-!
# Cocones at a terminal object

A diagram in a quasicategory which extends along a final functor to a category with a terminal
object has the value at the terminal object as colimit, through the cocone made of the maps to
the terminal object. Such a colimit is absolute: no property of the quasicategory is used.

## Main definitions and results

* `Canon.terminalCone P ht`: the cylinder of the maps from `P x` to the terminal object.
* `Canon.isColimitCylinder_terminalCone`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

namespace Canon

variable {K E : Type} [SmallCategory K] [SmallCategory E]

/-- The functor on the cylinder on `K` which is `P` at the start and a terminal object at the
end. -/
def terminalCone (P : K ⥤ E) {t : E} (ht : IsTerminal t) : Fin 2 × K ⥤ E :=
  Functor.uncurry.obj (ComposableArrows.mk₁
    ({ app := fun x ↦ ht.from (P.obj x)
       naturality := fun _ _ _ ↦ ht.hom_ext _ _ } : P ⟶ (Functor.const K).obj t))

/-- Cones at a terminal object are natural in the index. -/
theorem prod_comp_terminalCone {K' : Type} [SmallCategory K'] (Φ : K' ⥤ K) (P : K ⥤ E) {t : E}
    (ht : IsTerminal t) :
    (𝟭 (Fin 2)).prod Φ ⋙ terminalCone P ht = terminalCone (Φ ⋙ P) ht := by
  refine CategoryTheory.Functor.hext (fun x ↦ ?_) ?_
  · obtain ⟨i, x⟩ := x
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => rfl

/-- If a diagram extends along a final functor to a category with a terminal object, its colimit
is the value at the terminal object. -/
theorem isColimitCylinder_terminalCone {X : SSet.{u}} [SSet.Quasicategory X] (P : K ⥤ E)
    (hP : ∀ e, IsWeakEquivalence (terminal.from (nerve (StructuredArrow e P)))) {t : E}
    (ht : IsTerminal t) (h : SSet.uliftFunctor.{u, 0}.obj (nerve E) ⟶ X) :
    SSet.IsColimitCylinder
      (nerveCylinder K ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone P ht)) ≫ h)
      (h.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ t⟩) := by
  let z := h.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ t⟩
  have hend : ∀ {K' : Type} [SmallCategory K'] (Q : K' ⥤ E),
      SSet.ι₁ ≫ nerveCylinder K' ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone Q ht)) ≫ h = SSet.const z := by
    intro K' _ Q
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine (app_eq_map_const h _ t (fun i ↦ rfl) fun f ↦ ?_).trans rfl
    exact ht.hom_ext _ _
  let s : Discrete PUnit.{1} ⥤ E := Discrete.functor fun _ ↦ t
  have hs : ∀ e, IsWeakEquivalence (terminal.from (nerve (StructuredArrow e s))) := fun e ↦ by
    let d : StructuredArrow e s := StructuredArrow.mk (Y := (⟨⟨⟩⟩ : Discrete PUnit.{1})) (ht.from e)
    refine isWeakEquivalence_terminalFrom_nerve_of_natTrans ((Functor.const _).obj d) d
      { app := fun x ↦ StructuredArrow.homMk (Discrete.eqToHom (Subsingleton.elim _ _))
          (ht.hom_ext _ _)
        naturality := fun _ _ _ ↦ StructuredArrow.ext _ _ (Subsingleton.elim _ _) } (𝟙 _)
  have hpt : IsWeakEquivalence (terminal.from (nerve (Discrete PUnit.{1}))) :=
    isWeakEquivalence_terminalFrom_nerve_of_natTrans (𝟭 _) ⟨⟨⟩⟩ (𝟙 _)
      { app := fun _ ↦ Discrete.eqToHom (Subsingleton.elim _ _)
        naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  have hconst : nerveCylinder (Discrete PUnit.{1}) ≫
      SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone s ht)) ≫ h = SSet.const z := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    have hsub : ∀ {a b : E}, b = t → ∀ f g : a ⟶ b, f = g := by
      rintro a _ rfl f g
      exact ht.hom_ext f g
    refine (app_eq_map_const h _ t (fun i ↦ ?_) fun {i j} f ↦ ?_).trans rfl
    · show (terminalCone s ht).obj _ = t
      generalize hp : ((((nerveCylinder (Discrete PUnit.{1})).app m) x).down :
        ComposableArrows _ m.unop.len).obj i = p
      obtain ⟨a, b⟩ := p
      match a with
      | 0 => rfl
      | 1 => rfl
    · refine hsub ?_ _ _
      show (terminalCone s ht).obj _ = t
      generalize hp : ((((nerveCylinder (Discrete PUnit.{1})).app m) x).down :
        ComposableArrows _ m.unop.len).obj j = p
      obtain ⟨a, b⟩ := p
      match a with
      | 0 => rfl
      | 1 => rfl
  have key : ∀ {K' : Type} [SmallCategory K'] (Φ : K' ⥤ E),
      (∀ e, IsWeakEquivalence (terminal.from (nerve (StructuredArrow e Φ)))) →
      (SSet.IsColimitCylinder
        (nerveCylinder K' ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone Φ ht)) ≫ h) z ↔
      SSet.IsColimitCylinder
        (nerveCylinder E ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (terminalCone (𝟭 E) ht)) ≫ h)
          z) := by
    intro K' _ Φ hΦ
    have := SSet.IsColimitCylinder.precomp_iff (hend (𝟭 E))
      (SSet.uliftFunctor.{u, 0}.map (nerveMap Φ))
      fun H H' ↦ SSet.coconeSpace_o.isColimitCocone_reindex_final Φ hΦ H H'
    refine Iff.trans (iff_of_eq (congrArg (SSet.IsColimitCylinder · z) ?_)) this
    rw [← Functor.comp_id Φ, ← prod_comp_terminalCone]
    rfl
  refine (key P hP).2 ((key s hs).1 ?_)
  rw [hconst]
  exact isColimitCylinder_const hpt z

end Canon
