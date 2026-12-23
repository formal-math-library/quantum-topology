import Canon.Bridge.Proofs.HigherCat.Morita.DiagramBase
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Sifted
import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedNerve

/-!
# The nerve of the opposite of `Δⁿ` is sifted

The pairs of maps into two objects of `Δⁿ` form a contractible category: such a pair maps to the
pair with a new first place, sent to the first places of the two objects, and so does the pair of
maps out of the point to these first places. So the diagonal of the opposite of `Δⁿ` is homotopy
final, and the nerve `NDelta n` is sifted, with a small set of simplices in each dimension.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.4.

## Main results

* `InfinityCat.isWeakEquivalence_nerve_diag_simplexPi`
* `InfinityCat.isSifted_nDelta`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory
open CartesianMonoidalCategory (lift)
open HigherCat.Bridge (downFunctor)

namespace InfinityCat

/-- The map on the places of `[m + 1]` that sends the first place to the first place and the
others as a given map of `[m]` does. -/
def consFirst {m : ℕ} {a : SimplexCategory} (f : (⦋m⦌ : SimplexCategory) ⟶ a) :
    (⦋m + 1⦌ : SimplexCategory) ⟶ a :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 fun i => f.toOrderHom i, fun x y h => by
    induction x using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ x =>
      induction y using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos x))
      | succ y => exact f.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

variable {n : ℕ}

/-- The shape with one more place in every direction. -/
abbrev consShape (c : Fin n → SimplexCategory) : Fin n → SimplexCategory :=
  fun i => ⦋(c i).len + 1⦌

/-- A map between shapes, extended to the new first places. -/
def consShapeMap {c d : Fin n → SimplexCategory} (v : c ⟶ d) : consShape c ⟶ consShape d :=
  fun i => consFirst (v i ≫ SimplexCategory.δ 0)

/-- The diagonal of the opposite of `Δⁿ` is homotopy final. -/
theorem isWeakEquivalence_nerve_diag_simplexPi
    (l : (Fin n → SimplexCategory)ᵒᵖ × (Fin n → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence (terminal.from
      (nerve (StructuredArrow l (Functor.diag (Fin n → SimplexCategory)ᵒᵖ)))) := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := l
  let Y₀ : Fin n → SimplexCategory := fun _ => ⦋0⦌
  let T : StructuredArrow (op a, op b) (Functor.diag (Fin n → SimplexCategory)ᵒᵖ) :=
    StructuredArrow.mk (Y := op Y₀)
      ((Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (a i) 0,
        Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (b i) 0) :
        (op a, op b) ⟶ (Functor.diag _).obj (op Y₀))
  let G : StructuredArrow (op a, op b) (Functor.diag (Fin n → SimplexCategory)ᵒᵖ) ⥤
      StructuredArrow (op a, op b) (Functor.diag (Fin n → SimplexCategory)ᵒᵖ) :=
    { obj := fun X => StructuredArrow.mk (Y := op (consShape X.right.unop))
        ((Quiver.Hom.op fun i => consFirst (X.hom.1.unop i),
          Quiver.Hom.op fun i => consFirst (X.hom.2.unop i)) :
          (op a, op b) ⟶ (Functor.diag _).obj (op (consShape X.right.unop)))
      map := fun {X Y} f => StructuredArrow.homMk (consShapeMap f.right.unop).op (by
        have h := StructuredArrow.w f
        refine Prod.ext (Quiver.Hom.unop_inj (funext fun i => ?_))
          (Quiver.Hom.unop_inj (funext fun i => ?_)) <;>
        · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
          induction x using Fin.cases with
          | zero => rfl
          | succ x => first
              | exact congrArg (fun g => ((g.1.unop) i).toOrderHom x) h
              | exact congrArg (fun g => ((g.2.unop) i).toOrderHom x) h)
      map_id := fun X => StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
          induction x using Fin.cases with
          | zero => rfl
          | succ x => rfl))))
      map_comp := fun f g => StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
          induction x using Fin.cases with
          | zero => rfl
          | succ x => rfl)))) }
  exact Canon.isWeakEquivalence_terminalFrom_nerve_of_natTrans G T
    { app := fun X => StructuredArrow.homMk
        (Quiver.Hom.op fun i => SimplexCategory.δ 0)
        (Prod.ext (Quiver.Hom.unop_inj (funext fun i =>
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl))))
          (Quiver.Hom.unop_inj (funext fun i =>
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl)))))
      naturality := fun X Y f => StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl)))) }
    { app := fun X => StructuredArrow.homMk
        (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (consShape X.right.unop i) 0)
        (Prod.ext (Quiver.Hom.unop_inj (funext fun i =>
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl))))
          (Quiver.Hom.unop_inj (funext fun i =>
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl)))))
      naturality := fun X Y f => StructuredArrow.ext _ _ (Quiver.Hom.unop_inj (funext fun i =>
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => rfl)))) }

/-- `NDelta n` is the lift of a nerve in the lowest universe. -/
def nDeltaUliftIso (n : ℕ) :
    SSet.uliftFunctor.{u + 1}.obj (SSet.uliftFunctor.{u, 0}.obj
      (nerve (Fin n → SimplexCategory)ᵒᵖ)) ≅ NDelta.{u + 1} n :=
  NatIso.ofComponents fun _ =>
    { hom := ↾fun x => (x.down.down ⋙ (DeltaN.lift.{u + 1} n).op :
        ComposableArrows (DeltaN.{u + 1} n)ᵒᵖ _)
      inv := ↾fun c => ⟨⟨c ⋙ (downFunctor.{u + 1} n).op⟩⟩ }

/-- Siftedness is invariant under isomorphism. -/
theorem IsSifted.of_iso {K K' : SSet.{u}} (e : K ≅ K') (h : IsSifted K) : IsSifted K' := by
  obtain ⟨⟨x⟩, hc⟩ := h
  refine ⟨⟨e.hom.app _ x⟩, ?_⟩
  have hd : lift (𝟙 K') (𝟙 K') = e.symm.hom ≫ lift (𝟙 K) (𝟙 K) ≫ (tensorIso e e).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hd]
  exact (isCofinal_iso_comp_iff e.symm _).2 (hc.comp_iso (tensorIso e e))

/-- The nerve of the opposite of `Δⁿ` is sifted. -/
theorem isSifted_nDelta (n : ℕ) : IsSifted (NDelta.{u + 1} n) :=
  have : Nonempty (Fin n → SimplexCategory)ᵒᵖ := ⟨op fun _ => ⦋0⦌⟩
  .of_iso (nDeltaUliftIso n) (isSifted_uliftFunctor_obj
    (SSet.isSifted_uliftFunctor_nerve.{u} _ isWeakEquivalence_nerve_diag_simplexPi))

/-- The simplices of the nerve of the opposite of `Δⁿ` form small sets. -/
theorem small_nDelta (n : ℕ) (m : SimplexCategoryᵒᵖ) :
    Small.{u} ((NDelta.{u + 1} n).obj m) :=
  have : Small.{u} ((SSet.uliftFunctor.{u + 1}.obj (SSet.uliftFunctor.{u, 0}.obj
      (nerve (Fin n → SimplexCategory)ᵒᵖ))).obj m) :=
    inferInstanceAs (Small.{u} (ULift.{u + 1} (ULift.{u} (ComposableArrows _ m.unop.len))))
  small_map ((nDeltaUliftIso.{u} n).app m).toEquiv.symm

end InfinityCat
