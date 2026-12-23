import Canon.Lemmas.ComplementaryLemmas.InducedAction.Edges
import Canon.Lemmas.ComplementaryLemmas.InducedAction.FullPart
import Canon.RepresentationTheory.GeometricLanglands.WeakAction.InducedAction

/-!
# The action on the underlying infinity-category of a module

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  Then `B` acts on
the infinity-category underlying `M`: the families `(b₁, …, bᵢ, m)` without `aⱼ` are left tensored
over `B`.

## Main results

* `ComplementaryLemmas.InducedAction.isLeftTensored_underlying`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace ComplementaryLemmas.InducedAction

/-- A map to the nerve of a category that sends all vertices to an object without further
endomorphisms is constant. -/
theorem eq_const_of_forall_app {C : Type u} [Category.{0} C] {c : C} [Subsingleton (c ⟶ c)]
    {K : SSet.{u}} {g : K ⟶ nerve C} (h : ∀ k : K _⦋0⦌, g.app _ k = nerveEquiv.symm c) :
    g = SSet.const (nerveEquiv.symm c) := by
  have hobj : ∀ (Δ : SimplexCategoryᵒᵖ) (k : K.obj Δ) i, (g.app Δ k).obj i = c := fun Δ k i =>
    (congrArg (fun t : ComposableArrows C 0 => t.obj 0)
      (NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ Δ.unop i).op k).symm).trans
        (congrArg (fun t : ComposableArrows C 0 => t.obj 0) (h _))
  ext Δ k
  refine CategoryTheory.Functor.ext (fun i => hobj Δ k i) fun i j f => ?_
  have : Subsingleton ((g.app Δ k).obj i ⟶ (g.app Δ k).obj j) := by
    rw [hobj, hobj]
    infer_instance
  exact Subsingleton.elim _ _

/-- The fibre over `[0]` is a full part. -/
theorem fibre_eq_fullSubcomplex {X : SSet.{u}} (g : X ⟶ NDelta.{u} 1) :
    fibre g (NDelta.pt fun _ => ⦋0⦌) =
      InfinityCat.fullSubcomplex X {x | g.app _ x = NDelta.pt fun _ => ⦋0⦌} := by
  refine le_antisymm ?_ ?_
  · have h := range_le_fullSubcomplex (P := {x | g.app _ x = NDelta.pt fun _ => ⦋0⦌})
      (fibre g (NDelta.pt fun _ => ⦋0⦌)).ι fun x => (vertex_mem_fibre_iff _ _ _).1 x.2
    exact (Subfunctor.range_ι _).symm.trans_le h
  · have : Subsingleton (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌) ⟶ op (DeltaN.of fun _ => ⦋0⦌)) :=
      ⟨fun a b => Quiver.Hom.unop_inj (funext fun k => Subsingleton.elim _ _)⟩
    have h := range_le_fibre g (NDelta.pt fun _ => ⦋0⦌)
      (InfinityCat.fullSubcomplex X {x | g.app _ x = NDelta.pt fun _ => ⦋0⦌}).ι
        (eq_const_of_forall_app (c := op (DeltaN.of fun _ : Fin 1 => ⦋0⦌)) fun x =>
          (vertex_mem_fullSubcomplex_iff (P := {x | g.app _ x = NDelta.pt fun _ => ⦋0⦌}) _).1 x.2)
    exact (Subfunctor.range_ι _).symm.trans_le h

variable {A B M : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  (c : ActionOnModule q p r)

include c

/-- The action of `B` leaves the length of the family in `A` as it is. -/
theorem isInvertibleEdge_right (e : c.total _⦋1⦌) (he : IsCoCartesianEdge (c.toLeft ≫ q) e) :
    (NDelta.{u} 1).IsInvertibleEdge ((c.toRight ≫ p).app _ e) :=
  have := quasicategory_nDelta_one.{u}
  (isInvertibleEdge_iff_edge _).1 ((c.isInvertibleEdge_toRight e he).map p)

/-- The action of `A` leaves the length of the family in `B` as it is. -/
theorem isInvertibleEdge_left (e : c.total _⦋1⦌) (he : IsCoCartesianEdge (c.toRight ≫ p) e) :
    (NDelta.{u} 1).IsInvertibleEdge ((c.toLeft ≫ q).app _ e) :=
  have := quasicategory_nDelta_one.{u}
  (isInvertibleEdge_iff_edge _).1 ((c.isInvertibleEdge_toLeft e he).map q)

/-- **The action on the underlying infinity-category.**  The families `(b₁, …, bᵢ, m)` are left
tensored over `B`. -/
theorem isLeftTensored_underlying :
    IsLeftTensored q ((tensoredUnderlying p c.toRight).ι ≫ c.toLeft) := by
  have h := isLeftTensored_fullSubcomplex c.isLeftTensored
    (P := {x | (c.toRight ≫ p).app _ x = NDelta.pt fun _ => ⦋0⦌}) fun e he => by
      have h := eq_σ_of_isInvertibleEdge (isInvertibleEdge_right c e he)
      have h' := (congrArg ((NDelta.{u} 1).δ 0) h).trans
        (δ_comp_σ_self_apply (S := NDelta.{u} 1) (n := 0) (i := 0) _)
      rw [← δ_naturality_apply, ← δ_naturality_apply] at h'
      simp only [Set.mem_ofPred_eq, h']
  rw [← fibre_eq_fullSubcomplex] at h
  exact h

end ComplementaryLemmas.InducedAction
