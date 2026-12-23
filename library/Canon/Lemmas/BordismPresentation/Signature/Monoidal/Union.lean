/-
Disjoint unions of cells of the signature bordism bicategory are disjoint unions.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClassSum

/-!
# The disjoint unions are disjoint unions

The disjoint union of two objects, of two 1-morphisms and of two 2-morphisms, with the two
summands as inclusions, satisfy the recognition principles of disjoint unions.

## Main results

* `BordismPresentation.Signature.isDisjointUnion_sum`: objects.
* `BordismPresentation.Signature.isDisjointUnion_homSum`: 1-morphisms.
* `BordismPresentation.Signature.isDisjointUnion_twoHomSum`,
  `BordismPresentation.Signature.isDisjointUnion_classSum`: 2-morphisms.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- A disjoint union of manifolds is one, by the inclusions of its summands. -/
theorem isDisjointUnion_sumInclusions {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {A : Type} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
    {B : Type} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I 1 B]
    (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B) :
    BordismB.IsDisjointUnion I oA oB (oA.sum oB) Sum.inl Sum.inr :=
  ⟨⟨Sum.inl_injective, Sum.inr_injective⟩, isCompl_range_inl_range_inr,
    ⟨fun x => isLocalDiffeomorphAt_inl x, Manifold.Orientation.preserves_inl oA oB⟩,
    fun x => isLocalDiffeomorphAt_inr x, Manifold.Orientation.preserves_inr oA oB⟩

variable {A B A' B' : Obj}

/-- The disjoint union of two objects is a disjoint union, by the two summands. -/
theorem isDisjointUnion_sum (A B : Obj) :
    A.IsDisjointUnion B (A.sum B) Sum.inl Sum.inr :=
  ⟨isDisjointUnion_sumInclusions _ _, Sum.inl, Sum.inr, HEq.rfl, HEq.rfl,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- The disjoint union of two 1-morphisms is a disjoint union, by the summands. -/
theorem isDisjointUnion_homSum (f : Hom A B) (g : Hom A' B') :
    f.IsDisjointUnion g (f.sum g) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl
      Sum.inr := by
  refine ⟨⟨isDisjointUnion_sumInclusions _ _, isDisjointUnion_sumInclusions _ _⟩,
    isDisjointUnion_sumInclusions _ _, isDisjointUnion_sumInclusions _ _, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨?_, ?_⟩,
    ?_, ?_⟩
  all_goals
    intro t a c h
    rcases c with c | c
  · exact congrArg (fun b => Sum.inl (f.bordism.inCollar (t, b)))
      (congrArg Prod.snd (A.bounding.injective_outCollar (Sum.inl_injective h)))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg (fun b => Sum.inr (g.bordism.inCollar (t, b)))
      (congrArg Prod.snd (A'.bounding.injective_outCollar (Sum.inr_injective h)))
  · exact congrArg (fun b => Sum.inl (f.bordism.outCollar (t, b)))
      (congrArg Prod.snd (B.bounding.injective_outCollar (Sum.inl_injective h)))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg (fun b => Sum.inr (g.bordism.outCollar (t, b)))
      (congrArg Prod.snd (B'.bounding.injective_outCollar (Sum.inr_injective h)))

variable {f f' : Hom A B} {g g' : Hom A' B'}

/-- The disjoint union of two representatives of 2-morphisms is a disjoint union. -/
theorem isDisjointUnion_twoHomSum (x : TwoHom f f') (y : TwoHom g g') :
    x.IsDisjointUnion y (x.sum y) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl
      Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr := by
  refine ⟨⟨Sum.inl, Sum.inr, isDisjointUnion_homSum f g, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨Sum.inl, Sum.inr, isDisjointUnion_homSum f' g', fun _ _ => rfl, fun _ _ => rfl⟩,
    isDisjointUnion_sumInclusions _ _, ?_, ?_, ?_, ?_, isDisjointUnion_sumInclusions _ _,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  all_goals
    intro v u a c h
    rcases c with c | c
  · exact congrArg (fun b => Sum.inl (x.bordism.inCollar (v, (u, b))))
      (congrArg Prod.snd (A.bounding.injective_outCollar (Sum.inl_injective h)))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg (fun b => Sum.inr (y.bordism.inCollar (v, (u, b))))
      (congrArg Prod.snd (A'.bounding.injective_outCollar (Sum.inr_injective h)))
  · exact congrArg (fun b => Sum.inl (x.bordism.outCollar (v, (u, b))))
      (congrArg Prod.snd (B.bounding.injective_outCollar (Sum.inl_injective h)))
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inl_ne_inr
  · exact congrArg (fun b => Sum.inr (y.bordism.outCollar (v, (u, b))))
      (congrArg Prod.snd (B'.bounding.injective_outCollar (Sum.inr_injective h)))

/-- The disjoint union of two classes is a disjoint union. -/
theorem isDisjointUnion_classSum (η : TwoClass f f') (θ : TwoClass g g') :
    TwoClass.IsDisjointUnion η θ (classSum η θ) Sum.inl Sum.inr Sum.inl Sum.inr Sum.inl Sum.inr
      Sum.inl Sum.inr := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_classSum_eq η θ
  exact ⟨x, y, x.sum y, hx, hy, hxy, _, _, _, _, isDisjointUnion_twoHomSum x y⟩

end BordismPresentation.Signature

end
