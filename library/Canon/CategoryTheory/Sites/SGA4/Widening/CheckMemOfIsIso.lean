import Canon.CategoryTheory.Sites.SGA4.Family

namespace CategoryTheory

namespace IsFamilyPretopology

/-- For a system `T` of indexed covering families satisfying Milne's axioms (a)-(c), an
isomorphism `f : W ⟶ U`, indexed by any one-element type `ι`, is a covering of `U`. The square
with `f` on two sides and the identity of `U` on the other two is a pullback square, so the
family is a base change of the identity of `U`, which covers by axiom (c).
Original citation: Poonen, Rational Points on Varieties, §6.2.
See more: Stacks Project, Tag 00VH (1). -/
theorem mem_of_isIso.{w, v, u} {C : Type u} [Category.{v} C]
    {T : ∀ U : C, Set (CoveringFamily.{w} U)} (hT : IsFamilyPretopology T) {U W : C}
    (f : W ⟶ U) [IsIso f] (ι : Type w) [Unique ι] :
    (⟨ι, fun _ => W, fun _ => f⟩ : CoveringFamily.{w} U) ∈ T U :=
  hT.pullback_mem ⟨ι, fun _ => U, fun _ => 𝟙 U⟩ (hT.id_mem U ι) (𝟙 U) (fun _ => W) (fun _ => f)
    fun _ => ⟨f, IsPullback.of_horiz_isIso ⟨rfl⟩⟩

end IsFamilyPretopology

end CategoryTheory
