import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion

/-!
# Weak equivalences between unions of path components

A component inclusion is a retract: send the other path components to one vertex. So a weak
equivalence of simplicial sets restricts to a weak equivalence between a union of path components
and its preimage, without any Kan condition.
-/

open CategoryTheory Simplicial Opposite HigherCat

universe u

namespace CobordismLow.DualLink.IsComponentInclusion

variable {A X : SSet.{u}} {i : A ⟶ X}

/-- A structure map of the target of a component inclusion preserves and reflects the image. -/
theorem map_mem_range_iff (hi : IsComponentInclusion i) {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l')
    (s : X.obj l) : X.map θ s ∈ Set.range (i.app l') ↔ s ∈ Set.range (i.app l) := by
  constructor
  · rintro ⟨a, ha⟩
    induction l using Opposite.rec with | _ l
    induction l using SimplexCategory.rec with | _ m
    let v : ⦋0⦌ ⟶ l'.unop := SimplexCategory.const ⦋0⦌ l'.unop 0
    refine hi.mem_range s (v ≫ θ.unop) ⟨A.map v.op a, ?_⟩
    rw [NatTrans.naturality_apply, ha, ← Functor.map_comp_apply]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨A.map θ a, NatTrans.naturality_apply _ _ _⟩

open Classical in
/-- A component inclusion has a retraction that sends everything outside its image to a given
vertex. -/
theorem exists_retraction (hi : IsComponentInclusion i) (a : A _⦋0⦌) :
    ∃ r : X ⟶ A, i ≫ r = 𝟙 A ∧ ∀ l (s : X.obj l), s ∉ Set.range (i.app l) →
      r.app l s = (SSet.const a : X ⟶ A).app l s := by
  let r (l : SimplexCategoryᵒᵖ) (s : X.obj l) : A.obj l :=
    if h : s ∈ Set.range (i.app l) then h.choose else (SSet.const a : X ⟶ A).app l s
  have hr {l : SimplexCategoryᵒᵖ} (b : A.obj l) : r l (i.app l b) = b :=
    (dif_pos (Set.mem_range_self b)).trans (hi.injective l (Set.mem_range_self b).choose_spec)
  have hr' {l : SimplexCategoryᵒᵖ} {s : X.obj l} (hs : s ∉ Set.range (i.app l)) :
      r l s = (SSet.const a : X ⟶ A).app l s := dif_neg hs
  refine ⟨{ app := fun l => ↾(r l), naturality := fun l l' θ => ?_ }, ?_, fun l s => hr'⟩
  · ext s
    change r l' (X.map θ s) = A.map θ (r l s)
    by_cases hs : s ∈ Set.range (i.app l)
    · obtain ⟨b, rfl⟩ := hs
      rw [hr, ← NatTrans.naturality_apply, hr]
    · rw [hr' hs, hr' (mt (hi.map_mem_range_iff θ s).1 hs), NatTrans.naturality_apply]
  · ext l b
    exact hr b

/-- A weak equivalence restricts to a weak equivalence between a union of path components of its
target and the preimage of this union. -/
theorem isWeakEquivalence_restrict {Y B : SSet.{u}} {j : B ⟶ Y} {f : X ⟶ Y} {f' : A ⟶ B}
    (hi : IsComponentInclusion i) (hj : IsComponentInclusion j) (e : f' ≫ j = i ≫ f)
    (hcart : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x ∈ Set.range (j.app (op ⦋0⦌)) →
      x ∈ Set.range (i.app (op ⦋0⦌)))
    (a : A _⦋0⦌) (hf : IsWeakEquivalence f) : IsWeakEquivalence f' := by
  obtain ⟨r, hir, hr⟩ := hi.exists_retraction a
  obtain ⟨t, hjt, ht⟩ := hj.exists_retraction (f'.app (op ⦋0⦌) a)
  refine .of_retractArrow (f := f') (f' := f)
    { i := Arrow.homMk i j e.symm
      r := Arrow.homMk r t ?_
      retract := ?_ } hf
  · ext l s
    change f'.app l (r.app l s) = t.app l (f.app l s)
    have hfi (b : A.obj l) : f.app l (i.app l b) = j.app l (f'.app l b) :=
      (congrArg (fun φ : A ⟶ Y => φ.app l b) e).symm
    have htj (b : B.obj l) : t.app l (j.app l b) = b :=
      congrArg (fun φ : B ⟶ B => φ.app l b) hjt
    by_cases hs : s ∈ Set.range (i.app l)
    · obtain ⟨b, rfl⟩ := hs
      rw [hfi, htj]
      exact congrArg (f'.app l) (congrArg (fun φ : A ⟶ A => φ.app l b) hir)
    · let v : l ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ l.unop 0).op
      have hfs : f.app l s ∉ Set.range (j.app l) := fun h => hs <| (hi.map_mem_range_iff v s).1 <|
        hcart _ <| by rwa [NatTrans.naturality_apply, hj.map_mem_range_iff]
      rw [hr l s hs, ht l _ hfs]
      exact congrArg (fun φ : X ⟶ B => φ.app l s) (SSet.const_comp a f')
  · exact Arrow.hom_ext _ _ hir hjt

end CobordismLow.DualLink.IsComponentInclusion
