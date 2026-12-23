/-
The disjoint union of 2-morphisms of the signature bordism bicategory.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassSum
import Canon.Lemmas.Bordism.SignatureTwoHomSum
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumSignature
import Canon.Lemmas.BordismPresentation.Signature.Relation

/-!
# Disjoint unions of classes

The signature of a part of a disjoint union of representatives is the sum over the two
summands, so, where signatures determine the classes, the disjoint union of representatives
gives a disjoint union of classes.

## Main definitions

* `BordismPresentation.Signature.classSum`: the disjoint union of two classes.

## Main results

* `BordismPresentation.Signature.IsRelated.sum`, `BordismPresentation.Signature.classSum_mk`.
* `BordismPresentation.Signature.bordismClass_classSum`,
  `BordismPresentation.Signature.hasZeroSignature_classSum`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B A' B' : Obj} {f f' : Hom A B} {g g' : Hom A' B'}

/-- Disjoint unions of related representatives are related. -/
theorem IsRelated.sum {x x' : TwoHom f f'} {y y' : TwoHom g g'} (hx : IsRelated x x')
    (hy : IsRelated y y') : IsRelated (x.sum y) (x'.sum y') := by
  obtain ⟨ψ, ⟨hψ, ε, hε, hs, ht, hi, ho⟩, hsig⟩ := hx
  obtain ⟨φ, ⟨hφ, ε', hε', hs', ht', hi', ho'⟩, hsig'⟩ := hy
  have he : ∀ {r : ℝ}, r < min ε ε' → r < ε ∧ r < ε' := fun hr => lt_min_iff.1 hr
  refine ⟨Diffeomorph.sumCongr ψ φ, ⟨Manifold.Orientation.Preserves.sumMap hψ hφ, min ε ε',
    lt_min hε hε', ?_, ?_, fun q hq => ?_, fun q hq => ?_⟩, fun U U' hU hU' hUU' s => ?_⟩
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (hs (t, p) (he hp).1)
    · exact congrArg Sum.inr (hs' (t, p) (he hp).2)
  · rintro ⟨t, p | p⟩ hp
    · exact congrArg Sum.inl (ht (t, p) (he hp).1)
    · exact congrArg Sum.inr (ht' (t, p) (he hp).2)
  · show Diffeomorph.sumCongr ψ φ (Manifold.sumCollar x.bordism.inCollar y.bordism.inCollar
      (q.1, cylinderSumDiffeomorph A.manifold A'.manifold q.2)) =
      Manifold.sumCollar x'.bordism.inCollar y'.bordism.inCollar
        (q.1, cylinderSumDiffeomorph A.manifold A'.manifold q.2)
    rcases cylinderSumDiffeomorph A.manifold A'.manifold q.2 with c | c
    · exact congrArg Sum.inl (hi (q.1, c) (he hq).1)
    · exact congrArg Sum.inr (hi' (q.1, c) (he hq).2)
  · show Diffeomorph.sumCongr ψ φ (Manifold.sumCollar x.bordism.outCollar y.bordism.outCollar
      (q.1, cylinderSumDiffeomorph B.manifold B'.manifold q.2)) =
      Manifold.sumCollar x'.bordism.outCollar y'.bordism.outCollar
        (q.1, cylinderSumDiffeomorph B.manifold B'.manifold q.2)
    rcases cylinderSumDiffeomorph B.manifold B'.manifold q.2 with c | c
    · exact congrArg Sum.inl (ho (q.1, c) (he hq).1)
    · exact congrArg Sum.inr (ho' (q.1, c) (he hq).2)
  · obtain ⟨U₁, U₂, ⟨hc₁, hc₂⟩, e₁, e₂⟩ :=
      Bounding.exists_sum_parts (W := x.bounding) (W' := y.bounding) hU
    obtain ⟨U₁', U₂', ⟨hc₁', hc₂'⟩, e₁', e₂'⟩ :=
      Bounding.exists_sum_parts (W := x'.bounding) (W' := y'.bounding) hU'
    have h₁ := hsig U₁ U₁' hc₁ hc₁' fun p =>
      ((e₁ _).trans (hUU' (Sum.inl p))).trans (e₁' _).symm
    have h₂ := hsig' U₂ U₂' hc₂ hc₂' fun p =>
      ((e₂ _).trans (hUU' (Sum.inr p))).trans (e₂' _).symm
    exact (Bounding.isSignature_sum_iff finrank_closedModel hU e₁ e₂ s).trans
      ((exists₂_congr fun s₁ s₂ => and_congr_right' (and_congr (h₁ s₁) (h₂ s₂))).trans
        (Bounding.isSignature_sum_iff finrank_closedModel hU' e₁' e₂' s).symm)

/-- The disjoint union of two classes: the class of the disjoint union of representatives. -/
def classSum (η : TwoClass f f') (θ : TwoClass g g') : TwoClass (f.sum g) (f'.sum g') :=
  TwoClass.mk ((Quot.out η).sum (Quot.out θ))

/-- The disjoint union of the classes of two representatives is the class of their disjoint
union. -/
theorem classSum_mk (hdet : WeightsDetermine (A.sum A') (B.sum B')) (x : TwoHom f f')
    (y : TwoHom g g') :
    classSum (TwoClass.mk x) (TwoClass.mk y) = TwoClass.mk (x.sum y) :=
  ((isRelated_of_mk_eq_mk (Quot.out_eq _)).sum (isRelated_of_mk_eq_mk (Quot.out_eq _))).mk_eq_mk
    hdet

/-- The disjoint union of classes lies over the disjoint union of classes of bordisms. -/
theorem bordismClass_classSum (η : TwoClass f f') (θ : TwoClass g g') :
    (classSum η θ).bordismClass = TwoBordism.Class.sum η.bordismClass θ.bordismClass := by
  conv_rhs => rw [← Quot.out_eq η, ← Quot.out_eq θ]
  exact (TwoBordism.Class.sum_mk _ _).symm

/-- A disjoint union of classes has a representative which is the disjoint union of
representatives. -/
theorem exists_classSum_eq (η : TwoClass f f') (θ : TwoClass g g') :
    ∃ (x : TwoHom f f') (y : TwoHom g g'),
      TwoClass.mk x = η ∧ TwoClass.mk y = θ ∧ TwoClass.mk (x.sum y) = classSum η θ :=
  ⟨_, _, Quot.out_eq η, Quot.out_eq θ, rfl⟩

/-- A disjoint union of classes of signature weight zero has signature weight zero. -/
theorem hasZeroSignature_classSum {η : TwoClass f f'} {θ : TwoClass g g'}
    (hη : η.HasZeroSignature) (hθ : θ.HasZeroSignature) :
    (classSum η θ).HasZeroSignature := by
  obtain ⟨x, hx, hx0⟩ := hη
  obtain ⟨y, hy, hy0⟩ := hθ
  refine ⟨(Quot.out η).sum (Quot.out θ), rfl, fun U hU => ?_⟩
  obtain ⟨U₁, U₂, ⟨hc₁, hc₂⟩, e₁, e₂⟩ :=
    Bounding.exists_sum_parts (W := (Quot.out η).bounding) (W' := (Quot.out θ).bounding) hU
  exact (Bounding.isSignature_sum_iff finrank_closedModel hU e₁ e₂ 0).2
    ⟨0, 0, (add_zero 0).symm,
      (TwoClass.hasZeroSignature_mk_iff _).1 ⟨x, hx.trans (Quot.out_eq η).symm, hx0⟩ _ hc₁,
      (TwoClass.hasZeroSignature_mk_iff _).1 ⟨y, hy.trans (Quot.out_eq θ).symm, hy0⟩ _ hc₂⟩

end BordismPresentation.Signature

end
