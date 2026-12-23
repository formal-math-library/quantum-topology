/-
The tight morphisms of the signature bordism bicategory: diffeomorphisms of objects.
-/
import Canon.Lemmas.Bordism.Oriented.SumCores
import Canon.Lemmas.Bordism.Oriented.TightSum
import Canon.Lemmas.Bordism.Oriented.TwoSideRelabel
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.Bordism.SignatureEmpty
import Canon.Bordism.SignatureBicategory

/-!
# Diffeomorphisms of objects

A diffeomorphism of objects is a diffeomorphism of the 1-manifolds and one of the bounding
surfaces over it.  They compose, have disjoint unions, and contain the regrouping, the removal of
an empty summand and the exchange of two summands, which match the summands.

## Main definitions

* `BordismPresentation.Signature.TightMap A B`, with `refl`, `symm`, `trans`, `sum`.
* `TightMap.sumAssoc`, `emptySum`, `sumEmpty`, `sumComm`.

## Main results

* `TightMap.isSummandMatch_sumAssoc`, `TightMap.isSummandSwap_sumComm` and their inverses,
  `TightMap.emptySum_inr`, `TightMap.sumEmpty_inl`.
-/

open scoped Manifold ContDiff
open Set Function
open BordismB.ClosedOrientedManifold (empty OrientedDiffeo)

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- A diffeomorphism of objects: one of the 1-manifolds, and one of the bounding surfaces which
lies over it near the boundary. -/
structure TightMap (A B : Obj) : Type where
  /-- The diffeomorphism of the 1-manifolds. -/
  under : OrientedDiffeo A.manifold B.manifold
  /-- The diffeomorphism of the bounding surfaces. -/
  bound : A.bounding.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ B.bounding.carrier
  isOver : BordismB.IsOver (Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞) under.1 bound

namespace TightMap

variable {A A' A'' B B' B'' C : Obj}

/-- Diffeomorphisms of objects with the same maps are equal. -/
theorem ext {φ ψ : TightMap A B} (h : ∀ p, φ.bound p = ψ.bound p) : φ = ψ := by
  revert h
  obtain ⟨⟨u, hu⟩, b, hb, ε, hε, -, hb'⟩ := φ
  obtain ⟨⟨v, hv⟩, c, hc, ε', hε', -, hc'⟩ := ψ
  intro h
  obtain rfl : b = c := Diffeomorph.ext h
  obtain rfl : u = v := Diffeomorph.ext fun y => by
    have h0 : (Manifold.halfLineMk 0).1 0 < min ε ε' :=
      ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt (lt_min hε hε')
    have e := (hb' (Manifold.halfLineMk 0, y) (h0.trans_le (min_le_left _ _))).symm.trans
      (hc' (Manifold.halfLineMk 0, y) (h0.trans_le (min_le_right _ _)))
    exact congrArg Prod.snd (B.bounding.injective_outCollar e)
  rfl

/-- The identity. -/
def refl (A : Obj) : TightMap A A where
  under := OrientedDiffeo.refl A.manifold
  bound := Diffeomorph.refl _ _ _
  isOver := ⟨Manifold.Orientation.preserves_diffeomorph_refl _, 1, one_pos, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- The composite, first `φ`. -/
def trans (φ : TightMap A B) (ψ : TightMap B C) : TightMap A C where
  under := OrientedDiffeo.comp φ.under ψ.under
  bound := φ.bound.trans ψ.bound
  isOver := by
    obtain ⟨hφ, ε, hε, -, hφ'⟩ := φ.isOver
    obtain ⟨hψ, ε', hε', -, hψ'⟩ := ψ.isOver
    refine ⟨hφ.diffeomorph_trans hψ, min ε ε', lt_min hε hε', fun q _ => isEmptyElim q.2,
      fun q hq => ?_⟩
    exact (congrArg ψ.bound (hφ' q (hq.trans_le (min_le_left _ _)))).trans
      (hψ' (q.1, φ.under.1 q.2) (hq.trans_le (min_le_right _ _)))

/-- The inverse. -/
def symm (φ : TightMap A B) : TightMap B A where
  under := φ.under.symm
  bound := φ.bound.symm
  isOver := by
    obtain ⟨hφ, ε, hε, -, hφ'⟩ := φ.isOver
    refine ⟨hφ.diffeomorph_symm, ε, hε, fun q _ => isEmptyElim q.2, fun q hq => ?_⟩
    refine (φ.bound.symm_apply_eq).2 ?_
    refine Eq.trans ?_ (hφ' (q.1, φ.under.1.symm q.2) hq).symm
    exact congrArg (fun y => B.bounding.outCollar (q.1, y)) (φ.under.1.apply_symm_apply q.2).symm

theorem refl_trans (φ : TightMap A B) : (refl A).trans φ = φ :=
  ext fun _ => rfl

theorem trans_refl (φ : TightMap A B) : φ.trans (refl B) = φ :=
  ext fun _ => rfl

theorem trans_assoc {D : Obj} (φ : TightMap A B) (ψ : TightMap B C) (χ : TightMap C D) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) :=
  ext fun _ => rfl

theorem trans_symm (φ : TightMap A B) : φ.trans φ.symm = refl A :=
  ext φ.bound.symm_apply_apply

theorem symm_trans (φ : TightMap A B) : φ.symm.trans φ = refl B :=
  ext φ.bound.apply_symm_apply

/-- The disjoint union. -/
def sum (φ : TightMap A A') (ψ : TightMap B B') : TightMap (A.sum B) (A'.sum B') where
  under := Oriented.CobBicat.Tight.sum (X := A.manifold) (X' := A'.manifold)
    (Y := B.manifold) (Y' := B'.manifold) φ.under ψ.under
  bound := Diffeomorph.sumCongr φ.bound ψ.bound
  isOver := by
    obtain ⟨hφ, ε, hε, -, hφ'⟩ := φ.isOver
    obtain ⟨hψ, ε', hε', -, hψ'⟩ := ψ.isOver
    refine ⟨Manifold.Orientation.Preserves.sumMap hφ hψ, min ε ε', lt_min hε hε',
      fun q _ => isEmptyElim q.2, ?_⟩
    rintro ⟨t, y | y⟩ hq
    · exact congrArg Sum.inl (hφ' (t, y) (hq.trans_le (min_le_left _ _)))
    · exact congrArg Sum.inr (hψ' (t, y) (hq.trans_le (min_le_right _ _)))

theorem sum_refl (A B : Obj) : (refl A).sum (refl B) = refl (A.sum B) :=
  ext fun x => by rcases x with x | x <;> rfl

theorem sum_trans (φ : TightMap A A') (φ' : TightMap A' A'') (ψ : TightMap B B')
    (ψ' : TightMap B' B'') :
    (φ.trans φ').sum (ψ.trans ψ') = (φ.sum ψ).trans (φ'.sum ψ') :=
  ext fun x => by rcases x with x | x <;> rfl

/-- The regrouping `(A ⊔ B) ⊔ C → A ⊔ (B ⊔ C)`. -/
def sumAssoc (A B C : Obj) : TightMap ((A.sum B).sum C) (A.sum (B.sum C)) where
  under := Oriented.CobBicat.Tight.sumAssoc A.manifold B.manifold C.manifold
  bound := BordismB.sumAssocBordism A.bounding B.bounding C.bounding
  isOver := ⟨BordismB.preserves_sumAssocBordism _ _ _, 1, one_pos, fun q _ => isEmptyElim q.2,
    fun ⟨_, x⟩ _ => by rcases x with (x | x) | x <;> rfl⟩

/-- The exchange `A ⊔ B → B ⊔ A`. -/
def sumComm (A B : Obj) : TightMap (A.sum B) (B.sum A) where
  under := Oriented.CobBicat.Tight.sumComm A.manifold B.manifold
  bound := BordismB.sumCommBordism A.bounding B.bounding
  isOver := ⟨BordismB.preserves_sumCommBordism _ _, 1, one_pos, fun q _ => isEmptyElim q.2,
    fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩

/-- The bounding surface of the empty object has no points. -/
theorem isEmpty_bounding_empty : IsEmpty Obj.empty.bounding.carrier :=
  ⟨fun p => isEmptyElim (α := Obj.empty.manifold.carrier) (Obj.empty.componentwise.1 p).choose⟩

/-- The removal of an empty summand on the left, `∅ ⊔ A → A`. -/
def emptySum (A : Obj) : TightMap (Obj.empty.sum A) A where
  under := Oriented.CobBicat.Tight.emptySum A.manifold
  bound :=
    haveI := isEmpty_bounding_empty
    Diffeomorph.emptySum (𝓡∂ (1 + 1)) A.bounding.carrier Obj.empty.bounding.carrier ∞
  isOver := by
    have := isEmpty_bounding_empty
    refine ⟨Manifold.Orientation.preserves_emptySum A.bounding.orientation
      Obj.empty.bounding.orientation, 1, one_pos, fun q _ => isEmptyElim q.2, ?_⟩
    rintro ⟨t, y | y⟩ -
    · exact isEmptyElim (α := Obj.empty.manifold.carrier) y
    · rfl

/-- The removal of an empty summand on the right, `A ⊔ ∅ → A`. -/
def sumEmpty (A : Obj) : TightMap (A.sum Obj.empty) A where
  under := Oriented.CobBicat.Tight.sumEmpty A.manifold
  bound :=
    haveI := isEmpty_bounding_empty
    Diffeomorph.sumEmpty (𝓡∂ (1 + 1)) A.bounding.carrier ∞
  isOver := by
    have := isEmpty_bounding_empty
    refine ⟨Manifold.Orientation.preserves_sumEmpty A.bounding.orientation
      Obj.empty.bounding.orientation, 1, one_pos, fun q _ => isEmptyElim q.2, ?_⟩
    rintro ⟨t, y | y⟩ -
    · rfl
    · exact isEmptyElim (α := Obj.empty.manifold.carrier) y

/-- The regrouping matches the three summands. -/
theorem isSummandMatch_sumAssoc (A B C : Obj) :
    IsSummandMatch (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) Sum.inr Sum.inl (Sum.inr ∘ Sum.inl)
      (Sum.inr ∘ Sum.inr) (sumAssoc A B C).bound :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The regrouping back matches the three summands. -/
theorem isSummandMatch_sumAssoc_symm (A B C : Obj) :
    IsSummandMatch Sum.inl (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
      (Sum.inl ∘ Sum.inr) Sum.inr (sumAssoc A B C).symm.bound :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The exchange exchanges the summands. -/
theorem isSummandSwap_sumComm (A B : Obj) :
    IsSummandSwap Sum.inl Sum.inr Sum.inl Sum.inr (sumComm A B).bound :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The exchange back exchanges the summands. -/
theorem isSummandSwap_sumComm_symm (A B : Obj) :
    IsSummandSwap Sum.inl Sum.inr Sum.inl Sum.inr (sumComm A B).symm.bound :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- The removal of an empty summand on the left is the identity on the other one. -/
theorem emptySum_inr (A : Obj) (p : A.bounding.carrier) :
    (emptySum A).bound (Sum.inr p) = p :=
  rfl

/-- The removal of an empty summand on the right is the identity on the other one. -/
theorem sumEmpty_inl (A : Obj) (p : A.bounding.carrier) :
    (sumEmpty A).bound (Sum.inl p) = p :=
  rfl

end TightMap

end BordismPresentation.Signature

end
