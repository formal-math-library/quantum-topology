import Canon.Jacobi.LinearLabels
import Canon.Lemmas.Jacobi.LabelSum
import Canon.Lemmas.Jacobi.FreeStrut
import Canon.Lemmas.Jacobi.LegCount

/-!
# Tests for legs labelled by linear combinations of variables

The element denoted by a diagram with combinations on its free legs is the diagram itself for
ordinary labels, is additive and homogeneous in the combination of each leg, and is the sum over
all choices of variables when all coefficients are `1`. On the strut the coefficients of the
struts with given colours are computed, the legs on the skeleton stay where they are, and the
expansion of `x + y` on both legs is not the sum of the expansions of `x` and of `y`.
-/

noncomputable section

namespace Jacobi

namespace LinearLabelsTest

open TangleSpace TangleDiagram SmallDiagram Finsupp

section general

variable {X Y : Type} (k : Type*) [CommRing k] (κ : X → SiteKind) [DecidableEq Y]
  (D : TangleDiagram (X ⊕ Unit))

/-- Labels with one term each: the product of the coefficients times the labelled diagram. -/
theorem ofLabelled_single (y : D.FreeLeg → Y) (a : D.FreeLeg → k) :
    ofLabelled k κ D (fun ℓ => single (y ℓ) (a ℓ)) = (∏ ℓ, a ℓ) • of k _ (D.withLabels y) :=
  LabelSum.sum_single y a _

/-- Ordinary labels: the labelled diagram itself. -/
theorem ofLabelled_single_one (y : D.FreeLeg → Y) :
    ofLabelled k κ D (fun ℓ => single (y ℓ) 1) = of k _ (D.withLabels y) := by
  rw [ofLabelled_single, Finset.prod_const_one, one_smul]

/-- The element is additive in the combination of each leg. -/
theorem ofLabelled_update_add (c : D.FreeLeg → Y →₀ k) (ℓ₀ : D.FreeLeg) (u v : Y →₀ k) :
    ofLabelled k κ D (Function.update c ℓ₀ (u + v))
      = ofLabelled k κ D (Function.update c ℓ₀ u) + ofLabelled k κ D (Function.update c ℓ₀ v) :=
  LabelSum.sum_update_add c ℓ₀ u v _

/-- The element is homogeneous in the combination of each leg. -/
theorem ofLabelled_update_smul (c : D.FreeLeg → Y →₀ k) (ℓ₀ : D.FreeLeg) (a : k) (u : Y →₀ k) :
    ofLabelled k κ D (Function.update c ℓ₀ (a • u)) = a • ofLabelled k κ D (Function.update c ℓ₀ u) :=
  LabelSum.sum_update_smul c ℓ₀ a u _

/-- A leg labelled by the zero combination: the element is zero. -/
theorem ofLabelled_update_zero (c : D.FreeLeg → Y →₀ k) (ℓ₀ : D.FreeLeg) :
    ofLabelled k κ D (Function.update c ℓ₀ 0) = 0 := by
  have h := ofLabelled_update_smul k κ D c ℓ₀ 0 0
  rwa [zero_smul, zero_smul] at h

/-- All coefficients `1`: the sum over all ways of choosing one variable from the combination
of each leg. -/
theorem ofLabelled_sum_single_one (s : D.FreeLeg → Finset Y) :
    ofLabelled k κ D (fun ℓ => ∑ y ∈ s ℓ, single y 1)
      = ∑ i ∈ Fintype.piFinset s, of k _ (D.withLabels i) := by
  have hs : ∀ ℓ, (∑ y ∈ s ℓ, single y (1 : k)).support ⊆ s ℓ := fun ℓ =>
    Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.mpr fun y hy =>
        Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hy))
  unfold ofLabelled
  rw [LabelSum.sum_eq_of_subset _ _ s hs]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : ∀ ℓ, (∑ y ∈ s ℓ, single y (1 : k)) (i ℓ) = 1 := fun ℓ => by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (i ℓ) (fun y _ hy => single_eq_of_ne' hy)
      (fun h => absurd (Fintype.mem_piFinset.mp hi ℓ) h), single_eq_same]
  rw [Finset.prod_congr rfl fun ℓ _ => h1 ℓ, Finset.prod_const_one, one_smul]

/-- The combination `x₁ + ⋯ + xₙ` of all the variables on every free leg: the sum over all ways
of giving each free leg one of the variables, as for the map `Δ^x_{x₁ … xₙ}`. -/
theorem ofLabelled_sum_univ [Fintype Y] :
    ofLabelled k κ D (fun _ => ∑ y, single y 1) = ∑ i : D.FreeLeg → Y, of k _ (D.withLabels i) := by
  rw [ofLabelled_sum_single_one k κ D fun _ => Finset.univ, Fintype.piFinset_univ]

/-- The labelled diagram has the legs of `D` on the skeleton. -/
theorem withLabels_legs_inl (i : D.FreeLeg → Y) (x : X) :
    (D.withLabels i).legs (Sum.inl x) = D.legs (Sum.inl x) :=
  rfl

/-- The legs of the labelled diagram of colour `y` are the free legs that carry `y`. -/
theorem mem_withLabels_legs_inr (i : D.FreeLeg → Y) (y : Y) (ℓ : D.L) :
    ℓ ∈ (D.withLabels i).legs (Sum.inr y) ↔ ∃ h : ℓ ∈ D.legs (Sum.inr ()), i ⟨ℓ, h⟩ = y := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a.2, by simpa using (List.mem_filter.mp ha).2⟩
  · rintro ⟨h, rfl⟩
    exact List.mem_map.mpr ⟨⟨ℓ, h⟩, List.mem_filter.mpr ⟨List.mem_attach _ _, by simp⟩, rfl⟩

/-- Labelling the free legs keeps the degree. -/
theorem withLabels_degree (i : D.FreeLeg → Y) : (D.withLabels i).degree = D.degree :=
  rfl

end general

section strut

/-- The kinds of the sites for the free strut with two variables: no skeleton. -/
abbrev strutKinds : Empty ⊕ Bool → SiteKind :=
  Sum.elim (fun _ => SiteKind.interval) fun _ => SiteKind.asterisk

/-- The element denoted by the strut whose legs `0` and `1` carry the combinations `c₀` and
`c₁` of two variables. -/
abbrev strutOf (c₀ c₁ : Bool →₀ ℚ) : TangleSpace ℚ strutKinds :=
  ofLabelled ℚ (fun _ : Empty => SiteKind.interval) (freeStrut Empty)
    fun ℓ => ![c₀, c₁] (freeStrutLegEquiv Empty ℓ)

/-- The functional that reads the coefficient of the strut with one leg of each colour. -/
abbrev mixed : TangleSpace ℚ strutKinds →ₗ[ℚ] ℚ :=
  legCount ℚ strutKinds fun n => if n (Sum.inr true) = 1 then 1 else 0

/-- The product of the coefficients selected on the two legs of the strut. -/
theorem prod_freeStrut (c₀ c₁ : Bool →₀ ℚ) (b : Fin 2 → Bool) :
    ∏ ℓ : (freeStrut Empty).FreeLeg,
        ![c₀, c₁] (freeStrutLegEquiv Empty ℓ) (b (freeStrutLegEquiv Empty ℓ))
      = c₀ (b 0) * c₁ (b 1) :=
  (Fintype.prod_equiv (freeStrutLegEquiv Empty) _ (fun m => ![c₀, c₁] m (b m)) fun _ => rfl).trans
    (Fin.prod_univ_two _)

/-- The coefficient of the strut with one leg of each colour in the expansion of the strut whose
legs carry the combinations `c₀` and `c₁`: the two mixed products. -/
theorem mixed_strutOf (c₀ c₁ : Bool →₀ ℚ) :
    mixed (strutOf c₀ c₁) = c₀ true * c₁ false + c₀ false * c₁ true := by
  unfold strutOf ofLabelled
  rw [LabelSum.sum_eq_univ, map_sum, LabelSum.sum_two_bool (freeStrutLegEquiv Empty)]
  simp only [map_smul, legCount_of, smul_eq_mul]
  rw [prod_freeStrut, prod_freeStrut, prod_freeStrut, prod_freeStrut]
  have hV : ∀ i : (freeStrut Empty).FreeLeg → Bool,
      Fintype.card ((freeStrut Empty).withLabels i).V = 0 := fun i => rfl
  simp only [hV, if_true]
  have h1 : ((freeStrut Empty).withLabels fun ℓ =>
      ![true, true] (freeStrutLegEquiv Empty ℓ)).numLegs (Sum.inr true) = 2 := by decide
  have h2 : ((freeStrut Empty).withLabels fun ℓ =>
      ![true, false] (freeStrutLegEquiv Empty ℓ)).numLegs (Sum.inr true) = 1 := by decide
  have h3 : ((freeStrut Empty).withLabels fun ℓ =>
      ![false, true] (freeStrutLegEquiv Empty ℓ)).numLegs (Sum.inr true) = 1 := by decide
  have h4 : ((freeStrut Empty).withLabels fun ℓ =>
      ![false, false] (freeStrutLegEquiv Empty ℓ)).numLegs (Sum.inr true) = 0 := by decide
  rw [h1, h2, h3, h4]
  simp

/-- The strut with legs labelled `2x + 3y` and `5x + 7y`: the strut with one leg of each colour
has the coefficient `2 · 7 + 3 · 5`. -/
theorem mixed_strutOf_eq :
    mixed (strutOf (single true 2 + single false 3) (single true 5 + single false 7)) = 29 := by
  rw [mixed_strutOf]
  simp
  norm_num

/-- The sum of all the coefficients in the expansion of the strut whose legs carry the
combinations `c₀` and `c₁`: the product of the sums of their coefficients. -/
theorem vertexFree_ofLabelled_freeStrut (c₀ c₁ : Bool →₀ ℚ) :
    vertexFree ℚ (Sum.elim (fun _ : Empty => SiteKind.interval) fun _ : Bool => SiteKind.asterisk)
        2 (ofLabelled ℚ (fun _ : Empty => SiteKind.interval) (freeStrut Empty)
          fun ℓ => ![c₀, c₁] (freeStrutLegEquiv Empty ℓ))
      = (c₀ true + c₀ false) * (c₁ true + c₁ false) := by
  unfold ofLabelled
  rw [LabelSum.sum_eq_univ, map_sum, LabelSum.sum_two_bool (freeStrutLegEquiv Empty)]
  simp only [map_smul, vertexFree_of, smul_eq_mul]
  rw [prod_freeStrut, prod_freeStrut, prod_freeStrut, prod_freeStrut]
  have hV : ∀ i : (freeStrut Empty).FreeLeg → Bool,
      (Fintype.card ((freeStrut Empty).withLabels i).V = 0 ∧
        Fintype.card ((freeStrut Empty).withLabels i).L = 2) := fun i => ⟨rfl, rfl⟩
  simp only [hV, and_self, if_true]
  simp
  ring

/-- The strut with legs labelled `2x + 3y` and `5x + 7y`: the coefficients add up to
`(2 + 3) · (5 + 7)`. -/
theorem vertexFree_strutOf_eq :
    vertexFree ℚ strutKinds 2
      (strutOf (single true 2 + single false 3) (single true 5 + single false 7)) = 60 := by
  rw [strutOf, vertexFree_ofLabelled_freeStrut]
  simp
  norm_num

/-- The expansion is not additive in the label of all legs at once: the strut with `x + y` on
both legs is not the sum of the strut with `x` on both legs and the strut with `y` on both. -/
theorem strutOf_add_ne :
    strutOf (single true 1 + single false 1) (single true 1 + single false 1)
      ≠ strutOf (single true 1) (single true 1) + strutOf (single false 1) (single false 1) := by
  intro h
  have h' := congrArg mixed h
  rw [map_add, mixed_strutOf, mixed_strutOf, mixed_strutOf] at h'
  simp at h'

end strut

section hook

/-- The kinds of the sites for the strut with a leg on an interval and a free leg with two
variables. -/
abbrev hookKinds : Unit ⊕ Bool → SiteKind :=
  Sum.elim (fun _ => SiteKind.interval) fun _ => SiteKind.asterisk

/-- The element denoted by the strut with one leg on an interval whose free leg carries the
combination `c` of two variables. -/
abbrev hookOf (c : Bool →₀ ℚ) : TangleSpace ℚ hookKinds :=
  ofLabelled ℚ (fun _ : Unit => SiteKind.interval) hookStrut fun _ => c

/-- The leg on the skeleton stays on the skeleton, and the free leg takes each variable of its
combination with its coefficient: the coefficient of the strut from the interval to a leg of
colour `x`, and the sum of the coefficients of the struts with one leg on the interval. -/
theorem legCount_hookOf (c : Bool →₀ ℚ) :
    legCount ℚ hookKinds (fun n => if n (Sum.inl ()) = 1 ∧ n (Sum.inr true) = 1 then 1 else 0)
        (hookOf c) = c true ∧
      legCount ℚ hookKinds (fun n => if n (Sum.inl ()) = 1 then 1 else 0) (hookOf c)
        = c true + c false := by
  have hp : ∀ b : Bool, ∏ _ℓ : hookStrut.FreeLeg, c b = c b := fun b => by
    have : Unique hookStrut.FreeLeg := hookStrutLegEquiv.unique
    rw [Fintype.prod_unique]
  have hV : ∀ i : hookStrut.FreeLeg → Bool, Fintype.card (hookStrut.withLabels i).V = 0 :=
    fun i => rfl
  have h1 : (hookStrut.withLabels fun _ => true).numLegs (Sum.inr true) = 1 := by decide
  have h2 : (hookStrut.withLabels fun _ => false).numLegs (Sum.inr true) = 0 := by decide
  have h3 : ∀ i : hookStrut.FreeLeg → Bool, (hookStrut.withLabels i).numLegs (Sum.inl ()) = 1 :=
    fun i => rfl
  unfold hookOf ofLabelled
  rw [LabelSum.sum_eq_univ, map_sum, map_sum, LabelSum.sum_one_bool hookStrutLegEquiv,
    LabelSum.sum_one_bool hookStrutLegEquiv]
  simp only [map_smul, legCount_of, smul_eq_mul, hp, hV, h1, h2, h3, if_true]
  simp

end hook

end LinearLabelsTest

end Jacobi

end
