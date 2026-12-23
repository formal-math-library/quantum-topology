import Canon.Cluster.FeedTransformation.Sanity
import Canon.Cluster.FeedXVariety.Sanity
import Canon.Cluster.LanglandsDualVariety
import Canon.Lemmas.Cluster.FeedVarietyTypeAOne
import Canon.Lemmas.Cluster.FeedVarietyTypeBTwo
import Canon.Lemmas.Cluster.LaurentValue
import Canon.Cluster.RationalFeed.Sanity

/-!
# Tests for the Langlands dual cluster varieties of a feed

* The feed from which the varieties are obtained is the Langlands dual feed: its exchange
  matrix and its multipliers.
* The compatibility that the definition uses: the dual feed of a mutated feed is the mutation of
  the dual feed, a relabelling of feeds is a relabelling of the dual feeds, and the dual of a
  feed cluster transformation from `f` to `g` is a feed cluster transformation from the dual of
  `f` to the dual of `g`.  So the feeds equivalent to the dual feed are the duals of the feeds
  equivalent to the feed, and the Langlands dual varieties of a mutated feed are the cluster
  varieties of the mutated dual feed.
* The duality is an involution: the Langlands dual varieties of the dual feed are the cluster
  varieties of the feed; a feed with all multipliers `1` has the cluster varieties as its
  Langlands dual varieties.
* The feed of type `B₂`: its dual is a feed of type `C₂`, a different feed, and the dual
  varieties are the cluster varieties of that feed; in the first mutation of the dual `A`-torus
  the exchange relation is `A_0 * A_0' = A_1 ^ 2 + 1`, and for the feed itself it is
  `A_0 * A_0' = A_1 + 1`; likewise for the `X`-tori.
* The regular functions on the second dual variety of type `B₂` as rational functions on the
  `X`-torus of the dual feed: they are Laurent polynomials in `1 / X_0` and `X_1 * (1 + X_0)`.
* The regular functions on the first dual variety of type `B₂` as rational functions on the
  `A`-torus of the dual feed: they are Laurent polynomials in `(A_1 ^ 2 + 1) / A_0` and `A_1`;
  `(A_1 ^ 2 + 1) / A_0` is one of them, and it is not a regular function on the cluster
  `A`-variety of the feed of type `B₂`; `(A_1 + 1) / A_0`, a coordinate of the first mutation
  of the `A`-torus of the feed of type `B₂` itself, is not one of them.
* The feed of type `A₁`: on the first component `2 = A * (2 / A)` is a product of two regular
  functions that are not invertible, on the second, a torus, `2` is irreducible.
* The rings of regular functions, and the feed on the empty set, for which the dual varieties
  are the spectrum of the integers.
-/

namespace Cluster.LanglandsDualVarietySanity

open RationalFeed RationalFeed.ClusterTransformation FeedAVarietySanity FeedXVarietySanity
open AlgebraicGeometry CategoryTheory

universe u

/-- The feed from which the Langlands dual cluster varieties are obtained is the Langlands dual
feed. -/
theorem feed_eq_langlandsDual {I : Type u} [Finite I] (f : RationalFeed I) :
    langlandsDualVarieties.feed f = f.langlandsDual :=
  rfl

/-- The exchange matrix of the feed of the Langlands dual varieties: `ε∨_ij = -ε_ji`. -/
theorem feed_ε_apply {I : Type u} [Finite I] (f : RationalFeed I) (i j : I) :
    (langlandsDualVarieties.feed f).ε i j = -f.ε j i :=
  rfl

/-- The multipliers of the feed of the Langlands dual varieties: `d∨_i = 1 / d_i`. -/
theorem feed_d_apply {I : Type u} [Finite I] (f : RationalFeed I) (i : I) :
    (langlandsDualVarieties.feed f).d i = 1 / f.d i :=
  langlandsDual_d_apply f i

/-- The Langlands dual cluster varieties are the cluster varieties of the Langlands dual
feed. -/
theorem langlandsDualVarieties_eq {I : Type u} [Finite I] (f : RationalFeed I) :
    langlandsDualVarieties f = (clusterAVariety f.langlandsDual, clusterXVariety f.langlandsDual) :=
  rfl

/-- Forming the Langlands dual of a feed commutes with mutations: the feed of the Langlands dual
varieties of the feed mutated in the direction `k` is the mutation in the direction `k` of the
feed of the Langlands dual varieties. -/
theorem feed_mutation {I : Type u} [Finite I] (f : RationalFeed I) (k : I) :
    langlandsDualVarieties.feed (mutation f k) = mutation (langlandsDualVarieties.feed f) k :=
  langlandsDual_mutation f k

/-- The Langlands dual cluster varieties of a mutated feed are the cluster varieties of the
mutated dual feed. -/
theorem langlandsDualVarieties_mutation {I : Type u} [Finite I] (f : RationalFeed I) (k : I) :
    langlandsDualVarieties (mutation f k) =
      (clusterAVariety (mutation f.langlandsDual k),
        clusterXVariety (mutation f.langlandsDual k)) := by
  rw [langlandsDualVarieties_eq, langlandsDual_mutation]

/-- A relabelling of feeds is a relabelling of the feeds of their Langlands dual varieties. -/
theorem isRelabelling_feed {I I' : Type u} [Finite I] [Finite I'] {σ : I ≃ I'}
    {f : RationalFeed I} {f' : RationalFeed I'} (h : IsRelabelling σ f f') :
    IsRelabelling σ (langlandsDualVarieties.feed f) (langlandsDualVarieties.feed f') :=
  h.langlandsDual

/-- The Langlands duality of feeds commutes with the feed cluster transformations: if a feed
`g` is equivalent to a feed `f`, the feed of the Langlands dual varieties of `g` is equivalent
to that of `f`. -/
theorem nonempty_clusterTransformation_feed {I : Type u} [Finite I]
    {f : RationalFeed I} {J : Type u} [Finite J] {g : RationalFeed J}
    (c : ClusterTransformation f g) :
    Nonempty (ClusterTransformation (langlandsDualVarieties.feed f)
      (langlandsDualVarieties.feed g)) := by
  induction c with
  | nil => exact ⟨nil⟩
  | mutate c k ih =>
    obtain ⟨c'⟩ := ih
    exact ⟨(mutate c' k).cast (feed_mutation _ k).symm⟩
  | relabel c σ h ih =>
    obtain ⟨c'⟩ := ih
    exact ⟨relabel c' σ (isRelabelling_feed h)⟩

/-- The duality is an involution on feeds. -/
theorem feed_feed {I : Type u} [Finite I] (f : RationalFeed I) :
    langlandsDualVarieties.feed (langlandsDualVarieties.feed f) = f :=
  langlandsDual_langlandsDual f

/-- The feeds equivalent to the feed of the Langlands dual varieties of a feed `f` are exactly
the Langlands duals of the feeds equivalent to `f`. -/
theorem nonempty_clusterTransformation_feed_iff {I : Type u} [Finite I]
    (f : RationalFeed I) {J : Type u} [Finite J] (g : RationalFeed J) :
    Nonempty (ClusterTransformation (langlandsDualVarieties.feed f) g) ↔
      Nonempty (ClusterTransformation f (langlandsDualVarieties.feed g)) := by
  constructor
  · rintro ⟨c⟩
    have h := nonempty_clusterTransformation_feed c
    rwa [feed_feed] at h
  · rintro ⟨c⟩
    have h := nonempty_clusterTransformation_feed c
    rwa [feed_feed] at h

/-- The duality is an involution: the Langlands dual cluster varieties of the dual feed are the
cluster varieties of the feed. -/
theorem langlandsDualVarieties_langlandsDual {I : Type u} [Finite I] (f : RationalFeed I) :
    langlandsDualVarieties f.langlandsDual = (clusterAVariety f, clusterXVariety f) := by
  rw [langlandsDualVarieties_eq, langlandsDual_langlandsDual]

/-- For a feed with all multipliers `1`, whose exchange matrix is skew-symmetric, the Langlands
dual cluster varieties are the cluster varieties. -/
theorem langlandsDualVarieties_of_d_eq_one {I : Type u} [Finite I] (f : RationalFeed I)
    (h : ∀ i, f.d i = 1) :
    langlandsDualVarieties f = (clusterAVariety f, clusterXVariety f) := by
  rw [langlandsDualVarieties_eq, langlandsDual_of_d_eq_one f h]

/-- The rings of regular functions of the Langlands dual cluster varieties are the rings of
the rational functions that are Laurent polynomials in the cluster coordinates of all the
feeds equivalent to the dual feed. -/
theorem nonempty_Γ_langlandsDualVarieties_iso {I : Type u} [Finite I] (f : RationalFeed I) :
    Nonempty (Γ((langlandsDualVarieties f).1, ⊤) ≅
        CommRingCat.of (clusterAVariety.regularFunctions f.langlandsDual)) ∧
      Nonempty (Γ((langlandsDualVarieties f).2, ⊤) ≅
        CommRingCat.of (clusterXVariety.regularFunctions f.langlandsDual)) :=
  ⟨nonempty_Γ_clusterAVariety_iso _, nonempty_Γ_clusterXVariety_iso _⟩

/-- The Langlands dual cluster varieties are affine schemes. -/
theorem isAffine_langlandsDualVarieties {I : Type u} [Finite I] (f : RationalFeed I) :
    IsAffine (langlandsDualVarieties f).1 ∧ IsAffine (langlandsDualVarieties f).2 :=
  ⟨isAffine_clusterAVariety _, isAffine_clusterXVariety _⟩

/-- The dual of the feed of type `B₂` is a feed of type `C₂`: its exchange matrix is
`!![0, 2; -1, 0]` and its multipliers are `1 / 2` and `1`. It is not the feed of type `B₂`. -/
theorem langlandsDual_typeB2 :
    typeB2.langlandsDual.ε = !![0, 2; -1, 0] ∧ typeB2.langlandsDual.d = ![1 / 2, 1] ∧
      typeB2.langlandsDual ≠ typeB2 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · funext i
    fin_cases i <;> simp [langlandsDual, typeB2]
  · have h1 := congrArg (fun g : RationalFeed (Fin 2) => g.ε 0 1) h
    revert h1
    decide

/-- Value, type `B₂`: the feed of the Langlands dual varieties of the feed of type `B₂`, with
the exchange matrix `!![0, 1; -2, 0]` and the multipliers `2` and `1`, has the exchange matrix
`!![0, 2; -1, 0]` and the multipliers `1 / 2` and `1`.  It is not the feed of type `B₂`. -/
theorem feed_typeB2 :
    (langlandsDualVarieties.feed typeB2).ε = !![0, 2; -1, 0] ∧
      (langlandsDualVarieties.feed typeB2).d = ![1 / 2, 1] ∧
        langlandsDualVarieties.feed typeB2 ≠ typeB2 :=
  langlandsDual_typeB2

/-- Value: in the first mutation of the feed `A`-torus of the feed of the Langlands dual
varieties of type `B₂` the point `(2, 5)` goes to `((5 ^ 2 + 1) / 2, 5)`; for the feed of type
`B₂` itself it goes to `((5 + 1) / 2, 5)`. -/
theorem mutateA_feed_typeB2 :
    mutateA (langlandsDualVarieties.feed typeB2) 0 ![(2 : ℚ), 5] = ![13, 5] ∧
      mutateA typeB2 0 ![(2 : ℚ), 5] = ![3, 5] := by
  refine ⟨?_, mutateA_typeB2_zero⟩
  funext j
  fin_cases j
  · change mutateA (langlandsDualVarieties.feed typeB2) 0 ![(2 : ℚ), 5] 0 = 13
    rw [mutateA_self, feed_typeB2.1]
    simp [Fin.prod_univ_two]
    norm_num
  · exact mutateA_of_ne _ (by decide) _

/-- Value: in the first mutation of the feed `X`-torus of the feed of the Langlands dual
varieties of type `B₂` the point `(2, 5)` goes to `(1 / 2, 5 * (1 + 2))`; for the feed of type
`B₂` itself it goes to `(1 / 2, 5 * (1 + 2) ^ 2)`. -/
theorem mutateX_feed_typeB2 :
    mutateX (langlandsDualVarieties.feed typeB2) 0 ![(2 : ℚ), 5] = ![1 / 2, 15] ∧
      mutateX typeB2 0 ![(2 : ℚ), 5] = ![1 / 2, 45] := by
  refine ⟨?_, mutateX_typeB2_zero⟩
  have e : (langlandsDualVarieties.feed typeB2).ε 1 0 = -1 := by rw [feed_typeB2.1]; rfl
  funext j
  fin_cases j
  · change mutateX (langlandsDualVarieties.feed typeB2) 0 ![(2 : ℚ), 5] 0 = 1 / 2
    rw [mutateX_self]
    norm_num
  · change mutateX (langlandsDualVarieties.feed typeB2) 0 ![(2 : ℚ), 5] 1 = 15
    rw [mutateX_of_neg _ (by rw [e]; decide), e]
    change (5 : ℚ) * (1 + 2) ^ (-(-1 : ℤ)) = 15
    norm_num

/-- Value, type `B₂`: the Langlands dual cluster varieties of the feed of type `B₂` are the
cluster varieties of a feed of type `C₂`, with the exchange matrix `!![0, 2; -1, 0]` and the
multipliers `1 / 2` and `1`. -/
theorem langlandsDualVarieties_typeB2 :
    ∃ g : RationalFeed (Fin 2), g.ε = !![0, 2; -1, 0] ∧ g.d = ![1 / 2, 1] ∧
      langlandsDualVarieties typeB2 = (clusterAVariety g, clusterXVariety g) :=
  ⟨typeB2.langlandsDual, langlandsDual_typeB2.1, langlandsDual_typeB2.2.1, rfl⟩

/-- The cluster coordinates of the first mutation of the feed `A`-torus of the feed of the
Langlands dual varieties of type `B₂`: `(A_1 ^ 2 + 1) / A_0` and `A_1`. -/
theorem coordinates_feed_typeB2 :
    clusterAVariety.coordinates coordinate
        (mutate (nil : ClusterTransformation (langlandsDualVarieties.feed typeB2)
          (langlandsDualVarieties.feed typeB2)) 0) =
      ![(coordinate 1 ^ 2 + 1) / coordinate 0, coordinate 1] := by
  funext j
  fin_cases j
  · change mutateA (langlandsDualVarieties.feed typeB2) 0 coordinate 0 = _
    rw [mutateA_self, feed_typeB2.1]
    simp [Fin.prod_univ_two, div_eq_inv_mul]
  · exact mutateA_of_ne _ (by decide) _

/-- Type `B₂`, the first component: a regular function on the Langlands dual cluster
`A`-variety of the feed of type `B₂`, as a rational function on the feed `A`-torus of the dual
feed, is a Laurent polynomial with integer coefficients in `(A_1 ^ 2 + 1) / A_0` and `A_1`, the
coordinates of the first mutation of the torus. -/
theorem aFunctionOfSection_mem_closure_typeB2 (s : Γ((langlandsDualVarieties typeB2).1, ⊤)) :
    aFunctionOfSection (langlandsDualVarieties.feed typeB2) s ∈ Subring.closure
      (Set.range ![(coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0, coordinate 1] ∪
        Set.range fun j =>
          (![(coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0, coordinate 1] j)⁻¹) := by
  have h := FeedAVarietySanity.regularFunctions_le (langlandsDualVarieties.feed typeB2)
    (mutate nil 0) (by rw [← range_aFunctionOfSection]; exact ⟨s, rfl⟩ :
      aFunctionOfSection (langlandsDualVarieties.feed typeB2) s ∈
        clusterAVariety.regularFunctions (langlandsDualVarieties.feed typeB2))
  rwa [coordinates_feed_typeB2] at h

/-- Type `B₂`, the first component: the rational function `(A_1 + 1) / A_0`, a coordinate of
the first mutation of the feed `A`-torus of the feed of type `B₂` itself, is not a regular
function on the Langlands dual cluster `A`-variety of the feed of type `B₂`. -/
theorem not_exists_aFunctionOfSection_typeB2 :
    ¬ ∃ s : Γ((langlandsDualVarieties typeB2).1, ⊤),
      aFunctionOfSection (langlandsDualVarieties.feed typeB2) s =
        (coordinate 1 + 1) / coordinate 0 := by
  rintro ⟨s, hs⟩
  exact one_add_div_notMem_closure (hs ▸ aFunctionOfSection_mem_closure_typeB2 s)

/-- Type `B₂`, the first component: the rational function `(A_1 ^ 2 + 1) / A_0`, a coordinate
of the first mutation of the feed `A`-torus of the dual feed, is a regular function on the
Langlands dual cluster `A`-variety of the feed of type `B₂`: it is a Laurent polynomial in each
of the six clusters of type `C₂`.  It is not a regular function on the cluster `A`-variety of
the feed of type `B₂` itself. -/
theorem exists_aFunctionOfSection_typeB2 :
    (∃ s : Γ((langlandsDualVarieties typeB2).1, ⊤),
        aFunctionOfSection (langlandsDualVarieties.feed typeB2) s =
          (coordinate 1 ^ 2 + 1) / coordinate 0) ∧
      ¬ ∃ s : Γ(clusterAVariety typeB2, ⊤),
        aFunctionOfSection typeB2 s = (coordinate 1 ^ 2 + 1) / coordinate 0 := by
  constructor
  · have h := clusterAVariety.sq_add_one_div_mem_regularFunctions
      (langlandsDualVarieties.feed typeB2) feed_typeB2.1
    rwa [← range_aFunctionOfSection] at h
  · rintro ⟨s, hs⟩
    refine clusterAVariety.sq_add_one_div_notMem_regularFunctions_typeB2 ?_
    rw [← range_aFunctionOfSection]
    exact ⟨s, hs⟩

/-- The cluster coordinates of the first mutation of the feed `X`-torus of the feed of the
Langlands dual varieties of type `B₂`: `1 / X_0` and `X_1 * (1 + X_0)`; for the feed of type
`B₂` itself the second is `X_1 * (1 + X_0) ^ 2`. -/
theorem xCoordinates_feed_typeB2 :
    clusterXVariety.coordinates coordinate
        (mutate (nil : ClusterTransformation (langlandsDualVarieties.feed typeB2)
          (langlandsDualVarieties.feed typeB2)) 0) =
      ![(coordinate 0)⁻¹, coordinate 1 * (1 + coordinate 0)] := by
  have e : (langlandsDualVarieties.feed typeB2).ε 1 0 = -1 := by rw [feed_typeB2.1]; rfl
  funext j
  fin_cases j
  · exact mutateX_self _ _ _
  · change mutateX (langlandsDualVarieties.feed typeB2) 0 coordinate 1 = _
    rw [mutateX_of_neg _ (by rw [e]; decide), e]
    simp

/-- Type `B₂`, the second component: a regular function on the Langlands dual cluster
`X`-variety of the feed of type `B₂`, as a rational function on the feed `X`-torus of the dual
feed, is a Laurent polynomial with integer coefficients in `1 / X_0` and `X_1 * (1 + X_0)`, the
coordinates of the first mutation of the torus. -/
theorem xFunctionOfSection_mem_closure_typeB2 (s : Γ((langlandsDualVarieties typeB2).2, ⊤)) :
    xFunctionOfSection (langlandsDualVarieties.feed typeB2) s ∈ Subring.closure
      (Set.range ![(coordinate (0 : Fin 2))⁻¹, coordinate 1 * (1 + coordinate 0)] ∪
        Set.range fun j =>
          (![(coordinate (0 : Fin 2))⁻¹, coordinate 1 * (1 + coordinate 0)] j)⁻¹) := by
  have h := FeedXVarietySanity.regularFunctions_le (langlandsDualVarieties.feed typeB2)
    (mutate nil 0) (by rw [← range_xFunctionOfSection]; exact ⟨s, rfl⟩ :
      xFunctionOfSection (langlandsDualVarieties.feed typeB2) s ∈
        clusterXVariety.regularFunctions (langlandsDualVarieties.feed typeB2))
  rwa [xCoordinates_feed_typeB2] at h

/-- Value: the Langlands dual cluster varieties of the feed on the empty set are the spectrum
of the integers. -/
theorem nonempty_langlandsDualVarieties_typeEmpty_iso :
    Nonempty ((langlandsDualVarieties typeEmpty).1 ≅ Spec (CommRingCat.of ℤ)) ∧
      Nonempty ((langlandsDualVarieties typeEmpty).2 ≅ Spec (CommRingCat.of ℤ)) := by
  rw [langlandsDualVarieties_of_d_eq_one typeEmpty fun _ => rfl]
  exact ⟨nonempty_clusterAVariety_typeEmpty_iso, nonempty_clusterXVariety_typeEmpty_iso⟩

/-- Non-example: the Langlands dual cluster varieties of the feed of type `A₁` are not the
spectrum of the integers. -/
theorem not_nonempty_langlandsDualVarieties_typeA1_iso :
    ¬ Nonempty ((langlandsDualVarieties typeA1).1 ≅ Spec (CommRingCat.of ℤ)) ∧
      ¬ Nonempty ((langlandsDualVarieties typeA1).2 ≅ Spec (CommRingCat.of ℤ)) := by
  rw [langlandsDualVarieties_of_d_eq_one typeA1 fun _ => rfl]
  exact ⟨not_nonempty_clusterAVariety_typeA1_iso, not_nonempty_clusterXVariety_typeA1_iso⟩

/-- Type `A₁`, the first component: on the Langlands dual cluster `A`-variety of the feed of
type `A₁` the regular function `2` is a product of two regular functions that are not
invertible, the coordinates `A` and `2 / A` of the two tori. -/
theorem exists_mul_eq_two_langlandsDualVarieties_typeA1 :
    ∃ a b : Γ((langlandsDualVarieties typeA1).1, ⊤), a * b = 2 ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
  rw [langlandsDualVarieties_of_d_eq_one typeA1 fun _ => rfl]
  obtain ⟨s, s', hs, hs', hss⟩ := FeedAVarietySanity.sections_typeA1
  refine ⟨s, s', hss, not_isUnit_of_aFunctionOfSection_eq_coordinate_typeA1 s hs, fun h => ?_⟩
  obtain ⟨t, ht⟩ := h.exists_right_inv
  have h1 := congrArg (aFunctionOfSection typeA1) ht
  rw [map_mul, map_one, hs'] at h1
  have ht' : aFunctionOfSection typeA1 t ∈ laurentOne :=
    FeedAVarietySanity.regularFunctions_le_laurent typeA1
      (by rw [← range_aFunctionOfSection]; exact ⟨t, rfl⟩)
  have hA2 : (coordinate (0 : Fin 1))⁻¹ ∈ laurentOne := Subring.subset_closure (Or.inr ⟨0, rfl⟩)
  have h2 : (2 : FractionRing (MvPolynomial (Fin 1) ℤ))⁻¹ =
      (coordinate 0)⁻¹ * aFunctionOfSection typeA1 t :=
    (eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact h1)).symm
  exact inv_two_notMem_closure (h2 ▸ mul_mem hA2 ht')

/-- Type `A₁`, the second component: the Langlands dual cluster `X`-variety of the feed of type
`A₁` is a torus of dimension one, on which `2` is irreducible: one of two regular functions with
product `2` is invertible. The two components are told apart. -/
theorem isUnit_or_isUnit_of_mul_eq_two_langlandsDualVarieties_typeA1
    (a b : Γ((langlandsDualVarieties typeA1).2, ⊤)) (h : a * b = 2) : IsUnit a ∨ IsUnit b :=
  isUnit_or_isUnit_of_mul_eq_two_clusterXVariety typeA1.langlandsDual rfl a b h

end Cluster.LanglandsDualVarietySanity
