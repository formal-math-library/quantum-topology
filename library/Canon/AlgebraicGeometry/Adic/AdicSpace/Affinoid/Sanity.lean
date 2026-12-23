import Canon.AlgebraicGeometry.Adic.AdicSpace.Affinoid
import Canon.Lemmas.AdicSpace.DiscreteRing
import Canon.Lemmas.AdicSpace.FieldPair
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Lemmas.AdicSpace.IntegralElements
import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.AdicSpace.TwistedPoint
import Canon.Lemmas.AdicSpace.ValuedIso
import Canon.Models.AdicSpace.RankTwoPoint
import Canon.Models.SheafyHuberPairs

/-!
# Tests for affinoid adic spaces and adic spaces in `(V)`

* At a point `x` of the affinoid adic space `Spa(A, A⁺)` the valuation of the stalk restricts, on
  the germs of elements of `A`, to the valuation `x`.
* The valuations determine `A⁺` and `𝒪_X⁺`, as Proposition 3.1.7 of the source says: they consist
  of the elements of `A` and the sections `f` of `𝒪_X` with `|f(x)| ≤ 1` at every point.
* `Spa(ℚ₂, ℤ₂)` is a one-point affinoid adic space whose valuation is the `2`-adic one, and
  `Spa(k, k)` for a discrete field `k` carries the trivial valuation.
* Every affinoid adic space is an adic space; so is every object of `(V)` on the empty space,
  for instance the affinoid adic space of the zero ring.
* Every Huber pair on a discrete ring gives an affinoid adic space. In `Spa(ℤ, ℤ)` the stalk
  valuations at the prime `(2)` with the trivial valuation and at the `2`-adic valuation differ.
* Over `k = ℚ((X))` the points of `Spa(k, k⁺)` for a valuation ring `k⁺` of rank two have the same
  completed residue field and different valuations.
* The valuations matter: the one-point space `Spa(ℚ, ℚ)` of the discrete field `ℚ`, with its
  structure sheaf but with the `2`-adic valuation on the stalk, is not an adic space.
-/

section Affinoid

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A]

/-- At a point `x` of the affinoid adic space `Spa(A, A⁺)`, the valuation of the stalk compares
the germs of two elements of `A` as the valuation `x` compares the elements. -/
theorem Spa.valuedSpace_vle_germ_iff (P : HuberPair A) (hP : P.IsSheafy) (x : Spa P) (a b : A) :
    ((Spa.valuedSpace P hP).valuation x).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections P _ a))
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections P _ b)) ↔ x.1.vle a b :=
  StalkValuation.stalkRel_germ_toStructureSections_iff x a b

/-- Every affinoid adic space is an adic space: the whole space is an affinoid open. -/
theorem Spa.isAdicSpace_valuedSpace (P : HuberPair A) (hP : P.IsSheafy) :
    (Spa.valuedSpace P hP).IsAdicSpace := fun _ =>
  ⟨⊤, trivial, A, _, _, P, hP, ⟨(Spa.valuedSpace P hP).restrictTopIso⟩⟩

/-- The sections of `Spa(A, A⁺)` over an open `U` carry the values of fractions: if `b` is a
section over `U` with `s · b = t` and `|t(x)| ≤ |s(x)|`, `s(x) ≠ 0` at the point `x` of `U`, then
`|b(x)| ≤ 1`. -/
theorem Spa.valuedSpace_vle_one_of_mul_eq (P : HuberPair A) (hP : P.IsSheafy) (x : Spa P)
    (U : Opens (Spa.valuedSpace P hP).carrier) (hx : x ∈ U) {s t : A}
    (b : Spa.structureSections P U.1)
    (hb : Spa.toStructureSections P U.1 s * b = Spa.toStructureSections P U.1 t)
    (hts : x.1.vle t s) (hs : ¬ x.1.vle s 0) :
    ((Spa.valuedSpace P hP).valuation x).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) U x hx b)
        1 := by
  let F := (Spa.valuedSpace P hP).presheaf ⋙ forget₂ TopCommRingCat CommRingCat
  let g := TopCat.Presheaf.germ F U x hx
  let r := (Spa.valuedSpace P hP).valuation x
  have res : ∀ a : A, TopCat.Presheaf.germ F ⊤ x trivial (Spa.toStructureSections P _ a) =
      g (Spa.toStructureSections P U.1 a) := fun a =>
    (TopCat.Presheaf.germ_res_apply F (homOfLE le_top) x hx _).symm
  have key : ∀ a c : A, r.vle (g (Spa.toStructureSections P U.1 a))
      (g (Spa.toStructureSections P U.1 c)) ↔ x.1.vle a c := fun a c => by
    rw [← res a, ← res c]
    exact Spa.valuedSpace_vle_germ_iff P hP x a c
  have h : r.vle (g b * g (Spa.toStructureSections P U.1 s))
      (1 * g (Spa.toStructureSections P U.1 s)) := by
    have hmul : g b * g (Spa.toStructureSections P U.1 s) =
        g (Spa.toStructureSections P U.1 t) := by
      rw [mul_comm]
      exact (g.hom.map_mul (Spa.toStructureSections P U.1 s) b).symm.trans (congrArg g hb)
    rw [one_mul, hmul]
    exact (key t s).2 hts
  have hz : g (Spa.toStructureSections P U.1 0) = 0 :=
    (congrArg g (map_zero (Spa.toStructureSections P U.1))).trans g.hom.map_zero
  refine r.vle_mul_cancel (fun h0 => hs ((key s 0).1 ?_)) h
  rw [hz]
  exact h0

/-- The valuations determine `A⁺`: it consists of the elements `a` of `A` with `|a(x)| ≤ 1` at
every point `x` of the affinoid adic space `Spa(A, A⁺)`. -/
theorem Spa.valuedSpace_mem_plus_iff (P : HuberPair A) (hP : P.IsSheafy) (a : A) :
    a ∈ P.plus ↔ ∀ x : Spa P, ((Spa.valuedSpace P hP).valuation x).vle
      (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙
        forget₂ TopCommRingCat CommRingCat) ⊤ x trivial (Spa.toStructureSections P _ a))
      (TopCat.Presheaf.germ ((Spa.valuedSpace P hP).presheaf ⋙
        forget₂ TopCommRingCat CommRingCat) ⊤ x trivial (Spa.toStructureSections P _ 1)) :=
  (P.mem_plus_iff a).trans
    (forall_congr' fun x => (Spa.valuedSpace_vle_germ_iff P hP x a 1).symm)

/-- The valuations determine the sheaf `𝒪_X⁺` (Proposition 3.1.7 of the source): over every open
`U` of the affinoid adic space `Spa(A, A⁺)` it consists of the sections `f` of `𝒪_X` with
`|f(x)| ≤ 1` at every point `x` of `U`. -/
theorem Spa.valuedSpace_mem_plusSections_iff (P : HuberPair A) (hP : P.IsSheafy)
    (U : Opens (Spa.valuedSpace P hP).carrier) (f : Spa.structureSections P U.1) :
    f ∈ Spa.structurePlusSections P U.1 ↔ ∀ (x : Spa P) (hx : x ∈ U),
      ((Spa.valuedSpace P hP).valuation x).vle
        (StalkValuation.germ U x hx f) (StalkValuation.germ U x hx 1) :=
  Spa.mem_structurePlusSections_iff P U f

/-- Every Huber pair on a discrete ring is sheafy, so its adic spectrum is an adic space. -/
theorem Spa.exists_isAdicSpace_valuedSpace_of_discrete [DiscreteTopology A] (P : HuberPair A) :
    ∃ hP : P.IsSheafy, (Spa.valuedSpace P hP).IsAdicSpace :=
  ⟨Spa.DiscreteRing.isSheafy P, fun _ =>
    ⟨⊤, trivial, A, _, _, P, Spa.DiscreteRing.isSheafy P,
      ⟨(Spa.valuedSpace P (Spa.DiscreteRing.isSheafy P)).restrictTopIso⟩⟩⟩

/-- An object of `(V)` on the empty space is an adic space: there is no point to cover. -/
theorem AlgebraicGeometry.ValuedRingedSpace.isAdicSpace_of_isEmpty
    (X : ValuedRingedSpace.{u}) [IsEmpty X.carrier] : X.IsAdicSpace :=
  fun x => isEmptyElim x

end Affinoid

section Examples

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry SheafyHuberPairs

/-- The affinoid adic space `Spa(ℚ₂, ℤ₂)` has a point. -/
theorem nonempty_valuedSpace_Q2 : Nonempty (Spa.valuedSpace huberPair₂ isSheaf₂).carrier :=
  ⟨padicPoint⟩

/-- At the point of `Spa(ℚ₂, ℤ₂)` the valuation of the stalk is the `2`-adic one on the germs of
elements of `ℚ₂`. -/
theorem valuedSpace_Q2_vle_germ_iff (a b : ℚ_[2]) :
    ((Spa.valuedSpace huberPair₂ isSheaf₂).valuation padicPoint).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace huberPair₂ isSheaf₂).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ padicPoint trivial
          (Spa.toStructureSections huberPair₂ _ a))
        (TopCat.Presheaf.germ ((Spa.valuedSpace huberPair₂ isSheaf₂).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ padicPoint trivial
          (Spa.toStructureSections huberPair₂ _ b)) ↔ ‖a‖ ≤ ‖b‖ :=
  (Spa.valuedSpace_vle_germ_iff huberPair₂ isSheaf₂ padicPoint a b).trans (vle_iff₂ padicPoint a b)

/-- The valuation of `Spa(ℚ₂, ℤ₂)` is not trivial: `|1| ≤ |2|` fails at its point. -/
theorem valuedSpace_Q2_not_vle_one_two :
    ¬ ((Spa.valuedSpace huberPair₂ isSheaf₂).valuation padicPoint).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace huberPair₂ isSheaf₂).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ padicPoint trivial
          (Spa.toStructureSections huberPair₂ _ 1))
        (TopCat.Presheaf.germ ((Spa.valuedSpace huberPair₂ isSheaf₂).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ padicPoint trivial
          (Spa.toStructureSections huberPair₂ _ 2)) := by
  rw [valuedSpace_Q2_vle_germ_iff, norm_one, norm_two]
  norm_num

/-- The ring of global sections of `Spa(ℚ₂, ℤ₂)` is `ℚ₂` with its `2`-adic topology: the map
from `ℚ₂` is bijective, continuous and open. -/
theorem valuedSpace_Q2_toStructureSections_top :
    Function.Bijective (Spa.toStructureSections huberPair₂ (Set.univ : Set (Spa huberPair₂))) ∧
      Continuous (Spa.toStructureSections huberPair₂ (Set.univ : Set (Spa huberPair₂))) ∧
      IsOpenMap (Spa.toStructureSections huberPair₂ (Set.univ : Set (Spa huberPair₂))) :=
  ⟨(Spa.bijective_toStructureSections_univ huberPair₂).1,
    continuous_induced_rng.2 (continuous_pi fun q => q.1.continuous_toCompletedRing),
    (Spa.bijective_toStructureSections_univ huberPair₂).2⟩

/-- The global sections of `Spa(ℚ₂, ℤ₂)` are not discrete. -/
theorem valuedSpace_Q2_not_discreteTopology :
    ¬ DiscreteTopology ((Spa.valuedSpace huberPair₂ isSheaf₂).presheaf.obj (op ⊤)) := by
  intro h
  obtain ⟨hb, hc, -⟩ := valuedSpace_Q2_toStructureSections_top
  have hd : DiscreteTopology ℚ_[2] :=
    @DiscreteTopology.of_continuous_injective _ _ _ _ h _ hc hb.1
  have h0 : IsOpen ({0} : Set ℚ_[2]) := isOpen_discrete _
  exact not_isOpen_singleton 0 h0

/-- For a discrete field `k`, the affinoid adic space `Spa(k, k)` carries the trivial valuation
on the germs of elements of `k`. -/
theorem valuedSpace_discretePair_vle_germ_iff (k : Type) [Field k] [TopologicalSpace k]
    [DiscreteTopology k] (x : Spa (discretePair k)) (a b : k) :
    ((Spa.valuedSpace (discretePair k) isSheaf_discretePair).valuation x).vle
        (TopCat.Presheaf.germ ((Spa.valuedSpace (discretePair k) isSheaf_discretePair).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections (discretePair k) _ a))
        (TopCat.Presheaf.germ ((Spa.valuedSpace (discretePair k) isSheaf_discretePair).presheaf ⋙
          forget₂ TopCommRingCat CommRingCat) ⊤ x trivial
          (Spa.toStructureSections (discretePair k) _ b)) ↔ (b = 0 → a = 0) :=
  (Spa.valuedSpace_vle_germ_iff (discretePair k) isSheaf_discretePair x a b).trans
    (SheafyHuberPairs.vle_iff x a b)

/-- The affinoid adic space `Spa(ℤ, ℤ)` of the discrete ring `ℤ` has a point `x` with
`|0(x)| < |2(x)| < |1(x)|`, the `2`-adic valuation, and a point `y` with `|2(y)| = |0(y)|`. -/
theorem valuedSpace_int_vle_two :
    (∃ x : Spa (HuberPair.ofDiscrete ℤ),
      ¬ ((Spa.valuedSpace (HuberPair.ofDiscrete ℤ) (Spa.DiscreteRing.isSheafy _)).valuation x).vle
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 1))
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 2)) ∧
      ¬ ((Spa.valuedSpace (HuberPair.ofDiscrete ℤ) (Spa.DiscreteRing.isSheafy _)).valuation x).vle
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 2))
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 0))) ∧
    ∃ y : Spa (HuberPair.ofDiscrete ℤ),
      ((Spa.valuedSpace (HuberPair.ofDiscrete ℤ) (Spa.DiscreteRing.isSheafy _)).valuation y).vle
        (StalkValuation.germ ⊤ y trivial (Spa.toStructureSections _ _ 2))
        (StalkValuation.germ ⊤ y trivial (Spa.toStructureSections _ _ 0)) := by
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime two_ne_zero]
    exact Int.prime_two
  refine ⟨⟨⟨normRel (Int.castRingHom ℚ_[2]), fun _ => isOpen_discrete _, fun a _ => ?_⟩,
    fun h => ?_, fun h => ?_⟩,
    ⟨Spa.DiscreteRing.primePoint _ ⟨Ideal.span {2}, h2⟩,
      (Spa.valuedSpace_vle_germ_iff _ _ _ 2 0).2
        ((Spa.DiscreteRing.primePoint_vle_zero_iff _ _ 2).2 (Ideal.mem_span_singleton_self _))⟩⟩
  · simpa [normRel_vle_iff] using Padic.norm_int_le_one (p := 2) a
  · have h' := (normRel_vle_iff _ _ _).1 ((Spa.valuedSpace_vle_germ_iff _ _ _ 1 2).1 h)
    simp [norm_two] at h'
    norm_num at h'
  · have h' := (normRel_vle_iff _ _ _).1 ((Spa.valuedSpace_vle_germ_iff _ _ _ 2 0).1 h)
    simp [norm_two] at h'
    norm_num at h'

/-- `Spa(ℚ₂, ℤ₂)` is an adic space. -/
theorem isAdicSpace_valuedSpace_Q2 : (Spa.valuedSpace huberPair₂ isSheaf₂).IsAdicSpace :=
  Spa.isAdicSpace_valuedSpace huberPair₂ isSheaf₂

/-- The affinoid adic space of the zero ring is an adic space: the empty one. -/
theorem isAdicSpace_valuedSpace_punit :
    (Spa.valuedSpace (HuberPair.ofDiscrete PUnit.{1})
      (Spa.isSheafy_of_subsingleton _)).IsAdicSpace :=
  Spa.isAdicSpace_valuedSpace _ _

/-- The affinoid adic space of the zero ring has no point. -/
theorem isEmpty_valuedSpace_punit :
    IsEmpty (Spa.valuedSpace (HuberPair.ofDiscrete PUnit.{1})
      (Spa.isSheafy_of_subsingleton _)).carrier :=
  Spa.isEmpty_of_subsingleton _

/-- The affinoid adic space `Spa(ℚ, ℚ)` of the discrete field `ℚ` has a point. -/
theorem nonempty_valuedSpace_discreteRat :
    Nonempty (Spa.valuedSpace (HuberPair.ofDiscrete Spa.DiscreteField.DiscreteRat)
      (Spa.DiscreteField.isSheafy _)).carrier :=
  ⟨Spa.DiscreteField.point _⟩

end Examples

section RankTwo

open AlgebraicGeometry.ValuedSpaceOver.Test
open scoped LaurentSeries

attribute [local instance] RankTwoPoint.rankOne RankTwoPoint.normedField
  RankTwoPoint.isUltrametricDist

/-- The stalk at a point `x` carries the valuation `x` itself, and not only the one that gives the
topology of its completed residue field. For the field `k = ℚ((X))` and the ring `k⁺` of a
valuation of rank two, `Spa(k, k⁺)` has a point `x` with `|2(x)| < |1(x)|` and a point `η` with
`|2(η)| = |1(η)|`, the `X`-adic norm, although both have the completed residue field `k`. -/
theorem valuedSpace_rankTwo_vle :
    ∃ x η : Spa RankTwoPoint.huberPair,
      ¬ ((Spa.valuedSpace RankTwoPoint.huberPair (Spa.FieldPair.isSheafy _)).valuation x).vle
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 1))
        (StalkValuation.germ ⊤ x trivial (Spa.toStructureSections _ _ 2)) ∧
      ((Spa.valuedSpace RankTwoPoint.huberPair (Spa.FieldPair.isSheafy _)).valuation η).vle
        (StalkValuation.germ ⊤ η trivial (Spa.toStructureSections _ _ 1))
        (StalkValuation.germ ⊤ η trivial (Spa.toStructureSections _ _ 2)) := by
  let v := RankTwoPoint.valuation
  let x : Spa RankTwoPoint.huberPair := ⟨ValuativeRel.ofValuation v, fun b => by
    by_cases hb : b = 0
    · convert isOpen_empty
      refine Set.eq_empty_of_forall_notMem fun a ha => ha ?_
      change v b ≤ v a
      rw [hb, map_zero]
      exact zero_le
    · have hs : {a | ¬ (ValuativeRel.ofValuation v).vle b a} =
          {a | v a < (Units.mk0 (v b) ((Valuation.ne_zero_iff v).2 hb) :
            RankTwoPoint.valuationSubring.ValueGroup)} := Set.ext fun a => not_le
      exact hs ▸ RankTwoPoint.isOpen_valuation_lt _,
    fun a ha => by
      change v a ≤ v 1
      rw [map_one]
      exact (RankTwoPoint.valuationSubring.valuation_le_one_iff a).2 ha⟩
  refine ⟨x, Spa.normPoint _, fun h => ?_, ?_⟩
  · have h1 : v 1 ≤ v 2 := (Spa.valuedSpace_vle_germ_iff _ _ x 1 2).1 h
    rw [map_one] at h1
    exact absurd h1 (not_le.2 RankTwoPoint.valuation_two_lt_one)
  · refine (Spa.valuedSpace_vle_germ_iff _ _ _ 1 2).2 ((Spa.normRel_vle _ _).2 ?_)
    rw [norm_one]
    exact RankTwoPoint.one_le_norm_two

end RankTwo

section NonExample

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Spa.DiscreteField

/-- The one-point space `Spa(ℚ, ℚ)` of the discrete field `ℚ` with its structure sheaf but with
the `2`-adic valuation on the stalk is an object of `(V)` that is not an adic space, although its
underlying topologically ringed space is that of an affinoid adic space: a one-point affinoid
adic space with these sections carries the trivial valuation. -/
theorem not_isAdicSpace_twistedRat : ¬ twistedRat.IsAdicSpace := fun h => by
  obtain ⟨x⟩ := nonempty_twistedRat
  obtain ⟨U, hU, A', _, _, P', hP', ⟨e⟩⟩ := h x
  exact (isEmpty_restrict_twistedRat_iso U hU P' hP' _ (fun _ _ _ => Iff.rfl) _).false e

end NonExample
