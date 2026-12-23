import Canon.AlgebraicGeometry.Adic.ValuedSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Canon.Lemmas.AdicSpace.AffinoidIso
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Lemmas.AdicSpace.SpaNonarchimedeanField
import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.AdicSpace.T0
import Canon.Models.AdicSpace.FieldPairSpace
import Canon.Models.AdicSpace.IndiscretePair
import Canon.Models.AdicSpace.PointSpaIso
import Canon.Models.AdicSpace.RankTwoPoint
import Canon.Models.SheafyHuberPairs

/-!
# Tests for affinoid adic spaces over a nonarchimedean field

* Under an isomorphism in `(V)` of `X` with `Spa(R, R⁺)` the valuation of `X` at a point `x`
  compares the sections coming from `R` as the point `e(x)` of the adic spectrum, a valuation of
  `R`, does; the sections coming from `R⁺` have absolute value at most `1` everywhere; for `R`
  complete the ring of global sections of `X` is `R`.
* The space of an affinoid adic space is T0.
* Being an affinoid adic space is invariant under isomorphism in `(V)`.
* The one-point object of `(V)` over `ℚ₂` with ring of sections `ℚ₂` and the `2`-adic absolute
  value is the affinoid adic space `Spa(ℚ₂, ℤ₂)`; the indiscrete space with two points and the
  constant sheaf `k` is an object of `(V)` that is not an affinoid adic space.
* For every Huber pair `(k, k⁺)` on `k` the space `Spa(k, k⁺)` with the constant sheaf `k` is an
  affinoid adic space. For `k = ℚ((X))` and `k⁺` of a valuation of rank two it has two points,
  one of which specialises to the other.
* The valuations matter: the point over `k = ℚ((X))` with ring of sections `k` and a valuation
  of rank two is an object of `(V)` with a T0 space that is not an affinoid adic space, since
  the adic spectrum would contain the `X`-adic generisation of that valuation as a second point.
-/

namespace AlgebraicGeometry.ValuedSpaceOver

open CategoryTheory Opposite TopologicalSpace
open scoped LaurentSeries Valued WithZero

universe u v

section General

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X Y : ValuedSpaceOver.{u, v} k}

/-- The space of an affinoid adic space is a T0 space, as every adic spectrum is. -/
theorem IsAffinoid.t0Space (h : X.IsAffinoid) : T0Space X.carrier := by
  have := IsNonarchimedeanField.of_normed k
  obtain ⟨R, _, _, _, P, hP, e, -⟩ := h
  have : T0Space ↥((PresheafedSpace.forget TopCommRingCat).obj
      (Spa.valuedSpace P.toHuberPair hP).toPresheafedSpace) := Spa.t0Space P.toHuberPair
  exact (TopCat.homeoOfIso ((PresheafedSpace.forget TopCommRingCat).mapIso e)).isEmbedding.t0Space

variable {R : Type u} [CommRing R] [TopologicalSpace R] [Algebra k R] {P : HuberPair R}
  {hP : P.IsSheafy}

/-- Under an isomorphism in `(V)` of `X` with `Spa(R, R⁺)`, the valuation of `X` at a point `x`
compares the global sections coming from two elements `a`, `b` of `R` as the point `e(x)` of the
adic spectrum, a valuation of `R`, compares `a` and `b`. -/
theorem IsSpaIso.valuation_germ_le_iff
    {e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace}
    (he : X.IsSpaIso P hP e) (x : X.carrier) (a b : R) :
    X.valuation x (X.presheaf.germ ((Opens.map e.hom.base).obj ⊤) x trivial
        (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ a))) ≤
      X.valuation x (X.presheaf.germ ((Opens.map e.hom.base).obj ⊤) x trivial
        (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ b))) ↔
      (e.hom.base x : Spa P).1.vle a b :=
  (he.2 x ⊤ trivial _ _).trans
    (StalkValuation.stalkRel_germ_toStructureSections_iff (e.hom.base x) a b)

/-- Under an isomorphism in `(V)` of `X` with `Spa(R, R⁺)`, the global sections coming from
elements of `R⁺` have absolute value at most `1` at every point of `X`. -/
theorem IsSpaIso.valuation_germ_le_one_of_mem_plus
    {e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace}
    (he : X.IsSpaIso P hP e) (x : X.carrier) {a : R} (ha : a ∈ P.plus) :
    X.valuation x (X.presheaf.germ ((Opens.map e.hom.base).obj ⊤) x trivial
        (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ a))) ≤ 1 := by
  have h := (he.valuation_germ_le_iff x a 1).2 ((e.hom.base x : Spa P).2.2 a ha)
  have h1 : e.hom.c.app (op ⊤) (Spa.toStructureSections P _ 1) =
      (1 : X.presheaf.obj (op ((Opens.map e.hom.base).obj ⊤))) := by
    rw [map_one]
    exact (e.hom.c.app (op ⊤)).1.map_one
  exact h.trans_eq ((congrArg (fun s => X.valuation x
    (X.presheaf.germ ((Opens.map e.hom.base).obj ⊤) x trivial s)) h1).trans
      (by rw [map_one, map_one]))

/-- An isomorphism `X ≅ Y` in `(V)` followed by an isomorphism in `(V)` of `Y` with the affinoid
adic space `Spa(R, R⁺)` is an isomorphism in `(V)` of `X` with `Spa(R, R⁺)`. -/
theorem IsSpaIso.of_iso (e : X ≅ Y)
    {s : Y.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace}
    (hs : Y.IsSpaIso P hP s) : X.IsSpaIso P hP (topIso e ≪≫ s) := by
  refine ⟨fun U c => ?_, fun x U hx a b => ?_⟩
  · exact (congrArg (e.hom.1.c.app (op ((Opens.map s.hom.base).obj U))) (hs.1 U c)).trans
      (e.hom.2.2.1 _ c)
  · refine Iff.trans ?_ (hs.2 (e.hom.1.base x) U hx a b)
    have ha := congrArg (X.valuation x) (LocallyRingedSpace.stalkMap_germ_apply e.hom.1
      ((Opens.map s.hom.base).obj U) x hx (s.hom.c.app (op U) a))
    have hb := congrArg (X.valuation x) (LocallyRingedSpace.stalkMap_germ_apply e.hom.1
      ((Opens.map s.hom.base).obj U) x hx (s.hom.c.app (op U) b))
    exact (iff_of_eq (congrArg₂ (· ≤ ·) ha.symm hb.symm)).trans (e.hom.2.2.2 x _ _)

/-- Being an affinoid adic space is invariant under isomorphism in `(V)`. -/
theorem isAffinoid_iff_of_iso (e : X ≅ Y) : X.IsAffinoid ↔ Y.IsAffinoid :=
  ⟨fun ⟨R, _, _, _, P, hP, _, hs⟩ => ⟨R, _, _, _, P, hP, _, hs.of_iso e.symm⟩,
    fun ⟨R, _, _, _, P, hP, _, hs⟩ => ⟨R, _, _, _, P, hP, _, hs.of_iso e⟩⟩

end General

section Complete

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X : ValuedSpaceOver.{u, v} k} {R : Type u} [CommRing R] [UniformSpace R]
  [IsUniformAddGroup R] [CompleteSpace R] [T0Space R] [Algebra k R] {P : HuberPair R}
  {hP : P.IsSheafy} {e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace}

/-- The ring of global sections of an affinoid adic space `Spa(R, R⁺)` with `R` complete and
separated is `R`: under an isomorphism of `X` with `Spa(R, R⁺)`, every global section of `X`
comes from exactly one element of `R`. -/
theorem IsSpaIso.bijective_app_top (_he : X.IsSpaIso P hP e) :
    Function.Bijective fun a : R => e.hom.c.app (op ⊤) (Spa.toStructureSections P _ a) := by
  have h1 := (Spa.bijective_toStructureSections_univ P).1
  have := PresheafedSpace.c_isIso_of_iso e.hom
  have h2 : Function.Bijective (e.hom.c.app (op ⊤)) :=
    (isIso_iff_bijective _).1 ((forget TopCommRingCat).map_isIso (e.hom.c.app (op ⊤)))
  exact h2.comp h1

end Complete

section Examples

open SheafyHuberPairs

/-- The one-point object of `(V)` over `ℚ₂` with ring of sections `ℚ₂` and the `2`-adic absolute
value on its stalk is an affinoid adic space: it is `Spa(ℚ₂, ℤ₂)`. -/
theorem isAffinoid_point_padic : (Test.point ℚ_[2] ℚ_[2]).IsAffinoid := by
  obtain ⟨e, he⟩ := Test.nonempty_spaIso_point ℚ_[2] ℚ_[2] huberPair₂ isSheaf₂ padicPoint
    eq_padicPoint (vle_iff₂ padicPoint) (Spa.bijective_toStructureSections_univ huberPair₂).1
    (Spa.bijective_toStructureSections_univ huberPair₂).2 zero_eq_one_structureSections_empty₂
  exact ⟨ℚ_[2], _, _, _, ⟨huberPair₂, continuous_id⟩, isSheaf₂, e, he⟩

/-- For every complete nonarchimedean field `k`, the one-point object of `(V)` over `k` with
ring of sections `k` and the norm as valuation of the stalk is the affinoid adic space
`Spa(k, k°)`. -/
theorem isAffinoid_point (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] : (Test.point k k).IsAffinoid := by
  have := IsNonarchimedeanField.of_normed k
  obtain ⟨x₀⟩ : Nonempty (Spa (NonarchimedeanField.huberPair k)) := inferInstance
  obtain ⟨e, he⟩ := Test.nonempty_spaIso_point k k (NonarchimedeanField.huberPair k)
    (Spa.NonarchimedeanField.isSheafy k) x₀ (fun x => Subsingleton.elim x x₀)
    (Spa.NonarchimedeanField.vle_iff x₀)
    (Spa.bijective_toStructureSections_univ (NonarchimedeanField.huberPair k)).1
    (Spa.bijective_toStructureSections_univ (NonarchimedeanField.huberPair k)).2
    (Spa.NonarchimedeanField.zero_eq_one_structureSections_empty _)
  exact ⟨k, _, _, _, ⟨NonarchimedeanField.huberPair k, continuous_id⟩,
    Spa.NonarchimedeanField.isSheafy k, e, he⟩

/-- There is an affinoid adic space over `ℚ₂` that has a point. -/
theorem exists_nonempty_isAffinoid :
    ∃ X : ValuedSpaceOver.{0, 0} ℚ_[2], Nonempty X.carrier ∧ X.IsAffinoid :=
  ⟨Test.point ℚ_[2] ℚ_[2], ⟨PUnit.unit⟩, isAffinoid_point_padic⟩

/-- The space with two points and the indiscrete topology, with the constant sheaf `k` and the
norm of `k` as valuation of both stalks, is an object of `(V)` over `k` that is not an affinoid
adic space: its space is not T0. -/
theorem not_isAffinoid_indiscretePair (k : Type u) [NontriviallyNormedField k]
    [IsUltrametricDist k] [CompleteSpace k] : ¬ (Test.indiscretePair k).IsAffinoid :=
  fun h => Test.IndiscretePair.not_t0Space h.t0Space

end Examples

section FieldPair

/-- For every Huber pair `(k, k⁺)` on the field `k`, the space `Spa(k, k⁺)` with the constant
sheaf `k` and the valuations given by its points is an affinoid adic space. -/
theorem isAffinoid_fieldPairSpace {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] (P : HuberPair k) : (Test.fieldPairSpace P).IsAffinoid := by
  have := IsNonarchimedeanField.of_normed k
  obtain ⟨e, he⟩ := Test.exists_spaIso_fieldPairSpace P (Spa.FieldPair.isSheafy P)
  exact ⟨k, _, _, _, ⟨P, continuous_id⟩, Spa.FieldPair.isSheafy P, e, he⟩

end FieldPair

section RankTwo

open Test.RankTwoPoint

attribute [local instance] Test.RankTwoPoint.rankOne Test.RankTwoPoint.normedField
  Test.RankTwoPoint.isUltrametricDist

/-- The one-point object of `(V)` over `k = ℚ((X))` with ring of sections `k` and a valuation of
rank two is not an affinoid adic space: an adic spectrum with that point also has the point of
the `X`-adic norm, which the scalar `2` tells apart from it. -/
theorem not_isAffinoid_rankTwoPoint : ¬ Test.RankTwoPoint.space.IsAffinoid := by
  intro h
  have := IsNonarchimedeanField.of_normed ℚ⸨X⸩
  obtain ⟨R, _, _, _, P, hP, e, he⟩ := h
  let pt : Test.RankTwoPoint.space.carrier := PUnit.unit
  let x : Spa P.toHuberPair := e.hom.base pt
  let φ : R →+* ℚ⸨X⸩ :=
    (Pi.evalRingHom (fun _ : ((Opens.map e.hom.base).obj ⊤ : Opens Test.RankTwoPoint.space.carrier)
      => ℚ⸨X⸩) ⟨pt, trivial⟩).comp
      ((e.hom.c.app (op ⊤)).1.comp (Spa.toStructureSections P.toHuberPair _))
  have hcont : Continuous φ :=
    (continuous_apply _).comp ((e.hom.c.app (op ⊤)).2.comp
      (Spa.continuous_toStructureSections P.toHuberPair _))
  have hval : ∀ a, Test.RankTwoPoint.space.valuation pt
      (Test.RankTwoPoint.space.presheaf.germ ((Opens.map e.hom.base).obj ⊤) pt trivial
        (e.hom.c.app (op ⊤) (Spa.toStructureSections P.toHuberPair _ a))) =
      Test.RankTwoPoint.valuation (φ a) := fun a =>
    Test.ofFunctions_valuation_germ ℚ⸨X⸩ PUnit ℚ⸨X⸩ _ Test.RankTwoPoint.valuation
      Test.RankTwoPoint.isOpen_valuation_lt pt
      ((Opens.map e.hom.base).obj ⊤) trivial _
  have hx : ∀ a b, x.1.vle a b ↔ Test.RankTwoPoint.valuation (φ a) ≤ Test.RankTwoPoint.valuation (φ b) := fun a b => by
    rw [← hval a, ← hval b]
    exact (he.valuation_germ_le_iff pt a b).symm
  have halg : φ (algebraMap ℚ⸨X⸩ R 2) = 2 :=
    congrFun (he.1 ⊤ 2) ⟨pt, trivial⟩
  let v := (NormedField.valuation (K := ℚ⸨X⸩)).comap φ
  have hv : ∀ a b, (ValuativeRel.ofValuation v).vle a b ↔ ‖φ a‖ ≤ ‖φ b‖ := fun a b =>
    Iff.rfl
  let y : Spa P.toHuberPair := ⟨ValuativeRel.ofValuation v, fun b => by
    have hs : {a : R | ¬ (ValuativeRel.ofValuation v).vle b a} = {a | ‖φ a‖ < ‖φ b‖} := by
      ext a
      simp [hv]
    rw [hs]
    exact isOpen_lt (continuous_norm.comp hcont) continuous_const,
    fun a ha => (hv a 1).2 <| by
      rw [map_one, norm_one]
      have := (hx a 1).1 (x.2.2 a ha)
      rw [map_one, map_one] at this
      exact norm_le_one_of_valuation_le_one this⟩
  have hy : y = x := by
    obtain ⟨z, hz⟩ : ∃ z, e.hom.base z = y :=
      (TopCat.homeoOfIso ((PresheafedSpace.forget TopCommRingCat).mapIso e)).surjective y
    rw [← hz]
    exact congrArg e.hom.base (Subsingleton.elim (α := PUnit.{1}) z pt)
  have h12 : x.1.vle 1 (algebraMap ℚ⸨X⸩ R 2) := hy ▸ (hv 1 (algebraMap ℚ⸨X⸩ R 2)).2 (by
    rw [map_one, halg, norm_one]
    exact one_le_norm_two)
  have := (hx _ _).1 h12
  rw [map_one, map_one, halg] at this
  exact absurd this (not_le.2 valuation_two_lt_one)

/-- The adic spectrum of `ℚ((X))` and the valuation subring of the valuation of rank two is an
affinoid adic space with two different points, the first of which lies in every open set that
contains the second. -/
theorem exists_isAffinoid_two_points :
    ∃ X : ValuedSpaceOver.{0, 0} ℚ⸨X⸩, X.IsAffinoid ∧ ∃ η x : X.carrier,
      η ≠ x ∧ ∀ U : Opens X.carrier, x ∈ U → η ∈ U := by
  let v := Test.RankTwoPoint.valuation
  let x : Spa Test.RankTwoPoint.huberPair := ⟨ValuativeRel.ofValuation v, fun b => by
    by_cases hb : b = 0
    · convert isOpen_empty
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hb]
      change v 0 ≤ v a
      simp
    · have hs : {a | ¬ (ValuativeRel.ofValuation v).vle b a} =
          {a | v a < (Units.mk0 (v b) ((Valuation.ne_zero_iff v).2 hb) :
            Test.RankTwoPoint.valuationSubring.ValueGroup)} := by
        ext a
        exact not_le
      exact hs ▸ Test.RankTwoPoint.isOpen_valuation_lt _,
    fun a ha => by
      change v a ≤ v 1
      rw [map_one]
      exact (Test.RankTwoPoint.valuationSubring.valuation_le_one_iff a).2 ha⟩
  refine ⟨Test.fieldPairSpace Test.RankTwoPoint.huberPair,
    isAffinoid_fieldPairSpace _, Spa.normPoint _, x, fun h => ?_,
    fun U hU => Spa.FieldPair.normPoint_mem _ U.isOpen hU⟩
  have h1 : (Spa.normPoint Test.RankTwoPoint.huberPair).1.vle 1 (2 : ℚ⸨X⸩) := by
    refine (Spa.normRel_vle _ _).2 ?_
    rw [norm_one]
    exact Test.RankTwoPoint.one_le_norm_two
  rw [show Spa.normPoint Test.RankTwoPoint.huberPair = x from h] at h1
  have h1' : v 1 ≤ v 2 := h1
  rw [map_one] at h1'
  exact absurd h1' (not_le.2 Test.RankTwoPoint.valuation_two_lt_one)

end RankTwo

end AlgebraicGeometry.ValuedSpaceOver
