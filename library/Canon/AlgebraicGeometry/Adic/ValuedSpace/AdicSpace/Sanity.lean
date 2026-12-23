import Canon.AlgebraicGeometry.Adic.ValuedSpace.AdicSpace
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Affinoid
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Affinoid.Sanity
import Canon.AlgebraicGeometry.Adic.ValuedSpace.Sanity
import Canon.Lemmas.AdicSpace.GlobalSections
import Canon.Lemmas.AdicSpace.StalkGerm
import Canon.Lemmas.AdicSpace.T0
import Canon.Models.AdicSpace.DiscreteChart
import Canon.Models.AdicSpace.IndiscretePair
import Canon.Models.SheafyHuberPairs

/-!
# Tests for adic spaces over a nonarchimedean field

* In a chart `e` of `X` on an open set `U` with `Spa(R, R⁺)` the valuation of `X` at a point `x`
  of `U` compares the sections coming from `R` as the point `e(x)` of the adic spectrum, a
  valuation of `R`, does; the sections coming from `R⁺` have absolute value at most `1` on `U`.
* An isomorphism of `X` with `Spa(R, R⁺)` is an isomorphism in `(V)` exactly when it is a chart
  on the whole space: the affinoid adic spaces are the objects with a chart on the whole space,
  and every affinoid adic space is an adic space over `k`, as is the point `Spa(ℚ₂, ℤ₂)`.
* The disjoint union of copies of the point `Spa(ℚ₂, ℤ₂)` over any discrete space is an adic
  space over `ℚ₂`, so an adic space over `k` need not be quasi-compact.
* The space of an adic space over `k` is T0; the indiscrete space with two points and the
  constant sheaf `k` is an object of `(V)` that is not an adic space over `k`.
-/

namespace AlgebraicGeometry.ValuedSpaceOver

open CategoryTheory Opposite TopologicalSpace

universe u v

section General

variable {k : Type u} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  {X : ValuedSpaceOver.{u, v} k}

/-- The space of an adic space over `k` is a T0 space: it is covered by open subspaces that are
homeomorphic to adic spectra, which are T0. -/
theorem IsAdicSpace.t0Space (h : X.IsAdicSpace) : T0Space X.carrier := by
  have := IsNonarchimedeanField.of_normed k
  refine (t0Space_iff_inseparable _).2 fun x y hxy => ?_
  obtain ⟨U, hxU, R, _, _, _, P, hP, e, -⟩ := h x
  have hyU : y ∈ U := (hxy.mem_open_iff U.isOpen).1 hxU
  have : T0Space ↥((PresheafedSpace.forget TopCommRingCat).obj
      (Spa.valuedSpace P.toHuberPair hP).toPresheafedSpace) := Spa.t0Space P.toHuberPair
  have hU : T0Space U :=
    (TopCat.homeoOfIso ((PresheafedSpace.forget TopCommRingCat).mapIso e)).isEmbedding.t0Space
  have hi : Inseparable (⟨x, hxU⟩ : U) ⟨y, hyU⟩ :=
    Topology.IsInducing.subtypeVal.inseparable_iff.1 hxy
  exact congrArg Subtype.val hi.eq

variable {R : Type u} [CommRing R] [TopologicalSpace R] [Algebra k R] {P : HuberPair R}
  {hP : P.IsSheafy}

/-- In a chart of `X` on an open set `U` with `Spa(R, R⁺)`, the valuation of `X` at a point `x`
of `U` compares the sections over `U` coming from two elements `a`, `b` of `R` as the point
`e(x)` of the adic spectrum, a valuation of `R`, compares `a` and `b`. -/
theorem IsSpaChart.valuation_germ_le_iff {U : Opens X.carrier}
    {e : X.toTopPresheafedSpace.restrict U.isOpenEmbedding ≅
      (Spa.valuedSpace P hP).toPresheafedSpace}
    (he : X.IsSpaChart U P hP e) (x : U) (a b : R) :
    X.valuation x.1 (X.presheaf.germ
        (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj ⊤)) x.1
        ⟨x, trivial, rfl⟩ (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ a))) ≤
      X.valuation x.1 (X.presheaf.germ
        (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj ⊤)) x.1
        ⟨x, trivial, rfl⟩ (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ b))) ↔
      (e.hom.base x : Spa P).1.vle a b :=
  (he.2 x ⊤ trivial _ _).trans
    (StalkValuation.stalkRel_germ_toStructureSections_iff (e.hom.base x) a b)

/-- In a chart of `X` on an open set `U` with `Spa(R, R⁺)`, the sections over `U` coming from
elements of `R⁺` have absolute value at most `1` at every point of `U`. -/
theorem IsSpaChart.valuation_germ_le_one_of_mem_plus {U : Opens X.carrier}
    {e : X.toTopPresheafedSpace.restrict U.isOpenEmbedding ≅
      (Spa.valuedSpace P hP).toPresheafedSpace}
    (he : X.IsSpaChart U P hP e) (x : U) {a : R} (ha : a ∈ P.plus) :
    X.valuation x.1 (X.presheaf.germ
        (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj ⊤)) x.1
        ⟨x, trivial, rfl⟩ (e.hom.c.app (op ⊤) (Spa.toStructureSections P _ a))) ≤ 1 := by
  have h := (he.valuation_germ_le_iff x a 1).2 ((e.hom.base x : Spa P).2.2 a ha)
  have h1 : e.hom.c.app (op ⊤) (Spa.toStructureSections P _ 1) =
      (1 : X.presheaf.obj (op (U.isOpenEmbedding.isOpenMap.functor.obj
        ((Opens.map e.hom.base).obj ⊤)))) := by
    rw [map_one]
    exact (e.hom.c.app (op ⊤)).1.map_one
  exact h.trans_eq ((congrArg (fun s => X.valuation x.1 (X.presheaf.germ
    (U.isOpenEmbedding.isOpenMap.functor.obj ((Opens.map e.hom.base).obj ⊤)) x.1
      ⟨x, trivial, rfl⟩ s)) h1).trans (by rw [map_one, map_one]))

/-- An isomorphism in `(V)` of `X` with the affinoid adic space `Spa(R, R⁺)` is a chart of `X`
on the whole space. -/
theorem IsSpaIso.isSpaChart_top
    {e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace}
    (he : X.IsSpaIso P hP e) :
    X.IsSpaChart ⊤ P hP (X.toTopPresheafedSpace.restrictTopIso ≪≫ e) := by
  refine ⟨fun V c => ?_, fun x V hx a b => ?_⟩
  · exact (congrArg (X.presheaf.map ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app
      ((Opens.map e.hom.base).obj V)).op) (he.1 V c)).trans (X.map_algebraMap _ c)
  · refine Iff.trans ?_ (he.2 x.1 V hx a b)
    have ha := congrArg (X.valuation x.1) (TopCat.Presheaf.germ_res_apply X.presheaf
      ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app ((Opens.map e.hom.base).obj V))
      x.1 ⟨x, hx, rfl⟩ (e.hom.c.app (op V) a))
    have hb := congrArg (X.valuation x.1) (TopCat.Presheaf.germ_res_apply X.presheaf
      ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app ((Opens.map e.hom.base).obj V))
      x.1 ⟨x, hx, rfl⟩ (e.hom.c.app (op V) b))
    exact iff_of_eq (congrArg₂ (· ≤ ·) ha hb)

/-- Every affinoid adic space over `k` is an adic space over `k`. -/
theorem IsAffinoid.isAdicSpace (h : X.IsAffinoid) : X.IsAdicSpace := by
  obtain ⟨R, _, _, _, P, hP, e, he⟩ := h
  exact fun x => ⟨⊤, trivial, R, _, _, _, P, hP, _, he.isSpaChart_top⟩

/-- An isomorphism of `X` with `Spa(R, R⁺)` is an isomorphism in `(V)` exactly when it is a chart
of `X` on the whole space. -/
theorem isSpaChart_top_iff
    {e : X.toTopPresheafedSpace ≅ (Spa.valuedSpace P hP).toPresheafedSpace} :
    X.IsSpaChart ⊤ P hP (X.toTopPresheafedSpace.restrictTopIso ≪≫ e) ↔ X.IsSpaIso P hP e := by
  refine ⟨fun he => ⟨fun V c => ?_, fun x V hx a b => ?_⟩, IsSpaIso.isSpaChart_top⟩
  · have hi : Function.Injective (X.presheaf.map
        ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app
          ((Opens.map e.hom.base).obj V)).op) := by
      have : IsIso ((Opens.isOpenEmbedding (⊤ : Opens X.carrier)).isOpenMap.adjunction.counit.app
          ((Opens.map e.hom.base).obj V)) :=
        ⟨homOfLE fun y hy => ⟨⟨y, trivial⟩, hy, rfl⟩, rfl, rfl⟩
      exact ((isIso_iff_bijective _).1 ((forget CommRingCat).map_isIso (X.presheaf.map
        ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app
          ((Opens.map e.hom.base).obj V)).op))).1
    exact hi ((he.1 V c).trans (X.map_algebraMap _ c).symm)
  · refine Iff.trans ?_ (he.2 ⟨x, trivial⟩ V hx a b)
    have ha := congrArg (X.valuation x) (TopCat.Presheaf.germ_res_apply X.presheaf
      ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app ((Opens.map e.hom.base).obj V))
      x ⟨⟨x, trivial⟩, hx, rfl⟩ (e.hom.c.app (op V) a))
    have hb := congrArg (X.valuation x) (TopCat.Presheaf.germ_res_apply X.presheaf
      ((Opens.isOpenEmbedding ⊤).isOpenMap.adjunction.counit.app ((Opens.map e.hom.base).obj V))
      x ⟨⟨x, trivial⟩, hx, rfl⟩ (e.hom.c.app (op V) b))
    exact iff_of_eq (congrArg₂ (· ≤ ·) ha.symm hb.symm)

/-- An object of `(V)` is an affinoid adic space exactly when it has a chart on the whole space
with the adic spectrum of an affinoid `k`-algebra whose structure presheaf is a sheaf. -/
theorem isAffinoid_iff_exists_isSpaChart_top :
    X.IsAffinoid ↔
      haveI := IsNonarchimedeanField.of_normed k
      ∃ (R : Type u) (_ : CommRing R) (_ : TopologicalSpace R) (_ : Algebra k R)
        (P : AffinoidAlgebra k R) (hP : P.toHuberPair.IsSheafy)
        (e : X.toTopPresheafedSpace.restrict (⊤ : Opens X.carrier).isOpenEmbedding ≅
          (Spa.valuedSpace P.toHuberPair hP).toPresheafedSpace),
        X.IsSpaChart ⊤ P.toHuberPair hP e := by
  refine ⟨fun ⟨R, _, _, _, P, hP, e, he⟩ => ⟨R, _, _, _, P, hP, _, he.isSpaChart_top⟩,
    fun ⟨R, _, _, _, P, hP, e, he⟩ =>
      ⟨R, _, _, _, P, hP, X.toTopPresheafedSpace.restrictTopIso.symm ≪≫ e,
        isSpaChart_top_iff.1 ?_⟩⟩
  rwa [Iso.self_symm_id_assoc]

end General

section Examples

/-- The one-point object of `(V)` over `ℚ₂` with ring of sections `ℚ₂` and the `2`-adic absolute
value on its stalk, the affinoid adic space `Spa(ℚ₂, ℤ₂)`, is an adic space over `ℚ₂`. -/
theorem isAdicSpace_point_padic : (Test.point ℚ_[2] ℚ_[2]).IsAdicSpace :=
  isAffinoid_point_padic.isAdicSpace

/-- For every complete nonarchimedean field `k`, the point `Spa(k, k°)` is an adic space
over `k`. -/
theorem isAdicSpace_point (k : Type u) [NontriviallyNormedField k] [IsUltrametricDist k]
    [CompleteSpace k] : (Test.point k k).IsAdicSpace :=
  (isAffinoid_point k).isAdicSpace

/-- There is an adic space over `ℚ₂` that has a point. -/
theorem exists_nonempty_isAdicSpace :
    ∃ X : ValuedSpaceOver.{0, 0} ℚ_[2], Nonempty X.carrier ∧ X.IsAdicSpace :=
  ⟨Test.point ℚ_[2] ℚ_[2], ⟨PUnit.unit⟩, isAdicSpace_point_padic⟩

open SheafyHuberPairs in
/-- The disjoint union of copies of the point `Spa(ℚ₂, ℤ₂)`, one for each point of a discrete
space `X`, is an adic space over `ℚ₂`: each one-point open set carries a chart with
`Spa(ℚ₂, ℤ₂)`. -/
theorem isAdicSpace_points_padic (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    (Test.points ℚ_[2] ℚ_[2] X).IsAdicSpace := fun x => by
  obtain ⟨e, he⟩ := Test.nonempty_spaChart_points ℚ_[2] ℚ_[2] (X := X) x huberPair₂ isSheaf₂
    padicPoint eq_padicPoint (vle_iff₂ padicPoint)
    (Spa.bijective_toStructureSections_univ huberPair₂).1
    (Spa.bijective_toStructureSections_univ huberPair₂).2 zero_eq_one_structureSections_empty₂
  exact ⟨Test.singletonOpens ℚ_[2] ℚ_[2] x, rfl, ℚ_[2], _, _, _, ⟨huberPair₂, continuous_id⟩,
    isSheaf₂, e, he⟩

/-- An adic space over `ℚ₂` need not be quasi-compact: the disjoint union of countably many
copies of the point `Spa(ℚ₂, ℤ₂)` is an adic space over `ℚ₂` on an infinite discrete space. -/
theorem exists_isAdicSpace_not_compactSpace :
    ∃ X : ValuedSpaceOver.{0, 0} ℚ_[2], X.IsAdicSpace ∧ ¬ CompactSpace X.carrier :=
  ⟨Test.points ℚ_[2] ℚ_[2] ℕ, isAdicSpace_points_padic ℕ, fun h =>
    (not_compactSpace_iff (X := ℕ)).2 inferInstance h⟩

/-- The space with two points and the indiscrete topology, with the constant sheaf `k` and the
norm of `k` as valuation of both stalks, is an object of `(V)` over `k` that is not an adic
space over `k`: its space is not T0. -/
theorem not_isAdicSpace_indiscretePair (k : Type u) [NontriviallyNormedField k]
    [IsUltrametricDist k] [CompleteSpace k] : ¬ (Test.indiscretePair k).IsAdicSpace :=
  fun h => Test.IndiscretePair.not_t0Space h.t0Space

end Examples

end AlgebraicGeometry.ValuedSpaceOver
