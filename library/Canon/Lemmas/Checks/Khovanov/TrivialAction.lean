/-
Equivariant cohomology for a trivial action, and for the trivial group.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant

/-!
# Equivariant cohomology for a trivial action

Khovanov's systems `(R_G, A_G)` are the cohomology rings of `BG` and of `EG ×_G S²`, joined by the
pull-back `KhovanovB.equivariantPullback`.  The first of them, `(ℤ, ℤ[X]/(X²))`, belongs to the
group with one element: there the pull-back is the structure map of the ordinary cohomology of the
sphere over that of a point.  More generally, for an action that moves no point the space
`EG ×_G X` is the product `BG × X`, and the pull-back is that along the first coordinate.

## Main statements

* `Checks.TrivialAction.exists_ringEquiv_prod`: the pull-back for a trivial action.
* `Checks.TrivialAction.exists_ringEquiv_of_subsingleton`: the pull-back for the trivial group.
-/

open AlgebraicTopology MulAction Topology DirectSum KhovanovB

namespace Checks.TrivialAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The second coordinate of the Borel construction of a trivial action. -/
def secondCoordinate (h : ∀ (g : G) (x : X), g • x = x) : C(borelSpace G X, X) where
  toFun := Quot.lift (fun p => p.2) fun p q ⟨g, hq⟩ => by
    subst hq
    exact (h g p.2).symm
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- For a trivial action `EG ×_G X` is the product `BG × X`. -/
theorem isHomeomorph_prodMk (h : ∀ (g : G) (x : X), g • x = x) :
    IsHomeomorph ((borelProjection X (G := G)).prodMk (secondCoordinate h)) := by
  have hq : IsOpenQuotientMap ((borelProjection X (G := G)).prodMk (secondCoordinate h)) :=
    IsOpenQuotientMap.of_comp BorelChart.continuous_mk BorelChart.isOpenQuotientMap_mk.surjective
      (ContinuousMap.continuous _)
      (IsOpenQuotientMap.prodMap ⟨MilnorJoin.surjective_proj, MilnorJoin.continuous_proj,
        MilnorJoin.isOpenMap_proj⟩ IsOpenQuotientMap.id)
  refine ⟨hq.continuous, hq.isOpenMap, fun y y' hy => ?_, hq.surjective⟩
  obtain ⟨e, x, rfl⟩ := BorelChart.exists_mk y
  obtain ⟨e', x', rfl⟩ := BorelChart.exists_mk y'
  obtain ⟨g, hg⟩ := MilnorJoin.proj_eq_proj_iff.1 (congrArg Prod.fst hy)
  obtain rfl : x = x' := congrArg Prod.snd hy
  exact (BorelChart.mk_eq_mk_iff.2 ⟨g, hg, h g x⟩).symm

/-- For an action that moves no point `H^*_G(X)` is the cohomology ring of `BG × X`, and the
pull-back from `BG` is that along the first coordinate. -/
theorem exists_ringEquiv_prod (h : ∀ (g : G) (x : X), g • x = x) :
    ∃ b : (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G × X) ℤ n) ≃+*
        ⨁ n, singularCohomologyB ℤ (borelSpace G X) ℤ n,
      ∀ r, b (singularCohomologyRingMap ℤ ContinuousMap.fst r) = equivariantPullback X r :=
  ⟨RingEquiv.ofBijective (singularCohomologyRingMap ℤ
    ((borelProjection X (G := G)).prodMk (secondCoordinate h))).toRingHom
      (singularCohomologyRingMap_bijective ℤ
        (isHomeomorph_prodMk h).homeomorph.toHomotopyEquiv),
    fun r => singularCohomologyRingMap_map ℤ _ _ r⟩

/-- For the group with one element, `H^*_G(pt)` is the cohomology of a point, `H^*_G(X)` is that of
`X`, and the pull-back is the one along the map from `X` to the point: with the sphere for `X` this
is the system `F₁`. -/
theorem exists_ringEquiv_of_subsingleton [Subsingleton G] :
    ∃ (a : (⨁ n, singularCohomologyB ℤ (MilnorJoin.Base G) ℤ n) ≃+*
        ⨁ n, singularCohomologyB ℤ PUnit.{1} ℤ n)
      (b : (⨁ n, singularCohomologyB ℤ (borelSpace G X) ℤ n) ≃+* ⨁ n, singularCohomologyB ℤ X ℤ n),
      ∀ r, b (equivariantPullback X r) =
        singularCohomologyRingMap ℤ (ContinuousMap.const X PUnit.unit) (a r) := by
  have hB : ContractibleSpace (MilnorJoin.Base G) := by
    have hp : IsHomeomorph (MilnorJoin.proj G) :=
      ⟨MilnorJoin.continuous_proj, MilnorJoin.isOpenMap_proj, fun x y hxy => by
        obtain ⟨g, rfl⟩ := MilnorJoin.proj_eq_proj_iff.1 hxy
        rw [Subsingleton.elim g 1, one_smul], MilnorJoin.surjective_proj⟩
    exact hp.homeomorph.symm.contractibleSpace
  obtain ⟨b₀, ⟨F⟩⟩ := id_nullhomotopic (MilnorJoin.Base G)
  let point : ContinuousMap.HomotopyEquiv PUnit.{1} (MilnorJoin.Base G) :=
    ⟨ContinuousMap.const _ b₀, ContinuousMap.const _ PUnit.unit, ContinuousMap.Homotopic.refl _,
      ⟨F.symm⟩⟩
  let fibre : ContinuousMap.HomotopyEquiv X (MilnorJoin.Base G × X) :=
    ⟨(ContinuousMap.const X b₀).prodMk (ContinuousMap.id X), ContinuousMap.snd,
      ContinuousMap.Homotopic.refl _, ⟨F.symm.prodMap (ContinuousMap.Homotopy.refl _)⟩⟩
  have h : ∀ (g : G) (x : X), g • x = x := fun g x => by rw [Subsingleton.elim g 1, one_smul]
  let total := fibre.trans (isHomeomorph_prodMk h).homeomorph.symm.toHomotopyEquiv
  have htotal : (borelProjection X).comp total.toFun =
      point.toFun.comp (ContinuousMap.const X PUnit.unit) := by
    ext x
    exact congrArg Prod.fst ((isHomeomorph_prodMk h).homeomorph.apply_symm_apply (b₀, x))
  refine ⟨RingEquiv.ofBijective (singularCohomologyRingMap ℤ point.toFun).toRingHom
    (singularCohomologyRingMap_bijective ℤ point), RingEquiv.ofBijective
      (singularCohomologyRingMap ℤ total.toFun).toRingHom
        (singularCohomologyRingMap_bijective ℤ total), fun r => ?_⟩
  refine (singularCohomologyRingMap_map ℤ _ _ r).trans ?_
  rw [htotal]
  exact (singularCohomologyRingMap_map ℤ _ _ r).symm

end Checks.TrivialAction
