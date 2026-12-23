/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.CapWeight
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData
import Canon.DefectTQFT.HQFT.Surgery.Theory
import Canon.Lemmas.Supplements.GraphHQFT.LagrangianExchange

/-!
# The weight of a composite along a surface and of a capped disjoint union

An extended graph out of a surface, read backwards, fills the surface with the opposite orientation.
The composite with a graph that fills the surface has the weight of their disjoint union with the
elbow glued on.

## Main results

* `ComplementaryLemmas.ExtendedQuotient.isComposite_capW`: the weights agree.
-/

open Set AlgebraicTopology CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
open DefectTQFT.ExtendedXSurface DefectTQFT.ExtendedColouredXGraph FurtherTheory.GraphHQFT
open FieldTheoryResults.HQFTUnique ShortProofs.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.ExtendedQuotient

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- All classes restrict into a subspace of the cohomology of an empty surface. -/
theorem map_comap_restrict {L M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o o' : Bool}
    (f : L.EndIso P o) (g : M.EndIso P o') (hL : IsEmpty L.M)
    (V : Submodule ℝ (singularCohomologyB ℝ L.M ℝ 1)) :
    (V.comap (restrict f)).map (restrict g) = LinearMap.range (restrict g) := by
  have := subsingleton_singularCohomology_of_subsingleton ℝ L.M ℝ one_ne_zero
  refine (congrArg (Submodule.map (restrict g)) (eq_top_iff.2 fun c _ => ?_)).trans
    (Submodule.map_top _)
  exact (congrArg (· ∈ V) (Subsingleton.elim (restrict f c) 0)).mpr (zero_mem V)

/-- The range of a map that is the direct sum of two. -/
theorem range_eq_of_splitting {V V₁ V₂ W W₁ W₂ : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂] {b : W →ₗ[ℝ] V}
    {b₁ : W₁ →ₗ[ℝ] V₁} {b₂ : W₂ →ₗ[ℝ] V₂} {p₁ : V →ₗ[ℝ] V₁} {p₂ : V →ₗ[ℝ] V₂} {q₁ : W →ₗ[ℝ] W₁}
    {q₂ : W →ₗ[ℝ] W₂} (hp : Function.Injective (p₁.prod p₂)) (hq : Function.Surjective (q₁.prod q₂))
    (h₁ : p₁ ∘ₗ b = b₁ ∘ₗ q₁) (h₂ : p₂ ∘ₗ b = b₂ ∘ₗ q₂) : LinearMap.range b =
      (LinearMap.range b₁).comap p₁ ⊓ (LinearMap.range b₂).comap p₂ := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨q₁ z, (LinearMap.congr_fun h₁ z).symm⟩, q₂ z, (LinearMap.congr_fun h₂ z).symm⟩
  · rintro ⟨⟨z₁, hz₁⟩, z₂, hz₂⟩
    obtain ⟨z, hz⟩ := hq (z₁, z₂)
    refine ⟨z, hp (Prod.ext ?_ ?_)⟩
    · exact (LinearMap.congr_fun h₁ z).trans ((congrArg b₁ (congrArg Prod.fst hz)).trans hz₁)
    · exact (LinearMap.congr_fun h₂ z).trans ((congrArg b₂ (congrArg Prod.snd hz)).trans hz₂)

/-- The classes of a disjoint union restrict to the surfaces of both parts as those of the parts. -/
theorem range_restrict_union {M N L : ExtendedXSurface X x}
    (U : M.DisjointUnion N L) {P : M.Filling S φ} {F : N.Filling S φ} {J : L.Filling S φ}
    (hJ : IsUnion U P F J) : LinearMap.range (restrict J.target) =
      (LinearMap.range (restrict P.target)).comap (singularCohomologyB.map ℝ ℝ 1
          ⟨U.toDisjointUnion.i, U.toDisjointUnion.isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
        (LinearMap.range (restrict F.target)).comap (singularCohomologyB.map ℝ ℝ 1
          ⟨U.toDisjointUnion.j, U.toDisjointUnion.isLocalDiffeomorph_j.contMDiff.continuous⟩) := by
  obtain ⟨⟨U₀, U₁, hi, hj, ⟨D⟩⟩, -⟩ := hJ
  refine range_eq_of_splitting (bijective_prod_map_surfaces U.toDisjointUnion).injective
    (bijective_prod_map_union D.toManifoldUnion).surjective ?_ ?_
  · refine (singularCohomologyB.map_comp ℝ ℝ 1 _ _).symm.trans
      (Eq.trans (congrArg (singularCohomologyB.map ℝ ℝ 1) (ContinuousMap.ext fun m => ?_))
        (singularCohomologyB.map_comp ℝ ℝ 1 _ _))
    exact (congrArg J.target.toFun (hi m)).symm.trans (D.target_i.1 m)
  · refine (singularCohomologyB.map_comp ℝ ℝ 1 _ _).symm.trans
      (Eq.trans (congrArg (singularCohomologyB.map ℝ ℝ 1) (ContinuousMap.ext fun m => ?_))
        (singularCohomologyB.map_comp ℝ ℝ 1 _ _))
    exact (congrArg J.target.toFun (hj m)).symm.trans (D.target_j.1 m)

/-- The identity isomorphism of an extended surface is the identity on classes. -/
theorem map_isoRefl (M : ExtendedXSurface X x) : singularCohomologyB.map ℝ ℝ 1
      (⟨(isoRefl M).toXHomeomorph.toDiffeomorph,
        (isoRefl M).toXHomeomorph.toDiffeomorph.continuous⟩ :
        C(M.toXManifold.M, M.toXManifold.M)) = LinearMap.id :=
  singularCohomologyB.map_id ℝ ℝ 1 (X := M.toXManifold.M)

/-- On the doubled surface of the elbow the direct sum of two Lagrangian subspaces has the index of
the two. -/
theorem maslovIndexB_doubled (M : ExtendedXSurface X x)
    {βU : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (capW M 0).base₀.toXManifold.M ℝ 1)}
    (hβU : (toClosedSurface (capW M 0).base₀.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ βU)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)}
    (hβ : (toClosedSurface M.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ β)
    {A K : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)} (hA : β.IsLagrangianB A)
    (hK : β.IsLagrangianB K) :
    βU.maslovIndexB
        (A.comap (singularCohomologyB.map ℝ ℝ 1 ⟨(capUnion M.toXManifold).i,
            (capUnion M.toXManifold).isLocalDiffeomorph_i.contMDiff.continuous⟩) ⊓
          K.comap (singularCohomologyB.map ℝ ℝ 1 ⟨(capUnion M.toXManifold).j,
            (capUnion M.toXManifold).isLocalDiffeomorph_j.contMDiff.continuous⟩))
        (capW M 0).lagrangian₀ (capW M 0).forgetTarget.pullLagrangian =
      β.maslovIndexB A M.lagrangian K := by
  have e₁ := (congrArg (fun F => Submodule.comap F A) (map_isoRefl M)).trans (Submodule.comap_id _)
  have e₂ := (congrArg (fun F => Submodule.map F K) (map_isoRefl (revSurface M))).trans
    (Submodule.map_id _)
  have e₃ := (congrArg (fun F => Submodule.map F (capW M 0).forgetTarget.pullLagrangian)
    (map_isoRefl (capW M 0).base₀)).trans (Submodule.map_id _)
  have key := maslovIndexB_capped M (unionData M (revSurface M) (capUnion M.toXManifold))
    (isoRefl M) (isoRefl (revSurface M)) (isoRefl (capW M 0).base₀) (fun _ => rfl) (fun _ => rfl)
    hβU hβ (A := A) (e₁.symm ▸ hA) hK
  refine Eq.trans ?_ (key.trans (congrArg (fun A => β.maslovIndexB A M.lagrangian K) e₁))
  refine congr (congrArg₂ βU.maslovIndexB ?_ rfl) e₃.symm
  exact congrArg (fun K' : Submodule ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1) =>
    Submodule.comap _ A ⊓ Submodule.comap _ K') e₂.symm

/-- The classes of a filling restrict to a Lagrangian subspace. -/
theorem isLagrangianB_range_target {M : ExtendedXSurface X x} (P : M.Filling S φ)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)}
    (hβ : (toClosedSurface M.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.IsLagrangianB (LinearMap.range (restrict P.target)) := by
  have he : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  obtain ⟨β₀, hβ₀, h₀⟩ := (empty X x).isLagrangian
  refine (congrArg β.IsLagrangianB ?_).mp ((Supplements.GraphHQFT.underlyingBordism
    P.toCobordism).isLagrangianB_pushLagrangian hβ₀ hβ h₀)
  exact (Supplements.GraphHQFT.pushLagrangian_underlyingBordism P.toCobordism
    (empty X x).lagrangian).trans (map_comap_restrict P.source P.target he _)

/-- The classes of a graph out of a surface restrict to a Lagrangian subspace. -/
theorem isLagrangianB_range_source {M : ExtendedXSurface X x}
    (R : ExtendedColouredXGraph (M.coloured S φ) ((empty X x).coloured S φ))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.toXManifold.M ℝ 1)}
    (hβ : (toClosedSurface M.toXManifold).IsCupPairing (p := 1) (q := 1) ℝ β) :
    β.IsLagrangianB (LinearMap.range (restrict R.source)) := by
  have he : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  obtain ⟨β₀, hβ₀, h₀⟩ := (empty X x).isLagrangian
  refine (congrArg β.IsLagrangianB ?_).mp ((Supplements.GraphHQFT.underlyingBordism
    R.toCobordism).isLagrangianB_pullLagrangian hβ hβ₀ h₀)
  exact (Supplements.GraphHQFT.pullLagrangian_underlyingBordism R.toCobordism
    (empty X x).lagrangian).trans (map_comap_restrict R.target R.source he _)

/-- **The weights of the two ways to compose agree.**  Let `Q` be composed of `P` and `R` along the
surface `M`, and let `F` be a filling of `M` with the opposite orientation that has the weight of
`R` and whose classes have the same restrictions to `M`.  If the elbow is glued to the disjoint
union of `P` and `F`, then the result has the weight of `Q`. -/
theorem isComposite_capW {M : ExtendedXSurface X x} {P : M.Filling S φ}
    {R : ExtendedColouredXGraph (M.coloured S φ) ((empty X x).coloured S φ)}
    {Q : (empty X x).Filling S φ} {F : (revSurface M).Filling S φ}
    {J : (capW M 0).base₀.Filling S φ} {Q' : (capW M 0).base₁.Filling S φ}
    (hQ : P.IsComposite R Q) (hF : F.weight = R.weight)
    (hr : LinearMap.range (restrict F.target) = LinearMap.range (restrict R.source))
    (hJ : IsUnion (unionData M (revSurface M) (capUnion M.toXManifold)) P F J)
    (hQ' : Nonempty (J.toCobordism.Composite
      (ExtendedColouredXGraph.ofXCobordism S φ (capW M 0)).toCobordism Q'.toCobordism))
    (hw : Q'.weight = Q.weight) : J.IsComposite (.ofXCobordism S φ (capW M 0)) Q' := by
  obtain ⟨-, β, hβ, h⟩ := hQ
  obtain ⟨βU, hβU, -⟩ := (capW M 0).isLagrangian₀
  refine ⟨hQ', βU, hβU, ?_⟩
  have he : IsEmpty (empty X x).toXManifold.M := isEmpty_empty
  have key := maslovIndexB_doubled M hβU hβ (isLagrangianB_range_target P hβ)
    (hr ▸ isLagrangianB_range_source R hβ)
  have e₁ := map_comap_restrict P.source P.target he (empty X x).lagrangian
  have e₂ := (map_comap_restrict R.target R.source he (empty X x).lagrangian).trans hr.symm
  have e₃ := (map_comap_restrict J.source J.target he (empty X x).lagrangian).trans
    (range_restrict_union _ hJ)
  have e₄ := congr (congrArg₂ β.maslovIndexB e₁ (rfl : M.lagrangian = _)) e₂
  have e₅ := (congrArg (fun A => βU.maslovIndexB A (capW M 0).lagrangian₀
    (capW M 0).forgetTarget.pullLagrangian) e₃).trans (key.trans e₄.symm)
  have hJw : J.weight = P.weight + F.weight := hJ.2
  have aux : ∀ {q q' p r f j m m' : ℤ}, q = p + r - m → f = r → j = p + f → q' = q → m' = m →
      q' = j + 0 - m' := by
    intros
    omega
  exact aux h hF hJw hw e₅

end ComplementaryLemmas.ExtendedQuotient

end
