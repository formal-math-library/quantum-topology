/-
The Chern–Weil class of an invariant form is unique.
-/
import Canon.Lemmas.ChernSimons.ChernWeil.Existence
import Canon.Lemmas.ChernSimons.ChernWeil.Stages
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Geometry.Manifold.PeriodRealisation.Retraction

/-!
# The Chern–Weil class is unique

The periods of the Chern–Weil forms of all bundles over manifolds determine a class in `H⁴(BG; ℝ)`:
every cycle of the universal base comes from the base of the frames of `ℂ^N` for some `N`, a
manifold of finite dimension, and there it is homologous to a smooth cycle.

## Main results

* `Manifold.isDominatedNear_of_isCompact`: domination of manifolds of finite dimension.
* `ChernSimons.IsChernWeilClass.unique`: the class of an invariant form is unique.
-/

open Bundle MulOpposite AlgebraicTopology Manifold ChernSimons.Universal SingularSubdivision
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace AlgebraicTopology

variable {X : Type*} [TopologicalSpace X] {k : ℕ}

/-- A cocycle has the same value on homologous chains. -/
theorem linearCombination_eq_of_sbdry_eq (φ : singularCocyclesB ℝ X ℝ k) {a c : singularChain X k}
    {w : SChain X (k + 1)} (hw : sbdry X k w =
      chainEquiv (TopCat.of X) k a - chainEquiv (TopCat.of X) k c) :
    Finsupp.linearCombination ℤ φ.1 a = Finsupp.linearCombination ℤ φ.1 c := by
  have h : singularChainBoundary X (k + 1) ((chainEquiv (TopCat.of X) (k + 1)).symm w) = a - c :=
    (chainEquiv (TopCat.of X) k).injective (by
      rw [chainEquiv_singularChainBoundary, LinearEquiv.apply_symm_apply, hw, map_sub])
  rw [← sub_eq_zero, ← map_sub, ← h, ← linearCombination_singularCoboundary_eq (R := ℝ),
    LinearMap.mem_ker.1 φ.2, Finsupp.linearCombination_zero, LinearMap.zero_apply]

end AlgebraicTopology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A manifold without boundary of finite dimension is dominated near every compact set. -/
theorem isDominatedNear_of_isCompact {K : Set M} (hK : IsCompact K) : IsDominatedNear I K := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (⊥ : TopologicalSpace.Opens M) := ⟨fun x => x.2⟩
    have : IsEmpty (⊥ : TopologicalSpace.Opens ℝ) := ⟨fun x => x.2⟩
    exact ⟨⊥, ℝ, inferInstance, inferInstance, ⊥, isEmptyElim, isEmptyElim,
      fun x => isEmptyElim x.2, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x.2, fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  obtain ⟨d, ι, U, r, W, hι, hU, hr, hW, hKW, hrι⟩ :=
    exists_smooth_retraction_near_isCompact (I := I) hK
  exact ⟨⟨W, hW⟩, EuclideanSpace ℝ (Fin d), _, _, ⟨U, hU⟩, fun x => ⟨ι x, (hrι x x.2).1⟩,
    fun y => r y, fun p => p.2, hKW,
    (ContMDiff.subtypeVal_comp_iff _ _).1 (hι.comp contMDiff_subtype_val),
    hr.comp_contMDiff contMDiff_subtype_val fun y => y.2,
    contMDiff_subtype_val.comp contMDiff_snd, fun _ => rfl, fun x => (hrι x x.2).2.symm⟩

end Manifold

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {pol : LieGroup.InvariantQuadraticForm I G}

variable (pol) in
/-- The value of a Chern–Weil class of `pol` on a cycle of the universal base depends on `pol`
alone. -/
theorem exists_forall_isChernWeilClass_eq (R : FrameRep I G) {γ : C(frameBase R EllTwo, BG)}
    (hγ : letI : MulAction G (frameBundle R EllTwo).E :=
        MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
      IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R EllTwo).proj γ)
    {c : singularChain (frameBase R EllTwo) 4} (hc : singularChainBoundary _ 4 c = 0) :
    ∃ r : ℝ, ∀ α : singularCocyclesB ℝ BG ℝ 4,
      IsChernWeilClass I G ξ pol (Submodule.Quotient.mk α) →
        Finsupp.linearCombination ℤ (singularCocycleMap ℝ ℝ 4 γ α).1 c = r := by
  let _ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
      MulAction G (frameBundle R K).E := MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  obtain ⟨N, -, z, hz, v, hv⟩ := exists_homologous_finiteBase R (k := 3)
    (z := chainEquiv (TopCat.of (frameBase R EllTwo)) 4 c) (by
      rw [← chainEquiv_singularChainBoundary, hc, map_zero])
  have := finiteDimensional_frameModel R (EuclideanSpace ℂ (Fin N))
  obtain ⟨b, hb, u, hu⟩ := exists_smooth_cycle_of_isDominatedNear
    (I := 𝓘(ℝ, frameModel R (EuclideanSpace ℂ (Fin N))))
    (fun K hK => isDominatedNear_of_isCompact hK) hz
  have hj := contMDiff_frameBaseMap R (coordIncl N) (adjoint_coordIncl_comp N)
  let j : C(frameBase R (EuclideanSpace ℂ (Fin N)), frameBase R EllTwo) := ⟨_, hj.continuous⟩
  have hγj : IsPrincipalBundle.IsClassifyingMap G ξ
      (frameBundle R (EuclideanSpace ℂ (Fin N))).proj (γ.comp j) :=
    hγ.comp (frameBundle R _).isPrincipalBundle_inv
      ⟨FrameSpace.map (coordIncl N) (adjoint_coordIncl_comp N),
        (FrameSpace.contMDiff_map _ (adjoint_coordIncl_comp N)).continuous⟩
      (fun g F => FrameSpace.map_smul (coordIncl N) (adjoint_coordIncl_comp N) (op g⁻¹) F) j
      fun F => frameProj_map R _ (adjoint_coordIncl_comp N) F
  obtain ⟨Ω, -, hΩ⟩ :=
    (isConnection_frameConnection R (EuclideanSpace ℂ (Fin N))).exists_baseForm pol
  refine ⟨chainIntegral _ Ω b, fun α h => ?_⟩
  rw [h _ _ _ _ _ (isConnection_frameConnection R _) Ω hΩ _ hγj α rfl b hb,
    ← linearCombination_eq_of_sbdry_eq (a := toSingularChain 4 (pushChain hj 4 b))
      (w := push j 5 u + v) _ (by
        rw [map_add, ← push_sbdry, hu, hv, map_sub, chainEquiv_toSingularChain,
          StatementNotions.CurveArea.toSChain_pushChain]
        abel), toSingularChain_pushChain, linearCombination_singularChainPush,
    sum_singularCochainMap]
  rfl

/-- **The Chern–Weil class is unique.** -/
theorem IsChernWeilClass.unique [T2Space G] (hξ : IsUniversalPrincipalBundle G ξ)
    {w w' : singularCohomologyB ℝ BG ℝ 4}
    (h : IsChernWeilClass I G ξ pol w) (h' : IsChernWeilClass I G ξ pol w') : w = w' := by
  obtain ⟨R⟩ := exists_frameRep I G
  have := secondCountableTopology_ellTwo
  have : RegularSpace (frameBundle R EllTwo).E :=
    (FrameSpace.isOpenEmbedding_coe (R := R) (K := EllTwo)).isInducing.regularSpace
  have : SecondCountableTopology (frameBundle R EllTwo).E :=
    inferInstanceAs (SecondCountableTopology (FrameSpace R EllTwo))
  obtain ⟨γ, hγ⟩ := (frameBundle R EllTwo).exists_isClassifyingMap_inv hξ
  let _ : MulAction G (frameBundle R EllTwo).E :=
    MulAction.compHom _ (MulEquiv.inv' G).toMonoidHom
  obtain ⟨e, he⟩ := hγ.exists_homotopyEquiv (isUniversalPrincipalBundle_frameBundle R)
  refine (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 4 e).injective ?_
  rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
    singularCohomologyB.equivOfHomotopyEquiv_apply, he]
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq w
  obtain ⟨α', rfl⟩ := singularCohomologyB.exists_mk_eq w'
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff]
  obtain ⟨χ, -, hχ⟩ := exists_isVanishingOn_coboundary_eq (R := ℝ)
    (S := (∅ : Set (frameBase R EllTwo))) (Module.Baer.of_divisible ℝ) (m := 3)
    (φ := (singularCocycleMap ℝ ℝ 4 γ α).1 - (singularCocycleMap ℝ ℝ 4 γ α').1) fun c hc => by
      obtain ⟨r, hr⟩ := exists_forall_isChernWeilClass_eq pol R hγ
        (eq_zero_of_mem_singularChainsIn_of_disjoint
          (disjoint_bot_left (a := (∅ : Set (frameBase R EllTwo)))) hc hc)
      rw [linearCombination_sub_cochain, hr α h, hr α' h', sub_self]
  exact mem_singularCoboundaries_succ.2 ⟨χ, hχ⟩

end ChernSimons

end
