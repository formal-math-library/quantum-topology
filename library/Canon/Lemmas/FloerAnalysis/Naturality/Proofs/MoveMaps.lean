/-
The chain maps of moves induce the maps of moves on Floer groups.
-/
import Canon.Lemmas.SharedLemmasB.ContinuationMaps
import Canon.Lemmas.FloerTheory.Naturality.System.InducedMaps
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Supplements.StripFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.CrossingClass.Proofs.KeepsClass

/-!
# The maps of moves on complexes and on Floer groups

`FloerAnalysis.ElementaryMove.IsMap` assigns maps of Floer groups to the moves of a based manifold,
and `FloerAnalysis.ElementaryMove.IsChainMap` assigns maps of complexes to them.  A map of complexes
assigned to a move induces exactly one map of Floer groups, and this is assigned to the same move.

## Main results

* `FloerAnalysis.ElementaryMove.IsChainMap.existsUnique_isMap`: the comparison.
-/

open HeegaardFloer SharedLemmasB.ContinuationMaps
open scoped Manifold ContDiff Polynomial

namespace FloerAnalysis

/-- A map commutes with differentials if it does so after a surjective chain map. -/
private theorem comp_eq_of_surjective {R M N P : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] {d : M →ₗ[R] M}
    {d' : N →ₗ[R] N} {d'' : P →ₗ[R] P} {ψ : M →ₗ[R] N} {F : N →ₗ[R] P}
    (hs : Function.Surjective ψ) (h : ψ ∘ₗ d = d' ∘ₗ ψ)
    (h' : (F ∘ₗ ψ) ∘ₗ d = d'' ∘ₗ F ∘ₗ ψ) : F ∘ₗ d' = d'' ∘ₗ F := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := hs v
  exact (congrArg F (LinearMap.congr_fun h w).symm).trans (LinearMap.congr_fun h' w)

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
  {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **A stabilisation map of complexes** induces the stabilisation map of Floer groups, followed by
a continuation map. -/
theorem IsStabilisationChainMap.isStabilisationEdgeMap {K : StabilisationDatum n.diagram n.path}
    {ε : ℝ} {J' : n'.diagram.StructurePath} (h : IsStabilisationChainMap n n' K ε J' φ)
    (hg : n'.diagram.genus = n.diagram.genus + 1) (hm : InducesOnHomology φ m) :
    IsStabilisationEdgeMap n n' K ε J' m := by
  obtain ⟨hε, h, ψ, σ, hp, hψ, hσ, T, F, hF, hr, hφ⟩ := h
  -- the crossing is added by a bijection of the generators of the class
  obtain ⟨e, he⟩ := FloerTheory.NaturalityStabilisation.exists_generatorEquiv hp
  let e' : n.diagram.spinGenerators s ≃ n'.diagram.spinGenerators s := e.subtypeEquiv fun x =>
    FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s ((he x _).2 rfl)
  have hsurj : Function.Surjective ψ := by
    have h1 := levelMap_pointCoefficient_equiv e'
      (r := fun x y => K.AppendsCrossing ⟨ε, hε⟩ h x.1.1 y.1.1)
      (fun x y => (he x.1 y.1).trans ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩)
      f.levels
    rw [hψ]
    refine (congrArg (fun l : n.Chains →ₗ[ZMod 2] n'.Chains => Function.Surjective l) h1).mpr ?_
    exact Finsupp.mapDomain_surjective (e'.prodCongr (Equiv.refl f.levels)).surjective
  -- so the strips of the family give a map of complexes
  obtain ⟨c, hc⟩ := exists_inducesOnHomology (f := continuationChainMap n'.diagram f s F)
    (comp_eq_of_surjective hsurj hσ.1 hφ.2.1.2) (comp_eq_of_surjective hsurj hσ.2.1 hφ.2.1.1)
  subst hψ
  exact ⟨σ, c, ⟨hg, hε, h, hp, hσ⟩, ⟨T, F, hF, hr, hc⟩,
    (inducesOnHomology_congr hm hφ).unique (hc.comp hσ)⟩

namespace ElementaryMove.IsChainMap

variable {μ : ElementaryMove n n'}

/-- The maps of complexes assigned to moves are equivariant chain maps. -/
theorem isEquivariantChainMap (h : μ.IsChainMap φ) :
    IsEquivariantChainMap n.chainU n.chainDifferential n'.chainU n'.chainDifferential φ := by
  cases μ with
  | tautological => exact h.choose_spec.2.1
  | continuation =>
    obtain ⟨_, -, _, _, -, -, hφ⟩ := h
    exact hφ.1
  | deformation =>
    obtain ⟨_, _, _, _, _, -, hφ⟩ := h
    exact hφ.1
  | upper _ _ σ =>
    have h : IsUpperChainMap n n' σ φ := h
    unfold IsUpperChainMap at h
    obtain ⟨_, ⟨θ, hθ⟩, hφ⟩ := h.exists_path
    obtain ⟨⟨K, hK⟩, _, -, hd, hφ⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact (hφ K' hK').1
  | lower _ _ σ =>
    have h : IsLowerChainMap n n' σ φ := h
    unfold IsLowerChainMap at h
    obtain ⟨_, ⟨θ, hθ⟩, hφ⟩ := h.exists_path
    obtain ⟨⟨K, hK⟩, _, -, hd, hφ⟩ := hφ θ hθ 1 le_rfl
    obtain ⟨K', hK'⟩ := hd.nonempty_iff.2 ⟨⟨K, hK⟩⟩
    exact (hφ K' hK').1
  | stabilisation =>
    obtain ⟨_, _, _, _, -, -, -, _, _, -, -, hφ⟩ := h
    exact hφ.1
  | destabilisation =>
    obtain ⟨_, -, hφ⟩ := h
    exact hφ.2.1

/-- What a map of complexes assigned to a move induces on Floer groups is assigned to the move. -/
theorem isMap (h : μ.IsChainMap φ) (hm : InducesOnHomology φ m) : μ.IsMap m := by
  cases μ with
  | tautological _ _ d hd t =>
    obtain ⟨e, he, hφ⟩ := h
    exact ⟨FloerTheory.NaturalitySystem.pushesForward_of_isIsotopicToId hd s, e, he,
      inducesOnHomology_congr hm hφ⟩
  | continuation =>
    obtain ⟨_, -, T, K, hK, hr, hφ⟩ := h
    exact ⟨T, K, Supplements.isStripFamily_univ hK, hr, inducesOnHomology_congr hm hφ⟩
  | deformation =>
    obtain ⟨T, E, F, F', K, hK, hφ⟩ := h
    exact ⟨T, E, F, F', K, hK, inducesOnHomology_congr hm hφ⟩
  | upper =>
    obtain ⟨G, hG, hd, h⟩ := h
    refine ⟨G, hG, hd, fun J hJ => ⟨(h J hJ).1, fun θ hθ T hT => ?_⟩⟩
    obtain ⟨hK, G', hG', hd', h⟩ := (h J hJ).2 θ hθ T hT
    exact ⟨hK, G', hG', hd', fun K hK => inducesOnHomology_congr hm (h K hK)⟩
  | lower =>
    obtain ⟨G, hG, hd, h⟩ := h
    refine ⟨G, hG, hd, fun J hJ => ⟨(h J hJ).1, fun θ hθ T hT => ?_⟩⟩
    obtain ⟨hK, G', hG', hd', h⟩ := (h J hJ).2 θ hθ T hT
    exact ⟨hK, G', hG', hd', fun K hK => inducesOnHomology_congr hm (h K hK)⟩
  | stabilisation _ _ K _ _ ε J' hs _ => exact h.isStabilisationEdgeMap hs.1 hm
  | destabilisation _ _ K _ _ ε J' hs _ =>
    obtain ⟨ψ, hψ, hc, -, h₁, h₂⟩ := h
    obtain ⟨k, hk⟩ := exists_inducesOnHomology hc.2 hc.1
    exact ⟨.ofLinearMap k m ((inducesOnHomology_congr (hk.comp hm) h₂).unique .id)
      ((inducesOnHomology_congr (hm.comp hk) h₁).unique .id),
      hψ.isStabilisationEdgeMap hs.1 hk, rfl⟩

/-- **The maps of complexes assigned to moves give the maps of Floer groups assigned to them**: such
a map of complexes induces exactly one map of Floer groups, which is assigned to the same move. -/
theorem existsUnique_isMap (h : μ.IsChainMap φ) :
    ∃! m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup, InducesOnHomology φ m ∧ μ.IsMap m := by
  obtain ⟨m, hm⟩ := exists_inducesOnHomology h.isEquivariantChainMap.2 h.isEquivariantChainMap.1
  exact ⟨m, ⟨hm, h.isMap hm⟩, fun _ h' => h'.1.unique hm⟩

end ElementaryMove.IsChainMap

end FloerAnalysis
