/-
A rule for seeds on tagged arcs of a Farey set.
-/
import Canon.Lemmas.Cluster.Farey.TaggedInjective
import Canon.Lemmas.Cluster.Farey.TaggedSeedRule
import Canon.Lemmas.Cluster.Farey.TaggedStart

/-!
# The rule for seeds on tagged arcs

A triangulation with a seed of its matrix gives a rule for seeds, in the sense of
`Cluster.FlipSystem.SeedRule`, on every system of exchanges that is carried into the tagged arcs
and contains the triangulation: the variables of a cusp model of the triangulation, which
mutations keep and which separate the tagged arcs.

* `Cluster.Farey.exists_seedRule`: the rule.
-/

open Set Function FareySet FareySet.IdealTriangulation MarkedSurface ClusterAlgebra

namespace Cluster.Farey

variable {C G κ : Type*} [CircularOrder C] [Group G] [MulAction G C] [IsFareyAction G C]
  {S X ι : Type*} [TopologicalSpace S] [TopologicalSpace X] [MulAction G X]
  [SimplyConnectedSpace X] {p : X → S} {cusp : C → Filter X}
  {T : FareySet.IdealTriangulation G p cusp ι} {hι : T.HasEnoughEdges}
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- **A seed of a triangulation gives a rule for seeds** on a system of exchanges carried into
the tagged arcs, maximal sets to maximal sets. -/
theorem exists_seedRule {A' : Type*} {r' : A' → A' → Prop}
    (hr' : FlipSystem.HasExchanges r' κ) {j : A' → (T.arcSystem hι).Tagged} (hj : Injective j)
    (hmax : ∀ Z, FlipSystem.IsMaxCompatible r' Z → (T.arcSystem hι).IsTaggedTriangulation (j '' Z))
    {Y : κ → ArcOrbit C G} (hinj : Injective Y)
    (hY : (T.arcSystem hι).IsTriangulation (range Y)) {A : SemifieldSeed P F κ}
    (hB : IsArcMatrix ι p cusp Y A.B) {lab₁ : κ → A'}
    (hlab₁ : FlipSystem.IsLabelling r' lab₁) (h₁ : ∀ i, j (lab₁ i) = (T.arcSystem hι).tag (Y i)) :
    ∃ (φ : A' → F) (IsSeed : (κ → A') → SemifieldSeed P F κ → Prop),
      FlipSystem.SeedRule r' φ IsSeed ∧ IsSeed lab₁ A := by
  obtain ⟨V, e, D, _, H, π, M, E, -, -, -, hco, hR, hseed, -, -⟩ := exists_start hι hinj hY hB
  have hjlab : j ∘ lab₁ = fun i => (T.arcSystem hι).tag (Y i) := funext h₁
  refine ⟨fun a => M.taggedVar E (j a),
    fun lab B => FlipSystem.IsLabelling r' lab ∧ M.IsTaggedSeed E (j ∘ lab) B, ⟨?_, fun h => h.1,
      fun h => h.2.cluster_eq, ?_, ?_⟩, hlab₁, hjlab ▸ hseed⟩
  · -- exchanges of the system give exchanges of tagged arcs
    have hlift : ∀ {Z Z' : Set A'}, Relation.ReflTransGen (FlipSystem.IsExchange r') Z Z' →
        Relation.ReflTransGen (FlipSystem.IsExchange ArcSystem.Tagged.Compatible) (j '' Z)
          (j '' Z') := fun h => h.lift (image j) fun U U' ⟨hU, hU', x, hx, y, hy, he⟩ =>
      ⟨hmax _ hU, hmax _ hU', j x, mem_image_of_mem j hx, j y, by rwa [hj.mem_set_image],
        by rw [he, image_insert_eq, image_sdiff hj, image_singleton]⟩
    have hmem : ∀ a : A', ∃ Z, Relation.ReflTransGen
        (FlipSystem.IsExchange ArcSystem.Tagged.Compatible)
        (range fun i => (T.arcSystem hι).tag (Y i)) Z ∧ j a ∈ Z := fun a => by
      obtain ⟨Z, hZ, ha⟩ := hr'.exists_superset {a} (by simp)
      refine ⟨j '' Z, ?_, mem_image_of_mem j (ha (Finset.mem_coe.2 (Finset.mem_singleton_self a)))⟩
      rw [← hjlab, range_comp]
      exact hlift (hr'.connected hlab₁.2 hZ)
    intro a b hab
    refine hj (ArcSystem.eq_of_var_eq_of_recognition
      (IsSeed := fun lab B => M.IsTaggedSeed E lab B) (φ := M.taggedVar E)
      (fun h => h.cluster_eq) (fun h hne hT => h.mutate hR hco hne hT) hseed.isLabelling hseed
      ?_ (hmem a) (hmem b) hab)
    intro lab B σ T₀ hB hT₀ htri htag k hk
    obtain ⟨V', e', D', _, H', π', M', E', hV', hVι, hlabel, hco', hR', hseed', hν, hfold, -⟩ :=
      exists_start hι hT₀ htri (hB.isArcMatrix hT₀ htri htag)
    refine ⟨M'.taggedVar E', fun lab B => M'.IsTaggedSeed E' lab B, fun h => h.cluster_eq,
      fun h hne hT => h.mutate hR' hco' hne hT, hseed', fun γ hγ => ?_⟩
    refine CuspModel.eq_tag_of_taggedVar_eq hlabel hVι hV' htri hν hfold ?_ hk hγ
    rw [← hseed'.cluster_eq]
    exact B.algebraicIndependent.injective
  · intro lab B k γ h hne hZ
    refine ⟨(h.1.update hr' hne hZ).2, ?_⟩
    rw [comp_update]
    refine h.2.mutate hR hco (hj.ne hne) ?_
    rw [← comp_update, range_comp]
    exact hmax _ hZ
  · intro lab B B' σ h h'
    exact h.2.relabel σ h'.2

end Cluster.Farey
