import Canon.Cluster.SemifieldClusterComplex
import Canon.Lemmas.Cluster.SemifieldSeed.FlipSystem

/-!
# The cluster complex and the exchange graph of a system of flips

When a seed rule on a system of flips reaches an initial seed, the cluster variables are in
bijection with the labels so that the simplices of the cluster complex are the finite nonempty
compatible sets, and the exchange graph is isomorphic to the graph of exchanges of maximal sets,
each class of seeds going to the labels of its cluster and each variable to the label that names
it.
-/

namespace Cluster.FlipSystem

open ClusterAlgebra Function

variable {A : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {r : A → A → Prop}
  {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {φ : A → F} {IsSeed : (ι → A) → SemifieldSeed P F ι → Prop}
  {S₀ A₁ : SemifieldSeed P F ι} {T₁ : ι → A}

/-- A seed rule identifies the cluster variables with the labels, the cluster complex with the
complex of compatible sets, and the exchange graph with any graph on the maximal sets in which
two are joined when each has one member outside the other. -/
theorem SeedRule.exists_iso (h : SeedRule r φ IsSeed) (hr : HasExchanges r ι)
    (h₁ : IsSeed T₁ A₁) (hA₁ : S₀.Reachable A₁) {p : Set A → Prop}
    (hp : ∀ X, p X ↔ IsMaxCompatible r X) (G : SimpleGraph {X : Set A // p X})
    (hG : ∀ X Y, G.Adj X Y ↔ (X.1 \ Y.1).ncard = 1 ∧ (Y.1 \ X.1).ncard = 1) :
    ∃ (e : {z : F // z ∈ S₀.clusterVariables} ≃ A) (ψ : S₀.exchangeGraph ≃g G),
      (∀ s, s ∈ S₀.clusterComplex ↔
        (s.map e.toEmbedding).Nonempty ∧ (↑(s.map e.toEmbedding) : Set A).Pairwise r) ∧
      (∀ C, (ψ C).1 = e '' SemifieldSeed.SeedClass.cluster C) ∧ ∀ z, φ (e z) = z.1 := by
  classical
  have hV := h.clusterVariables_eq hr h₁ hA₁
  let e : {z : F // z ∈ S₀.clusterVariables} ≃ A :=
    ((Equiv.ofInjective φ h.injective).trans (Equiv.setCongr hV.symm)).symm
  have he : ∀ z, φ (e z) = z.1 := fun z =>
    congrArg Subtype.val (e.symm_apply_apply z)
  have hrange : ∀ (S : SemifieldSeed P F ι) (T : ι → A), IsSeed T S →
      e '' {z | z.1 ∈ Set.range S.x} = Set.range T := by
    intro S T hT
    ext a
    constructor
    · rintro ⟨z, ⟨i, hi⟩, rfl⟩
      refine ⟨i, h.injective ?_⟩
      rw [he, ← hi, h.cluster_eq hT]
      rfl
    · rintro ⟨i, rfl⟩
      refine ⟨e.symm (T i), ⟨i, ?_⟩, e.apply_symm_apply _⟩
      have := he (e.symm (T i))
      rw [e.apply_symm_apply] at this
      rw [← this, h.cluster_eq hT]
      rfl
  have hcl : ∀ C : S₀.SeedClass, ∃ (S : SemifieldSeed P F ι) (hS : S₀.Reachable S) (T : ι → A),
      IsSeed T S ∧ C = SemifieldSeed.SeedClass.mk S₀ S hS ∧
        e '' SemifieldSeed.SeedClass.cluster C = Set.range T := by
    rintro ⟨S, hS⟩
    obtain ⟨T, hT⟩ := h.exists_isSeed_of_reachable hr h₁ hA₁ hS
    exact ⟨S, hS, T, hT, rfl, hrange S T hT⟩
  let toMax : S₀.SeedClass → {X : Set A // p X} := fun C =>
    ⟨e '' SemifieldSeed.SeedClass.cluster C, by
      obtain ⟨S, hS, T, hT, -, hc⟩ := hcl C
      rw [hc, hp]
      exact (h.isLabelling hT).2⟩
  have hmk : ∀ (S : SemifieldSeed P F ι) (hS : S₀.Reachable S) (T : ι → A), IsSeed T S →
      (toMax (SemifieldSeed.SeedClass.mk S₀ S hS)).1 = Set.range T := fun S _ T hT =>
    hrange S T hT
  have hbij : Bijective toMax := by
    constructor
    · intro C D hCD
      obtain ⟨S, hS, T, hT, rfl, hc⟩ := hcl C
      obtain ⟨S', hS', T', hT', rfl, hd⟩ := hcl D
      have hee : Set.range T' = Set.range T := by
        rw [← hmk S hS T hT, ← hmk S' hS' T' hT', hCD]
      obtain ⟨σ, hσ⟩ := h.exists_perm hT hT' hee
      exact Quot.sound ⟨σ, hσ⟩
    · rintro ⟨X, hX⟩
      obtain ⟨T, S, hS, hT, rfl⟩ := h.exists_reachable_isSeed hr h₁ hA₁ ((hp X).1 hX)
      exact ⟨SemifieldSeed.SeedClass.mk S₀ S hS, Subtype.ext (hmk S hS T hT)⟩
  -- a mutation changes the set of labels in one place
  have hmut : ∀ (S : SemifieldSeed P F ι) (hS : S₀.Reachable S) (k : ι),
      G.Adj (toMax (SemifieldSeed.SeedClass.mk S₀ S hS))
        (toMax (SemifieldSeed.SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩))) := by
    intro S hS k
    obtain ⟨T, hT⟩ := h.exists_isSeed_of_reachable hr h₁ hA₁ hS
    obtain ⟨γ, ⟨hne, hmax⟩, -⟩ := hr.existsUnique_exchange (h.isLabelling hT) k
    obtain ⟨hγ, -⟩ := (h.isLabelling hT).update hr hne hmax
    have h2 : (toMax (SemifieldSeed.SeedClass.mk S₀ (S.mutate k) (hS.tail ⟨k, rfl⟩))).1 =
        insert γ (Set.range T \ {T k}) :=
      (hmk (S.mutate k) (hS.tail ⟨k, rfl⟩) _ (h.mutate hT hne hmax)).trans
        (range_update (h.isLabelling hT).1 k γ)
    rw [hG, hmk S hS T hT, h2]
    constructor <;> rw [Set.ncard_eq_one]
    · refine ⟨T k, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
      · by_contra hne'
        exact hz.2 (Or.inr ⟨hz.1, hne'⟩)
      · rintro rfl
        exact ⟨⟨k, rfl⟩, fun hz => hz.elim (fun e' => hne e'.symm) fun hz => hz.2 rfl⟩
    · refine ⟨γ, Set.ext fun z => ⟨fun hz => ?_, ?_⟩⟩
      · exact hz.1.resolve_right fun hz' => hz.2 hz'.1
      · rintro rfl
        exact ⟨Or.inl rfl, hγ⟩
  let ψ : S₀.exchangeGraph ≃g G :=
    { toEquiv := Equiv.ofBijective toMax hbij
      map_rel_iff' := by
        intro C D
        change G.Adj (toMax C) (toMax D) ↔ _
        rw [SemifieldSeed.exchangeGraph, SimpleGraph.fromRel_adj]
        constructor
        · intro hadj
          refine ⟨fun e' => G.irrefl (e' ▸ hadj), Or.inl ?_⟩
          obtain ⟨S, hS, T, hT, rfl, -⟩ := hcl C
          rw [hG, hmk S hS T hT] at hadj
          obtain ⟨x, hx⟩ := Set.ncard_eq_one.1 hadj.1
          obtain ⟨y, hy⟩ := Set.ncard_eq_one.1 hadj.2
          have hxm : x ∈ Set.range T \ (toMax D).1 := hx ▸ rfl
          have hym : y ∈ (toMax D).1 \ Set.range T := hy ▸ rfl
          obtain ⟨k, rfl⟩ := hxm.1
          have hD : (toMax D).1 = Set.range (update T k y) := by
            rw [range_update (h.isLabelling hT).1]
            refine Set.ext fun z => ⟨fun hz => ?_, ?_⟩
            · by_cases hzT : z ∈ Set.range T
              · exact Or.inr ⟨hzT, fun e' : z = T k => hxm.2 (e' ▸ hz)⟩
              · exact Or.inl (show z ∈ ({y} : Set A) from hy ▸ ⟨hz, hzT⟩)
            · rintro (rfl | ⟨hzT, hzk⟩)
              · exact hym.1
              · by_contra hzD
                exact hzk (hx ▸ ⟨hzT, hzD⟩ : z ∈ ({T k} : Set A))
          have hne : y ≠ T k := fun e' => hym.2 ⟨k, e'.symm⟩
          have hmax : IsMaxCompatible r (Set.range (update T k y)) :=
            hD ▸ (hp _).1 (toMax D).2
          refine ⟨S, hS, k, rfl, hbij.1 (Subtype.ext ?_)⟩
          exact hD.trans (hmk (S.mutate k) (hS.tail ⟨k, rfl⟩) _ (h.mutate hT hne hmax)).symm
        · rintro ⟨-, ⟨S, hS, k, rfl, rfl⟩ | ⟨S, hS, k, rfl, rfl⟩⟩
          · exact hmut S hS k
          · exact (hmut S hS k).symm }
  refine ⟨e, ψ, fun s => ?_, fun C => rfl, he⟩
  change (s.Nonempty ∧ ∃ S, S₀.Reachable S ∧ ∀ z ∈ s, z.1 ∈ Set.range S.x) ↔ _
  rw [Finset.map_nonempty, Finset.coe_map]
  refine and_congr_right fun _ => ⟨?_, fun hs => ?_⟩
  · rintro ⟨S, hS, hsS⟩
    obtain ⟨T, hT⟩ := h.exists_isSeed_of_reachable hr h₁ hA₁ hS
    refine Set.Pairwise.mono ?_ (h.isLabelling hT).2.1
    rw [← hrange S T hT]
    exact Set.image_mono hsS
  · obtain ⟨X, hX, hsX⟩ := hr.exists_superset (s.map e.toEmbedding) (by rwa [Finset.coe_map])
    obtain ⟨T, S, hS, hT, rfl⟩ := h.exists_reachable_isSeed hr h₁ hA₁ hX
    refine ⟨S, hS, fun z hz => ?_⟩
    have hzX : e z ∈ Set.range T := hsX (by simpa using hz)
    obtain ⟨i, hi⟩ := hzX
    exact ⟨i, by rw [h.cluster_eq hT, Function.comp_apply, hi, he]⟩

end Cluster.FlipSystem
