import Canon.Lemmas.Cluster.SemifieldSeed.Basic
import Mathlib.Data.Set.Card

/-!
# Seeds carried by a system of flips

Let a set of labels be compatible in pairs by a relation, let every maximal compatible set be the
image of a family on a fixed index set, let each member of such a family have exactly one other
exchange, let the exchanges connect all maximal sets and let every finite compatible set lie in a
maximal one.  A rule that gives the families seeds, with clusters the images under an injection
`φ`, and turns exchanges into mutations then identifies the cluster variables of the cluster
algebra of any of its seeds with the labels, and the clusters with the maximal compatible sets.

* `Cluster.FlipSystem.IsMaxCompatible`, `IsLabelling`: maximal sets and their labellings.
* `Cluster.FlipSystem.HasExchanges`: the combinatorial hypotheses.
* `Cluster.FlipSystem.SeedRule`: the algebraic hypotheses.
* `Cluster.FlipSystem.exists_of_step`: what is kept by exchanges reaches all maximal sets that
  exchanges connect to the first.
* `Cluster.FlipSystem.SeedRule.exists_isSeed_of_reachable`, `exists_reachable_isSeed`,
  `clusterVariables_eq`: the consequences.
-/

namespace Cluster.FlipSystem

open ClusterAlgebra Function

variable {A : Type*} {ι : Type*} {r : A → A → Prop}

/-- A maximal set of pairwise related labels. -/
def IsMaxCompatible (r : A → A → Prop) (X : Set A) : Prop :=
  X.Pairwise r ∧ ∀ a, (∀ c ∈ X, r a c) → a ∈ X

/-- An injective family whose image is a maximal set of pairwise related labels. -/
def IsLabelling (r : A → A → Prop) (T : ι → A) : Prop :=
  Injective T ∧ IsMaxCompatible r (Set.range T)

/-- One member of a maximal set is exchanged for a label outside it. -/
def IsExchange (r : A → A → Prop) (X Y : Set A) : Prop :=
  IsMaxCompatible r X ∧ IsMaxCompatible r Y ∧ ∃ x ∈ X, ∃ y, y ∉ X ∧ Y = insert y (X \ {x})

/-- The combinatorial hypotheses on a relation of compatibility: labellings by `ι`, unique
exchanges, connectedness by exchanges and extension of finite compatible sets. -/
structure HasExchanges (r : A → A → Prop) (ι : Type*) [DecidableEq ι] : Prop where
  /-- The relation is reflexive. -/
  refl : ∀ a, r a a
  /-- The relation is symmetric. -/
  symm : ∀ {a b}, r a b → r b a
  /-- Every maximal set is the image of an injective family on `ι`. -/
  exists_labelling : ∀ {X}, IsMaxCompatible r X → ∃ T : ι → A, Injective T ∧ Set.range T = X
  /-- Each member of a labelling has exactly one other exchange. -/
  existsUnique_exchange : ∀ {T : ι → A}, IsLabelling r T → ∀ k,
    ∃! γ, γ ≠ T k ∧ IsMaxCompatible r (Set.range (update T k γ))
  /-- Exchanges connect all maximal sets. -/
  connected : ∀ {X Y}, IsMaxCompatible r X → IsMaxCompatible r Y →
    Relation.ReflTransGen (IsExchange r) X Y
  /-- Every finite set of pairwise related labels lies in a maximal one. -/
  exists_superset : ∀ s : Finset A, (s : Set A).Pairwise r →
    ∃ X, IsMaxCompatible r X ∧ (s : Set A) ⊆ X

/-- Replacing one label of an injective family by a new one replaces it in the image. -/
theorem range_update [DecidableEq ι] {T : ι → A} (hT : Injective T) (k : ι) (γ : A) :
    Set.range (update T k γ) = insert γ (Set.range T \ {T k}) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i = k
    · exact Or.inl (by rw [h, update_self])
    · exact Or.inr ⟨⟨i, (update_of_ne h _ _).symm⟩, by
        rw [update_of_ne h]
        exact fun e => h (hT e)⟩
  · rintro (rfl | ⟨⟨i, rfl⟩, hi⟩)
    · exact ⟨k, update_self ..⟩
    · exact ⟨i, update_of_ne (fun e => hi (by rw [e]; exact rfl)) _ _⟩

/-- An exchange of a member of a labelling gives a labelling. -/
theorem IsLabelling.update [DecidableEq ι] (hr : HasExchanges r ι) {T : ι → A}
    (hT : IsLabelling r T) {k : ι} {γ : A} (hne : γ ≠ T k)
    (hmax : IsMaxCompatible r (Set.range (Function.update T k γ))) :
    γ ∉ Set.range T ∧ IsLabelling r (Function.update T k γ) := by
  have hγ : γ ∉ Set.range T := by
    rintro ⟨j, rfl⟩
    have hsub : ∀ z ∈ Set.range (Function.update T k (T j)), z ∈ Set.range T := by
      rw [range_update hT.1]
      rintro z (rfl | hz)
      · exact ⟨j, rfl⟩
      · exact hz.1
    have hk : T k ∈ Set.range (Function.update T k (T j)) := hmax.2 (T k) fun z hz => by
      rcases eq_or_ne (T k) z with h | h
      · exact h ▸ hr.refl _
      · exact hT.2.1 ⟨k, rfl⟩ (hsub z hz) h
    rw [range_update hT.1] at hk
    exact hk.elim (fun h => hne h.symm) fun h => h.2 rfl
  refine ⟨hγ, fun i j e => ?_, hmax⟩
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [hi, hj]
  · rw [hi, update_self, update_of_ne hj] at e
    exact absurd ⟨j, e.symm⟩ hγ
  · rw [hj, update_self, update_of_ne hi] at e
    exact absurd ⟨i, e⟩ hγ
  · rw [update_of_ne hi, update_of_ne hj] at e
    exact hT.1 e

/-- An exchange can be undone. -/
theorem IsExchange.symm {X Y : Set A} (h : IsExchange r X Y) : IsExchange r Y X := by
  obtain ⟨hX, hY, x, hx, y, hy, rfl⟩ := h
  have hxy : x ≠ y := fun e => hy (e ▸ hx)
  refine ⟨hY, hX, y, Set.mem_insert _ _, x, ?_, ?_⟩
  · rintro (e | e)
    exacts [hxy e, e.2 rfl]
  · rw [Set.insert_sdiff_self_of_notMem fun e => hy e.1, Set.insert_sdiff_singleton,
      Set.insert_eq_self.2 hx]

/-- A property of labellings that is kept by exchanges reaches, from one labelling, a labelling of
every maximal set to which exchanges lead from it. -/
theorem exists_of_step [DecidableEq ι] {α : Type*} {Q : (ι → A) → α → Prop}
    (step : ∀ {T s k γ}, Q T s → IsLabelling r T → γ ≠ T k →
      IsMaxCompatible r (Set.range (update T k γ)) → ∃ s', Q (update T k γ) s')
    {T₁ : ι → A} {s₁ : α} (h₁ : IsLabelling r T₁) (hQ : Q T₁ s₁) {X : Set A}
    (hconn : Relation.ReflTransGen (IsExchange r) (Set.range T₁) X) :
    ∃ T s, Q T s ∧ IsLabelling r T ∧ Set.range T = X := by
  induction hconn with
  | refl => exact ⟨T₁, s₁, hQ, h₁, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨T, s, hT, hlab, rfl⟩ := ih
    obtain ⟨-, hY, x, ⟨k, rfl⟩, y, hy, rfl⟩ := hstep
    have hne : y ≠ T k := fun e => hy ⟨k, e.symm⟩
    rw [← range_update hlab.1] at hY ⊢
    obtain ⟨s', hs'⟩ := step hT hlab hne hY
    refine ⟨_, s', hs', ⟨fun a b e => ?_, hY⟩, rfl⟩
    by_cases ha : a = k <;> by_cases hb : b = k
    · rw [ha, hb]
    · rw [ha, update_self, update_of_ne hb] at e
      exact absurd ⟨b, e.symm⟩ hy
    · rw [hb, update_self, update_of_ne ha] at e
      exact absurd ⟨a, e⟩ hy
    · rw [update_of_ne ha, update_of_ne hb] at e
      exact hlab.1 e

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] [Fintype ι] [DecidableEq ι]

variable (r) in
/-- The algebraic hypotheses: an injection of the labels in the field and a relation between
labellings and seeds whose clusters are the images of the labellings, which is kept by exchanges
and mutations and is compatible with renumbering. -/
structure SeedRule (φ : A → F) (IsSeed : (ι → A) → SemifieldSeed P F ι → Prop) : Prop where
  /-- Different labels have different variables. -/
  injective : Injective φ
  /-- A seed belongs to labellings only. -/
  isLabelling : ∀ {T S}, IsSeed T S → IsLabelling r T
  /-- The cluster of the seed of a labelling. -/
  cluster_eq : ∀ {T S}, IsSeed T S → S.x = φ ∘ T
  /-- Exchanges are mutations. -/
  mutate : ∀ {T S} {k : ι} {γ : A}, IsSeed T S → γ ≠ T k →
    IsMaxCompatible r (Set.range (update T k γ)) → IsSeed (update T k γ) (S.mutate k)
  /-- Renumbered labellings have renumbered seeds. -/
  relabel : ∀ {T S S'} (σ : Equiv.Perm ι), IsSeed T S → IsSeed (T ∘ σ) S' →
    S'.x = S.x ∘ σ ∧ S'.y = S.y ∘ σ ∧ S'.B = S.B.submatrix σ σ

variable {φ : A → F} {IsSeed : (ι → A) → SemifieldSeed P F ι → Prop}
  {S₀ A₁ : SemifieldSeed P F ι} {T₁ : ι → A}

/-- Every reachable seed belongs to some labelling. -/
theorem SeedRule.exists_isSeed_of_reachable (h : SeedRule r φ IsSeed) (hr : HasExchanges r ι)
    (h₁ : IsSeed T₁ A₁) (hA₁ : S₀.Reachable A₁) {S : SemifieldSeed P F ι}
    (hS : S₀.Reachable S) : ∃ T, IsSeed T S := by
  have hAS : A₁.Reachable S := hA₁.symm.trans hS
  induction hAS with
  | refl => exact ⟨T₁, h₁⟩
  | @tail S S' hAS hstep ih =>
    obtain ⟨k, rfl⟩ := hstep
    obtain ⟨T, hT⟩ := ih (hA₁.trans hAS)
    obtain ⟨γ, ⟨hne, hmax⟩, -⟩ := hr.existsUnique_exchange (h.isLabelling hT) k
    exact ⟨_, h.mutate hT hne hmax⟩

/-- Every maximal set is the image of the labelling of a reachable seed. -/
theorem SeedRule.exists_reachable_isSeed (h : SeedRule r φ IsSeed) (hr : HasExchanges r ι)
    (h₁ : IsSeed T₁ A₁) (hA₁ : S₀.Reachable A₁) {X : Set A} (hX : IsMaxCompatible r X) :
    ∃ T S, S₀.Reachable S ∧ IsSeed T S ∧ Set.range T = X := by
  obtain ⟨T, S, ⟨hS, hT⟩, -, hTX⟩ := exists_of_step
    (Q := fun T S => S₀.Reachable S ∧ IsSeed T S)
    (fun {_ S k _} hQ _ hne hmax => ⟨S.mutate k, hQ.1.tail ⟨k, rfl⟩, h.mutate hQ.2 hne hmax⟩)
    (h.isLabelling h₁) ⟨hA₁, h₁⟩ (hr.connected (h.isLabelling h₁).2 hX)
  exact ⟨T, S, hS, hT, hTX⟩

/-- The cluster variables are the variables of the labels. -/
theorem SeedRule.clusterVariables_eq (h : SeedRule r φ IsSeed) (hr : HasExchanges r ι)
    (h₁ : IsSeed T₁ A₁) (hA₁ : S₀.Reachable A₁) : S₀.clusterVariables = Set.range φ := by
  ext z
  simp only [SemifieldSeed.clusterVariables, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hS, hz⟩
    obtain ⟨T, hT⟩ := h.exists_isSeed_of_reachable hr h₁ hA₁ hS
    rw [h.cluster_eq hT, Set.range_comp] at hz
    exact Set.image_subset_range _ _ hz
  · rintro ⟨a, rfl⟩
    obtain ⟨X, hX, ha⟩ := hr.exists_superset {a} (by simp)
    obtain ⟨T, S, hS, hT, rfl⟩ := h.exists_reachable_isSeed hr h₁ hA₁ hX
    refine ⟨S, hS, ?_⟩
    rw [h.cluster_eq hT, Set.range_comp]
    exact Set.mem_image_of_mem φ (ha (by simp))

/-- Two seeds with the same set of labels are renumberings of each other. -/
theorem SeedRule.exists_perm (h : SeedRule r φ IsSeed) {T T' : ι → A}
    {S S' : SemifieldSeed P F ι} (hT : IsSeed T S) (hT' : IsSeed T' S')
    (e : Set.range T' = Set.range T) :
    ∃ σ : Equiv.Perm ι, S'.x = S.x ∘ σ ∧ S'.y = S.y ∘ σ ∧ S'.B = S.B.submatrix σ σ := by
  have hmem : ∀ i, ∃ j, T j = T' i := fun i => e.subset (Set.mem_range_self i)
  choose g hg using hmem
  have hg_inj : Injective g := fun i j hij =>
    (h.isLabelling hT').1 (by rw [← hg i, ← hg j, hij])
  refine ⟨Equiv.ofBijective g hg_inj.bijective_of_finite, h.relabel _ hT ?_⟩
  have : T ∘ Equiv.ofBijective g hg_inj.bijective_of_finite = T' := funext hg
  rwa [this]

end Cluster.FlipSystem
