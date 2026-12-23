import Canon.Lemmas.Cluster.QuantumXTorus
import Canon.Models.Cluster.QuantumDoubleKronecker

/-!
# The morphisms of quantum torus algebras given by feed isomorphisms and mutations

A feed whose rational multipliers are positive integers has a quantum torus algebra.  A feed
isomorphism gives the relabelling of the generators and a mutation the quantum mutation, from the
algebra of the second feed to that of the first.  These morphisms satisfy the relations of the
saturated coordinate groupoid that do not come from polygons.

## Main definitions and results

* `Cluster.IntegerFeed.integerFeed g`: the feed with integral multipliers.
* `Cluster.IntegerFeed.relabel`, `Cluster.IntegerFeed.mutate`: the morphisms.
* `Cluster.IntegerFeed.mutate_comp_relabel`, `Cluster.IntegerFeed.relabel_comp_mutate`,
  `Cluster.IntegerFeed.mutate_comp_mutate`: the relations.
-/

noncomputable section

namespace Cluster.IntegerFeed

open CategoryTheory IsQuantumXVariety Feed Feed.SkewField QuantumXVarietySanity

attribute [local instance] FintypeCat.fintype

/-- The multipliers of the feed are integers. -/
def HasIntegerMultipliers (g : IndexedFeed.{0}) : Prop :=
  ∀ a, ∃ n : ℕ, g.2.d a = n

open Classical in
/-- The feed `g` as a feed with integral multipliers.  If its multipliers are not integers, the
value is the feed with matrix `0` and multipliers `1`. -/
def integerFeed (g : IndexedFeed.{0}) : Feed g.1 :=
  if h : HasIntegerMultipliers g then
    { ε := g.2.ε
      d a := (h a).choose
      d_pos a := by
        have h1 := g.2.d_pos a
        rw [(h a).choose_spec] at h1
        exact_mod_cast h1
      skew a b := by
        rw [← (h a).choose_spec, ← (h b).choose_spec]
        exact g.2.skew a b }
  else
    { ε := 0
      d _ := 1
      d_pos _ := Nat.one_pos
      skew _ _ := by simp }

/-- A feed with integral multipliers is unchanged. -/
theorem toRationalFeed_integerFeed {g : IndexedFeed.{0}} (h : HasIntegerMultipliers g) :
    (integerFeed g).toRationalFeed = g.2 := by
  rw [integerFeed, dif_pos h]
  exact RationalFeed.ext rfl (funext fun a => (h a).choose_spec.symm)

variable {x g y : IndexedFeed.{0}}

/-- For two feeds with the same multipliers along a bijection, `integerFeed` either keeps the
matrices of both or replaces both by `0`, and it has the same multipliers along the bijection. -/
theorem integerFeed_cases {σ : x.1 ≃ g.1} (h : ∀ a, g.2.d (σ a) = x.2.d a) :
    ((integerFeed x).ε = x.2.ε ∧ (integerFeed g).ε = g.2.ε ∨
      (integerFeed x).ε = 0 ∧ (integerFeed g).ε = 0) ∧
      ∀ a, (integerFeed g).d (σ a) = (integerFeed x).d a := by
  by_cases hx : HasIntegerMultipliers x
  · have hg : HasIntegerMultipliers g := fun b => by
      obtain ⟨a, rfl⟩ := σ.surjective b
      rw [h]
      exact hx a
    have h1 := toRationalFeed_integerFeed hx
    have h2 := toRationalFeed_integerFeed hg
    refine ⟨Or.inl ⟨congrArg RationalFeed.ε h1, congrArg RationalFeed.ε h2⟩, fun a => ?_⟩
    have h3 := congrFun (congrArg RationalFeed.d h1) a
    have h4 := congrFun (congrArg RationalFeed.d h2) (σ a)
    rw [h, ← h3] at h4
    exact Nat.cast_injective h4
  · have hg : ¬HasIntegerMultipliers g := fun hg => hx fun a => by
      rw [← h]
      exact hg (σ a)
    rw [integerFeed, integerFeed, dif_neg hx, dif_neg hg]
    exact ⟨Or.inr ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- A feed isomorphism carries the matrix to that of the second feed. -/
theorem integerFeed_ε_of_isIsomorphism (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ)
    (a b : x.1) : (integerFeed g).ε (σ a) (σ b) = (integerFeed x).ε a b := by
  rcases (integerFeed_cases h.2).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, h.1]
  · rw [h1, h2]
    rfl

/-- A mutation carries the mutated matrix to that of the second feed. -/
theorem integerFeed_ε_of_isMutation [DecidableEq x.1] (k : x.1) (μ : x.1 ≃ g.1)
    (h : x.2.IsMutation g.2 k μ) (a b : x.1) :
    (integerFeed g).ε (μ a) (μ b) = matrixMutation id (integerFeed x).ε k a b := by
  rcases (integerFeed_cases h.1).1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
    exact matrixMutation_of_isMutation h a b
  · rw [h1, h2, matrixMutation_zero]
    rfl

/-- The relabelling of the generators along a feed isomorphism. -/
def relabel (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    QuantumTorusCat.of (integerFeed g) ⟶ QuantumTorusCat.of (integerFeed x) :=
  (QuantumTorusCat.exists_hom_relabel (integerFeed x) (integerFeed g) σ
    (integerFeed_ε_of_isIsomorphism σ h) (integerFeed_cases h.2).2).choose

/-- The relabelling fixes `q ^ (1 / N)`. -/
theorem relabel_qRoot (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) :
    TorusHom.toRingHom (relabel σ h) (qRoot (integerFeed g)) = qRoot (integerFeed x) :=
  (QuantumTorusCat.exists_hom_relabel (integerFeed x) (integerFeed g) σ
    (integerFeed_ε_of_isIsomorphism σ h) (integerFeed_cases h.2).2).choose_spec.1

/-- The relabelling on the generators. -/
theorem relabel_X (σ : x.1 ≃ g.1) (h : x.2.IsIsomorphism g.2 σ) (a : x.1) :
    TorusHom.toRingHom (relabel σ h) (X (integerFeed g) (σ a)) = X (integerFeed x) a :=
  (QuantumTorusCat.exists_hom_relabel (integerFeed x) (integerFeed g) σ
    (integerFeed_ε_of_isIsomorphism σ h) (integerFeed_cases h.2).2).choose_spec.2 a

open Classical in
/-- The quantum mutation. -/
def mutate (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    QuantumTorusCat.of (integerFeed g) ⟶ QuantumTorusCat.of (integerFeed x) :=
  (IsQuantumDouble.exists_hom_mutationImage (integerFeed x) (integerFeed g) k μ
    (integerFeed_cases h.1).2 (integerFeed_ε_of_isMutation k μ h)).choose

/-- The quantum mutation fixes `q ^ (1 / N)`. -/
theorem mutate_qRoot (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) :
    TorusHom.toRingHom (mutate k μ h) (qRoot (integerFeed g)) = qRoot (integerFeed x) := by
  classical exact (IsQuantumDouble.exists_hom_mutationImage (integerFeed x) (integerFeed g) k μ
    (integerFeed_cases h.1).2 (integerFeed_ε_of_isMutation k μ h)).choose_spec.1

/-- The quantum mutation on the generators. -/
theorem mutate_X (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ) (a : x.1) :
    TorusHom.toRingHom (mutate k μ h) (X (integerFeed g) (μ a)) =
      mutationImage (integerFeed x) (qRoot (integerFeed x)) (X (integerFeed x)) k a := by
  classical exact (IsQuantumDouble.exists_hom_mutationImage (integerFeed x) (integerFeed g) k μ
    (integerFeed_cases h.1).2 (integerFeed_ε_of_isMutation k μ h)).choose_spec.2.1 a

open Classical in
/-- The quantum mutation is the restriction of that of the doubles. -/
theorem xEmbedding_mutate (k : x.1) (μ : x.1 ≃ g.1) (h : x.2.IsMutation g.2 k μ)
    (z : (integerFeed g).SkewField) :
    IsQuantumDouble.xEmbedding (integerFeed x) (TorusHom.toRingHom (mutate k μ h) z) =
      IsQuantumDouble.relabelMutation (integerFeed x) (integerFeed g) k μ
        (integerFeed_cases h.1).2 (integerFeed_ε_of_isMutation k μ h)
        (IsQuantumDouble.xEmbedding (integerFeed g) z) :=
  (IsQuantumDouble.exists_hom_mutationImage (integerFeed x) (integerFeed g) k μ
    (integerFeed_cases h.1).2 (integerFeed_ε_of_isMutation k μ h)).choose_spec.2.2 z

/-- The right-hand sides of the quantum mutation formula for two isomorphic feeds. -/
theorem mutationImage_relabel {I J : Type*} [Finite I] [Finite J] {f : Feed I} {f' : Feed J}
    {σ : I ≃ J} (hε : ∀ a b, f'.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, f'.d (σ a) = f.d a)
    {D : Type*} [DivisionRing D] (t : D) (Y : J → D) (k a : I) :
    mutationImage f' t Y (σ k) (σ a) = mutationImage f t (fun b => Y (σ b)) k a := by
  unfold mutationImage
  by_cases h : a = k
  · simp [h]
  · simp [h, hε, hd, IsQuantumDouble.lcmD_congr f f' σ hd]

/-- Relabellings compose. -/
theorem relabel_comp (σ : x.1 ≃ g.1) (τ : g.1 ≃ y.1) (hσ : x.2.IsIsomorphism g.2 σ)
    (hτ : g.2.IsIsomorphism y.2 τ) (hστ : x.2.IsIsomorphism y.2 (σ.trans τ)) :
    relabel τ hτ ≫ relabel σ hσ = relabel (σ.trans τ) hστ := by
  refine QuantumTorusCatSanity.hom_ext (fun k => ?_) ?_
  · obtain ⟨a, rfl⟩ := (σ.trans τ).surjective k
    rw [QuantumTorusCatSanity.comp_apply]
    exact ((congrArg _ (relabel_X τ hτ (σ a))).trans (relabel_X σ hσ a)).trans
      (relabel_X (σ.trans τ) hστ a).symm
  · rw [QuantumTorusCatSanity.comp_apply]
    exact ((congrArg _ (relabel_qRoot τ hτ)).trans (relabel_qRoot σ hσ)).trans
      (relabel_qRoot (σ.trans τ) hστ).symm

/-- The relabelling along the identity is the identity. -/
theorem relabel_refl (h : x.2.IsIsomorphism x.2 (Equiv.refl x.1)) :
    relabel (Equiv.refl x.1) h = 𝟙 _ :=
  QuantumTorusCatSanity.hom_ext (relabel_X (Equiv.refl x.1) h) (relabel_qRoot (Equiv.refl x.1) h)

/-- A feed isomorphism followed by a mutation. -/
theorem mutate_comp_relabel (σ : x.1 ≃ g.1) (k : g.1) (μ : g.1 ≃ y.1)
    (hσ : x.2.IsIsomorphism g.2 σ) (hμ : g.2.IsMutation y.2 k μ)
    (hσμ : x.2.IsMutation y.2 (σ.symm k) (σ.trans μ)) :
    mutate k μ hμ ≫ relabel σ hσ = mutate (σ.symm k) (σ.trans μ) hσμ := by
  refine QuantumTorusCatSanity.hom_ext (fun l => ?_) ?_
  · obtain ⟨a, rfl⟩ := (σ.trans μ).surjective l
    rw [QuantumTorusCatSanity.comp_apply]
    refine ((congrArg _ (mutate_X k μ hμ (σ a))).trans ?_).trans
      (mutate_X (σ.symm k) (σ.trans μ) hσμ a).symm
    refine (IsQuantumDouble.map_mutationImage ..).trans ?_
    have h1 := mutationImage_relabel (integerFeed_ε_of_isIsomorphism σ hσ)
      (integerFeed_cases hσ.2).2 (TorusHom.toRingHom (relabel σ hσ) (qRoot (integerFeed g)))
      (fun b => TorusHom.toRingHom (relabel σ hσ) (X (integerFeed g) b)) (σ.symm k) a
    rw [σ.apply_symm_apply] at h1
    exact h1.trans (congrArg₂ (fun t Y => mutationImage (integerFeed x) t Y (σ.symm k) a)
      (relabel_qRoot σ hσ) (funext (relabel_X σ hσ)))
  · rw [QuantumTorusCatSanity.comp_apply]
    exact ((congrArg _ (mutate_qRoot k μ hμ)).trans (relabel_qRoot σ hσ)).trans
      (mutate_qRoot (σ.symm k) (σ.trans μ) hσμ).symm

/-- A mutation followed by a feed isomorphism. -/
theorem relabel_comp_mutate (k : x.1) (μ : x.1 ≃ g.1) (σ : g.1 ≃ y.1)
    (hμ : x.2.IsMutation g.2 k μ) (hσ : g.2.IsIsomorphism y.2 σ)
    (hμσ : x.2.IsMutation y.2 k (μ.trans σ)) :
    relabel σ hσ ≫ mutate k μ hμ = mutate k (μ.trans σ) hμσ := by
  refine QuantumTorusCatSanity.hom_ext (fun l => ?_) ?_
  · obtain ⟨a, rfl⟩ := (μ.trans σ).surjective l
    rw [QuantumTorusCatSanity.comp_apply]
    exact ((congrArg _ (relabel_X σ hσ (μ a))).trans (mutate_X k μ hμ a)).trans
      (mutate_X k (μ.trans σ) hμσ a).symm
  · rw [QuantumTorusCatSanity.comp_apply]
    exact ((congrArg _ (relabel_qRoot σ hσ)).trans (mutate_qRoot k μ hμ)).trans
      (mutate_qRoot k (μ.trans σ) hμσ).symm

/-- The quantum mutation of the mutated feed in the same direction is the inverse. -/
theorem mutate_comp_mutate (k : x.1) (μ : x.1 ≃ g.1) (hμ : x.2.IsMutation g.2 k μ)
    (hμ' : g.2.IsMutation x.2 (μ k) μ.symm) :
    mutate (μ k) μ.symm hμ' ≫ mutate k μ hμ = 𝟙 _ := by
  classical
  refine Subtype.ext (RingHom.ext fun z => IsQuantumDouble.xEmbedding_injective _ ?_)
  refine (xEmbedding_mutate k μ hμ _).trans ?_
  refine (congrArg _ (xEmbedding_mutate (μ k) μ.symm hμ' z)).trans ?_
  exact IsQuantumDouble.relabelMutation_relabelMutation _ _ _ _ _ _ _ _ _

end Cluster.IntegerFeed
