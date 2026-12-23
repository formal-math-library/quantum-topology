/-
Common cores for the edges and nodes of a tree of convex cocompact subgroups.
-/
import Canon.Lemmas.CubeComplex.Combination.Basic
import Canon.Lemmas.CubeComplex.Filling.PrepareCores
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Cores of edges and nodes

A subgroup acting on a median graph acts on a tree so that node and edge stabilisers are convex
cocompact. Convex sets can then be chosen equivariantly, one for each unoriented edge and one for
each node, cofinite under the stabilisers, so that the set of a node contains those of its edges.
An exact cover at each node then sees the same set on both sides of each edge.

## Main results

* `CubeComplex.HalfspaceSystem.exists_finite_hull`
* `CubeComplex.Agol.exists_cores`
-/

open MulAction CubeComplex.HalfspaceSystem

universe u

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- A set cofinite under a group that keeps a convex cofinite set has a cofinite hull. -/
theorem exists_finite_hull [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) {K : Subgroup G} {A S : Set V}
    (hA : X.IsConvex A) (hAne : A.Nonempty) (hAK : ∀ k ∈ K, ∀ v ∈ A, k • v ∈ A)
    (hAF : ∃ F : Set V, F.Finite ∧ ∀ v ∈ A, ∃ k ∈ K, k • v ∈ F)
    (hSF : ∃ F : Set V, F.Finite ∧ ∀ v ∈ S, ∃ k ∈ K, k • v ∈ F) :
    ∃ F : Set V, F.Finite ∧ ∀ v ∈ X.hull S, ∃ k ∈ K, k • v ∈ F := by
  obtain ⟨D, hD⟩ := exists_card_le_of_pairwise_crosses (X := X) (G := G) hstep hnext
  obtain ⟨F₀, hF₀, hcov₀⟩ := hSF
  obtain ⟨r, hr⟩ := (hF₀.image fun f => X.graph.dist f hAne.some).bddAbove
  have hnear : ∀ s ∈ S, ∃ c ∈ A, X.graph.dist s c ≤ r := fun s hs => by
    obtain ⟨k, hk, hks⟩ := hcov₀ s hs
    refine ⟨k⁻¹ • hAne.some, hAK _ (K.inv_mem hk) _ hAne.some_mem, ?_⟩
    rw [← dist_smul hstep k, smul_inv_smul]
    exact hr ⟨_, hks, rfl⟩
  obtain ⟨F, hF, hcov⟩ := hAF
  refine ⟨⋃ f ∈ F, {w | X.graph.dist f w ≤ r * D},
    hF.biUnion fun f _ => finite_setOf_dist_le hnext f _, fun v hv => ?_⟩
  obtain ⟨c, hc⟩ := hA.exists_isGate hAne v
  obtain ⟨k, hk, hkc⟩ := hcov c hc.1
  refine ⟨k, hk, Set.mem_iUnion₂.2 ⟨_, hkc, ?_⟩⟩
  rw [Set.mem_ofPred_eq, dist_smul hstep, SimpleGraph.dist_comm]
  exact dist_gate_le_of_mem_hull hD hnear hv hc

end CubeComplex.HalfspaceSystem

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)]
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
  (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)

omit [Finite (orbitRel.Quotient G V)] in
include hstep in
/-- Convex cofinite sets of stabilisers in a subgroup, chosen equivariantly. -/
theorem exists_equivariant_sets (H : Subgroup G) {ι : Type u} [MulAction H ι]
    (hι : ∀ i : ι, IsConvexCocompact X (stabilizerIn H i)) :
    ∃ C : ι → Set V, (∀ (h : H) i, ∀ v ∈ C i, (h : G) • v ∈ C (h • i)) ∧
      (∀ i, X.IsConvex (C i)) ∧ (∀ i, (C i).Nonempty) ∧
      ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizerIn H i, g • v ∈ F := by
  obtain ⟨C, hC, hconv, hne, hfin⟩ := exists_equivariant_family (G := H) (X := X)
    (fun h _ _ _ hs => hstep (h : G) hs) (ι := ι) fun i => by
      obtain ⟨C, hne, hinv, hconv, F, hF, hcov⟩ := hι i
      refine ⟨C, isConvex_iff.2 hconv, hne, fun h hh v hv => hinv _ ⟨h, hh, rfl⟩ v hv,
        F, hF, fun v hv => ?_⟩
      obtain ⟨_, ⟨h, hh, rfl⟩, hv'⟩ := hcov v hv
      exact ⟨h, hh, hv'⟩
  refine ⟨C, hC, hconv, hne, fun i => ?_⟩
  obtain ⟨F, hF, hcov⟩ := hfin i
  refine ⟨F, hF, fun v hv => ?_⟩
  obtain ⟨h, hh, hv'⟩ := hcov v hv
  exact ⟨h, ⟨h, hh, rfl⟩, hv'⟩

include hstep hnext in
/-- **Common cores.** Equivariant convex sets for unoriented edges and for nodes, cofinite under
the stabilisers, the set of a node containing those of its edges. -/
theorem exists_cores [Nonempty V] (H : Subgroup G) {α : Type u} [MulAction H α]
    {T : SimpleGraph α} (hadj : ∀ (h : H) (a b : α), T.Adj a b → T.Adj (h • a) (h • b))
    (hloc : ∀ a : α, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ h : H, h • a = a ∧ h • b ∈ B)
    (hnode : ∀ a : α, IsConvexCocompact X (stabilizerIn H a))
    (hedge : ∀ a b : α, T.Adj a b → IsConvexCocompact X (stabilizerIn H a ⊓ stabilizerIn H b)) :
    ∃ (Y : α → α → Set V) (C : α → Set V),
      (∀ (h : H) a b, T.Adj a b → ∀ v ∈ Y a b, (h : G) • v ∈ Y (h • a) (h • b)) ∧
      (∀ a b, T.Adj a b → Y a b = Y b a ∧ X.IsConvex (Y a b) ∧ (Y a b).Nonempty ∧
        Y a b ⊆ C a ∧
        ∃ F : Set V, F.Finite ∧
          ∀ v ∈ Y a b, ∃ g ∈ stabilizerIn H a ⊓ stabilizerIn H b, g • v ∈ F) ∧
      (∀ (h : H) a, ∀ v ∈ C a, (h : G) • v ∈ C (h • a)) ∧
      ∀ a, X.IsConvex (C a) ∧ (C a).Nonempty ∧
        ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizerIn H a, g • v ∈ F := by
  classical
  let E : SubMulAction H (α × α) :=
    { carrier := {d | T.Adj d.1 d.2}
      smul_mem' := fun h _ hd => hadj h _ _ hd }
  have hstE : ∀ d : E, stabilizerIn H d = stabilizerIn H d.1.1 ⊓ stabilizerIn H d.1.2 := fun d => by
    simp only [stabilizerIn]
    rw [← Subgroup.map_inf _ _ _ H.subtype_injective]
    refine congrArg _ (SetLike.ext fun h => ?_)
    simp [Subtype.ext_iff, Prod.ext_iff]
  obtain ⟨Yd, hYd, hYdc, hYdne, hYdF⟩ :=
    exists_equivariant_sets hstep H (ι := E) fun d => hstE d ▸ hedge _ _ d.2
  -- both orientations together
  let S : α → α → Set V := fun a b => {v | ∃ hab : T.Adj a b,
    v ∈ Yd ⟨(a, b), hab⟩ ∨ v ∈ Yd ⟨(b, a), hab.symm⟩}
  let Y : α → α → Set V := fun a b => X.hull (S a b)
  have hS : ∀ (h : H) a b, ∀ v ∈ S a b, (h : G) • v ∈ S (h • a) (h • b) := by
    rintro h a b v ⟨hab, hv | hv⟩
    · exact ⟨hadj h a b hab, Or.inl (hYd h ⟨(a, b), hab⟩ v hv)⟩
    · exact ⟨hadj h a b hab, Or.inr (hYd h ⟨(b, a), hab.symm⟩ v hv)⟩
  have hSne : ∀ a b, T.Adj a b → (S a b).Nonempty := fun a b hab =>
    ⟨_, hab, Or.inl (hYdne ⟨(a, b), hab⟩).some_mem⟩
  have hYh : ∀ (h : H) a b, T.Adj a b → ∀ v ∈ Y a b, (h : G) • v ∈ Y (h • a) (h • b) :=
    fun h a b hab v hv => smul_mem_hull hstep (h : G) (hSne a b hab) (hS h a b) hv
  have hYF : ∀ a b, T.Adj a b → ∃ F : Set V, F.Finite ∧
      ∀ v ∈ Y a b, ∃ g ∈ stabilizerIn H a ⊓ stabilizerIn H b, g • v ∈ F := by
    intro a b hab
    obtain ⟨F₁, hF₁, h₁⟩ := hYdF ⟨(a, b), hab⟩
    obtain ⟨F₂, hF₂, h₂⟩ := hYdF ⟨(b, a), hab.symm⟩
    rw [hstE] at h₁ h₂
    refine exists_finite_hull hstep hnext (hYdc ⟨(a, b), hab⟩) (hYdne _) (fun k hk v hv => ?_)
      ⟨F₁, hF₁, h₁⟩ ⟨F₁ ∪ F₂, hF₁.union hF₂, ?_⟩
    · obtain ⟨⟨x, hx, rfl⟩, hb⟩ := hk
      obtain ⟨y, hy, hye⟩ := hb
      obtain rfl : y = x := Subtype.ext hye
      have hv' := hYd y ⟨(a, b), hab⟩ v hv
      have e : y • (⟨(a, b), hab⟩ : E) = ⟨(a, b), hab⟩ := Subtype.ext (Prod.ext hx hy)
      rwa [e] at hv'
    · rintro v ⟨_, hv | hv⟩
      · obtain ⟨g, hg, hgv⟩ := h₁ v hv
        exact ⟨g, hg, Or.inl hgv⟩
      · obtain ⟨g, hg, hgv⟩ := h₂ v hv
        exact ⟨g, ⟨hg.2, hg.1⟩, Or.inr hgv⟩
  obtain ⟨C₀, hC₀, hC₀c, hC₀ne, hC₀F⟩ := exists_equivariant_sets hstep H hnode
  let Z : α → Set V := fun a => C₀ a ∪ {v | ∃ b, T.Adj a b ∧ v ∈ Y a b}
  have hZ : ∀ (h : H) a, ∀ v ∈ Z a, (h : G) • v ∈ Z (h • a) := by
    rintro h a v (hv | ⟨b, hab, hv⟩)
    · exact Or.inl (hC₀ h a v hv)
    · exact Or.inr ⟨_, hadj h a b hab, hYh h a b hab v hv⟩
  have hZne : ∀ a, (Z a).Nonempty := fun a => (hC₀ne a).mono Set.subset_union_left
  refine ⟨Y, fun a => X.hull (Z a), hYh, fun a b hab => ⟨congrArg X.hull ?_, isConvex_hull _,
      (hSne a b hab).mono (subset_hull _), fun v hv => subset_hull _ (Or.inr ⟨b, hab, hv⟩),
      hYF a b hab⟩,
    fun h a v hv => smul_mem_hull hstep (h : G) (hZne a) (hZ h a) hv,
    fun a => ⟨isConvex_hull _, (hZne a).mono (subset_hull _), ?_⟩⟩
  · exact Set.ext fun v => ⟨fun ⟨h, hv⟩ => ⟨h.symm, hv.symm⟩, fun ⟨h, hv⟩ => ⟨h.symm, hv.symm⟩⟩
  obtain ⟨F₀, hF₀, h₀⟩ := hC₀F a
  obtain ⟨B, hB, hBcov⟩ := hloc a
  choose FY hFY hFYcov using hYF a
  refine exists_finite_hull hstep hnext (hC₀c a) (hC₀ne a) (fun k hk v hv => ?_) ⟨F₀, hF₀, h₀⟩
    ⟨F₀ ∪ ⋃ b ∈ B, ⋃ hb : T.Adj a b, FY b hb,
      hF₀.union (hB.biUnion fun b _ => Set.finite_iUnion fun hb => hFY b hb), ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hk
    have hv' := hC₀ x a v hv
    rwa [show x • a = a from hx] at hv'
  rintro v (hv | ⟨b, hab, hv⟩)
  · obtain ⟨g, hg, hgv⟩ := h₀ v hv
    exact ⟨g, hg, Or.inl hgv⟩
  obtain ⟨h, hha, hhB⟩ := hBcov b hab
  have hab' : T.Adj a (h • b) := hha ▸ hadj h a b hab
  have hv' : (h : G) • v ∈ Y a (h • b) := by
    have := hYh h a b hab v hv
    rwa [hha] at this
  obtain ⟨g, hg, hgv⟩ := hFYcov _ hab' _ hv'
  refine ⟨g * h, (stabilizerIn H a).mul_mem hg.1 ⟨h, hha, rfl⟩, Or.inr ?_⟩
  rw [mul_smul]
  exact Set.mem_iUnion₂.2 ⟨_, hhB, Set.mem_iUnion.2 ⟨hab', hgv⟩⟩

end CubeComplex.Agol
