/-
Combination of subgroups with separable quasiconvex subgroups in one median graph.
-/
import Canon.Lemmas.CubeComplex.Agol.Inputs
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Canon.Lemmas.GroupTheory.TreeSeparability.Hyperbolic

/-!
# Combinations in a median graph

A word-hyperbolic group acts properly and cofinitely on a median graph. Its convex cocompact
subgroups are quasiconvex, so a convex cocompact subgroup that splits over an acylindrical tree
with convex cocompact node stabilisers has separable quasiconvex subgroups when the node
stabilisers do, given compatible deep families of subgroups of the node stabilisers.

## Main results

* `CubeComplex.Agol.IsConvexCocompact.isQuasiconvex`
* `CubeComplex.Agol.hasCombinations_of_compatible`
-/

open MulAction CubeComplex.HalfspaceSystem

universe u

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)]
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
  (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
  (hstab : ∀ v : V, (stabilizer G v : Set G).Finite)
  (hG : Group.IsWordHyperbolic G)

include hstep hnext hstab hG in
/-- Convex cocompact subgroups are quasiconvex. -/
theorem IsConvexCocompact.isQuasiconvex {H : Subgroup G} (hH : IsConvexCocompact X H) {S : Set G}
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤) : H.IsQuasiconvex S := by
  obtain ⟨C, ⟨o, ho⟩, hinv, hconv, F, hF, hcov⟩ := hH
  have : Nonempty V := ⟨o⟩
  obtain ⟨D, hD⟩ := exists_cobounded (G := G) hstep o
  obtain ⟨κ, hκ⟩ := (hF.image fun t => X.graph.dist t o).bddAbove
  refine Subgroup.IsQuasiconvex.of_near_orbit hG hS hSg connected_graph (graph_adj_smul hstep) o
    (fun _ _ _ _ v _ => hD v) (finite_setOf_dist_smul_le hnext hstab o) (κ := κ)
    fun a ha b hb => ?_
  obtain ⟨q, hq⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist (a • o) (b • o)
  refine ⟨q, hq, fun v hv => ?_⟩
  obtain ⟨l, -, hnd, hsupp⟩ := exists_nodup_isPath_of_geodesic q hq
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsupp v hv
  have hvC : v ∈ C := hconv _ (hinv a ha o ho) _ (hinv b hb o ho) v l₁ l₂ h₁ h₂ hnd
  obtain ⟨h, hh, hvF⟩ := hcov v hvC
  refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
  have h' := (connected_graph (X := X)).dist_map_le (connected_graph (X := X)) (h⁻¹ • ·) (B := 1)
    (fun a b e => (SimpleGraph.dist_eq_one_iff_adj.2 (graph_adj_smul hstep h⁻¹ a b e)).le)
    (h • v) o
  simp only [one_mul, inv_smul_smul] at h'
  exact h'.trans (hκ ⟨_, hvF, rfl⟩)

include hstep hnext hstab hG in
/-- A convex cocompact subgroup is word-hyperbolic. -/
theorem IsConvexCocompact.isWordHyperbolic {H : Subgroup G} (hH : IsConvexCocompact X H) :
    Group.IsWordHyperbolic H := by
  have hG' := hG
  obtain ⟨S, hfin, hS, -⟩ := hG'
  exact (hH.isQuasiconvex hstep hnext hstab hG hfin hS).isWordHyperbolic hG hS hfin

/-- The stabiliser in a subgroup and its copy in the whole group. -/
noncomputable def stabilizerInEquiv (H : Subgroup G) {α : Type u} [MulAction H α] (a : α) :
    stabilizer H a ≃* stabilizerIn H a :=
  (stabilizer H a).equivMapOfInjective H.subtype H.subtype_injective

include hstep hnext hstab hG in
/-- **Combination.** If the node stabilisers of acylindrical trees of convex cocompact subgroups
always have deep families of subgroups of finite index agreeing on edges, then having separable
quasiconvex subgroups admits combinations. -/
theorem hasCombinations_of_compatible
    (hcompat : ∀ H : Subgroup G, IsConvexCocompact X H →
      ∀ (α : Type u) [MulAction H α] (T : SimpleGraph α), T.IsTree →
      (∀ (h : H) (a b : α), T.Adj a b → T.Adj (h • a) (h • b)) →
      (∀ (h : H) (a b : α), T.Adj a b → h • a = b → h • b ≠ a) →
      Finite (orbitRel.Quotient H α) →
      (∀ a : α, ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ h : H, h • a = a ∧ h • b ∈ B) →
      (∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizerIn H a) ∧
        IsConvexCocompact X (stabilizerIn H a)) →
      (∀ a b : α, T.Adj a b → IsConvexCocompact X (stabilizerIn H a ⊓ stabilizerIn H b)) →
      (∀ a b c : α, T.Adj a b → T.Adj a c → b ≠ c →
        ((stabilizerIn H a ⊓ stabilizerIn H b ⊓ stabilizerIn H c : Subgroup G) : Set G).Finite) →
      ∀ D : Set (α × Subgroup H), D.Finite → (∀ d ∈ D, d.2.relIndex (stabilizer H d.1) ≠ 0) →
        ∃ M : α → Subgroup H, (∀ a, M a ≤ stabilizer H a) ∧
          (∀ a, (M a).relIndex (stabilizer H a) ≠ 0) ∧
          (∀ (g : H) a, ∀ x ∈ M a, g * x * g⁻¹ ∈ M (g • a)) ∧
          (∀ a b, T.Adj a b → ∀ x ∈ M a, x • b = b → x ∈ M b) ∧ ∀ d ∈ D, M d.1 ≤ d.2) :
    HasCombinations X (fun H : Subgroup G => Group.HasSeparableQuasiconvexSubgroups H) := by
  intro H hH α _ T hT hadj hinv hquot hloc hnode hedge hacyl
  have := hquot
  have hHh := hH.isWordHyperbolic hstep hnext hstab hG
  have hG' := hG
  obtain ⟨S, hfin, hS, -⟩ := hG'
  have hHh' := hHh
  obtain ⟨R, hR, hRg, -⟩ := hHh'
  have hHq := hH.isQuasiconvex hstep hnext hstab hG hfin hS
  have hqc : ∀ a : α, (stabilizer H a).IsQuasiconvex R := fun a => by
    have h := ((hnode a).2.isQuasiconvex hstep hnext hstab hG hfin hS).subgroupOf hG hS hfin hHq
      (Subgroup.map_subtype_le _) hR hRg
    rwa [stabilizerIn, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective] at h
  refine hT.hasSeparableQuasiconvexSubgroups hadj hinv (fun a b c hab hac hbc => ?_) hHh hRg hR hqc
    (fun a => (hnode a).1.of_mulEquiv ((hnode a).2.isWordHyperbolic hstep hnext hstab hG)
      (stabilizerInEquiv H a).symm) hloc
    (hcompat H hH α T hT hadj hinv hquot hloc hnode hedge hacyl)
  refine Set.Finite.of_finite_image ((hacyl a b c hab hac hbc).subset ?_)
    H.subtype_injective.injOn
  rintro _ ⟨x, ⟨⟨ha, hb⟩, hc⟩, rfl⟩
  exact ⟨⟨⟨x, ha, rfl⟩, x, hb, rfl⟩, x, hc, rfl⟩

end CubeComplex.Agol
