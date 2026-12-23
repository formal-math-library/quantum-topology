/-
Malnormal families of cores in hyperbolic groups with separable quasiconvex subgroups.
-/
import Canon.Lemmas.CubeComplex.ExactCover.Displacement
import Canon.Lemmas.CubeComplex.Filling.Prepare
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable

/-!
# Core families

A word-hyperbolic group with separable quasiconvex subgroups acts properly and cofinitely on a
halfspace system, and an equivariant almost malnormal family of convex cofinite cores is given.
Products of two quasiconvex subgroups are then closed, so an element that does not lie in the
orbit of a point under a quasiconvex subgroup stays out of it modulo a normal subgroup of finite
index, and everything about finitely many configurations can be separated at once.

## Main definitions

* `CubeComplex.ExactCover.IsCoreFamily`, `IsFamily`.

## Main results

* `IsCoreFamily.exists_normal_orbit`: separation of one orbit.
* `IsCoreFamily.exists_finite_walls`, `exists_finite_cores`: finitely many configurations.
* `IsCoreFamily.isQuasiconvex_of_cofinite`: quasiconvexity from a cofinite convex set.
-/

open MulAction
open scoped Pointwise
open scoped Classical

universe u

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
include hstep

/-- Translation preserves cutting. -/
theorem CutsSet.smul {C D : Set V} (g : G) (hD : ∀ v ∈ C, g • v ∈ D) {p : P}
    (h : X.CutsSet C p) :
    X.CutsSet D (g • p) :=
  let ⟨v, hv, w, hw, hne⟩ := h
  ⟨g • v, hD v hv, g • w, hD w hw, (side_smul_ne_iff hstep g p v w).2 hne⟩

/-- Translation preserves nearness. -/
theorem NearIn.smul {C D : Set V} (g : G) (hD : ∀ v ∈ C, g • v ∈ D) {n : ℕ} {p q : P}
    (h : X.NearIn C n p q) : X.NearIn D n (g • p) (g • q) :=
  let ⟨x, hx, y, hy, ⟨x', hx', hp⟩, ⟨y', hy', hq⟩, hd⟩ := h
  ⟨g • x, hD x hx, g • y, hD y hy, ⟨g • x', hD x' hx', hstep g hp⟩,
    ⟨g • y', hD y' hy', hstep g hq⟩, by rwa [dist_smul hstep]⟩

end CubeComplex.HalfspaceSystem

namespace CubeComplex.ExactCover

variable {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G α]

variable (G) in
/-- A proper cofinite action of a word-hyperbolic group with separable quasiconvex subgroups and
an almost malnormal family of cores. -/
structure IsCoreFamily (X : HalfspaceSystem V P) (C : α → Set V) : Prop where
  /-- The group is word-hyperbolic. -/
  hyperbolic : Group.IsWordHyperbolic G
  /-- Its quasiconvex subgroups are separable. -/
  separable : Group.HasSeparableQuasiconvexSubgroups G
  /-- The action carries steps to steps. -/
  smul_step : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w)
  /-- The graph is locally finite. -/
  finite_next : ∀ v, {p | ∃ w, X.Step v p w}.Finite
  /-- The action is proper. -/
  finite_stabilizer : ∀ v : V, (stabilizer G v : Set G).Finite
  /-- There are finitely many orbits of vertices. -/
  finite_orbits : Finite (orbitRel.Quotient G V)
  /-- There is a vertex. -/
  nonempty : Nonempty V
  /-- There are finitely many orbits of cores. -/
  finite_cores : Finite (orbitRel.Quotient G α)
  /-- The action permutes the cores. -/
  smul_mem : ∀ (g : G) a, ∀ v ∈ C a, g • v ∈ C (g • a)
  /-- Cores are convex. -/
  convex : ∀ a, X.IsConvex (C a)
  /-- Cores are not empty. -/
  core_nonempty : ∀ a, (C a).Nonempty
  /-- The stabiliser of a core has finitely many orbits on it. -/
  cofinite : ∀ a, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C a, ∃ g ∈ stabilizer G a, g • v ∈ F
  /-- The stabilisers of different cores meet in finite groups. -/
  malnormal : ∀ a b : α, a ≠ b →
    ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite

variable (G) in
/-- An equivariant family of subgroups of finite index in the stabilisers. -/
structure IsFamily (N : α → Subgroup G) : Prop where
  /-- The subgroup of an index fixes it. -/
  le_stabilizer : ∀ a, N a ≤ stabilizer G a
  /-- It has finite index there. -/
  relIndex_ne_zero : ∀ a, (N a).relIndex (stabilizer G a) ≠ 0
  /-- The family is equivariant. -/
  mem_smul_iff : ∀ (g : G) a (x : G), x ∈ N (g • a) ↔ g⁻¹ * x * g ∈ N a

namespace IsCoreFamily

variable {X : HalfspaceSystem V P} {C : α → Set V} (hC : IsCoreFamily G X C)
include hC

/-- The translated core. -/
theorem smul_mem_iff (g : G) (a : α) (v : V) : g • v ∈ C (g • a) ↔ v ∈ C a :=
  ⟨fun h => by simpa using hC.smul_mem g⁻¹ _ _ h, hC.smul_mem g a v⟩

/-- An element fixing the index preserves the core. -/
theorem smul_mem_of_stabilizer {g : G} {a : α} (hg : g ∈ stabilizer G a) {v : V} (hv : v ∈ C a) :
    g • v ∈ C a :=
  mem_stabilizer_iff.1 hg ▸ hC.smul_mem g a v hv

/-- A finite generating set. -/
theorem exists_generators : ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ := by
  obtain ⟨S, hS, hSg, -⟩ := hC.hyperbolic
  exact ⟨S, hS, hSg⟩

/-- Products of two quasiconvex subgroups through an element avoid some normal subgroup of finite
index unless they contain the identity. -/
theorem exists_normal_doubleCoset {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    {H K : Subgroup G} (hH : H.IsQuasiconvex S) (hK : K.IsQuasiconvex S) (c : G)
    (h1 : ∀ h ∈ H, ∀ k ∈ K, h * c * k ≠ 1) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ h ∈ H, ∀ k ∈ K, h * c * k ∉ N := by
  obtain ⟨k₀, hk₀⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hC.hyperbolic hS hSg
  have hmem : ∀ x : G, x ∈ ConjAct.toConjAct c • K ↔ c⁻¹ * x * c ∈ K := fun x => by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, inv_inv]
  obtain ⟨N, hN, hfin, hsep⟩ := hC.separable.exists_normal_forall_mul_ne hC.hyperbolic hS hSg hH
    (hK.smul_conjAct hSg hk₀ c) c⁻¹ (fun a ha b hb e => by
      refine h1 a ha (c⁻¹ * b * c) ((hmem b).1 hb) ?_
      rw [show a * c * (c⁻¹ * b * c) = a * b * c by group, e, inv_mul_cancel])
  refine ⟨N, hN, hfin, fun h hh k hk hn => ?_⟩
  refine hsep h hh (c * k * c⁻¹) ((hmem _).2 (by simpa [mul_assoc] using hk))
    ((h * (c * k * c⁻¹))⁻¹ * (h * c * k)⁻¹ * (h * (c * k * c⁻¹))⁻¹⁻¹)
    (hN.conj_mem _ (N.inv_mem hn) _) ?_
  group

/-- An element outside the orbit of `r` under a quasiconvex subgroup is not moved into it by a
deep normal subgroup. -/
theorem exists_normal_orbit {β : Type*} [MulAction G β] {S : Set G} (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) {H : Subgroup G} (hH : H.IsQuasiconvex S) (q r : β)
    (hq : (stabilizer G q).IsQuasiconvex S) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      ∀ n ∈ N, ∀ h ∈ H, n • q = h • r → ∃ h' ∈ H, q = h' • r := by
  by_cases hqr : ∃ h' ∈ H, q = h' • r
  · exact ⟨⊤, inferInstance, inferInstance, fun _ _ _ _ _ => hqr⟩
  by_cases hc : ∃ c : G, c • q = r
  swap
  · exact ⟨⊤, inferInstance, inferInstance, fun n _ h _ e => (hc ⟨h⁻¹ * n, by
      rw [mul_smul, e, inv_smul_smul]⟩).elim⟩
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨N, hN, hfin, hsep⟩ := hC.exists_normal_doubleCoset hS hSg hH hq c
    fun h hh k hk e => hqr ⟨h, hh, by
      rw [← mul_smul, eq_mul_inv_of_mul_eq e, one_mul,
        mem_stabilizer_iff.1 ((stabilizer G q).inv_mem hk)]⟩
  refine ⟨N, hN, hfin, fun n hn h hh e => (hsep h hh (c⁻¹ * h⁻¹ * n) ?_ ?_).elim⟩
  · rw [mem_stabilizer_iff, mul_smul, e, mul_smul, inv_smul_smul, inv_smul_smul]
  · rwa [show h * c * (c⁻¹ * h⁻¹ * n) = n by group]

/-- A group keeping a convex set with finitely many orbits on it is quasiconvex. -/
theorem isQuasiconvex_of_cofinite {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    {H : Subgroup G} {Z : Set V} (hZ : X.IsConvex Z) (hne : Z.Nonempty)
    (hinv : ∀ h ∈ H, ∀ v ∈ Z, h • v ∈ Z)
    (hcof : ∃ F : Set V, F.Finite ∧ ∀ v ∈ Z, ∃ h ∈ H, h • v ∈ F) : H.IsQuasiconvex S := by
  have := hC.finite_orbits
  have := hC.nonempty
  obtain ⟨o, ho⟩ := hne
  obtain ⟨D, hD⟩ := HalfspaceSystem.exists_cobounded (G := G) hC.smul_step o
  obtain ⟨F, hF, hFc⟩ := hcof
  obtain ⟨κ, hκ⟩ := (hF.image fun f => X.graph.dist f o).bddAbove
  refine Subgroup.IsQuasiconvex.of_near_orbit hC.hyperbolic hS hSg
    HalfspaceSystem.connected_graph (HalfspaceSystem.graph_adj_smul hC.smul_step) o
    (fun _ _ _ _ v _ => hD v)
    (HalfspaceSystem.finite_setOf_dist_smul_le hC.finite_next hC.finite_stabilizer o) (κ := κ)
    fun a ha b hb => ?_
  obtain ⟨q, hq⟩ :=
    (HalfspaceSystem.connected_graph (X := X)).exists_walk_length_eq_dist (a • o) (b • o)
  refine ⟨q, hq, fun v hv => ?_⟩
  obtain ⟨l, -, hnd, hsupp⟩ := HalfspaceSystem.exists_nodup_isPath_of_geodesic q hq
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := hsupp v hv
  have hvZ : v ∈ Z := hZ _ (hinv a ha o ho) _ (hinv b hb o ho) v
    (HalfspaceSystem.between_of_isPath h₁ h₂ hnd)
  obtain ⟨h, hh, hhv⟩ := hFc v hvZ
  refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
  rw [← HalfspaceSystem.dist_smul hC.smul_step h v, smul_inv_smul]
  exact hκ ⟨_, hhv, rfl⟩

/-- Stabilisers of cores are quasiconvex. -/
theorem isQuasiconvex_stabilizer {S : Set G} (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    (a : α) : (stabilizer G a).IsQuasiconvex S :=
  hC.isQuasiconvex_of_cofinite hS hSg (hC.convex a) (hC.core_nonempty a)
    (fun _ hg _ hv => hC.smul_mem_of_stabilizer hg hv) (hC.cofinite a)

/-- Stabilisers of hyperplanes next to vertices are quasiconvex. -/
theorem isQuasiconvex_stabilizer_wall {S : Set G} (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) {p : P} (hp : ∃ v w, X.Step v p w) :
    (stabilizer G p).IsQuasiconvex S :=
  have := hC.finite_orbits
  HalfspaceSystem.isQuasiconvex_stabilizer hC.hyperbolic hC.smul_step hC.finite_next
    hC.finite_stabilizer hp hS hSg

omit hC in
/-- A set cofinite under a group is cofinite under a subgroup of finite index. -/
theorem exists_finite_of_relIndex {Z : Set V} {H K : Subgroup G} (hidx : H.relIndex K ≠ 0)
    (hcof : ∃ F : Set V, F.Finite ∧ ∀ v ∈ Z, ∃ g ∈ K, g • v ∈ F) :
    ∃ F : Set V, F.Finite ∧ ∀ v ∈ Z, ∃ h ∈ H, h • v ∈ F := by
  obtain ⟨F, hF, hFc⟩ := hcof
  have : (H.subgroupOf K).FiniteIndex := ⟨hidx⟩
  have : Finite (K ⧸ H.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  refine ⟨⋃ c : K ⧸ H.subgroupOf K, ((c.out : G)⁻¹ • ·) '' F,
    Set.finite_iUnion fun _ => hF.image _, fun v hv => ?_⟩
  obtain ⟨g, hg, hgv⟩ := hFc v hv
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) (⟨g, hg⟩ : K)
  refine ⟨((l : K) : G)⁻¹, H.inv_mem l.2,
    Set.mem_iUnion.2 ⟨QuotientGroup.mk (⟨g, hg⟩ : K), g • v, hgv, ?_⟩⟩
  simp only [hl, Subgroup.coe_mul, mul_inv_rev, mul_smul, inv_smul_smul]

/-- The finitely many cores through a vertex. -/
theorem finite_cores_through (v : V) : {b : α | v ∈ C b}.Finite := by
  have := hC.finite_cores
  choose F hF hFc using fun o : orbitRel.Quotient G α => hC.cofinite o.out
  refine (Set.finite_iUnion fun o : orbitRel.Quotient G α =>
    (HalfspaceSystem.finite_setOf_smul_mem hC.finite_stabilizer v (hF o)).image
      fun k : G => k⁻¹ • o.out).subset fun b hb => ?_
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) b)
  simp only at hg
  obtain ⟨h, hh, hhv⟩ := hFc _ _ (hg ▸ hC.smul_mem g b v hb)
  refine Set.mem_iUnion.2 ⟨⟦b⟧, h * g, ?_, ?_⟩
  · rwa [Set.mem_ofPred_eq, mul_smul]
  · simp only
    rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hh).symm, ← hg,
      inv_smul_smul]

/-- Up to a subgroup cofinite on a core there are finitely many hyperplanes cutting it. -/
theorem exists_finite_walls {a : α} {H : Subgroup G} (hH : H ≤ stabilizer G a)
    (hidx : H.relIndex (stabilizer G a) ≠ 0) :
    ∃ W : Set P, W.Finite ∧ (∀ q ∈ W, X.CutsSet (C a) q) ∧
      ∀ p, X.CutsSet (C a) p → ∃ h ∈ H, h • p ∈ W := by
  obtain ⟨F, hF, hFc⟩ := exists_finite_of_relIndex hidx (hC.cofinite a)
  refine ⟨{q | X.CutsSet (C a) q ∧ ∃ f ∈ F, ∃ w, X.Step f q w},
    (hF.biUnion fun f _ => hC.finite_next f).subset fun q ⟨_, f, hf, hq⟩ =>
      Set.mem_iUnion₂.2 ⟨f, hf, hq⟩, fun q hq => hq.1, fun p hp => ?_⟩
  obtain ⟨v, hv, w, hw, hne⟩ := id hp
  obtain ⟨x, hx, ⟨y, hy, hxy⟩, -⟩ := HalfspaceSystem.exists_edge_between (hC.convex a) hv hw hne
  obtain ⟨h, hh, hhx⟩ := hFc x hx
  exact ⟨h, hh, hp.smul hC.smul_step h (fun z hz => hC.smul_mem_of_stabilizer (hH hh) hz),
    h • x, hhx, h • y, hC.smul_step h hxy⟩

/-- Up to a subgroup cofinite on the carrier there are finitely many cores cut by a hyperplane. -/
theorem exists_finite_cores {p : P} {H : Subgroup G} (hH : H ≤ stabilizer G p)
    (hidx : H.relIndex (stabilizer G p) ≠ 0) :
    ∃ B : Set α, B.Finite ∧ (∀ b ∈ B, X.CutsSet (C b) p) ∧
      ∀ b, X.CutsSet (C b) p → ∃ h ∈ H, h • b ∈ B := by
  have := hC.finite_orbits
  obtain ⟨T, hT, hTc⟩ :=
    HalfspaceSystem.exists_finite_carrier_orbits (G := G) hC.smul_step hC.finite_next p
  obtain ⟨F, hF, hFc⟩ := exists_finite_of_relIndex (Z := {v | ∃ w, X.Step v p w}) hidx
    ⟨T, hT, fun v hv => let ⟨h, hh, t, ht, e⟩ := hTc v hv
      ⟨h⁻¹, inv_mem hh, by rwa [e, inv_smul_smul]⟩⟩
  refine ⟨{b | X.CutsSet (C b) p ∧ ∃ f ∈ F, f ∈ C b},
    (hF.biUnion fun f _ => hC.finite_cores_through f).subset fun b ⟨_, f, hf, hb⟩ =>
      Set.mem_iUnion₂.2 ⟨f, hf, hb⟩, fun b hb => hb.1, fun b hb => ?_⟩
  obtain ⟨v, hv, w, hw, hne⟩ := id hb
  obtain ⟨x, hx, ⟨y, hy, hxy⟩, -⟩ := HalfspaceSystem.exists_edge_between (hC.convex b) hv hw hne
  obtain ⟨h, hh, hhx⟩ := hFc x ⟨y, hxy⟩
  refine ⟨h, hh, ?_, h • x, hhx, hC.smul_mem h b x hx⟩
  simpa [mem_stabilizer_iff.1 (hH hh)] using hb.smul hC.smul_step h (hC.smul_mem h b)

end IsCoreFamily

end CubeComplex.ExactCover
