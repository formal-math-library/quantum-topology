/-
Images of the stabilisers of components in the filled group.
-/
import Canon.Lemmas.CubeComplex.Filling.ComponentTree
import Canon.Lemmas.CubeComplex.Filling.LinkedPath
import Canon.Lemmas.GroupTheory.DehnFilling.OrbitGraph
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex

/-!
# Images of component stabilisers

The set of a component is cofinite under the stabiliser of the component, what lies between two of
its vertices is near it, and a rotation about a core on which it projects widely keeps it.  So
geodesics of the orbit graph between images of its vertices stay near its image, and in the
word-hyperbolic filled group, which acts properly and cofinitely on the orbit graph, the image of
the stabiliser is quasiconvex.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.exists_dist_smul_componentSet_le`.
* `CubeComplex.Filling.Setting.IsPrepared.isQuasiconvex_map_stabilizer_component`.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G}

namespace IsPrepared

variable (hS : S.IsPrepared G δ B R)
include hS

/-- The vertices of a component are near the orbit of any vertex under its stabiliser. -/
theorem exists_dist_smul_componentSet_le (κ : S.ClassComponent n) (o : V) :
    ∃ M, ∀ z ∈ componentSet κ, ∃ h,
      (letI := hS.classAction n; h ∈ stabilizer G (Sum.inr κ : S.ClassNode n)) ∧
      S.X.graph.dist z (h • o) ≤ M := by
  classical
  let _ := hS.classAction n
  have := hS.nonempty
  have := hS.finite_orbits
  let F : Set V := Set.range (Quotient.out : orbitRel.Quotient G V → V)
  -- translations carrying hyperplanes and cores into the component
  let r : P → G := fun p => if h : ∃ g : G, InComponent κ (g • p) then h.choose else 1
  let c : ι → G := fun i => if h : ∃ g : G, Absorbs κ (g • i) then h.choose else 1
  let A : Set V := ⋃ f ∈ F, (fun p => r p • f) '' {p | ∃ w, S.X.Step f p w} ∪
    (fun i => c i • f) '' {i | f ∈ S.core i}
  have hA : A.Finite := (Set.finite_range _).biUnion fun f _ =>
    ((hS.finite_next f).image _).union ((hS.finite_setOf_mem_core f).image _)
  obtain ⟨M, hM⟩ := (hA.image fun x => S.X.graph.dist x o).bddAbove
  refine ⟨M, fun z hz => ?_⟩
  obtain ⟨g, hg⟩ : ∃ g : G, g • z ∈ F := by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) z)
    simp only at hg
    exact ⟨g, hg ▸ Set.mem_range_self _⟩
  suffices ∃ h ∈ stabilizer G (Sum.inr κ : S.ClassNode n), h⁻¹ • z ∈ A by
    obtain ⟨h, hh, hA'⟩ := this
    refine ⟨h, hh, ?_⟩
    rw [← dist_smul hS.smul_step h⁻¹, inv_smul_smul]
    exact hM ⟨_, hA', rfl⟩
  rcases hz with ⟨p, w, hp, hs⟩ | ⟨i, hi, hzi⟩
  · have hex : ∃ x : G, InComponent κ (x • g • p) := ⟨g⁻¹, by rwa [inv_smul_smul]⟩
    have hr : InComponent κ (r (g • p) • g • p) := by
      simp only [r, dif_pos hex]
      exact hex.choose_spec
    refine ⟨(r (g • p) * g)⁻¹, Subgroup.inv_mem _
      (hS.mem_stabilizer_of_inComponent _ hp (by rwa [mul_smul])), ?_⟩
    rw [inv_inv, mul_smul]
    exact Set.mem_iUnion₂.2 ⟨_, hg, Or.inl ⟨_, ⟨_, hS.smul_step g hs⟩, rfl⟩⟩
  · have hex : ∃ x : G, Absorbs κ (x • g • i) := ⟨g⁻¹, by rwa [inv_smul_smul]⟩
    have hc : Absorbs κ (c (g • i) • g • i) := by
      simp only [c, dif_pos hex]
      exact hex.choose_spec
    refine ⟨(c (g • i) * g)⁻¹, Subgroup.inv_mem _
      (hS.mem_stabilizer_of_absorbs _ hi (by rwa [mul_smul])), ?_⟩
    rw [inv_inv, mul_smul]
    exact Set.mem_iUnion₂.2 ⟨_, hg, Or.inr ⟨_, hS.smul_mem_core g i z hzi, rfl⟩⟩

/-- **Components stay quasiconvex.**  The image of the stabiliser of a component in the
word-hyperbolic quotient by the kernel of a deep family is quasiconvex. -/
theorem isQuasiconvex_map_stabilizer_component (hR : IsRadius δ B R) (hN : S.IsDeep G N L)
    (hL : 1000 * (δ + B + 1) ≤ L) (κ : S.ClassComponent n) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) (hQ : Group.IsWordHyperbolic (G ⧸ K)) {T : Set (G ⧸ K)} (hT : T.Finite)
    (hTg : Subgroup.closure T = ⊤) :
    letI := hS.classAction n
    ((stabilizer G (Sum.inr κ : S.ClassNode n)).map (QuotientGroup.mk' K)).IsQuasiconvex T := by
  let _ := hS.classAction n
  have := hS.nonempty
  have := hS.finite_orbits
  let _ := S.X.graphMetric
  have := isIsometricSMul_graphMetric (X := S.X) hS.smul_step
  obtain ⟨π, hπ, hF⟩ := hS.exists_isRotationFamily hN
  have hc := connected_graph (X := S.X)
  have hadj : ∀ (g : G) u v, S.X.graph.Adj u v → S.X.graph.Adj (g • u) (g • v) :=
    graph_adj_smul hS.smul_step
  obtain ⟨p₀, hp₀⟩ := exists_inComponent κ
  obtain ⟨o, o', ho⟩ := hp₀.1.2
  obtain ⟨M, hM⟩ := hS.exists_dist_smul_componentSet_le κ o
  obtain ⟨D, hD⟩ := exists_cobounded (G := G) hS.smul_step o
  have hoc := DehnFilling.connected_orbitGraph (K := K) hc
  have hstab : ∀ v : V, (stabilizer G v : Set G).Finite := fun v =>
    (Set.finite_singleton 1).subset fun g hg => hS.free g v hg
  refine Subgroup.IsQuasiconvex.of_near_orbit (V := OrbitNode K V)
    (Γ := orbitTree S.X.graph K) hQ hT hTg hoc (fun q _ _ => orbitTree_adj_smul hadj q)
    (orbitNode K o) (D := D) (fun a b p _ v _ => ?_) (fun m => ?_)
    (κ := 40 * (δ + B + 1) + M) fun a ha b hb => ?_
  · obtain ⟨z, rfl⟩ := orbitNode_surjective v
    obtain ⟨g, hg⟩ := hD z
    exact ⟨g, (DehnFilling.dist_orbit_le hc z (g • o)).trans hg⟩
  · refine ((finite_setOf_dist_smul_le hS.finite_next hstab o m).image
      (QuotientGroup.mk : G → G ⧸ K)).subset fun q hq => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨p, hp⟩ := hoc.exists_walk_length_eq_dist (orbitNode K o) (orbitNode K (g • o))
    obtain ⟨b, hb, hob⟩ := DehnFilling.exists_lift_orbit_walk hc hadj p o rfl
    obtain ⟨k, hk, rfl⟩ := SimpleGraph.orbit_mk_eq_iff.1 hb
    refine ⟨k * g, ?_, QuotientGroup.eq.2 ?_⟩
    · rw [Set.mem_ofPred_eq, mul_smul]
      exact hob.trans (hp.trans_le hq)
    · simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹_› _ (K.inv_mem hk) g
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have hZ : ∀ g ∈ stabilizer G (Sum.inr κ : S.ClassNode n), g • o ∈ componentSet κ := fun g hg =>
    hS.smul_mem_componentSet g hg (Or.inl ⟨p₀, o', hp₀, ho⟩)
  obtain ⟨p, hp⟩ := hoc.exists_walk_length_eq_dist (orbitNode K (x • o)) (orbitNode K (y • o))
  have key := hF.exists_near_image_of_geodesic (K := K) hc (fun _ _ => rfl) hadj
    (show (400 : ℝ) * ((δ + B + 1 : ℕ) : ℝ) ≤ L by
      exact_mod_cast (show 400 * (δ + B + 1) ≤ L by omega))
    (Z := componentSet κ) (κ := 40 * (δ + B + 1))
    (fun a ha b hb s hs v hv => by
      obtain ⟨m, rfl, hm⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
      obtain ⟨h₁, h₂⟩ := s.dist_getVert_of_length_eq_dist hs hc hm
      exact hS.exists_mem_componentSet_near hR ha hb (between_of_dist_add (by omega)))
    (R := (40 * (δ + B + 1) : ℕ))
    (fun i ⟨a, ha, b, hb, hlt⟩ h hh z hz => by
      by_cases hi : Absorbs κ i
      · exact hS.smul_mem_componentSet h
          (hS.stabilizer_le_of_absorbs hi (hN.le_stabilizer i hh)) hz
      · exact absurd (hS.dist_gate_le_of_not_absorbs hR hi ha hb (hπ i a) (hπ i b))
          (not_le.2 (Nat.cast_lt.1 hlt)))
    (show (2 : ℝ) * ((40 * (δ + B + 1) : ℕ) : ℝ) + 87 * ((δ + B + 1 : ℕ) : ℝ) < L by
      exact_mod_cast (show 2 * (40 * (δ + B + 1)) + 87 * (δ + B + 1) < L by omega))
    hK (hZ x hx) (hZ y hy) p hp
  refine ⟨p, hp, fun v hv => ?_⟩
  obtain ⟨z, hz, hvz⟩ := key v hv
  obtain ⟨h, hh, hd⟩ := hM z hz
  exact ⟨QuotientGroup.mk' K h, ⟨h, hh, rfl⟩, hoc.dist_triangle.trans
    (Nat.add_le_add hvz ((DehnFilling.dist_orbit_le hc z (h • o)).trans hd))⟩

end IsPrepared

end CubeComplex.Filling.Setting
