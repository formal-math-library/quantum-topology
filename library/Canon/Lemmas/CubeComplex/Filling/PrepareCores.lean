/-
Thickened cores of a hyperbolic action on a halfspace system.
-/
import Canon.Lemmas.CubeComplex.Filling.Convex
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser
import Canon.Lemmas.Geometry.Hyperbolic.Graph.MetricGraphSlim
import Canon.Lemmas.Geometry.Hyperbolic.SlimFourPoint
import Canon.Lemmas.GroupTheory.Quasiconvex.BrokenLine

/-!
# Thick cores with bounded overlaps

A word-hyperbolic group acts properly and cofinitely on a halfspace system, and an equivariant
family of convex sets is given, each cofinite under the stabiliser of its index, two of them with
finite common stabiliser. The sets are thickened to the hulls of their neighbourhoods. Then a
hyperplane whose stabiliser has an infinite set in common with that of an index cuts the set of
this index, and the projections of the other sets, and of the carriers of the hyperplanes missing
a set, have uniformly bounded diameters.

## Main results

* `CubeComplex.HalfspaceSystem.exists_fourPoint`: the four-point condition.
* `CubeComplex.HalfspaceSystem.exists_dist_le_of_infinite`: two convex sets with an infinite
  common stabiliser come near one another.
* `CubeComplex.HalfspaceSystem.exists_overlap_bound`: uniformly bounded overlaps of two cofinite
  equivariant families.
* `CubeComplex.HalfspaceSystem.exists_equivariant_family`: convex sets chosen equivariantly.
* `CubeComplex.HalfspaceSystem.exists_thick_cores`: the thickened cores.
-/

open MulAction SimpleGraph

open scoped Classical

namespace CubeComplex.HalfspaceSystem

variable {G V P : Type*} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}

/-- A group carrying steps to steps acts by isometries. -/
theorem dist_smul (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (g : G) (v w : V) : X.graph.dist (g • v) (g • w) = X.graph.dist v w := by
  obtain ⟨l, hl, hnd⟩ := exists_geodesic (X := X) v w
  rw [hl.dist_eq hnd, (hl.smul hstep g).dist_eq (hnd.map (MulAction.injective g)),
    List.length_map]

/-- A translate of a vertex between two others is between their translates. -/
theorem Between.smul (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (g : G) {v u w : V} (h : X.Between v u w) : X.Between (g • v) (g • u) (g • w) := by
  intro p hp
  rw [← smul_inv_smul g p, side_smul_eq_iff hstep] at hp ⊢
  exact h _ hp

/-- A translate of the hull of a set lies in the hull of any set containing its translate. -/
theorem smul_mem_hull (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (g : G) {S S' : Set V} (hne : S.Nonempty) (h : ∀ s ∈ S, g • s ∈ S') {u : V}
    (hu : u ∈ X.hull S) : g • u ∈ X.hull S' := by
  obtain ⟨s₀, hs₀⟩ := hne
  intro p b hb
  have e : X.side (g⁻¹ • p) u = X.side (g⁻¹ • p) s₀ := hu _ _ fun s hs => by
    rw [← side_smul_eq_iff hstep g, smul_inv_smul, hb _ (h s hs), hb _ (h s₀ hs₀)]
  rw [← side_smul_eq_iff hstep g, smul_inv_smul, hb _ (h s₀ hs₀)] at e
  exact e

/-- With finitely many orbits of vertices and a step across each hyperplane there are finitely
many orbits of hyperplanes. -/
theorem finite_orbits_hyperplanes [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (hp : ∀ p, ∃ v w, X.Step v p w) :
    Finite (orbitRel.Quotient G P) := by
  have : ∀ o : orbitRel.Quotient G V, Finite {p | ∃ w, X.Step o.out p w} :=
    fun o => (hnext o.out).to_subtype
  refine Finite.of_surjective
    (fun x : Σ o : orbitRel.Quotient G V, {p | ∃ w, X.Step o.out p w} => ⟦(x.2 : P)⟧)
    fun c => Quotient.inductionOn c fun p => ?_
  obtain ⟨v, w, hvw⟩ := hp p
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G V) v)
  simp only at hg
  exact ⟨⟨⟦v⟧, g • p, g • w, hg ▸ hstep g hvw⟩, Quotient.sound ⟨g, rfl⟩⟩

omit [MulAction G P] in
/-- Only finitely many elements carry a given vertex into a finite set. -/
theorem finite_setOf_smul_mem (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (v : V)
    {F : Set V} (hF : F.Finite) : {g : G | g • v ∈ F}.Finite := by
  refine (hF.biUnion (t := fun w => {g : G | g • v = w}) fun w _ => ?_).subset fun g hg =>
    Set.mem_iUnion₂.2 ⟨g • v, hg, rfl⟩
  rcases Set.eq_empty_or_nonempty {g : G | g • v = w} with h | ⟨g₀, hg₀⟩
  · rw [h]; exact Set.finite_empty
  refine ((hstab v).image (g₀ * ·)).subset fun g hg => ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
  rw [SetLike.mem_coe, mem_stabilizer_iff, mul_smul, hg, ← hg₀, inv_smul_smul]

/-- In a word-hyperbolic group acting properly and cofinitely the graph satisfies the four-point
condition. -/
theorem exists_fourPoint [Finite (orbitRel.Quotient G V)] [Nonempty V]
    (hG : Group.IsWordHyperbolic G)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) :
    ∃ δ : ℕ, ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ := by
  obtain ⟨D, hD⟩ := exists_cobounded (G := G) hstep (Classical.arbitrary V)
  obtain ⟨k, hk⟩ := hG.exists_isCentredHyperbolic_of_orbit connected_graph (graph_adj_smul hstep)
    _ hD (finite_setOf_dist_smul_le hnext hstab _)
  have hc : X.graph.Connected := connected_graph
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (MetricGraph.edist_ne_top hc)
  obtain ⟨η, -, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint
    (MetricGraph.isSlimHyperbolic_of_isCentredHyperbolic hk)
  have hd : ∀ a b : V, Dist.dist (MetricGraph.ofVertex a : MetricGraph X.graph)
      (MetricGraph.ofVertex b) = (X.graph.dist a b : ℝ) := fun a b => by
    rw [dist_edist, MetricGraph.edist_ofVertex hc, ENNReal.toReal_natCast]
  refine ⟨⌈η⌉₊, fun x y z w => ?_⟩
  have h := hη (MetricGraph.ofVertex x) (MetricGraph.ofVertex y) (MetricGraph.ofVertex z)
    (MetricGraph.ofVertex w)
  simp only [hd] at h
  exact_mod_cast h.trans (add_le_add le_rfl (Nat.le_ceil η))

/-- Two convex sets kept by an infinite group come within `δ / 2` of one another. -/
theorem exists_dist_le_of_infinite [Nonempty V] {δ : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {A C : Set V} (hA : X.IsConvex A)
    (hAne : A.Nonempty) (hC : X.IsConvex C) (hCne : C.Nonempty) {H : Subgroup G}
    (hH : (H : Set G).Infinite) (hHA : ∀ g ∈ H, ∀ a ∈ A, g • a ∈ A)
    (hHC : ∀ g ∈ H, ∀ c ∈ C, g • c ∈ C) :
    ∃ a ∈ A, ∃ c ∈ C, 2 * X.graph.dist a c ≤ δ := by
  have hex : ∃ n, ∃ a ∈ A, ∃ c ∈ C, X.graph.dist a c = n :=
    ⟨_, _, hAne.some_mem, _, hCne.some_mem, rfl⟩
  obtain ⟨a, ha, c, hc, hac⟩ := Nat.find_spec hex
  refine ⟨a, ha, c, hc, ?_⟩
  have hmin : ∀ a' ∈ A, ∀ c' ∈ C, X.graph.dist a c ≤ X.graph.dist a' c' := fun a' ha' c' hc' =>
    hac.le.trans (Nat.find_le ⟨a', ha', c', hc', rfl⟩)
  obtain ⟨c₁, hc₁⟩ := hC.exists_isGate hCne a
  obtain rfl : c₁ = c := (connected_graph (X := X)).dist_eq_zero_iff.1 <| by
    have h₁ := hc₁.dist_eq hc
    have h₂ := hmin a ha c₁ hc₁.1
    omega
  obtain ⟨a₁, ha₁⟩ := hA.exists_isGate hAne c₁
  obtain rfl : a₁ = a := (connected_graph (X := X)).dist_eq_zero_iff.1 <| by
    have h₁ := ha₁.dist_eq ha
    have h₂ := hmin a₁ ha₁.1 c₁ hc
    rw [X.graph.dist_comm (u := c₁) (v := a₁), X.graph.dist_comm (u := c₁) (v := a)] at h₁
    omega
  obtain ⟨g, hg, hfar⟩ :=
    hH.exists_notMem_finset
      (finite_setOf_dist_smul_le (G := G) hnext hstab a₁ (X.graph.dist a₁ c₁)).toFinset
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hfar
  have h₁ := hc₁.dist_eq (hHC g hg c₁ hc)
  have h₂ := ha₁.dist_eq (hHA g hg a₁ ha)
  have h₃ := hc₁.dist_eq (hHC g⁻¹ (H.inv_mem hg) c₁ hc)
  rw [← dist_smul hstep g a₁ (g⁻¹ • c₁), smul_inv_smul,
    ← dist_smul hstep g c₁ (g⁻¹ • c₁), smul_inv_smul] at h₃
  have h₄ := hδ a₁ c₁ (g • c₁) (g • a₁)
  rw [dist_smul hstep g c₁ a₁] at h₄
  simp only [X.graph.dist_comm (u := c₁) (v := a₁), X.graph.dist_comm (u := c₁) (v := g • a₁),
    X.graph.dist_comm (u := g • c₁) (v := c₁)] at h₂ h₃ h₄
  omega

/-- A vertex within `η` of being between two points of a convex set is within `η + δ` of the
set. -/
theorem IsConvex.exists_dist_le [Nonempty V] {δ η : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    {B : Set V} (hB : X.IsConvex B) {v w z : V} (hv : v ∈ B) (hw : w ∈ B)
    (hz : X.graph.dist v z + X.graph.dist z w ≤ X.graph.dist v w + η) :
    ∃ u ∈ B, X.graph.dist z u ≤ η + δ := by
  obtain ⟨q, hq⟩ := (connected_graph (X := X)).exists_walk_length_eq_dist v w
  obtain ⟨u, hu, hd⟩ := exists_mem_support_dist_le connected_graph hδ q hq hz
  obtain ⟨l, hl, hnd, hsupp⟩ := exists_nodup_isPath_of_geodesic q hq
  obtain ⟨l₁, l₂, rfl, hl₁, hl₂⟩ := hsupp u hu
  exact ⟨u, isConvex_iff.1 hB v hv w hw u l₁ l₂ hl₁ hl₂ hnd, hd⟩

/-- A gate of a point of a convex set `B` that is more than `δ` from the gate of another one is
within `2 δ` of `B`. -/
theorem IsGate.exists_dist_le [Nonempty V] {δ : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    {A B : Set V} (hB : X.IsConvex B) {v w g g' : V} (hv : v ∈ B) (hw : w ∈ B)
    (hg : X.IsGate A v g) (hg' : X.IsGate A w g') (hlong : δ < X.graph.dist g g') :
    ∃ u ∈ B, X.graph.dist g u ≤ 2 * δ := by
  have h₁ := hg.dist_eq hg'.1
  have h₂ := hg'.dist_eq hg.1
  rw [X.graph.dist_comm (u := g') (v := g), X.graph.dist_comm (u := w) (v := g)] at h₂
  have h₃ := hδ v g g' w
  rw [X.graph.dist_comm (u := g') (v := w)] at h₃
  obtain ⟨u, hu, hd⟩ := hB.exists_dist_le hδ hv hw (z := g) (η := δ) (by omega)
  exact ⟨u, hu, by omega⟩

variable {α β : Type*} [MulAction G α] [MulAction G β]

omit [MulAction G V] [MulAction G P] in
/-- Translated indices have conjugate common stabilisers. -/
theorem finite_stabilizer_inf_smul (g : G) {a : α} {b : β}
    (h : ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite) :
    ((stabilizer G (g • a) ⊓ stabilizer G (g • b) : Subgroup G) : Set G).Finite := by
  refine (h.image fun x => g * x * g⁻¹).subset fun x ⟨hx, hx'⟩ =>
    ⟨g⁻¹ * x * g, ⟨?_, ?_⟩, by group⟩
  · show (g⁻¹ * x * g) • a = a
    rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hx,
      inv_smul_smul]
  · show (g⁻¹ * x * g) • b = b
    rw [mul_smul, mul_smul, mem_stabilizer_iff.1 hx',
      inv_smul_smul]

/-- The points of one cofinite set within `r` of another are cofinite under the intersection of
the two groups. -/
theorem exists_finite_near_inf [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {H K : Subgroup G} {A B : Set V}
    (hA : ∃ F : Set V, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ H, g • v ∈ F)
    (hB : ∃ F : Set V, F.Finite ∧ ∀ v ∈ B, ∃ g ∈ K, g • v ∈ F) (r : ℕ) :
    ∃ F : Set V, F.Finite ∧
      ∀ u ∈ A, (∃ v ∈ B, X.graph.dist u v ≤ r) → ∃ g ∈ H ⊓ K, g • u ∈ F := by
  obtain ⟨FA, hFA, hA⟩ := hA
  obtain ⟨FB, hFB, hB⟩ := hB
  have hN : (⋃ f ∈ FA, {w | X.graph.dist f w ≤ r}).Finite :=
    hFA.biUnion fun f _ => finite_setOf_dist_le hnext f r
  have hΦ : (⋃ f ∈ FB, {φ : G | φ • f ∈ ⋃ f ∈ FA, {w | X.graph.dist f w ≤ r}}).Finite :=
    hFB.biUnion fun f _ => finite_setOf_smul_mem hstab f hN
  let c : G → G := fun φ => if h : ∃ x ∈ H, φ⁻¹ * x ∈ K then h.choose else 1
  refine ⟨⋃ φ ∈ (⋃ f ∈ FB, {φ : G | φ • f ∈ ⋃ f ∈ FA, {w | X.graph.dist f w ≤ r}}),
      ((c φ)⁻¹ • ·) '' FA, hΦ.biUnion fun φ _ => hFA.image _, fun u hu ⟨v, hv, huv⟩ => ?_⟩
  obtain ⟨h, hh, hhu⟩ := hA u hu
  obtain ⟨k, hk, hkv⟩ := hB v hv
  have hex : ∃ x ∈ H, (h * k⁻¹)⁻¹ * x ∈ K := ⟨h, hh, by simpa using hk⟩
  obtain ⟨hc, hc'⟩ : c (h * k⁻¹) ∈ H ∧ (h * k⁻¹)⁻¹ * c (h * k⁻¹) ∈ K := by
    simp only [c, dif_pos hex]
    exact hex.choose_spec
  refine ⟨(c (h * k⁻¹))⁻¹ * h, ⟨H.mul_mem (H.inv_mem hc) hh, ?_⟩,
    Set.mem_iUnion₂.2 ⟨h * k⁻¹, ?_, h • u, hhu, (mul_smul _ _ _).symm⟩⟩
  · simpa [mul_assoc] using K.mul_mem (K.inv_mem hc') hk
  refine Set.mem_iUnion₂.2 ⟨k • v, hkv, Set.mem_iUnion₂.2 ⟨h • u, hhu, ?_⟩⟩
  rw [Set.mem_ofPred_eq, mul_smul, inv_smul_smul, dist_smul hstep]
  exact huv

/-- Two cofinite sets come within `r` of one another along a finite set only, if their groups
meet in a finite group. -/
theorem finite_setOf_near [Nonempty V]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {H K : Subgroup G}
    (hHK : ((H ⊓ K : Subgroup G) : Set G).Finite) {A B : Set V}
    (hA : ∃ F : Set V, F.Finite ∧ ∀ v ∈ A, ∃ g ∈ H, g • v ∈ F)
    (hB : ∃ F : Set V, F.Finite ∧ ∀ v ∈ B, ∃ g ∈ K, g • v ∈ F) (r : ℕ) :
    {u | u ∈ A ∧ ∃ v ∈ B, X.graph.dist u v ≤ r}.Finite := by
  obtain ⟨F, hF, hcov⟩ := exists_finite_near_inf hstep hnext hstab hA hB r
  refine (hHK.biUnion (t := fun g => (g⁻¹ • ·) '' F) fun g _ => hF.image _).subset
    fun u ⟨hu, hv⟩ => ?_
  obtain ⟨g, hg, hgu⟩ := hcov u hu hv
  exact Set.mem_iUnion₂.2 ⟨g, hg, g • u, hgu, inv_smul_smul _ _⟩

/-- The stabiliser of a hyperplane is cofinite on its carrier. -/
theorem carrier_cofinite [Finite (orbitRel.Quotient G V)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite) (p : P) :
    ∃ F : Set V, F.Finite ∧
      ∀ v ∈ {v | ∃ w, X.Step v p w}, ∃ g ∈ stabilizer G p, g • v ∈ F := by
  obtain ⟨T, hT, hTp⟩ := exists_finite_carrier_orbits (G := G) hstep hnext p
  refine ⟨T, hT, fun v hv => ?_⟩
  obtain ⟨h, hh, t, ht, rfl⟩ := hTp v hv
  exact ⟨h⁻¹, inv_mem hh, by rwa [inv_smul_smul]⟩

omit [MulAction G P] in
/-- A vertex lies in finitely many members of a cofinite equivariant family with finitely many
orbits. -/
theorem finite_setOf_mem [Finite (orbitRel.Quotient G β)]
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {B : β → Set V}
    (hB : ∀ (g : G) b, ∀ v ∈ B b, g • v ∈ B (g • b))
    (hBF : ∀ b, ∃ F : Set V, F.Finite ∧ ∀ v ∈ B b, ∃ g ∈ stabilizer G b, g • v ∈ F) (v : V) :
    {b | v ∈ B b}.Finite := by
  choose FB hFB hFB' using hBF
  refine (Set.finite_iUnion (f := fun o : orbitRel.Quotient G β =>
    (fun k : G => k⁻¹ • o.out) '' {k | k • v ∈ FB o.out}) fun o =>
      (finite_setOf_smul_mem hstab v (hFB _)).image _).subset fun b hb => ?_
  obtain ⟨k, hk⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G β) b)
  simp only at hk
  obtain ⟨h, hh, hhv⟩ := hFB' _ _ (hk ▸ hB k b v hb)
  refine Set.mem_iUnion.2 ⟨⟦b⟧, h * k, by rwa [Set.mem_ofPred_eq, mul_smul], ?_⟩
  simp only
  rw [mul_inv_rev, mul_smul, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hh).symm, ← hk,
    inv_smul_smul]

/-- Two cofinite equivariant families with finitely many orbits overlap boundedly wherever the
common stabiliser is finite. -/
theorem exists_overlap_bound [Nonempty V] [Finite (orbitRel.Quotient G α)]
    [Finite (orbitRel.Quotient G β)]
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) {A : α → Set V} {B : β → Set V}
    (hA : ∀ (g : G) a, ∀ v ∈ A a, g • v ∈ A (g • a))
    (hB : ∀ (g : G) b, ∀ v ∈ B b, g • v ∈ B (g • b))
    (hAF : ∀ a, ∃ F : Set V, F.Finite ∧ ∀ v ∈ A a, ∃ g ∈ stabilizer G a, g • v ∈ F)
    (hBF : ∀ b, ∃ F : Set V, F.Finite ∧ ∀ v ∈ B b, ∃ g ∈ stabilizer G b, g • v ∈ F) (r : ℕ) :
    ∃ L, ∀ a b, ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite →
      ∀ u ∈ A a, ∀ u' ∈ A a, (∃ v ∈ B b, X.graph.dist u v ≤ r) →
        (∃ v ∈ B b, X.graph.dist u' v ≤ r) → X.graph.dist u u' ≤ L := by
  choose FA hFA hFA' using hAF
  choose FB hFB hFB' using hBF
  let ra : orbitRel.Quotient G α → α := fun o => o.out
  let M : α → β → Set V := fun a b => {u | u ∈ A a ∧ ∃ v ∈ B b, X.graph.dist u v ≤ r}
  let E : orbitRel.Quotient G α → Set β := fun o =>
    ⋃ f ∈ FA (ra o), ⋃ v ∈ {w | X.graph.dist f w ≤ r}, {b | v ∈ B b}
  have hE : ∀ o, (E o).Finite := fun o =>
    (hFA _).biUnion fun f _ => (finite_setOf_dist_le hnext f r).biUnion fun v _ =>
      finite_setOf_mem hstab hB (fun b => ⟨_, hFB b, hFB' b⟩) v
  let Dist : Set ℕ := ⋃ o, ⋃ b ∈ E o,
    if ((stabilizer G (ra o) ⊓ stabilizer G b : Subgroup G) : Set G).Finite
    then (fun x : V × V => X.graph.dist x.1 x.2) '' (M (ra o) b ×ˢ M (ra o) b) else ∅
  have hDist : Dist.Finite := Set.finite_iUnion fun o => (hE o).biUnion fun b _ => by
    split_ifs with h
    · exact ((finite_setOf_near hstep hnext hstab h ⟨_, hFA _, hFA' _⟩
        ⟨_, hFB _, hFB' _⟩ r).prod (finite_setOf_near hstep hnext hstab h ⟨_, hFA _, hFA' _⟩
        ⟨_, hFB _, hFB' _⟩ r)).image _
    · exact Set.finite_empty
  obtain ⟨L, hL⟩ := hDist.bddAbove
  refine ⟨L, fun a b hab u hu u' hu' ⟨v, hv, huv⟩ ⟨v', hv', huv'⟩ => ?_⟩
  obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G α) a)
  simp only at hg
  have hga : g • a = ra ⟦a⟧ := hg
  obtain ⟨h, hh, hhu⟩ := hFA' _ _ (hga ▸ hA g a u hu)
  have hm : (h * g) • a = ra ⟦a⟧ := by rw [mul_smul, hga, mem_stabilizer_iff.1 hh]
  rw [← dist_smul hstep (h * g) u u']
  refine hL (Set.mem_iUnion.2 ⟨⟦a⟧, Set.mem_iUnion₂.2 ⟨(h * g) • b, ?_, ?_⟩⟩)
  · refine Set.mem_iUnion₂.2 ⟨_, hhu, Set.mem_iUnion₂.2 ⟨(h * g) • v, ?_, hB _ b v hv⟩⟩
    rw [Set.mem_ofPred_eq, ← mul_smul, dist_smul hstep]
    exact huv
  · rw [if_pos (hm ▸ finite_stabilizer_inf_smul (h * g) hab)]
    exact ⟨((h * g) • u, (h * g) • u'),
      ⟨⟨hm ▸ hA _ a u hu, _, hB _ b v hv, by rwa [dist_smul hstep]⟩,
        ⟨hm ▸ hA _ a u' hu', _, hB _ b v' hv', by rwa [dist_smul hstep]⟩⟩, rfl⟩

variable {ι : Type*} [MulAction G ι]

/-- Convex cofinite sets kept by the stabilisers can be chosen equivariantly. -/
theorem exists_equivariant_family
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hC : ∀ i : ι, ∃ C : Set V, X.IsConvex C ∧ C.Nonempty ∧
      (∀ g ∈ stabilizer G i, ∀ v ∈ C, g • v ∈ C) ∧
      ∃ F : Set V, F.Finite ∧ ∀ v ∈ C, ∃ g ∈ stabilizer G i, g • v ∈ F) :
    ∃ C : ι → Set V, (∀ (g : G) i, ∀ v ∈ C i, g • v ∈ C (g • i)) ∧ (∀ i, X.IsConvex (C i)) ∧
      (∀ i, (C i).Nonempty) ∧
      ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizer G i, g • v ∈ F := by
  choose C₀ hconv hne hinv hfin using hC
  let rep : ι → ι := fun i => (⟦i⟧ : orbitRel.Quotient G ι).out
  have hrep : ∀ i, ∃ g : G, g • rep i = i := fun i => by
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G ι) i)
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  let C : ι → Set V := fun i => {v | ∃ g : G, g • rep i = i ∧ g⁻¹ • v ∈ C₀ (rep i)}
  have hC : ∀ i, ∀ g : G, g • rep i = i → ∀ v, v ∈ C i ↔ g⁻¹ • v ∈ C₀ (rep i) := by
    refine fun i g hg v => ⟨fun ⟨g', hg', hv⟩ => ?_, fun hv => ⟨g, hg, hv⟩⟩
    have hk : g⁻¹ * g' ∈ stabilizer G (rep i) := by
      rw [mem_stabilizer_iff, mul_smul, hg', inv_smul_eq_iff, hg]
    simpa [mul_smul] using hinv _ _ hk _ hv
  refine ⟨C, fun g i v ⟨k, hk, hv⟩ => ?_, fun i a ha b hb u hu => ?_, fun i => ?_, fun i => ?_⟩
  · have e : rep (g • i) = rep i := congrArg Quotient.out (Quotient.sound ⟨g, rfl⟩)
    exact ⟨g * k, by rw [e, mul_smul, hk], by rw [e]; simpa [mul_smul] using hv⟩
  · obtain ⟨g, hg⟩ := hrep i
    rw [hC i g hg] at ha hb ⊢
    exact hconv _ _ ha _ hb _ (hu.smul hstep g⁻¹)
  · obtain ⟨g, hg⟩ := hrep i
    exact ⟨g • (hne (rep i)).some, g, hg, by rw [inv_smul_smul]; exact (hne _).some_mem⟩
  · obtain ⟨g, hg⟩ := hrep i
    obtain ⟨F, hF, hF'⟩ := hfin (rep i)
    refine ⟨(g • ·) '' F, hF.image _, fun v hv => ?_⟩
    obtain ⟨h, hh, hhv⟩ := hF' _ ((hC i g hg v).1 hv)
    refine ⟨g * h * g⁻¹, ?_, _, hhv, by simp [mul_smul]⟩
    rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.2 hg.symm,
      mem_stabilizer_iff.1 hh, hg]

/-- **Thick cores**: convex sets containing the given ones, cut by each hyperplane with
infinitely much stabiliser in common, with bounded overlaps. -/
theorem exists_thick_cores [Finite (orbitRel.Quotient G V)] [Nonempty V]
    [Finite (orbitRel.Quotient G ι)] {δ : ℕ}
    (hδ : ∀ x y z w : V, X.graph.dist x z + X.graph.dist y w ≤
      max (X.graph.dist x y + X.graph.dist z w) (X.graph.dist x w + X.graph.dist y z) + δ)
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hp : ∀ p, ∃ v w, X.Step v p w)
    {C : ι → Set V} (hC : ∀ (g : G) i, ∀ v ∈ C i, g • v ∈ C (g • i))
    (hconv : ∀ i, X.IsConvex (C i)) (hne : ∀ i, (C i).Nonempty)
    (hCF : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ C i, ∃ g ∈ stabilizer G i, g • v ∈ F)
    (hmal : ∀ i j : ι, i ≠ j →
      ((stabilizer G i ⊓ stabilizer G j : Subgroup G) : Set G).Finite) :
    ∃ (core : ι → Set V) (B : ℕ), (∀ i, C i ⊆ core i) ∧
      (∀ (g : G) i, ∀ v ∈ core i, g • v ∈ core (g • i)) ∧ (∀ i, X.IsConvex (core i)) ∧
      (∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ core i, ∃ g ∈ stabilizer G i, g • v ∈ F) ∧
      (∀ p i, ((stabilizer G p ⊓ stabilizer G i : Subgroup G) : Set G).Infinite →
        ∃ v ∈ core i, ∃ w ∈ core i, X.side p v ≠ X.side p w) ∧
      (∀ i j, i ≠ j → ∀ v ∈ core j, ∀ w ∈ core j, ∀ g g', X.IsGate (core i) v g →
        X.IsGate (core i) w g' → X.graph.dist g g' ≤ B) ∧
      ∀ i p, (¬∃ v ∈ core i, ∃ w ∈ core i, X.side p v ≠ X.side p w) → ∀ v v' w w',
        X.Step v p v' → X.Step w p w' → ∀ g g', X.IsGate (core i) v g →
          X.IsGate (core i) w g' → X.graph.dist g g' ≤ B := by
  obtain ⟨D, hD⟩ := exists_card_le_of_pairwise_crosses (X := X) (G := G) hstep hnext
  have := finite_orbits_hyperplanes (G := G) hstep hnext hp
  set T : ι → Set V := fun i => {u | ∃ c ∈ C i, X.graph.dist u c ≤ δ + 1} with hT
  have hTC : ∀ i, C i ⊆ T i := fun i v hv => ⟨v, hv, by simp⟩
  set core : ι → Set V := fun i => X.hull (T i) with hcore
  have hsm : ∀ (g : G) i, ∀ v ∈ core i, g • v ∈ core (g • i) := fun g i v hv =>
    smul_mem_hull hstep g (S' := T (g • i)) ((hne i).mono (hTC i))
      (fun s ⟨c, hc, hsc⟩ => ⟨g • c, hC g i c hc, by rwa [dist_smul hstep]⟩) hv
  have hcF : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ v ∈ core i, ∃ g ∈ stabilizer G i, g • v ∈ F := by
    intro i
    obtain ⟨F, hF, hF'⟩ := hCF i
    refine ⟨⋃ f ∈ F, {w | X.graph.dist f w ≤ (δ + 1) * D},
      hF.biUnion fun f _ => finite_setOf_dist_le hnext f _, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := (hconv i).exists_isGate (hne i) v
    obtain ⟨g, hg, hgc⟩ := hF' c hc.1
    refine ⟨g, hg, Set.mem_iUnion₂.2 ⟨_, hgc, ?_⟩⟩
    rw [Set.mem_ofPred_eq, dist_smul hstep, SimpleGraph.dist_comm]
    exact dist_gate_le_of_mem_hull hD (fun s hs => hs) hv hc
  have hthick : ∀ p i, ((stabilizer G p ⊓ stabilizer G i : Subgroup G) : Set G).Infinite →
      ∃ v ∈ core i, ∃ w ∈ core i, X.side p v ≠ X.side p w := by
    intro p i hinf
    obtain ⟨a, ⟨w, haw⟩, c, hc, hac⟩ := exists_dist_le_of_infinite hδ hstep hnext hstab
      (isConvex_carrier p) (hp p) (hconv i) (hne i) hinf
      (fun g hg a ⟨w, haw⟩ => ⟨g • w, mem_stabilizer_iff.1 hg.1 ▸ hstep g haw⟩)
      (fun g hg c hc => mem_stabilizer_iff.1 hg.2 ▸ hC g i c hc)
    refine ⟨a, subset_hull _ ⟨c, hc, by omega⟩, w, subset_hull _ ⟨c, hc, ?_⟩, haw.side_ne⟩
    have h := (connected_graph (X := X)).dist_triangle (u := w) (v := a) (w := c)
    have h' : X.graph.dist w a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 ⟨p, haw.symm⟩
    omega
  obtain ⟨L, hL⟩ := exists_overlap_bound hstep hnext hstab hsm hsm hcF hcF (2 * δ)
  obtain ⟨L', hL'⟩ := exists_overlap_bound hstep hnext hstab hsm
    (B := fun p : P => {v | ∃ w, X.Step v p w})
    (fun g p v ⟨w, hw⟩ => ⟨g • w, hstep g hw⟩) hcF (fun p => carrier_cofinite hstep hnext p) (2 * δ)
  refine ⟨core, max δ (max L L'), fun i => (hTC i).trans (subset_hull _), hsm,
    fun i => isConvex_hull _, hcF, hthick, fun i j hij v hv w hw g g' hg hg' => ?_,
    fun i p hnot v v' w w' hv hw g g' hg hg' => ?_⟩
  · by_contra hlong
    have hlong' : δ < X.graph.dist g g' := by omega
    have h := hL i j (hmal i j hij) g hg.1 g' hg'.1
      (hg.exists_dist_le hδ (isConvex_hull _) hv hw hg' hlong')
      (hg'.exists_dist_le hδ (isConvex_hull _) hw hv hg (by rwa [SimpleGraph.dist_comm]))
    omega
  · by_contra hlong
    have hlong' : δ < X.graph.dist g g' := by omega
    have hfin := Set.not_infinite.1 (mt (hthick p i) hnot)
    rw [inf_comm] at hfin
    have h := hL' i p hfin g hg.1 g' hg'.1
      (hg.exists_dist_le hδ (isConvex_carrier p) ⟨v', hv⟩ ⟨w', hw⟩ hg' hlong')
      (hg'.exists_dist_le hδ (isConvex_carrier p) ⟨w', hw⟩ ⟨v', hv⟩ hg
        (by rwa [SimpleGraph.dist_comm]))
    omega

end CubeComplex.HalfspaceSystem
