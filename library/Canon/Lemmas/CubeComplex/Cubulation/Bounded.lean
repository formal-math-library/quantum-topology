import Canon.Lemmas.CubeComplex.Cubulation.Basic
import Canon.Lemmas.Geometry.Hyperbolic.Graph.Centred
import Canon.Combinatorics.SimpleGraph.Hyperbolic

/-!
# Crossing walls in a hyperbolic graph

In a hyperbolic graph finitely many walls with quasiconvex frontiers that cross pairwise are all
near one vertex. When the group acts coboundedly, the dual complex of the family of walls
therefore has bounded dimension and finitely many orbits of maximal crossing families.

## Main results

* `SimpleGraph.IsCentredHyperbolic.exists_near_all`: pairwise close quasiconvex sets are all
  close to one vertex.
* `CubeComplex.WallFamily.bounded_base`: the dimension is bounded.
* `CubeComplex.WallFamily.finite_isMaxCrossing_orbits`: finitely many orbits of maximal crossing
  families.
-/

namespace SimpleGraph

variable {V : Type*} {Γ : SimpleGraph V}

/-- A centred hyperbolic graph has centres within a natural distance of the three sides of every
geodesic triangle. -/
theorem IsCentredHyperbolic.exists_nat_centre {k : ℝ} (h : Γ.IsCentredHyperbolic k)
    (x y z : V) (p : Γ.Walk x y) (q : Γ.Walk x z) (r : Γ.Walk y z)
    (hp : p.length = Γ.dist x y) (hq : q.length = Γ.dist x z) (hr : r.length = Γ.dist y z) :
    ∃ c, (∃ u ∈ p.support, Γ.dist c u ≤ ⌊k⌋₊) ∧ (∃ v ∈ q.support, Γ.dist c v ≤ ⌊k⌋₊) ∧
      ∃ w ∈ r.support, Γ.dist c w ≤ ⌊k⌋₊ := by
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨w, hw, hcw⟩, ⟨v, hv, hcv⟩⟩ := h.2 x y z p r q.reverse hp hr
    (by rw [Walk.length_reverse, hq, SimpleGraph.dist_comm])
  exact ⟨c, ⟨u, hu, Nat.le_floor hcu⟩, ⟨v, by simpa using hv, Nat.le_floor hcv⟩,
    ⟨w, hw, Nat.le_floor hcw⟩⟩

/-- In a hyperbolic graph finitely many `κ`-quasiconvex sets that are pairwise within distance
`r` are all within a bounded distance of one vertex. -/
theorem IsCentredHyperbolic.exists_near_all {k : ℝ} (h : Γ.IsCentredHyperbolic k) {ι : Type*}
    {F : Set ι} (hF : F.Finite) (S : ι → Set V) {κ r : ℕ}
    (hS : ∀ a ∈ F, ∀ x ∈ S a, ∀ y ∈ S a, ∀ p : Γ.Walk x y, p.length = Γ.dist x y →
      ∀ v ∈ p.support, ∃ z ∈ S a, Γ.dist v z ≤ κ)
    (hclose : ∀ a ∈ F, ∀ b ∈ F, ∃ x ∈ S a, ∃ y ∈ S b, Γ.dist x y ≤ r) (o : V) :
    ∃ p : V, ∀ b ∈ F, ∃ w ∈ S b, Γ.dist p w ≤ 36 * ⌊k⌋₊ + 2 * κ + r := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨o, by simp⟩
  have hG := h.1
  have : Nonempty V := ⟨o⟩
  have hmin : ∀ a ∈ F, ∃ q ∈ S a, ∀ x ∈ S a, Γ.dist o q ≤ Γ.dist o x := by
    intro a ha
    obtain ⟨x, hx, -⟩ := hclose a ha a ha
    obtain ⟨q, hq, hq'⟩ := (InvImage.wf (Γ.dist o) wellFounded_lt).has_min (S a) ⟨x, hx⟩
    exact ⟨q, hq, fun y hy => not_lt.1 (hq' y hy)⟩
  choose! q hqS hqmin using hmin
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image F (fun a => Γ.dist o (q a)) hF hne
  set K := ⌊k⌋₊ with hK
  refine ⟨q a, fun b hb => ?_⟩
  have slim : ∀ {x y z : V} (p : Γ.Walk x y) (p' : Γ.Walk x z) (r : Γ.Walk y z),
      p.length = Γ.dist x y → p'.length = Γ.dist x z → r.length = Γ.dist y z →
      ∀ v ∈ p.support, ∃ w, (w ∈ p'.support ∨ w ∈ r.support) ∧ Γ.dist v w ≤ 7 * K :=
    fun p p' r h₁ h₂ h₃ v hv =>
      exists_dist_le_union_of_centred hG h.exists_nat_centre p p' r h₁ h₂ h₃ hv
  obtain ⟨x, hx, y, hy, hxy⟩ := hclose a ha b hb
  obtain ⟨op, hop⟩ := hG.exists_walk_length_eq_dist o (q a)
  obtain ⟨ox, hox⟩ := hG.exists_walk_length_eq_dist o x
  obtain ⟨px, hpx⟩ := hG.exists_walk_length_eq_dist (q a) x
  obtain ⟨oy, hoy⟩ := hG.exists_walk_length_eq_dist o y
  obtain ⟨l, hl⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨oq, hoq⟩ := hG.exists_walk_length_eq_dist o (q b)
  obtain ⟨yq, hyq⟩ := hG.exists_walk_length_eq_dist y (q b)
  -- a vertex of the geodesic to `x` near `q a`
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, ⟨u', hu', hcu'⟩⟩ :=
    h.exists_nat_centre o (q a) x op ox px hop hox hpx
  obtain ⟨z, hz, hu'z⟩ := hS a ha _ (hqS a ha) x hx px hpx u' hu'
  have hpv : Γ.dist (q a) v ≤ 4 * K + κ := by
    have h0 := hqmin a ha z hz
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨h1, h2⟩ := op.dist_getVert_of_length_eq_dist hop hG hi
    have h3 := hG.dist_triangle (u := o) (v := op.getVert i) (w := z)
    have h4 := hG.dist_triangle (u := op.getVert i) (v := c) (w := z)
    have h5 := hG.dist_triangle (u := c) (v := u') (w := z)
    have h6 := hG.dist_triangle (u := q a) (v := op.getVert i) (w := v)
    have h7 := hG.dist_triangle (u := op.getVert i) (v := c) (w := v)
    simp only [Γ.dist_comm (u := op.getVert i) (v := c),
      Γ.dist_comm (u := q a) (v := op.getVert i)] at h4 h6 h7
    omega
  obtain ⟨v', hv', hvv'⟩ := slim ox oy l hox hoy hl v hv
  have hpv' := hG.dist_triangle (u := q a) (v := v) (w := v')
  rcases hv' with hv' | hv'
  swap
  · refine ⟨y, hy, ?_⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv'
    obtain ⟨-, h1⟩ := l.dist_getVert_of_length_eq_dist hl hG hi
    have h2 := hG.dist_triangle (u := q a) (v := l.getVert i) (w := y)
    omega
  obtain ⟨v'', hv'', hv'v''⟩ := slim oy oq yq hoy hoq hyq v' hv'
  have hpv'' := hG.dist_triangle (u := q a) (v := v') (w := v'')
  rcases hv'' with hv'' | hv''
  · refine ⟨q b, hqS b hb, ?_⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv''
    obtain ⟨h1, h2⟩ := oq.dist_getVert_of_length_eq_dist hoq hG hi
    have h3 := hG.dist_triangle (u := o) (v := oq.getVert i) (w := q a)
    rw [Γ.dist_comm (u := oq.getVert i) (v := q a)] at h3
    have h4 := hG.dist_triangle (u := q a) (v := oq.getVert i) (w := q b)
    have : Γ.dist o (q b) ≤ Γ.dist o (q a) := hmax b hb
    omega
  · obtain ⟨w, hw, hww⟩ := hS b hb y hy _ (hqS b hb) yq hyq v'' hv''
    refine ⟨w, hw, ?_⟩
    have := hG.dist_triangle (u := q a) (v := v'') (w := w)
    omega

end SimpleGraph

namespace CubeComplex.WallFamily

open SimpleGraph SurfaceSubgroups.Pocset
open scoped Pointwise

variable {G V : Type*} [Group G] [MulAction G V] {W : WallFamily G V} {Γ : SimpleGraph V}
  {k : ℝ} {κ D : ℕ} {o : V}

/-- Finitely many pairwise crossing halves, up to complements, can be translated to have their
frontiers near a given vertex. -/
theorem exists_smul_near (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D)
    {F : Set W.Half} (hF : F.Finite)
    (hcross : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → a ≠ bᶜ → Crosses a b) :
    ∃ g : G, ∀ a ∈ F,
      ∃ x ∈ frontier Γ (g • a).1, Γ.dist o x ≤ 36 * ⌊k⌋₊ + 3 * κ + D := by
  have hclose : ∀ a ∈ F, ∀ b ∈ F,
      ∃ x ∈ frontier Γ a.1, ∃ y ∈ frontier Γ b.1, Γ.dist x y ≤ κ := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      obtain ⟨x, hx⟩ := Half.nonempty_frontier h.1 a
      exact ⟨x, hx, x, hx, by simp⟩
    by_cases hab' : a = bᶜ
    · subst hab'
      obtain ⟨x, hx⟩ := Half.nonempty_frontier h.1 b
      exact ⟨x, by rwa [coe_compl, frontier_compl], x, hx, by simp⟩
    exact exists_frontier_near_of_crosses h.1 hqc (hcross a ha b hb hab hab')
  obtain ⟨p, hp⟩ := h.exists_near_all hF (fun a : W.Half => frontier Γ a.1)
    (fun a _ => hqc a.1 a.2) hclose o
  obtain ⟨g, hg⟩ := hcob p
  refine ⟨g⁻¹, fun a ha => ?_⟩
  obtain ⟨w, hw, hpw⟩ := hp a ha
  refine ⟨g⁻¹ • w, by rw [coe_smul, frontier_smul hadj]; exact Set.smul_mem_smul_set hw, ?_⟩
  rw [← dist_smul hadj h.1 g, smul_inv_smul]
  have := h.1.dist_triangle (u := g • o) (v := p) (w := w)
  omega

/-- A cobounded family of walls with quasiconvex frontiers in a hyperbolic graph has a dual
complex of bounded dimension. -/
theorem bounded_base (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D) :
    Bounded (base h.1 hloc o) := by
  have hS := hloc.finite_near hball o (36 * ⌊k⌋₊ + 3 * κ + D)
  refine ⟨{A : W.Half | ∃ x ∈ frontier Γ A.1,
    Γ.dist o x ≤ 36 * ⌊k⌋₊ + 3 * κ + D}.ncard, fun σ hσ => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_near h hadj hqc hcob hσ.finite_free
    fun a ha b hb hab _ => hσ.crosses ha hb hab
  calc (free (base h.1 hloc o) σ).ncard
      = ((fun a => g • a) '' free (base h.1 hloc o) σ).ncard :=
        (Set.ncard_image_of_injective _ (MulAction.injective g)).symm
    _ ≤ _ := Set.ncard_le_ncard (by rintro _ ⟨a, ha, rfl⟩; exact hg a ha) hS

/-- A cobounded family of walls with quasiconvex frontiers in a hyperbolic graph has finitely
many orbits of maximal families of pairwise crossing walls. -/
theorem finite_isMaxCrossing_orbits (h : Γ.IsCentredHyperbolic k)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w))
    (hball : ∀ v n, {w | Γ.dist v w ≤ n}.Finite)
    (hqc : W.HasQuasiconvexFrontiers Γ κ) (hloc : W.IsLocallyFinite Γ)
    (hcob : ∀ v, ∃ g : G, Γ.dist (g • o) v ≤ D) :
    ∃ 𝒯 : Set (Set W.Half), 𝒯.Finite ∧ ∀ T : Set W.Half, IsMaxCrossing T → ∃ g : G, g • T ∈ 𝒯 := by
  refine ⟨_, (hloc.finite_near hball o (36 * ⌊k⌋₊ + 3 * κ + D)).finite_subsets, fun T hT => ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_near h hadj hqc hcob hT.finite hT.crosses
  exact ⟨g, Set.image_subset_iff.2 fun a ha => hg a ha⟩

end CubeComplex.WallFamily
