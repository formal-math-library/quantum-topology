import Canon.Lemmas.CubeComplex.Cubulation.Criterion
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks

/-!
# Cubulating with quasiconvex codimension-one subgroups

Finitely many sets in a Cayley graph, each invariant under a quasiconvex subgroup with finitely
many orbits on its frontier, give by translation a locally finite family of walls with uniformly
quasiconvex frontiers. If these walls separate the two ends of every bi-infinite geodesic deeply,
the group acts properly and cocompactly on a halfspace system.

## Main results

* `CubeComplex.WallFamily.translates`: the family.
* `CubeComplex.WallFamily.exists_halfspaceSystem_of_subgroups`: the cubulation criterion.
-/

open SimpleGraph MulAction
open scoped Pointwise

namespace CubeComplex.WallFamily

variable {G : Type*} [Group G] {ι : Type*} {S : Set G} {k : ℝ}

/-- The translates of some sets and of their complements. -/
def translates (U : ι → Set G) (hne : ∀ i, (U i).Nonempty ∧ (U i)ᶜ.Nonempty) :
    WallFamily G G where
  halves := {A | ∃ (g : G) (i : ι), A = g • U i ∨ A = (g • U i)ᶜ}
  compl_mem := by
    rintro A ⟨g, i, rfl | rfl⟩
    · exact ⟨g, i, Or.inr rfl⟩
    · exact ⟨g, i, Or.inl (compl_compl _)⟩
  nonempty := by
    rintro A ⟨g, i, rfl | rfl⟩
    · exact (hne i).1.smul_set
    · rw [← Set.smul_set_compl]
      exact (hne i).2.smul_set
  smul_mem := by
    rintro g A ⟨g', i, rfl | rfl⟩
    · exact ⟨g * g', i, Or.inl (mul_smul g g' _).symm⟩
    · exact ⟨g * g', i, Or.inr (by rw [Set.smul_set_compl, mul_smul])⟩

/-- Left translation preserves adjacency in a Cayley graph. -/
theorem adj_mulCayley_smul (g v w : G) (h : (mulCayley S).Adj v w) :
    (mulCayley S).Adj (g • v) (g • w) :=
  (mulCayleyTranslate S g).map_rel_iff'.2 h

/-- A half of the family of translates has the frontier of a translate. -/
theorem exists_frontier_eq_of_mem_translates {U : ι → Set G}
    {hne : ∀ i, (U i).Nonempty ∧ (U i)ᶜ.Nonempty} {A : Set G}
    (hA : A ∈ (translates U hne).halves) :
    ∃ (g : G) (i : ι), (A = g • U i ∨ A = (g • U i)ᶜ) ∧
      frontier (mulCayley S) A = g • frontier (mulCayley S) (U i) := by
  obtain ⟨g, i, h⟩ := hA
  refine ⟨g, i, h, ?_⟩
  rcases h with rfl | rfl <;> simp only [frontier_compl, frontier_smul adj_mulCayley_smul]

variable {H : ι → Subgroup G} {U : ι → Set G} {hne : ∀ i, (U i).Nonempty ∧ (U i)ᶜ.Nonempty}

/-- When the frontier of each set meets finitely many cosets of a subgroup that preserves it, the
translates are locally finite. -/
theorem isLocallyFinite_translates [Finite ι] (hinv : ∀ i, ∀ h ∈ H i, h • U i = U i)
    (hfront : ∀ i, ∃ B : Set G, B.Finite ∧
      ∀ x ∈ frontier (mulCayley S) (U i), ∃ h ∈ H i, h⁻¹ * x ∈ B) :
    (translates U hne).IsLocallyFinite (mulCayley S) := by
  choose B hB hcov using hfront
  intro v
  refine (Set.finite_iUnion fun i => (hB i).biUnion fun b _ =>
    Set.toFinite ({(v * b⁻¹) • U i, ((v * b⁻¹) • U i)ᶜ} : Set (Set G))).subset ?_
  rintro A ⟨hA, hv⟩
  obtain ⟨g, i, h, hfr⟩ := exists_frontier_eq_of_mem_translates (S := S) hA
  rw [hfr, Set.mem_smul_set_iff_inv_smul_mem] at hv
  obtain ⟨a, ha, hb⟩ := hcov i _ hv
  refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨_, hb, ?_⟩⟩
  have : (v * (a⁻¹ * g⁻¹ • v)⁻¹) • U i = g • U i := by
    rw [show v * (a⁻¹ * g⁻¹ • v)⁻¹ = g * a by simp [smul_eq_mul, mul_assoc], mul_smul,
      hinv i a ha]
  rw [this]
  exact h

/-- When the frontier of each set meets finitely many cosets of a quasiconvex subgroup that
preserves it, the translates have uniformly quasiconvex frontiers. -/
theorem exists_hasQuasiconvexFrontiers_translates [Finite ι]
    (hS : Subgroup.closure S = ⊤) (hk : (mulCayley S).IsCentredHyperbolic k)
    (hH : ∀ i, (H i).IsQuasiconvex S) (hinv : ∀ i, ∀ h ∈ H i, h • U i = U i)
    (hfront : ∀ i, ∃ B : Set G, B.Finite ∧
      ∀ x ∈ frontier (mulCayley S) (U i), ∃ h ∈ H i, h⁻¹ * x ∈ B) :
    ∃ κ, (translates U hne).HasQuasiconvexFrontiers (mulCayley S) κ := by
  classical
  choose B hB hcov using hfront
  choose κ₀ hκ₀ using fun i => (hH i).exists_walk_bound hS
  choose d hd using fun i => ((hB i).image ((mulCayley S).dist 1)).bddAbove
  choose x₀ hx₀ using fun i =>
    nonempty_frontier (connected_mulCayley hS) (hne i).1 (hne i).2
  obtain ⟨N, hN⟩ := (Set.finite_range fun i =>
    14 * ⌊k⌋₊ + κ₀ i + d i + (mulCayley S).dist 1 (x₀ i)).bddAbove
  refine ⟨N, fun A hA x hx y hy p hp v hv => ?_⟩
  obtain ⟨g, i, -, hfr⟩ := exists_frontier_eq_of_mem_translates (S := S) hA
  rw [hfr, Set.mem_smul_set_iff_inv_smul_mem] at hx hy
  obtain ⟨a, ha, hab⟩ := hcov i _ hx
  obtain ⟨b, hb, hbb⟩ := hcov i _ hy
  simp only [smul_eq_mul] at hab hbb
  have hcon := connected_mulCayley (S := S) hS
  have hnear : ∀ {z c : G}, c⁻¹ * (g⁻¹ * z) ∈ B i → (mulCayley S).dist z (g * c) ≤ d i := by
    intro z c hc
    rw [SimpleGraph.dist_comm, dist_mulCayley_eq_dist_one hS,
      show (g * c)⁻¹ * z = c⁻¹ * (g⁻¹ * z) by simp [mul_assoc]]
    exact hd i ⟨_, hc, rfl⟩
  obtain ⟨l, hl⟩ := hcon.exists_walk_length_eq_dist x (g * a)
  obtain ⟨r, hr⟩ := hcon.exists_walk_length_eq_dist y (g * b)
  obtain ⟨q, hq⟩ := hcon.exists_walk_length_eq_dist a b
  let q' : (mulCayley S).Walk (g * a) (g * b) := q.map (mulCayleyTranslate S g).toHom
  have hq' : q'.length = (mulCayley S).dist (g * a) (g * b) :=
    ((q.length_map _).trans hq).trans (dist_mulCayley_mul_left hS g a b).symm
  obtain ⟨w, hw, hvw⟩ := hk.exists_near_quadrilateral p l q' r hp hl hq' hr hv
  obtain ⟨c, hc, hwc⟩ : ∃ c ∈ H i, (mulCayley S).dist w (g * c) ≤ κ₀ i + d i := by
    rcases hw with hw | hw | hw
    · obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      obtain ⟨-, h1⟩ := l.dist_getVert_of_length_eq_dist hl hcon hn
      exact ⟨a, ha, h1.le.trans (by have := hnear hab; omega)⟩
    · obtain ⟨w', hw', rfl⟩ : ∃ w' ∈ q.support, g * w' = w := by
        exact List.mem_map.1 ((congrArg (w ∈ ·)
          (q.support_map (mulCayleyTranslate S g).toHom)).mp hw)
      obtain ⟨c, hc, hd'⟩ := hκ₀ i a ha b hb q hq w' hw'
      exact ⟨c, hc, by rw [dist_mulCayley_mul_left hS]; omega⟩
    · obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      obtain ⟨-, h1⟩ := r.dist_getVert_of_length_eq_dist hr hcon hn
      exact ⟨b, hb, h1.le.trans (by have := hnear hbb; omega)⟩
  refine ⟨g * (c * x₀ i), ?_, ?_⟩
  · rw [hfr, ← smul_eq_mul g, Set.smul_mem_smul_set_iff]
    have : c • x₀ i ∈ c • frontier (mulCayley S) (U i) := Set.smul_mem_smul_set (hx₀ i)
    rwa [← frontier_smul adj_mulCayley_smul, hinv i c hc] at this
  · have h1 := hcon.dist_triangle (u := v) (v := w) (w := g * (c * x₀ i))
    have h2 := hcon.dist_triangle (u := w) (v := g * c) (w := g * (c * x₀ i))
    have h3 : (mulCayley S).dist (g * c) (g * (c * x₀ i)) = (mulCayley S).dist 1 (x₀ i) := by
      rw [dist_mulCayley_eq_dist_one hS, ← mul_assoc g c, inv_mul_cancel_left]
    have h4 : 14 * ⌊k⌋₊ + κ₀ i + d i + (mulCayley S).dist 1 (x₀ i) ≤ N := hN ⟨i, rfl⟩
    omega

/-- A hyperbolic group with finitely many quasiconvex subgroups, each cutting the Cayley graph
into two sides, whose translated walls separate the ends of every bi-infinite geodesic, acts
properly and cocompactly on a halfspace system. -/
theorem exists_halfspaceSystem_of_subgroups.{u} {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hfin : S.Finite) (hk : (mulCayley S).IsCentredHyperbolic k)
    [Finite ι] {H : ι → Subgroup G} {U : ι → Set G}
    (hne : ∀ i, (U i).Nonempty ∧ (U i)ᶜ.Nonempty)
    (hH : ∀ i, (H i).IsQuasiconvex S) (hinv : ∀ i, ∀ h ∈ H i, h • U i = U i)
    (hfront : ∀ i, ∃ B : Set G, B.Finite ∧
      ∀ x ∈ frontier (mulCayley S) (U i), ∃ h ∈ H i, h⁻¹ * x ∈ B)
    (hsep : ∀ γ : ℤ → G, (∀ a b, ((mulCayley S).dist (γ a) (γ b) : ℤ) = |a - b|) → ∀ R : ℕ,
      ∃ (g : G) (i : ι) (a b : ℤ), γ a ∈ g • U i ∧ γ b ∉ g • U i ∧
        Deep (mulCayley S) R (g • U i) (γ a) ∧ Deep (mulCayley S) R (g • U i) (γ b)) :
    ∃ (V' P' : Type u) (_ : MulAction G V') (_ : MulAction G P')
      (X : CubeComplex.HalfspaceSystem V' P'), Nonempty V' ∧
      (∀ (g : G) {a p b}, X.Step a p b → X.Step (g • a) (g • p) (g • b)) ∧
      Finite (orbitRel.Quotient G V') ∧ (∀ a, {p | ∃ b, X.Step a p b}.Finite) ∧
      ∀ a : V', (stabilizer G a : Set G).Finite := by
  obtain ⟨κ, hqc⟩ := exists_hasQuasiconvexFrontiers_translates (hne := hne) hS hk hH hinv hfront
  have hball := finite_setOf_dist_mulCayley_le hS hfin
  have hcob : ∀ v : G, ∃ g : G, (mulCayley S).dist (g • (1 : G)) v ≤ 0 := fun v =>
    ⟨v, by simp⟩
  obtain ⟨L, hL⟩ := exists_separatesDeeply (W := translates U hne) hk adj_mulCayley_smul hball
    hqc hcob fun γ hγ => by
      obtain ⟨g, i, a, b, h₁, h₂, h₃, h₄⟩ := hsep γ hγ (7 * ⌊k⌋₊ + κ)
      exact ⟨⟨g • U i, g, i, Or.inl rfl⟩, a, b, h₁, h₂, h₃, h₄⟩
  exact exists_halfspaceSystem hk adj_mulCayley_smul hball hqc
    (isLocallyFinite_translates hinv hfront) hcob hL
    ((Set.finite_singleton 1).subset fun g hg => by simpa using hg)

end CubeComplex.WallFamily
