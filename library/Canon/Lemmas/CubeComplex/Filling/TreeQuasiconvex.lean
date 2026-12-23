/-
Node stabilisers of trees with quasiconvex edge stabilisers.
-/
import Canon.Lemmas.CubeComplex.Filling.TreeQuotient
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks

/-!
# Quasiconvex node stabilisers

A word-hyperbolic group acts on a tree so that, up to the stabiliser of a node `v`, finitely many
edges leave `v`, and their stabilisers are quasiconvex.  Then the stabiliser of `v` is
quasiconvex.  A geodesic between two of its elements can only leave it through an edge at `v`;
it does so and comes back at elements near one translate of an edge stabiliser, so in between it
stays near that translate.

## Main result

* `CubeComplex.Filling.isQuasiconvex_stabilizer_of_tree`.
-/

open MulAction SimpleGraph

namespace CubeComplex.Filling

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α} {S : Set G}

/-- A sequence taking two values at two indices changes at some step between them. -/
private theorem exists_step_ne {β : Type*} (F : ℕ → β) {i j : ℕ} (hij : i ≤ j) (h : F i ≠ F j) :
    ∃ l, i ≤ l ∧ l < j ∧ F l ≠ F (l + 1) := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd rfl h
  | succ j hij ih =>
    by_cases hj : F j = F (j + 1)
    · obtain ⟨l, h₁, h₂, h₃⟩ := ih (hj ▸ h)
      exact ⟨l, h₁, h₂.trans (Nat.lt_succ_self j), h₃⟩
    · exact ⟨j, hij, Nat.lt_succ_self j, hj⟩

/-- In a geodesic quadrilateral whose opposite side runs between elements of a translate of a
quasiconvex subgroup, with short sides, every vertex is near that translate. -/
private theorem exists_near_translate (hS : Subgroup.closure S = ⊤) {k : ℝ}
    (hk : (mulCayley S).IsCentredHyperbolic k) {H : Subgroup G} {κ M : ℕ}
    (hκ : ∀ a ∈ H, ∀ b ∈ H, ∀ p : (mulCayley S).Walk a b, p.length = (mulCayley S).dist a b →
      ∀ v ∈ p.support, ∃ x ∈ H, (mulCayley S).dist v x ≤ κ)
    (h : G) {a b y z : G} (hy : y ∈ H) (hz : z ∈ H)
    (hay : (mulCayley S).dist (h * a) y ≤ M) (hbz : (mulCayley S).dist (h * b) z ≤ M)
    (p : (mulCayley S).Walk a b) (hp : p.length = (mulCayley S).dist a b) {t : G}
    (ht : t ∈ p.support) :
    ∃ x ∈ H, (mulCayley S).dist (h * t) x ≤ 14 * ⌊k⌋₊ + M + κ := by
  classical
  have hG := connected_mulCayley (S := S) hS
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist y z
  let f : mulCayley S →g mulCayley S := (mulCayleyTranslate S h).toHom
  have hf : ∀ x, f x = h * x := fun _ => rfl
  obtain ⟨l, hl⟩ := hG.exists_walk_length_eq_dist (f a) y
  obtain ⟨r, hr⟩ := hG.exists_walk_length_eq_dist (f b) z
  rw [← hf] at hay hbz
  have hp' : (p.map f).length = (mulCayley S).dist (f a) (f b) := by
    rw [Walk.length_map, hp, hf, hf, dist_mulCayley_mul_left hS]
  have ht' : h * t ∈ (p.map f).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨t, ht, hf t⟩
  obtain ⟨w, hw, htw⟩ :=
    hk.exists_near_quadrilateral (p.map f) l q r hp' hl hq hr ht'
  have htri : ∀ x, (mulCayley S).dist (h * t) x ≤ 14 * ⌊k⌋₊ + (mulCayley S).dist w x := fun x =>
    hG.dist_triangle.trans (Nat.add_le_add_right htw _)
  rcases hw with hw | hw | hw
  · refine ⟨y, hy, (htri y).trans ?_⟩
    have := (dist_le (l.dropUntil w hw)).trans (l.length_dropUntil_le_length hw)
    omega
  · obtain ⟨x, hx, hxw⟩ := hκ y hy z hz q hq w hw
    exact ⟨x, hx, (htri x).trans (by omega)⟩
  · refine ⟨z, hz, (htri z).trans ?_⟩
    have := (dist_le (r.dropUntil w hw)).trans (r.length_dropUntil_le_length hw)
    omega

/-- **Node stabilisers are quasiconvex.**  For a word-hyperbolic group acting on a tree, the
stabiliser of a node at which there are finitely many edges up to that stabiliser is quasiconvex
when the stabilisers of these edges are. -/
theorem isQuasiconvex_stabilizer_of_tree (hG : Group.IsWordHyperbolic G) (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (hT : T.IsTree)
    (hadj : ∀ (g : G) a b, T.Adj a b → T.Adj (g • a) (g • b)) {v : α} {B : Set α}
    (hB : B.Finite) (hloc : ∀ w, T.Adj v w → ∃ g : G, g • v = v ∧ g • w ∈ B)
    (hedge : ∀ w, T.Adj v w → (stabilizer G v ⊓ stabilizer G w).IsQuasiconvex S) :
    (stabilizer G v).IsQuasiconvex S := by
  classical
  obtain ⟨k, hk⟩ := Subgroup.exists_isCentredHyperbolic_mulCayley hG hfin hS
  have hC := connected_mulCayley (S := S) hS
  -- constants of the edge stabilisers
  have hκ : ∀ u, ∃ κ : ℕ, T.Adj v u → ∀ a ∈ stabilizer G v ⊓ stabilizer G u,
      ∀ b ∈ stabilizer G v ⊓ stabilizer G u, ∀ p : (mulCayley S).Walk a b,
        p.length = (mulCayley S).dist a b → ∀ x ∈ p.support,
          ∃ y ∈ stabilizer G v ⊓ stabilizer G u, (mulCayley S).dist x y ≤ κ := fun u => by
    by_cases hu : T.Adj v u
    · obtain ⟨κ, hκ⟩ := (hedge u hu).exists_walk_bound hS
      exact ⟨κ, fun _ => hκ⟩
    · exact ⟨0, fun h => absurd h hu⟩
  choose κ hκ using hκ
  obtain ⟨κ₀, hκ₀⟩ := (hB.image κ).bddAbove
  -- a walk for each generator, and the elements carrying a pair of its nodes to an edge at `v`
  let W : ∀ s : G, T.Walk v (s • v) := fun s => (hT.connected v (s • v)).some
  let pts : Set α := ⋃ s ∈ S ∪ S⁻¹, {a | a ∈ (W s).support}
  have hpts : pts.Finite :=
    (hfin.union hfin.inv).biUnion fun s _ => (W s).support.finite_toSet
  let R : α × α × α → G := fun τ =>
    if h : ∃ r : G, r • τ.1 = v ∧ r • τ.2.1 = τ.2.2 then h.choose else 1
  obtain ⟨M, hM⟩ := ((hpts.prod (hpts.prod hB)).image
    fun τ => (mulCayley S).dist 1 (R τ)⁻¹).bddAbove
  refine Subgroup.isQuasiconvex_of_walk_bound hk (14 * ⌊k⌋₊ + M + κ₀) fun a ha b hb => ?_
  obtain ⟨p, hp⟩ := hC.exists_walk_length_eq_dist a b
  refine ⟨p, hp, fun x hx => ?_⟩
  by_cases hxv : x • v = v
  · exact ⟨x, hxv, by simp⟩
  -- the first edge from `v` towards the image of `x`
  obtain ⟨q, hq⟩ := (hT.connected v (x • v)).some.toPath
  obtain ⟨w, hvw, q', rfl⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hxv) q
  obtain ⟨-, hvq⟩ := (Walk.cons_isPath_iff hvw q').1 hq
  obtain ⟨f, hf⟩ := hT.exists_parity ({s(v, w)} : Set (Sym2 α))
  -- the parity is constant along walks avoiding that edge
  have hconst : ∀ {c d : α} (r : T.Walk c d), s(v, w) ∉ r.edges → f d = f c := fun r hr =>
    parity_eq_of_reachable (fun c d hcd => by
      obtain ⟨hcd, hne⟩ := deleteEdges_adj.1 hcd
      rw [hf c d hcd, if_neg hne, add_zero])
      (reachable_deleteEdges_iff_exists_walk.2 ⟨r, hr⟩)
  have hxf : f (x • v) ≠ f v := by
    rw [hconst q' fun he => hvq (q'.fst_mem_support_of_mem_edges he), hf v w hvw, if_pos (Set.mem_singleton _)]
    generalize f v = t
    revert t; decide
  obtain ⟨h, hhv, hu⟩ := hloc w hvw
  have hvu : T.Adj v (h • w) := by simpa [hhv] using hadj h v w hvw
  -- where the parity changes the walk is near the translated edge stabiliser
  have hcross : ∀ l < p.length, f (p.getVert l • v) ≠ f (p.getVert (l + 1) • v) →
      ∃ y ∈ stabilizer G v ⊓ stabilizer G (h • w),
        (mulCayley S).dist (h * p.getVert l) y ≤ M := by
    intro l hl hne
    set g := p.getVert l
    obtain ⟨s, hs, hgs⟩ : ∃ s ∈ S ∪ S⁻¹, p.getVert (l + 1) = g * s := by
      refine ⟨g⁻¹ * p.getVert (l + 1), ?_, by rw [mul_inv_cancel_left]⟩
      rcases ((mulCayley_adj S _ _).1 (p.adj_getVert_succ hl)).2 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simpa using h')
    rw [hgs, mul_smul] at hne
    let t : T →g T := ⟨(g • ·), fun h => hadj g _ _ h⟩
    obtain ⟨e, he, hge⟩ : ∃ e ∈ (W s).edges, Sym2.map (g • ·) e = s(v, w) := by
      by_contra hno
      push Not at hno
      refine hne (hconst ((W s).map t) fun he => ?_).symm
      rw [Walk.edges_map, List.mem_map] at he
      obtain ⟨e, he, hge⟩ := he
      exact hno e he hge
    obtain ⟨c, d, hc, hd, hgc, hgd⟩ : ∃ c d, c ∈ pts ∧ d ∈ pts ∧ g • c = v ∧ g • d = w := by
      induction e using Sym2.ind with
      | _ c d =>
        have hc : c ∈ pts := Set.mem_biUnion hs ((W s).fst_mem_support_of_mem_edges he)
        have hd : d ∈ pts := Set.mem_biUnion hs ((W s).snd_mem_support_of_mem_edges he)
        rcases Sym2.eq_iff.1 hge with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        exacts [⟨c, d, hc, hd, h₁, h₂⟩, ⟨d, c, hd, hc, h₂, h₁⟩]
    have hR : R (c, d, h • w) • c = v ∧ R (c, d, h • w) • d = h • w := by
      have hex : ∃ r : G, r • c = v ∧ r • d = h • w :=
        ⟨h * g, by rw [mul_smul, hgc, hhv], by rw [mul_smul, hgd]⟩
      simp only [R, dif_pos hex]
      exact hex.choose_spec
    refine ⟨h * g * (R (c, d, h • w))⁻¹, ⟨?_, ?_⟩, ?_⟩
    · show (h * g * (R (c, d, h • w))⁻¹) • v = v
      rw [mul_smul (h * g), inv_smul_eq_iff.2 hR.1.symm, mul_smul, hgc, hhv]
    · show (h * g * (R (c, d, h • w))⁻¹) • (h • w) = h • w
      rw [mul_smul (h * g), inv_smul_eq_iff.2 hR.2.symm, mul_smul, hgd]
    · rw [dist_mulCayley_eq_dist_one hS, ← mul_assoc, inv_mul_cancel, one_mul]
      exact hM ⟨(c, d, h • w), ⟨hc, hd, hu⟩, rfl⟩
  obtain ⟨m, rfl, hm⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  have h0 : f (p.getVert 0 • v) = f v := by rw [Walk.getVert_zero, show a • v = v from ha]
  have hn : f (p.getVert p.length • v) = f v := by
    rw [Walk.getVert_length, show b • v = v from hb]
  obtain ⟨i, -, him, hi⟩ :=
    exists_step_ne (fun l => f (p.getVert l • v)) (Nat.zero_le m) (h0 ▸ hxf.symm)
  obtain ⟨j, hmj, hjn, hj⟩ :=
    exists_step_ne (fun l => f (p.getVert l • v)) hm (hn ▸ hxf)
  obtain ⟨y, hy, hiy⟩ := hcross i (by omega) hi
  obtain ⟨z, hz, hjz⟩ := hcross j hjn hj
  have hij : i ≤ j := by omega
  obtain ⟨r, hr, hmr⟩ : ∃ r : (mulCayley S).Walk (p.getVert i) (p.getVert j),
      r.length = (mulCayley S).dist (p.getVert i) (p.getVert j) ∧ p.getVert m ∈ r.support := by
    refine ⟨((p.take j).drop i).copy (by rw [Walk.take_getVert, min_eq_right hij]) rfl, ?_, ?_⟩
    · rw [Walk.length_copy, Walk.drop_length, Walk.take_length,
        p.dist_getVert_getVert_of_length_eq_dist hp hC hij hjn.le]
      omega
    · rw [Walk.support_copy]
      have e : ((p.take j).drop i).getVert (m - i) = p.getVert m := by
        rw [Walk.drop_getVert, Walk.take_getVert]
        congr 1
        omega
      exact e ▸ ((p.take j).drop i).getVert_mem_support (m - i)
  obtain ⟨e, he, hme⟩ := exists_near_translate hS hk (hκ _ hvu) h hy hz hiy hjz r hr hmr
  refine ⟨h⁻¹ * e, mul_mem (inv_mem (show h ∈ stabilizer G v from hhv)) he.1, ?_⟩
  rw [← dist_mulCayley_mul_left hS h, mul_inv_cancel_left]
  exact hme.trans (Nat.add_le_add_left (hκ₀ ⟨_, hu, rfl⟩) _)

end CubeComplex.Filling
