/-
Geodesic lines near two given elements of an infinite hyperbolic group.
-/
import Canon.Lemmas.ComparisonTheorems.Anosov.Rays
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks

/-!
# Lines near two given points

In a connected graph with finite balls and the four-point condition, in which a geodesic line runs
through every vertex, any two vertices are near one line. In the Cayley graph of an infinite group
there is a geodesic line through every vertex.

## Main results

* `ComparisonTheorems.Anosov.exists_line_near_pair`
* `ComparisonTheorems.Anosov.exists_line_through`
-/

open Filter SimpleGraph

namespace ComparisonTheorems.Anosov

/-- One half of a line through `u` leads away from `v`. -/
theorem exists_dist_eq_away {V : Type*} {Γ : SimpleGraph V} {δ : ℕ}
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ) {c : ℤ → V}
    (hc : ∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i) (v : V) (n : ℕ) :
    ∃ a, Γ.dist (c 0) a = n ∧ n + Γ.dist (c 0) v ≤ Γ.dist a v + δ := by
  have h1 := hc 0 n (by omega)
  have h2 := hc (-n) 0 (by omega)
  have h3 := hc (-n) n (by omega)
  have h4 := hδ (c (-n)) (c 0) (c n) v
  have h5 := Γ.dist_comm (u := c 0) (v := c (-n))
  by_cases h : n + Γ.dist (c 0) v ≤ Γ.dist (c n) v + δ
  · exact ⟨c n, by omega, h⟩
  · exact ⟨c (-n), by omega, by omega⟩

/-- Any two vertices are near one geodesic line, at parameters that differ by their distance. -/
theorem exists_line_near_pair {V : Type*} {Γ : SimpleGraph V} {δ : ℕ} (hΓ : Γ.Connected)
    (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hline : ∀ v, ∃ c : ℤ → V, c 0 = v ∧ ∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i)
    (u v : V) :
    ∃ c : ℤ → V, (∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i) ∧ Γ.dist u (c 0) ≤ 4 * δ ∧
      Γ.dist v (c (Γ.dist u v)) ≤ 4 * δ := by
  obtain ⟨cu, hu0, hcu⟩ := hline u
  obtain ⟨cv, hv0, hcv⟩ := hline v
  have huv := Γ.dist_comm (u := v) (v := u)
  by_cases hL : 2 * Γ.dist u v ≤ 3 * δ
  · refine ⟨cu, hcu, by simp [hu0], ?_⟩
    have h1 := hcu 0 (Γ.dist u v) (by omega)
    have h2 := hΓ.dist_triangle (u := v) (v := u) (w := cu (Γ.dist u v))
    rw [hu0] at h1
    omega
  choose a ha ha' using fun n => exists_dist_eq_away hδ hcu v (n + 3 * δ)
  choose b hb hb' using fun n => exists_dist_eq_away hδ hcv u (n + 3 * δ)
  simp only [hu0, hv0] at ha ha' hb hb'
  choose q hq using fun n => hΓ.exists_walk_length_eq_dist (a n) (b n)
  have hlen : ∀ n, 2 * n + 3 * δ + Γ.dist u v ≤ (q n).length := fun n => by
    have h1 := hδ u (a n) (b n) v
    have h2 := Γ.dist_comm (u := b n) (v := u)
    have h3 := Γ.dist_comm (u := b n) (v := v)
    rw [hq]
    have := ha n; have := ha' n; have := hb n; have := hb' n
    omega
  have hnear : ∀ n, Γ.dist u ((q n).getVert (n + 3 * δ)) ≤ 4 * δ ∧
      Γ.dist v ((q n).getVert (n + 3 * δ + Γ.dist u v)) ≤ 4 * δ := fun n => by
    have h0 := hlen n
    have := ha n; have := hb n; have := hq n
    obtain ⟨h1, h2⟩ := (q n).dist_getVert_of_length_eq_dist (hq n) hΓ
      (i := n + 3 * δ) (by omega)
    obtain ⟨h3, h4⟩ := (q n).dist_getVert_of_length_eq_dist (hq n) hΓ
      (i := n + 3 * δ + Γ.dist u v) (by omega)
    have h5 := hδ u (a n) ((q n).getVert (n + 3 * δ)) (b n)
    have h6 := hδ v (a n) ((q n).getVert (n + 3 * δ + Γ.dist u v)) (b n)
    have h7 := hΓ.dist_triangle (u := u) (v := v) (w := b n)
    have h8 := hΓ.dist_triangle (u := v) (v := u) (w := a n)
    constructor <;> omega
  obtain ⟨U, hU, c, hc, hlim⟩ := exists_line_limit hΓ hfin q hq (fun n => n + 3 * δ)
    (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega)
    (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by
      have := hlen n
      omega)
    (o := u) (D := 4 * δ) fun n => (hnear n).1
  refine ⟨c, hc, ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((hlim 0).and (hlim (Γ.dist u v))).exists
  rw [← hn, ← hn']
  rw [show (((n + 3 * δ : ℕ) : ℤ) + 0).toNat = n + 3 * δ by omega,
    show (((n + 3 * δ : ℕ) : ℤ) + (Γ.dist u v : ℤ)).toNat = n + 3 * δ + Γ.dist u v by omega]
  exact hnear n

/-- In the Cayley graph of an infinite group a geodesic line runs through every vertex. -/
theorem exists_line_through {G : Type*} [Group G] [Infinite G] {S : Set G} (hfin : S.Finite)
    (hS : Subgroup.closure S = ⊤) (g : G) :
    ∃ c : ℤ → G, c 0 = g ∧ ∀ i j, i ≤ j → ((mulCayley S).dist (c i) (c j) : ℤ) = j - i := by
  have hΓ := connected_mulCayley hS
  have hfar : ∀ n : ℕ, ∃ x, 2 * n < (mulCayley S).dist 1 x := fun n => by
    by_contra! h
    exact Set.infinite_univ ((finite_setOf_dist_mulCayley_le hS hfin 1 (2 * n)).subset
      fun x _ => h x)
  choose x hx using hfar
  choose p hp using fun n => hΓ.exists_walk_length_eq_dist 1 (x n)
  let φ : ∀ n, mulCayley S ≃g mulCayley S := fun n =>
    mulCayleyTranslate S (g * ((p n).getVert n)⁻¹)
  let q := fun n => (p n).map (φ n).toHom
  have hmid : ∀ n, (q n).getVert n = g := fun n => by
    simp only [q, Walk.getVert_map]
    exact inv_mul_cancel_right _ _
  obtain ⟨U, -, c, hc, hlim⟩ := exists_line_limit hΓ (finite_setOf_dist_mulCayley_le hS hfin) q
    (fun n => by rw [Walk.length_map, hp]; exact ((φ n).dist_apply hΓ _ _).symm) (fun n => n)
    tendsto_id (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by
      rw [Walk.length_map, hp]
      have := hx n
      omega) (o := g) (D := 0) fun n => by rw [hmid, dist_self]
  obtain ⟨n, hn⟩ := (hlim 0).exists
  exact ⟨c, by simpa [hmid] using hn.symm, hc⟩

end ComparisonTheorems.Anosov
