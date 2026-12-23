/-
Geodesic rays and lines in hyperbolic graphs.
-/
import Canon.Lemmas.Geometry.Hyperbolic.Graph.Centred
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Geodesic rays and lines in hyperbolic graphs

Rays and lines are sequences of vertices whose distances are the differences of the indices, in a
connected graph with finite balls that satisfies the four-point condition.

* Long geodesic walks converge to rays and lines along an ultrafilter.
* Rays from one vertex stay together or part for good; in the second case a line runs near both.
* From each vertex starts a ray that stays near a given one.
-/

open Filter SimpleGraph

namespace ComparisonTheorems.Anosov

variable {V : Type*} {Γ : SimpleGraph V} {δ : ℕ}

/-- Functions whose values lie in finite sets have a limit along some ultrafilter. -/
theorem exists_ultrafilter_limit {ι : Type*} (f : ℕ → ι → V)
    (hf : ∀ i, ∃ F : Set V, F.Finite ∧ ∀ᶠ n in atTop, f n i ∈ F) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ c : ι → V, ∀ i, ∀ᶠ n in (U : Filter ℕ), f n i = c i := by
  refine ⟨Ultrafilter.of atTop, Ultrafilter.of_le _, ?_⟩
  have h : ∀ i, ∃ v, ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), f n i = v := by
    intro i
    obtain ⟨F, hF, h⟩ := hf i
    have h1 := Ultrafilter.of_le (atTop : Filter ℕ) h
    have h2 : {n | f n i ∈ F} = ⋃ v ∈ F, {n | f n i = v} := by
      ext n
      simp
    have h3 : (⋃ v ∈ F, {n | f n i = v}) ∈ Ultrafilter.of (atTop : Filter ℕ) := by
      rw [← h2]
      exact h1
    obtain ⟨v, -, hv⟩ := (Ultrafilter.finite_biUnion_mem_iff hF).1 h3
    exact ⟨v, hv⟩
  choose c hc using h
  exact ⟨c, hc⟩

/-- Long geodesic walks from one vertex have a geodesic ray as a limit. -/
theorem exists_ray_limit (hΓ : Γ.Connected) (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    {o : V} {b : ℕ → V} (p : ∀ n, Γ.Walk o (b n)) (hp : ∀ n, (p n).length = Γ.dist o (b n))
    (hlen : Tendsto (fun n => (p n).length) atTop atTop) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∃ r : ℕ → V, r 0 = o ∧
      (∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i) ∧
      ∀ i, ∀ᶠ n in (U : Filter ℕ), (p n).getVert i = r i := by
  obtain ⟨U, hU, r, hr⟩ := exists_ultrafilter_limit (fun n i => (p n).getVert i) fun i =>
    ⟨_, hfin o i, (hlen.eventually_ge_atTop i).mono fun n hn =>
      ((p n).dist_getVert_of_length_eq_dist (hp n) hΓ hn).1.le⟩
  refine ⟨U, hU, r, ?_, fun i j hij => ?_, hr⟩
  · obtain ⟨n, hn⟩ := (hr 0).exists
    rw [← hn, Walk.getVert_zero]
  · obtain ⟨n, hi, hj, hn⟩ :=
      ((hr i).and ((hr j).and (hU (hlen.eventually_ge_atTop j)))).exists
    rw [← hi, ← hj]
    exact (p n).dist_getVert_getVert_of_length_eq_dist (hp n) hΓ hij hn

/-- Geodesic walks that are long on both sides of a vertex near a fixed one have a geodesic line
as a limit. -/
theorem exists_line_limit (hΓ : Γ.Connected)
    (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite) {a b : ℕ → V}
    (q : ∀ n, Γ.Walk (a n) (b n)) (hq : ∀ n, (q n).length = Γ.dist (a n) (b n)) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hk' : Tendsto (fun n => (q n).length - k n) atTop atTop)
    {o : V} {D : ℕ} (ho : ∀ n, Γ.dist o ((q n).getVert (k n)) ≤ D) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧ ∃ c : ℤ → V,
      (∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i) ∧
      ∀ i, ∀ᶠ n in (U : Filter ℕ), (q n).getVert ((k n : ℤ) + i).toNat = c i := by
  have hin : ∀ i : ℤ, ∀ᶠ n in atTop, 0 ≤ k n + i ∧ ((k n : ℤ) + i).toNat ≤ (q n).length := by
    intro i
    filter_upwards [hk.eventually_ge_atTop i.natAbs,
      hk'.eventually_ge_atTop (i.natAbs + 1)] with n h h'
    omega
  have hd : ∀ i j : ℤ, i ≤ j → ∀ᶠ n in atTop,
      (Γ.dist ((q n).getVert ((k n : ℤ) + i).toNat)
        ((q n).getVert ((k n : ℤ) + j).toNat) : ℤ) = j - i := by
    intro i j hij
    filter_upwards [hin i, hin j] with n h h'
    rw [(q n).dist_getVert_getVert_of_length_eq_dist (hq n) hΓ (by omega) h'.2]
    omega
  obtain ⟨U, hU, c, hc⟩ := exists_ultrafilter_limit
    (fun n (i : ℤ) => (q n).getVert ((k n : ℤ) + i).toNat) fun i => by
      refine ⟨_, hfin o (D + i.natAbs), ?_⟩
      rcases le_total 0 i with h | h
      · filter_upwards [hd 0 i h] with n hn
        have h1 := hΓ.dist_triangle (u := o) (v := (q n).getVert (k n))
          (w := (q n).getVert ((k n : ℤ) + i).toNat)
        have h2 := ho n
        simp only [add_zero, Int.toNat_natCast] at hn
        change Γ.dist _ _ ≤ _
        omega
      · filter_upwards [hd i 0 h] with n hn
        have h1 := hΓ.dist_triangle (u := o) (v := (q n).getVert (k n))
          (w := (q n).getVert ((k n : ℤ) + i).toNat)
        have h2 := ho n
        have h3 := Γ.dist_comm (u := (q n).getVert (k n)) (v := (q n).getVert ((k n : ℤ) + i).toNat)
        simp only [add_zero, Int.toNat_natCast] at hn
        change Γ.dist _ _ ≤ _
        omega
  refine ⟨U, hU, c, fun i j hij => ?_, hc⟩
  obtain ⟨n, hi, hj, hn⟩ := ((hc i).and ((hc j).and (hU (hd i j hij)))).exists
  rw [← hi, ← hj]
  exact hn

/-- Two geodesic rays that come near each other infinitely often stay near each other. -/
theorem dist_ray_le (hΓ : Γ.Connected)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {r r' : ℕ → V} (hr : ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hr' : ∀ i j, i ≤ j → Γ.dist (r' i) (r' j) = j - i) {D : ℕ}
    (hD : ∀ N, ∃ m ≥ N, ∃ n, Γ.dist (r m) (r' n) ≤ D) (i : ℕ) :
    Γ.dist (r i) (r' i) ≤ 3 * Γ.dist (r 0) (r' 0) + 2 * δ := by
  obtain ⟨m, hm, n, hmn⟩ := hD (2 * i + 2 * D + 2 * Γ.dist (r 0) (r' 0))
  have c1 := Γ.dist_comm (u := r' 0) (v := r 0)
  have c2 := Γ.dist_comm (u := r' n) (v := r m)
  have c3 := Γ.dist_comm (u := r' n) (v := r' 0)
  have c4 := Γ.dist_comm (u := r m) (v := r' 0)
  have c5 := Γ.dist_comm (u := r m) (v := r' i)
  have c6 := Γ.dist_comm (u := r' i) (v := r' 0)
  have c7 := Γ.dist_comm (u := r i) (v := r 0)
  have h1 := hr 0 m (by omega)
  have h2 := hr' 0 n (by omega)
  have h3 := hΓ.dist_triangle (u := r 0) (v := r' 0) (w := r m)
  have h4 := hΓ.dist_triangle (u := r' 0) (v := r 0) (w := r m)
  have h5 := hΓ.dist_triangle (u := r' 0) (v := r' n) (w := r m)
  have h6 := hΓ.dist_triangle (u := r' 0) (v := r m) (w := r' n)
  have h7 := hr 0 i (by omega)
  have h8 := hr' 0 i (by omega)
  have h9 := hr i m (by omega)
  have h10 := hr' i n (by omega)
  have h11 := hδ (r' i) (r' n) (r m) (r' 0)
  have h12 := hδ (r i) (r m) (r' i) (r' 0)
  have h13 := hΓ.dist_triangle (u := r i) (v := r 0) (w := r' 0)
  omega

/-- Two geodesic rays from one vertex either stay together or part for good. -/
theorem dist_ray_le_or_exists
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {r r' : ℕ → V} (hr : ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hr' : ∀ i j, i ≤ j → Γ.dist (r' i) (r' j) = j - i) (h0 : r 0 = r' 0) :
    (∀ i, Γ.dist (r i) (r' i) ≤ 2 * δ) ∨ ∃ D, ∀ n, 2 * n ≤ Γ.dist (r n) (r' n) + D := by
  by_contra! h
  obtain ⟨⟨i, hi⟩, h⟩ := h
  obtain ⟨n, hn⟩ := h (2 * i)
  have h1 := hr 0 i (by omega)
  have h2 := hr' 0 i (by omega)
  have h3 := hr 0 n (by omega)
  have h4 := hr' 0 n (by omega)
  have h5 := hr i n (by omega)
  have h6 := hr' i n (by omega)
  rw [← h0] at h2 h4
  have c1 := Γ.dist_comm (u := r' n) (v := r 0)
  have c2 := Γ.dist_comm (u := r' n) (v := r n)
  have c3 := Γ.dist_comm (u := r' i) (v := r 0)
  have c4 := Γ.dist_comm (u := r n) (v := r 0)
  have c5 := Γ.dist_comm (u := r i) (v := r 0)
  have c6 := Γ.dist_comm (u := r n) (v := r' i)
  have h7 := hδ (r' i) (r' n) (r n) (r 0)
  have h8 := hδ (r i) (r n) (r' i) (r 0)
  omega

/-- From each vertex starts a geodesic ray that stays near a given one. -/
theorem exists_ray_near (hΓ : Γ.Connected)
    (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {r : ℕ → V} (hr : ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i) (o : V) :
    ∃ r' : ℕ → V, r' 0 = o ∧ (∀ i j, i ≤ j → Γ.dist (r' i) (r' j) = j - i) ∧
      ∀ i, Γ.dist (r i) (r' i) ≤ Γ.dist (r 0) o + δ := by
  choose p hp using fun n => hΓ.exists_walk_length_eq_dist o (r n)
  have hlen : ∀ n, n ≤ (p n).length + Γ.dist (r 0) o := fun n => by
    have h1 := hr 0 n (by omega)
    have h2 := hΓ.dist_triangle (u := r 0) (v := o) (w := r n)
    have h3 := hp n
    omega
  have ht : Tendsto (fun n => (p n).length) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop (b + Γ.dist (r 0) o)).mono fun n hn => by
      have := hlen n
      omega
  obtain ⟨U, hU, r', h0, hr', h⟩ := exists_ray_limit hΓ hfin p hp ht
  refine ⟨r', h0, hr', fun i => ?_⟩
  have e1 : ∀ᶠ n in (U : Filter ℕ), i ≤ n := hU (eventually_ge_atTop i)
  have e2 : ∀ᶠ n in (U : Filter ℕ), i ≤ (p n).length := hU (ht.eventually_ge_atTop i)
  obtain ⟨n, hn, hin, hil⟩ := ((h i).and (e1.and e2)).exists
  obtain ⟨h1, h2⟩ := (p n).dist_getVert_of_length_eq_dist (hp n) hΓ hil
  rw [hn] at h1 h2
  have h3 := hr 0 i (by omega)
  have h4 := hr 0 n (by omega)
  have h5 := hr i n hin
  have h6 := hp n
  have h7 := hΓ.dist_triangle (u := o) (v := r 0) (w := r n)
  have h8 := hΓ.dist_triangle (u := r 0) (v := o) (w := r' i)
  have h9 := hδ (r i) (r 0) (r' i) (r n)
  have c1 := Γ.dist_comm (u := r i) (v := r 0)
  have c2 := Γ.dist_comm (u := r' i) (v := r 0)
  have c3 := Γ.dist_comm (u := o) (v := r 0)
  omega

/-- Two geodesic rays from one vertex that part for good are near the two halves of a geodesic
line. -/
theorem exists_line_near_rays (hΓ : Γ.Connected)
    (hfin : ∀ (v : V) (n : ℕ), {x | Γ.dist v x ≤ n}.Finite)
    (hδ : ∀ x y z w : V, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    {r r' : ℕ → V} (hr : ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hr' : ∀ i j, i ≤ j → Γ.dist (r' i) (r' j) = j - i) (h0 : r 0 = r' 0) {D : ℕ}
    (hD : ∀ n, 2 * n ≤ Γ.dist (r n) (r' n) + D) :
    ∃ c : ℤ → V, (∀ i j, i ≤ j → (Γ.dist (c i) (c j) : ℤ) = j - i) ∧
      ∀ i : ℕ, Γ.dist (c i) (r i) ≤ D + δ ∧ Γ.dist (c (-i)) (r' i) ≤ D + δ := by
  choose q hq using fun n => hΓ.exists_walk_length_eq_dist (r' (n + D)) (r (n + D))
  have hlen : ∀ n, 2 * n + D ≤ (q n).length ∧ (q n).length ≤ 2 * (n + D) := fun n => by
    have h1 := hD (n + D)
    have h2 := hr 0 (n + D) (by omega)
    have h3 := hr' 0 (n + D) (by omega)
    have h4 := hΓ.dist_triangle (u := r' (n + D)) (v := r 0) (w := r (n + D))
    have c1 := Γ.dist_comm (u := r' (n + D)) (v := r (n + D))
    have c2 := Γ.dist_comm (u := r' (n + D)) (v := r 0)
    rw [← h0] at h3
    have h5 := hq n
    omega
  -- the points of the walks are near those of the two rays
  have hnear : ∀ n i : ℕ, i ≤ n → Γ.dist ((q n).getVert (n + D + i)) (r i) ≤ D + δ ∧
      Γ.dist ((q n).getVert (n + D - i)) (r' i) ≤ D + δ := by
    intro n i hi
    have hl := hlen n
    have hqn := hq n
    have h1 := hr 0 (n + D) (by omega)
    have h2 := hr' 0 (n + D) (by omega)
    have h3 := hr 0 i (by omega)
    have h4 := hr' 0 i (by omega)
    have h5 := hr i (n + D) (by omega)
    have h6 := hr' i (n + D) (by omega)
    rw [← h0] at h2 h4
    have t1 := hΓ.dist_triangle (u := r i) (v := r 0) (w := r' (n + D))
    have t2 := hΓ.dist_triangle (u := r' i) (v := r 0) (w := r (n + D))
    have c1 := Γ.dist_comm (u := r i) (v := r 0)
    have c2 := Γ.dist_comm (u := r' i) (v := r 0)
    have c3 := Γ.dist_comm (u := r (n + D)) (v := r' (n + D))
    constructor
    · obtain ⟨h7, h8⟩ := (q n).dist_getVert_of_length_eq_dist hqn hΓ
        (i := n + D + i) (by omega)
      have h9 := hδ ((q n).getVert (n + D + i)) (r' (n + D)) (r i) (r (n + D))
      have c4 := Γ.dist_comm (u := (q n).getVert (n + D + i)) (v := r' (n + D))
      have c5 := Γ.dist_comm (u := r' (n + D)) (v := r i)
      omega
    · obtain ⟨h7, h8⟩ := (q n).dist_getVert_of_length_eq_dist hqn hΓ
        (i := n + D - i) (by omega)
      have h9 := hδ ((q n).getVert (n + D - i)) (r' (n + D)) (r' i) (r (n + D))
      have c4 := Γ.dist_comm (u := (q n).getVert (n + D - i)) (v := r' (n + D))
      have c5 := Γ.dist_comm (u := r' (n + D)) (v := r' i)
      omega
  obtain ⟨U, hU, c, hc, hlim⟩ := exists_line_limit hΓ hfin q hq (fun n => n + D)
    (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega)
    (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by
      have := hlen n
      omega)
    (o := r 0) (D := D + δ) fun n => by
      have := (hnear n 0 (by omega)).1
      rw [Γ.dist_comm]
      simpa using this
  refine ⟨c, hc, fun i => ?_⟩
  have e1 : ∀ᶠ n in (U : Filter ℕ), i ≤ n := hU (eventually_ge_atTop i)
  obtain ⟨n, hn, hn', hi⟩ := ((hlim i).and ((hlim (-i)).and e1)).exists
  obtain ⟨h1, h2⟩ := hnear n i hi
  rw [← hn, ← hn']
  rw [show (((n + D : ℕ) : ℤ) + (i : ℤ)).toNat = n + D + i by omega,
    show (((n + D : ℕ) : ℤ) + -(i : ℤ)).toNat = n + D - i by omega]
  exact ⟨h1, h2⟩

end ComparisonTheorems.Anosov
