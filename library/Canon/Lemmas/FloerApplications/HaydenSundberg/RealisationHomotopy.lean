/-
Homotopies of realisations of polygonal links.
-/
import Canon.Lemmas.Knot.PolygonChain.Class

/-!
# Homotopies of realisations of polygonal links

A triangle move of a realised polygonal link is a straight homotopy of paths inside the carrier
and the triangle; a link near a path has reparametrisations near a composite of the path with a
change of parameter.  Both are needed to follow moves inside an open set of space.

## Main results

* `FarFloer.HaydenSundberg.exists_slide`: the homotopy of a move.
* `FarFloer.HaydenSundberg.realises_polygonLoop`: the loops round the polygons.
* `FarFloer.HaydenSundberg.exists_isNear_reparam`: reparametrisations near a composite.
-/

open scoped Manifold ContDiff InnerProductSpace
open Knot PolyLink

noncomputable section

namespace FarFloer.HaydenSundberg

section Slide

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- **Sliding a new vertex.**  In a triangle move of a realised polygonal link the straight
homotopy to a realisation of the result runs through paths that are injective, advance in some
direction on short intervals and stay in the carrier and the triangle. -/
theorem exists_slide (h : Realises P B γ q) (hP : P.Embedded) {i : Fin n} {A Bv C : R3}
    {l : List R3} (hrot : (P i).IsRotated (A :: Bv :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (Bv - A))
    (hT : ∀ x ∈ triangle A Bv C, x ∈ P.carrier → x ∈ segment ℝ A Bv) :
    ∃ B' γ' q', Realises (Function.update P i (A :: C :: Bv :: l)) B' γ' q' ∧ 0 < γ' ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∀ j j' s s', (1 - u) • q j s + u • q' j s = (1 - u) • q j' s' + u • q' j' s' →
          j = j' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) ∧
        (∀ j, LocDir (fun x => (1 - u) • q j x + u • q' j x) (γ' / 2)) ∧
        ∀ j x, (1 - u) • q j x + u • q' j x ∈ P.carrier ∪ triangle A Bv C := by
  have hAB : (A, Bv) ∈ edgeList (P i) :=
    (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
  obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
  have hba : 0 < b - a := sub_pos.2 hg.2.2.1
  have hat : a < (a + b) / 2 := by linarith
  have htb : (a + b) / 2 < b := by linarith
  obtain ⟨B₁, γ₁, hR, hg1, hg2⟩ := h.insert_time hP hrot hg hqa hqb hat htb
  generalize htdef : (a + b) / 2 = t at hat htb hR hg1 hg2
  have hMopen : q i t ∈ openSegment ℝ A Bv := by
    rw [mem_openSegment_iff]
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
    congr 2
    rw [← htdef]
    field_simp
    ring
  generalize hMdef : q i t = M at hR hMopen
  -- a piecewise linear function which is `1` at `t` and `0` at the other break points
  have hfper : Function.Periodic
      (Set.indicator {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} fun _ => (1 : ℝ))
      (2 * Real.pi) := by
    intro x
    have hiff : x + 2 * Real.pi ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} ↔
        x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} := by
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m - 1, by push_cast; linarith⟩
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by push_cast; linarith⟩
    by_cases hx : x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (hiff.1 h'))]
  obtain ⟨τ, hτper, hτB, hτpl⟩ := (hR.breaks i).exists_interpolation _ hfper
  have hτt : τ t = 1 := by
    rw [hτB t hg1.2.1]
    exact Set.indicator_of_mem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
      ⟨0, by simp⟩ _
  have hτ0 : ∀ x ∈ B₁ i, (∀ m : ℤ, x ≠ t + m * (2 * Real.pi)) → τ x = 0 := by
    intro x hx hxT
    rw [hτB x hx]
    exact Set.indicator_of_notMem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
      (fun ⟨m, hm⟩ => hxT m hm) _
  -- the polygonal links and the paths on the way
  have hnd₁ : (A :: M :: Bv :: l).Nodup := by
    have h1 := (hP.insert_of_mem_openSegment hrot hMopen).nodup i
    rwa [Function.update_self] at h1
  have hRu : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Realises (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) B₁ γ₁
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) ∧
      Embedded (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) := by
    intro u hu
    have hE := hP.insert_lineMap hrot hC hT hMopen hu
    have hnd := hE.nodup i
    rw [Function.update_self] at hnd
    have hCu : AffineMap.lineMap M C u ∉ A :: Bv :: l := by
      intro hmem
      rcases List.mem_cons.1 hmem with h1 | h1
      · exact (List.nodup_cons.1 hnd).1 (h1 ▸ List.mem_cons_self)
      · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 h1
    have h1 := hR.replace_vertex (Function.update_self i _ P) hnd₁ hg1 hg2 hqa hMdef hqb hτper
      hτt hτ0 hτpl hCu
    rw [Function.update_idem] at h1
    exact ⟨h1, hE⟩
  have h1 := (hRu 1 ⟨zero_le_one, le_rfl⟩).1
  rw [AffineMap.lineMap_apply_one] at h1
  have hγ₁ := hR.pos i
  -- the straight-line homotopy between the two paths is the family of the paths on the way
  have hfam : ∀ (u : ℝ) (j : Fin n) (x : ℝ),
      (1 - u) • q j x + u • (Function.update q i fun x => q i x + τ x • (C - M)) j x =
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j x := by
    intro u j x
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, AffineMap.lineMap_apply_module']
      module
    · simp only [Function.update_of_ne hj]
      module
  refine ⟨B₁, γ₁, _, h1, hγ₁, fun u hu => ⟨?_, fun j => ?_, fun j x => ?_⟩⟩
  · intro j j' s s' hss'
    rw [hfam, hfam] at hss'
    exact (hRu u hu).1.injective (hRu u hu).2 j j' s s' hss'
  · have he : (fun x => (1 - u) • q j x +
        u • (Function.update q i fun x => q i x + τ x • (C - M)) j x) =
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j :=
      funext fun x => hfam u j x
    rw [he]
    exact ((hRu u hu).1.pl j).locDir hγ₁ (hRu u hu).1.lt_pi fun s s' hss' =>
      ((hRu u hu).1.injective (hRu u hu).2 j j s s' hss').2
  · rw [hfam]
    have hmem : (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j x ∈
        ⋃ j, Set.range
          ((Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j) :=
      Set.mem_iUnion.2 ⟨j, x, rfl⟩
    rw [(hRu u hu).1.iUnion_range] at hmem
    obtain ⟨e, ⟨k, he⟩, hxe⟩ := hmem
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self, edgeList_cons_cons_cons] at he
      obtain ⟨m, hm0, hm1, hM⟩ := mem_openSegment_iff.1 hMopen
      have hCu : AffineMap.lineMap M C u ∈ triangle A Bv C :=
        ⟨(1 - u) * (1 - m), (1 - u) * m, u, mul_nonneg (sub_nonneg.2 hu.2) (by linarith),
          mul_nonneg (sub_nonneg.2 hu.2) hm0.le, hu.1, by ring, by
          rw [AffineMap.lineMap_apply_module', hM]
          module⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact Or.inr (triangle_subset_of_mem hCu (segment_left_subset_triangle A Bv _ hxe))
      · rcases List.mem_cons.1 he with rfl | he
        · exact Or.inr (triangle_subset_of_mem hCu (segment_right_subset_triangle A Bv _ hxe))
        · refine Or.inl ⟨e, ⟨k, (mem_edgeList_of_isRotated hrot).2 ?_⟩, hxe⟩
          rw [edgeList_cons_cons]
          exact List.mem_cons_of_mem _ he
    · rw [Function.update_of_ne hk] at he
      exact Or.inl ⟨e, ⟨k, he⟩, hxe⟩

end Slide

section Loop

variable {n : ℕ}

/-- **The loops round the polygons realise them.** -/
theorem realises_polygonLoop {m : Fin n → ℕ} {v : (i : Fin n) → Fin (m i + 1) → R3}
    (hv : ∀ i, Function.Injective (v i)) :
    ∃ γ, Realises (fun i => List.ofFn (v i)) (fun i => Diagram.polygonBreaks (m i)) γ
      fun i => Diagram.polygonLoop (v i) := by
  have hπ := Real.pi_pos
  obtain ⟨γ, hγ, hγle⟩ := exists_pos_forall_le_of_finite
    (fun i => 2 * Real.pi / ((m i : ℝ) + 1)) fun i => by positivity
  obtain ⟨γ₀, hγ₀, hγ₀le, hγ₀π⟩ : ∃ γ₀, 0 < γ₀ ∧ γ₀ ≤ γ ∧ γ₀ < Real.pi :=
    ⟨min γ (Real.pi / 2), lt_min hγ (half_pos hπ), min_le_left _ _,
      (min_le_right _ _).trans_lt (half_lt_self hπ)⟩
  have hset : ∀ i, Diagram.polygonBreaks (m i) =
      {x : ℝ | ∃ k : ℤ, x = 2 * Real.pi * k / ((m i + 1 : ℕ) : ℝ)} := by
    intro i
    ext x
    simp [Diagram.polygonBreaks, Diagram.polygonAngle, eq_comm]
  have hb : ∀ i, IsBreakSet (Diagram.polygonBreaks (m i)) γ₀ := fun i => by
    rw [hset]
    exact (isBreakSet_vertices (Nat.succ_pos _)).mono hγ₀ ((hγ₀le.trans (hγle i)).trans
      (le_of_eq (by push_cast; ring)))
  have hval : ∀ i (k : ℤ), ∃ r : Fin (m i + 1),
      Diagram.polygonLoop (v i) (Diagram.polygonAngle (m i) k) = v i r ∧
      Diagram.polygonLoop (v i) (Diagram.polygonAngle (m i) (k + 1 : ℤ)) = v i (r + 1) ∧
      ∃ z : ℤ, (k : ℤ) = r + z * ((m i : ℤ) + 1) := by
    intro i k
    refine ⟨Diagram.polygonEdgeAt (m i) k, ?_, ?_, k / ((m i : ℤ) + 1), ?_⟩
    · simp [Diagram.polygonLoop_polygonAngle, Diagram.polygonRun_eq]
    · have h1 := Diagram.polygonRun_of_floor_le (v i) (k : ℝ) (x := ((k + 1 : ℤ) : ℝ))
        (by simp) (by simp)
      rw [Diagram.polygonLoop_polygonAngle, h1]
      simp
    · have := Int.emod_add_mul_ediv k ((m i : ℤ) + 1)
      rw [Diagram.polygonEdgeAt_coe, Int.floor_intCast]
      linarith
  have hedge : ∀ i (r : Fin (m i + 1)), (v i r, v i (r + 1)) ∈ edgeList (List.ofFn (v i)) := by
    intro i r
    exact ofFn_edge (v i) r
  have hangle : ∀ i (k : ℤ), Diagram.polygonAngle (m i) k =
      2 * Real.pi * k / ((m i + 1 : ℕ) : ℝ) := fun i k => by simp [Diagram.polygonAngle]
  refine ⟨γ₀, hγ₀π, hb,
    fun i => (Diagram.isPLPath_polygonLoop (v i)).mono (hγ₀le.trans (hγle i)),
    fun i => Diagram.polygonLoop_periodic (v i), fun i e he => ?_, fun i a b hg => ?_,
    fun i a b ha hb' hab => ?_⟩
  · rw [edgeList_ofFn', List.mem_ofFn] at he
    obtain ⟨⟨r, hr'⟩, rfl⟩ := he
    have hg := isGap_vertices (N := m i + 1) (Nat.succ_pos _) (r : ℤ)
    rw [← hset, ← hangle, show (((r : ℤ) : ℝ) + 1) = (((r : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring,
      ← hangle] at hg
    refine ⟨_, _, hg, ?_⟩
    obtain ⟨r', h1, h2, z, hz⟩ := hval i r
    have hz0 : z = 0 := by
      have := r'.isLt
      nlinarith
    rw [hz0, zero_mul, add_zero] at hz
    obtain rfl : r = (r' : ℕ) := by exact_mod_cast hz
    exact ⟨h1.trans rfl, h2.trans rfl⟩
  · rw [hset] at hg
    obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices (Nat.succ_pos _) hg
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℤ) : ℝ) by push_cast; ring, ← hangle, ← hangle]
    obtain ⟨r, h1, h2, -⟩ := hval i k
    rw [h1, h2]
    exact hedge i r
  · obtain ⟨k, rfl⟩ := ha
    obtain ⟨k', rfl⟩ := hb'
    obtain ⟨r, h1, -, z, hz⟩ := hval i k
    obtain ⟨r', h1', -, z', hz'⟩ := hval i k'
    rw [h1, h1'] at hab
    obtain rfl := hv i hab
    refine ⟨z - z', ?_⟩
    have e : (k : ℝ) = k' + (z - z' : ℤ) * ((m i : ℝ) + 1) := by
      have : k = k' + (z - z') * ((m i : ℤ) + 1) := by linarith
      exact_mod_cast this
    show Diagram.polygonAngle (m i) k - Diagram.polygonAngle (m i) k' = _
    rw [e, Diagram.polygonAngle_add_int_mul]
    ring

end Loop

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Where the change of parameter `φ` has rates at most `C`, a path that advances at the rate `m`
after the change advances at the rate `m / C` before it. -/
theorem monoRate_of_comp {p : ℝ → F} {φ : ℝ → ℝ} {C m lo hi : ℝ} {w : F} (hC : 0 < C) (hm : 0 < m)
    (hφc : Continuous φ) (hφm : StrictMono φ) (hhi : ∀ x y, x ≤ y → φ y - φ x ≤ C * (y - x))
    (hlo : lo ≤ hi) (h : MonoRate (fun x => p (φ x)) w m lo hi) :
    MonoRate p w (m / C) (φ lo) (φ hi) := by
  intro a b ha hab hb
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc hlo hφc.continuousOn ⟨ha, hab.trans hb⟩
  obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hlo hφc.continuousOn ⟨ha.trans hab, hb⟩
  have hxy := hφm.le_iff_le.1 hab
  refine le_trans ?_ (h x y hx.1 hxy hy.2)
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc, mul_comm (y - x) C]
  exact mul_le_mul_of_nonneg_left (hhi x y hxy) hm.le

/-- **Reparametrisations near a composite.**  At every scale, every link near enough to a path
has a reparametrisation near the composite of the path with a change of parameter. -/
theorem exists_isNear_reparam {p : Fin n → ℝ → F} (hp : ∀ i, Continuous (p i))
    (hper : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {φ : Fin n → ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hlo : ∀ i x y, x ≤ y → c * (y - x) ≤ φ i y - φ i x)
    (hhi : ∀ i x y, x ≤ y → φ i y - φ i x ≤ C * (y - x))
    (hφ : ∀ i x, φ i (x + 2 * Real.pi) = φ i x + 2 * Real.pi) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ ρ', 0 < ρ' ∧ ∃ ε', 0 < ε' ∧ ∀ L' : Link 𝓘(ℝ, F) F n, IsNear p ρ' ε' L' →
      ∃ (ψ : Fin n → ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (hpos : ∀ i t, 0 < deriv (ψ i) t)
        (hper : ∀ i t, ψ i (t + 2 * Real.pi) = ψ i t + 2 * Real.pi),
        IsNear (fun i x => p i (φ i x)) ρ ε (L'.reparam ψ hψ hpos hper) := by
  choose η hη hηp using fun i =>
    exists_forall_norm_sub_le_of_periodic (hp i) (hper i) (half_pos hε)
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_forall_le_of_finite η hη
  have hcρ : 0 < c * ρ / 2 := by positivity
  choose ψ hψ hψpos hψper hψφ using fun i =>
    exists_contDiff_near_of_rate hc (hlo i) (hhi i) (hφ i) (lt_min hcρ (half_pos hη₀))
  refine ⟨c * ρ / 2, hcρ, ε / 2, half_pos hε, fun L' hL' => ⟨ψ, hψ, hψpos, hψper, fun i t => ?_,
    fun i x w m hm hmono => ?_⟩⟩
  · have h1 := hL'.1 i (ψ i t)
    have h2 := hηp i (φ i t) (ψ i t) (((hψφ i t).trans (min_le_right _ _)).trans_lt
      ((half_lt_self hη₀).trans_le (hη₀le i)))
    rw [Link.reparam_apply]
    linarith [norm_sub_le_norm_sub_add_norm_sub (L' i (ψ i t)) (p i (ψ i t)) (p i (φ i t))]
  · have hC : 0 < C := by linarith [hlo i 0 1 zero_le_one, hhi i 0 1 zero_le_one]
    have hsm : StrictMono (φ i) := fun a b hab => by
      linarith [hlo i a b hab.le, mul_pos hc (sub_pos.2 hab)]
    have hcont : Continuous (φ i) :=
      (LipschitzWith.of_le_add_mul C.toNNReal fun a b => by
        rw [Real.coe_toNNReal C hC.le, Real.dist_eq]
        rcases le_total a b with hab | hab
        · linarith [hsm.monotone hab, mul_nonneg hC.le (abs_nonneg (a - b))]
        · linarith [hhi i b a hab,
            mul_le_mul_of_nonneg_left (le_abs_self (a - b)) hC.le]).continuous
    have hnear := abs_le.1 ((hψφ i x).trans (min_le_left _ _))
    have hadv := hL'.2 i (ψ i x) w (m / C) (div_pos hm hC)
      ((monoRate_of_comp hC hm hcont hsm (hhi i) (by linarith) hmono).mono
        (by linarith [hlo i (x - ρ) x (by linarith)]) (by linarith [hlo i x (x + ρ) (by linarith)]))
    have hd : HasDerivAt (fun t => L' i (ψ i t)) (deriv (ψ i) x • deriv (L' i) (ψ i x)) x :=
      (((L'.contDiff i).differentiable (by simp) _).hasDerivAt).scomp x
        (((hψ i).differentiable (by simp) x).hasDerivAt)
    show 0 < ⟪deriv (fun t => L' i (ψ i t)) x, w⟫_ℝ
    rw [hd.deriv, real_inner_smul_left]
    exact mul_pos (hψpos i x) hadv

end FarFloer.HaydenSundberg

end
