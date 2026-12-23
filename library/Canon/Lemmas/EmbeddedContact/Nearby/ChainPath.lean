/-
Chains of regular linear equations on a punctured surface as paths with fixed limits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SlowPath

/-!
# Paths from chains of regular equations

A chain of regular linear equations on a punctured surface changes their limits at the punctures.
We replace it by a path of regular equations with fixed limits: the first equation is changed far
out, where it runs slowly through the loops of the chain.

## Main result

* `EmbeddedContact.IsRegularChain.exists_path`: the path.
-/

universe u

open FarFloer.Taubes Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {Y : v.Domain → ℂ}

section Segments

variable [T1Space v.Domain] {hY : IsSurfaceField v σ l Y} {θ : v.Domain → ℂ}
  {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {s : List ℝ}

/-- The equations of a chain. -/
private theorem IsRegularChain.exists_family (h : IsRegularChain hY θ S η B s B') :
    ∃ N : ℕ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ, (∀ z ∈ v.interior, N 0 z = B z) ∧
      (∀ j ≥ s.length, N j = B') ∧ ∀ (j : ℕ) (hj : j < s.reverse.length),
        s.reverse[j] ∈ Icc (0 : ℝ) 1 ∧
          IsRegularSegment hY θ (fun p => S p s.reverse[j]) η (N j) (N (j + 1)) := by
  induction s generalizing B' with
  | nil => exact ⟨fun _ => B', h, fun _ _ => rfl, fun j hj => absurd hj (by simp)⟩
  | cons r s ih =>
    obtain ⟨B'', h1, hr, h2⟩ := h
    obtain ⟨N, hN0, hN1, hN⟩ := ih h1
    refine ⟨fun j => if j ≤ s.length then N j else B', by simpa using hN0,
      fun j hj => if_neg (not_le.2 hj), fun j hj => ?_⟩
    simp only [List.reverse_cons]
    obtain hj' | rfl : j < s.length ∨ j = s.length := by
      rw [List.length_reverse, List.length_cons] at hj
      omega
    · have h3 : j < s.reverse.length := by simpa using hj'
      simp only [List.getElem_append_left h3, if_pos hj'.le, if_pos (Nat.succ_le_of_lt hj')]
      exact hN j h3
    · have h3 : (s.reverse ++ [r])[s.length]'(by simp) = r := by simp
      simp only [h3, le_refl, if_true, if_neg (Nat.not_succ_le_self s.length)]
      exact ⟨hr, hN1 _ le_rfl ▸ h2⟩

/-- The constant segments at the ends of a segment. -/
private theorem IsRegularSegment.const {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (h : IsRegularSegment hY θ A' η B B') (hη : 0 < η) :
    (HasEndLoops σ l A B → IsRegularSegment hY θ A η B B) ∧
      (HasEndLoops σ l A B' → IsRegularSegment hY θ A η B' B') := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  constructor <;> intro hA
  · refine ⟨⟨h.continuousOn.1, h.continuousOn.1⟩, ⟨C, fun z hz => ⟨(hC z hz).1, (hC z hz).1⟩⟩,
      fun t ht => ?_, fun p hp => (hA p hp η hη).mono fun z hz q => ⟨hz q, hz q⟩,
      fun z P hz => ⟨(h.norm_apply_le z P hz).1, (h.norm_apply_le z P hz).1⟩⟩
    exact (congrArg (IsRegularTerm hY θ) (funext fun z => by module)).mp
      (h.isRegularTerm 0 (left_mem_Icc.2 zero_le_one))
  · refine ⟨⟨h.continuousOn.2, h.continuousOn.2⟩, ⟨C, fun z hz => ⟨(hC z hz).2, (hC z hz).2⟩⟩,
      fun t ht => ?_, fun p hp => (hA p hp η hη).mono fun z hz q => ⟨hz q, hz q⟩,
      fun z P hz => ⟨(h.norm_apply_le z P hz).2, (h.norm_apply_le z P hz).2⟩⟩
    exact (congrArg (IsRegularTerm hY θ) (funext fun z => by module)).mp
      (h.isRegularTerm 1 (right_mem_Icc.2 zero_le_one))

/-- The equations of a chain, with constant segments at the ends. -/
private theorem IsRegularChain.exists_segments (h : IsRegularChain hY θ S η B s B') (hs : s ≠ [])
    (hη : 0 < η) (hB : HasEndLoops σ l (fun p => S p 0) B)
    (hB' : HasEndLoops σ l (fun p => S p 1) B') {L : List ℝ} (hL : L = 0 :: s.reverse ++ [1]) :
    ∃ N : ℕ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ, (∀ z ∈ v.interior, N 0 z = B z) ∧
      N L.length = B' ∧ ∀ (j : ℕ) (hj : j < L.length), L[j] ∈ Icc (0 : ℝ) 1 ∧
        IsRegularSegment hY θ (fun p => S p L[j]) η (N j) (N (j + 1)) := by
  obtain ⟨N, hN0, hN1, hN⟩ := h.exists_family
  have h0 : 0 < s.length := List.length_pos_of_ne_nil hs
  refine ⟨fun j => N (j - 1), hN0, hN1 _ (by simp [hL]), fun j hj => ?_⟩
  subst hL
  have h1 (k : ℕ) (hk : k < s.length) := hN k (by simpa using hk)
  obtain _ | j := j
  · refine ⟨left_mem_Icc.2 zero_le_one, ((h1 0 h0).2.const hη).1 (hB.congr fun p hp => ?_)⟩
    exact (eventually_mem_interior p).mono hN0
  obtain hj' | rfl : j < s.length ∨ j = s.length := by
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_reverse,
      List.length_nil] at hj
    omega
  · have h2 : (0 :: s.reverse ++ [1])[j + 1] = s.reverse[j]'(by simpa using hj') := by
      simp [List.getElem_append_left, hj']
    rw [h2]
    exact h1 j hj'
  · have h2 : (0 :: s.reverse ++ [1])[s.length + 1] = 1 := by simp
    rw [h2]
    refine ⟨right_mem_Icc.2 zero_le_one, ?_⟩
    have h3 := (h1 (s.length - 1) (by omega)).2.const (A := fun p => S p 1) hη
    rw [Nat.sub_add_cancel h0, hN1 _ le_rfl] at h3
    simp only [Nat.add_sub_cancel]
    rw [hN1 _ le_rfl, hN1 _ (Nat.le_succ _)]
    exact h3.2 hB'

end Segments

variable [CompactSpace v.Domain] [T2Space v.Domain] (hY : IsSurfaceField v σ l Y)

/-- **A chain of regular equations as a path with fixed limits.**  The path ends at the last
equation of the chain.  It begins with the first one, changed far out by the polygon `A` through the
loops of the chain, which is run through slowly. -/
theorem IsRegularChain.exists_path {θ : v.Domain → ℂ} (hθ : Continuous θ)
    (hθ' : tsupport θ ⊆ v.interior) {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} (hη : 0 < η)
    (hS : ∀ p ∈ v.punctures, ∀ s ∈ Icc (0 : ℝ) 1,
      Ends.IsSymmetricLoop (S p s) ∧ HasCylinderBound (S p s) (4 * η))
    {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {s : List ℝ} (h : IsRegularChain hY θ S η B s B')
    (hs : s ≠ []) (hB : HasEndLoops σ l (fun p => S p 0) B)
    (hB' : HasEndLoops σ l (fun p => S p 1) B') :
    let A (p : v.Domain) (x t : ℝ) : ℂ →L[ℝ] ℂ :=
      polygonPath ((0 :: s.reverse ++ [1]).map fun r => S p r t) x
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) →
      (∀ᶠ x in atTop, φ x = s.length + 1) → (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) →
      ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ D : ℝ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| < δ →
          ∀ z ∈ v.interior, ‖D x z - D y z‖ ≤ ε) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, IsBoundedTerm v (D x) ∧ IsRegularTerm hY θ (D x) ∧
          (∀ z ∈ v.interior, ∀ P, ‖D x z (0, P)‖ ≤ 1 / 4 * ‖P‖) ∧
          HasEndLoops σ l (fun p => S p 1) (D x)) ∧
        (∀ z ∈ v.interior, D 1 z = B' z ∧ ((∀ p ∈ v.punctures, z ∈ (chartAt ℂ p).source →
          (σ p : ℤ) * (endCoordinate v p (σ p) z).re ≤ R) → D 0 z = B z)) ∧
        ∀ p ∈ v.punctures, ∀ z ∈ v.interior, z ∈ (chartAt ℂ p).source →
          R < (σ p : ℤ) * (endCoordinate v p (σ p) z).re → ∀ q,
            endTurn v p (σ p) (l p) z * D 0 z q =
              endTurn v p (σ p) (l p) z * B z q + A p 0 (endCoordinate v p (σ p) z).im q.1 -
                A p (φ ((σ p : ℤ) * (endCoordinate v p (σ p) z).re - R))
                  (endCoordinate v p (σ p) z).im q.1 := by
  intro A
  obtain ⟨L, hL⟩ : ∃ L, L = 0 :: s.reverse ++ [1] := ⟨_, rfl⟩
  obtain ⟨N, hN0, hN1, hN⟩ := h.exists_segments hs hη hB hB' hL
  obtain ⟨m, hm⟩ : ∃ m, m = s.length + 1 := ⟨_, rfl⟩
  have hLm : L.length = m + 1 := by simp [hL, hm]
  obtain ⟨H, hH⟩ := exists_isHeight v σ fun p => (σ p : ℤ)
  -- the potentials
  have h1 (r : ℝ) : ∃ T, r ∈ Icc (0 : ℝ) 1 → IsSurfacePotential v σ l T (fun p => S p r) ∧
      ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
        endTurn v p (σ p) (l p) z • T z = S p r (endCoordinate v p (σ p) z).im := by
    by_cases hr : r ∈ Icc (0 : ℝ) 1
    · obtain ⟨T, hT⟩ := exists_isSurfacePotential σ l fun p hp => (hS p hp r hr).1
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose T hT using h1
  have hLI {r : ℝ} (hr : r ∈ L) : r ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact (hN j hj).1
  obtain ⟨P, hP⟩ : ∃ P : ℝ → v.Domain → ℂ →L[ℝ] ℂ, P = polygonPath (L.map T) := ⟨_, rfl⟩
  have hPj (j : ℕ) (hj : j < L.length) : P j = T L[j] := by
    rw [hP, polygonPath_natCast (by simpa using hj), List.getElem_map]
  have hPA (c : ℂ) (z : v.Domain) (y : ℝ) :
      c • P y z = polygonPath (L.map fun r => c • T r z) y := by
    have h1 := map_polygonPath (c • LinearMap.proj z : (v.Domain → ℂ →L[ℝ] ℂ) →ₗ[ℝ] ℂ →L[ℝ] ℂ)
      (L.map T) y
    rw [List.map_map, ← hP] at h1
    exact h1
  have hPz (z : v.Domain) (y : ℝ) : P y z = polygonPath (L.map fun r => T r z) y := by
    simpa using hPA 1 z y
  have hPm : P (m + 1 : ℕ) = P m := by
    have h1 : L.map T ≠ [] := by simp [hL]
    rw [hP, polygonPath_of_le h1 (by simp [hLm]), polygonPath_of_le h1 (by simp [hLm])]
  have hA0 (p : v.Domain) (t : ℝ) : A p 0 t = S p 0 t := polygonPath_of_nonpos _ _ le_rfl
  have hA1 (p : v.Domain) (t : ℝ) : A p m t = S p 1 t := by
    simp only [A]
    rw [polygonPath_natCast (by simp [hm]), List.getElem_map]
    simp [hm]
  -- the ends
  let Q (p z : v.Domain) : Prop := ∀ (j : ℕ) (hj : j < L.length),
    endTurn v p (σ p) (l p) z • T L[j] z = S p L[j] (endCoordinate v p (σ p) z).im ∧
    ∀ q, ‖endTurn v p (σ p) (l p) z * N j z q +
        S p L[j] (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖ ∧
      ‖endTurn v p (σ p) (l p) z * N (j + 1) z q +
        S p L[j] (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖
  have h2 (p : v.Domain) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, Q p z :=
    (eventually_all.2 fun j : Fin L.length => ((hT L[j] (hN j j.2).1).2 p hp).and
      ((hN j j.2).2.eventually_le p hp)).mono fun z hz j hj => hz ⟨j, hj⟩
  have h3 (p : v.Domain) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, ∀ y,
      endTurn v p (σ p) (l p) z • P y z = A p y (endCoordinate v p (σ p) z).im := by
    filter_upwards [h2 p hp] with z hz y
    simp only [A]
    rw [hPA, ← hL]
    congr 1
    refine List.map_congr_left fun r hr => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    exact (hz j hj).1
  obtain ⟨R₁, hR₁⟩ := hH.exists_forall_lt (P := fun z => ∃ p ∈ v.punctures, Q p z)
    fun p hp => (h2 p hp).mono fun z hz => ⟨p, hp, hz⟩
  have h4 (z : v.Domain) (hz : z ∈ v.interior) (hzR : R₁ < H z) (j : ℕ) (hj : j < L.length)
      (q : ℂ × ℂ × ℂ) :
      ‖N j z q + P j z q.1‖ ≤ η * ‖q‖ ∧ ‖N (j + 1) z q + P j z q.1‖ ≤ η * ‖q‖ := by
    obtain ⟨p, hp, h5⟩ := hR₁ z hz hzR
    obtain ⟨h6, h7⟩ := h5 j hj
    have h8 (w : ℂ) : ‖endTurn v p (σ p) (l p) z * w +
        S p L[j] (endCoordinate v p (σ p) z).im q.1‖ = ‖w + P j z q.1‖ := by
      rw [hPj j hj, ← h6, smul_apply, smul_eq_mul, ← mul_add, norm_mul, norm_endTurn, one_mul]
    have h9 := h7 q
    simp only [h8] at h9
    exact h9
  have h5 (z : v.Domain) (hz : z ∈ v.interior) (hzR : R₁ < H z) :
      (∀ x y, ‖P x z - P y z‖ ≤ 2 * η * |x - y|) ∧
        ∀ j ≤ m + 1, ∀ q, ‖N j z q + P j z q.1‖ ≤ η * ‖q‖ := by
    refine ⟨fun x y => ?_, fun j hj q => ?_⟩
    · rw [hPz, hPz]
      refine norm_polygonPath_sub_le (by positivity) (fun j hj => ?_) x y
      rw [List.length_map] at hj
      rw [List.getElem_map, List.getElem_map, ← hPj j (by omega), ← hPj (j + 1) hj]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      have h6 := norm_sub_le_of_le (h4 z hz hzR j (by omega) (w, 0, 0)).2
        (h4 z hz hzR (j + 1) hj (w, 0, 0)).1
      have h7 : ‖(w, (0 : ℂ), (0 : ℂ))‖ = ‖w‖ := by simp
      rw [add_sub_add_left_eq_sub, h7] at h6
      rw [sub_apply]
      linarith
    · obtain rfl | hj := eq_or_lt_of_le hj
      · have h6 := (h4 z hz hzR m (by omega) q).2
        rwa [hPm]
      · exact (h4 z hz hzR j (by omega) q).1
  have h6 (j : ℕ) (hj : j ≤ m + 1) : IsBoundedTerm v (N j) ∧
      ∀ z ∈ v.interior, ∀ P, ‖N j z (0, P)‖ ≤ 1 / 4 * ‖P‖ := by
    obtain rfl | hj := eq_or_lt_of_le hj
    · have h7 := (hN m (by omega)).2
      exact ⟨⟨h7.continuousOn.2, h7.exists_norm_le.imp fun C hC z hz => (hC z hz).2⟩,
        fun z hz P => (h7.norm_apply_le z P hz).2⟩
    · have h7 := (hN j (by omega)).2
      exact ⟨⟨h7.continuousOn.1, h7.exists_norm_le.imp fun C hC z hz => (hC z hz).1⟩,
        fun z hz P => (h7.norm_apply_le z P hz).1⟩
  obtain ⟨b, hb, hNb, hPb⟩ : ∃ b ≥ 0, (∀ j ≤ m + 1, ∀ z ∈ v.interior, ‖N j z‖ ≤ b) ∧
      ∀ r ∈ L, ∀ z ∈ v.interior, ‖T r z‖ ≤ b := by
    have h7 : ∀ᶠ b : ℝ in atTop, ∀ j ∈ Finset.range (m + 2), ∀ z ∈ v.interior, ‖N j z‖ ≤ b :=
      (Finset.eventually_all _).2 fun j hj => by
        obtain ⟨C, hC⟩ := (h6 j (Finset.mem_range_succ_iff.1 hj)).1.exists_norm_le
        exact (eventually_ge_atTop C).mono fun b hb z hz => (hC z hz).trans hb
    have h8 : ∀ᶠ b : ℝ in atTop, ∀ r ∈ L.toFinset, ∀ z ∈ v.interior, ‖T r z‖ ≤ b :=
      (Finset.eventually_all _).2 fun r hr => by
        obtain ⟨C, hC⟩ := (hT r (hLI (List.mem_toFinset.1 hr))).1.exists_norm_le
        exact (eventually_ge_atTop C).mono fun b hb z hz => (hC z).trans hb
    obtain ⟨b, hb, h7, h8⟩ := ((eventually_ge_atTop 0).and (h7.and h8)).exists
    exact ⟨b, hb, fun j hj => h7 j (Finset.mem_range_succ_iff.2 hj),
      fun r hr => h8 r (List.mem_toFinset.2 hr)⟩
  obtain ⟨C, hC, h7⟩ : ∃ C > 0, ∀ j ≤ m, ∀ t ∈ Icc (0 : ℝ) 1,
      HasTermBound hY θ (fun z => (1 - t) • N j z + t • N (j + 1) z) C := by
    have h7 : ∀ᶠ C : ℝ in atTop, ∀ j ∈ Finset.range (m + 1), ∀ t ∈ Icc (0 : ℝ) 1,
        HasTermBound hY θ (fun z => (1 - t) • N j z + t • N (j + 1) z) C :=
      (Finset.eventually_all _).2 fun j hj => by
        have hj := Finset.mem_range.1 hj
        obtain ⟨C, -, hC⟩ := exists_forall_hasTermBound hθ hθ' (h6 j hj.le).1 (h6 (j + 1) hj).1
          (hN j (by omega)).2.isRegularTerm
        exact (eventually_ge_atTop C).mono fun C' hC' t ht => (hC t ht).mono hC'
    obtain ⟨C, hC, h7⟩ := ((eventually_gt_atTop 0).and h7).exists
    exact ⟨C, hC, fun j hj => h7 j (Finset.mem_range_succ_iff.2 hj)⟩
  have h8 : IsRegularTerm hY θ (N (m + 1)) :=
    (congrArg (IsRegularTerm hY θ) (funext fun z => by module)).mp
      ((hN m (by omega)).2.isRegularTerm 1 (right_mem_Icc.2 zero_le_one))
  have hPc : ContinuousOn (fun x : ℝ × v.Domain => P x.1 x.2) (univ ×ˢ v.interior) := by
    rw [hP]
    refine continuousOn_polygonPath fun f hf => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact (hT r (hLI hr)).1.contMDiffOn.continuousOn
  have hPb' (x : ℝ) (z : v.Domain) (hz : z ∈ v.interior) : ‖P x z‖ ≤ b := by
    rw [hP]
    refine norm_polygonPath_le hb (fun f hf => ?_) x
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hf
    exact hPb r hr z hz
  have hPq (p z : v.Domain) (h : ∀ y, endTurn v p (σ p) (l p) z • P y z =
      A p y (endCoordinate v p (σ p) z).im) (y : ℝ) (w : ℂ) : endTurn v p (σ p) (l p) z * P y z w =
        A p y (endCoordinate v p (σ p) z).im w := DFunLike.congr_fun (h y) w
  have hA2 : HasEndLoops σ l (fun p => S p 1) fun z => -(P m z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
    intro p hp ε hε
    filter_upwards [h3 p hp] with z hz q
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', mul_neg]
    rw [hPq p z hz, hA1, neg_add_cancel, norm_zero]
    positivity
  have hA3 : HasEndLoops σ l (fun p => S p 1)
      fun z => N 0 z + (P 0 z - P m z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
    intro p hp ε hε
    filter_upwards [h3 p hp, hB p hp ε hε, eventually_mem_interior p] with z hz h9 h10 q
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      mul_add, mul_sub]
    rw [hPq p z hz, hPq p z hz, hA1, hA0, hN0 z h10, ← add_sub_assoc, sub_add_cancel]
    exact h9 q
  obtain ⟨c, hc, h9⟩ := exists_slow_path (hY := hY) hH hθ hθ' hη hb hC (m := m) (by omega) (B := N)
    (T := P) (S := fun i p => S p (L.getD i 0)) (A := fun p => S p 1)
    (fun j hj => ⟨(h6 j hj).1.continuousOn, fun z hz => ⟨hNb j hj z hz, (h6 j hj).2 z hz⟩⟩) h7 h8
    (fun i hi => by
      have h9 : i < L.length := by omega
      rw [List.getD_eq_getElem _ _ h9, hPj i h9]
      have h10 := hT L[i] (hN i h9).1
      exact ⟨h10.1, fun p hp => ⟨(hS p hp _ (hN i h9).1).2, h10.2 p hp⟩⟩)
    hPc hPb' h5 hA3 hA2 (by rwa [← hLm, hN1])
  refine ⟨c, hc, fun φ hφ hφ0 hφm hφc => ?_⟩
  obtain ⟨R₀, hR₀⟩ := h9 φ hφ hφ0 (by simpa [hm] using hφm) hφc
  -- the heights and the coordinates of the ends
  have h10 (p : v.Domain) (hp : p ∈ v.punctures) :=
    exists_endMap (σ p) ((hH.eventually_eq p hp).and (h3 p hp))
  choose! R₂ hR₂ using h10
  obtain ⟨R₃, hR₃⟩ := (v.punctures.image R₂).exists_le
  obtain ⟨R₄, hR₄⟩ := hH.exists_forall_lt (P := fun z => ∃ p ∈ v.punctures,
    z ∈ (chartAt ℂ p).source ∧ H z = (σ p : ℤ) * (endCoordinate v p (σ p) z).re) fun p hp => by
      filter_upwards [hH.eventually_eq p hp, nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds
        (mem_chart_source ℂ p))] with z h11 h12
      exact ⟨p, hp, h12, h11⟩
  refine ⟨max R₀ (max R₃ R₄), fun R hR => ?_⟩
  obtain ⟨hR1, hR3, hR4⟩ : R₀ ≤ R ∧ R₃ ≤ R ∧ R₄ ≤ R := by simpa [max_le_iff] using hR
  obtain ⟨D, hD0, hD1, hD, hD'⟩ := hR₀ R hR1
  refine ⟨D, fun ε hε => ?_, fun x _ => hD' x, fun z hz => ⟨by rw [hD1, ← hLm, hN1], fun h11 => ?_⟩,
    fun p hp z hz hzp hzR q => ?_⟩
  · obtain ⟨δ, hδ, h11⟩ := hD ε hε
    exact ⟨δ, hδ, fun x _ y _ => h11 x y⟩
  · have h12 : H z ≤ R := by
      by_contra h12
      obtain ⟨p, hp, hzp, h13⟩ := hR₄ z hz (hR4.trans_lt (not_le.1 h12))
      exact h12 (h13.trans_le (h11 p hp hzp))
    rw [hD0, hφ0 _ (sub_nonpos.2 h12), sub_self, hN0 z hz]
    simp
  · have h11 := (hR₂ p hp (endCoordinate v p (σ p) z)
      (((hR₃ _ (Finset.mem_image_of_mem _ hp)).trans hR3).trans_lt hzR)).2.2
    rw [endMap_endCoordinate (σ p) hzp fun h => hz (h ▸ hp)] at h11
    rw [hD0, h11.1, hN0 z hz, ← hPq p z h11.2, ← hPq p z h11.2]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    ring

end EmbeddedContact
