import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Sections of open sets with highly connected slices

An open subset `G` of `S × A`, for a finite-dimensional normed space `A`, over whose points every
map from the boundary of a cube of dimension at most `l` into the slice extends over the cube,
admits extensions over every cube of dimension at most `l` in `S` of values given on its boundary.

## Main definitions

* `CobordismLow.CubeExtends`: values on the boundary of a cube over `S` extend within `G`.

## Main results

* `CobordismLow.cubeExtends_of_const`: it suffices that this holds over constant cubes.
-/

open Set Filter
open scoped Topology unitInterval

namespace CobordismLow

variable {S A : Type*} [TopologicalSpace S] [TopologicalSpace A]

/-- Every continuous choice on the boundary of a cube in `S` of points of `A` that lie in `G`
extends over the cube. -/
def CubeExtends (G : Set (S × A)) {N : Type*} (c : C(I^N, S)) : Prop :=
  ∀ g : (I^N) → A, ContinuousOn g (Cube.boundary N) → (∀ u ∈ Cube.boundary N, (c u, g u) ∈ G) →
    ∃ h : C(I^N, A), EqOn h g (Cube.boundary N) ∧ ∀ u, (c u, h u) ∈ G

/-- The boundary of a finite cube is closed. -/
theorem isClosed_cubeBoundary (N : Type*) [Finite N] : IsClosed (Cube.boundary N) := by
  have : Cube.boundary N = ⋃ i, {y : I^N | y i = 0} ∪ {y | y i = 1} := by
    ext y
    simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

end CobordismLow

namespace CobordismLow

variable {S : Type*} [TopologicalSpace S] {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {G : Set (S × A)} {N : Type} [DecidableEq N]

/-- The point of the cube with coordinate `t`, projected to the interval, at `i`. -/
private noncomputable def slicePoint (i : N) : C(ℝ × (I^{j // j ≠ i}), I^N) :=
  (ContinuousMap.mk _ (Cube.insertAt i).continuous).comp
    ((ContinuousMap.mk _ (continuous_projIcc (h := zero_le_one' ℝ))).prodMap (ContinuousMap.id _))

private theorem slicePoint_split (i : N) (v : I^N) :
    slicePoint i ((v i : ℝ), ((Cube.splitAt i) v).2) = v := by
  simp only [slicePoint, ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
    ContinuousMap.coe_mk, ContinuousMap.id_apply, projIcc_val, Prod.map_apply]
  exact (Cube.splitAt i).symm_apply_apply v

private theorem slicePoint_apply_self (i : N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (u : I^{j // j ≠ i}) : slicePoint i (t, u) i = ⟨t, ht⟩ := by
  simp [slicePoint, projIcc_of_mem _ ht]

private theorem slicePoint_apply_ne (i : N) (t : ℝ) (u : I^{j // j ≠ i}) {j : N} (h : j ≠ i) :
    slicePoint i (t, u) j = u ⟨j, h⟩ := by
  simp [slicePoint, h]

private theorem mem_boundary_iff (i : N) (v : I^N) : v ∈ Cube.boundary N ↔
    v i = 0 ∨ v i = 1 ∨ ((Cube.splitAt i) v).2 ∈ Cube.boundary {j // j ≠ i} := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst h; exact hj.imp id Or.inl
    · exact Or.inr (Or.inr ⟨⟨j, h⟩, hj⟩)
  · rintro (h | h | ⟨j, hj⟩)
    exacts [⟨i, Or.inl h⟩, ⟨i, Or.inr h⟩, ⟨j.1, hj⟩]

private theorem slicePoint_mem_boundary (i : N) (t : ℝ) {u : I^{j // j ≠ i}}
    (hu : u ∈ Cube.boundary {j // j ≠ i}) : slicePoint i (t, u) ∈ Cube.boundary N :=
  Cube.insertAt_boundary i (Or.inr hu)

/-- A filler between two levels: values in `G` that agree with `φ` on the sides. -/
private def IsFill (G : Set (S × A)) (c : C(I^N, S)) (φ : C(I^N, A)) (i : N) (a b : ℝ)
    (F : C(ℝ × (I^{j // j ≠ i}), A)) : Prop :=
  ∀ t ∈ Icc a b, ∀ u, (c (slicePoint i (t, u)), F (t, u)) ∈ G ∧
    (u ∈ Cube.boundary _ → F (t, u) = φ (slicePoint i (t, u)))

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- A level near which a continuous choice stays in `G`. -/
private theorem eventually_forall_mem (hG : IsOpen G) {U : Type} [TopologicalSpace U]
    [CompactSpace U] {f : ℝ × U → S × A} (hf : Continuous f) {t : ℝ} (h : ∀ u, f (t, u) ∈ G) :
    ∀ᶠ t' in 𝓝 t, ∀ u, f (t', u) ∈ G := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun t' u => f (t', u) ∈ G) fun u _ => (hG.preimage hf).eventually_mem (h u)
  exact this.mono fun t' ht' u => ht' u trivial

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- Two fillers over adjacent levels join, given extensions over the cube spanned by their
common level. -/
private theorem IsFill.join [Finite N] (hG : IsOpen G) {c : C(I^N, S)} {φ : C(I^N, A)} {i : N}
    {a t₀ t₁ : ℝ} (hat : a ≤ t₀) (ht : t₀ < t₁) {F F' : C(ℝ × (I^{j // j ≠ i}), A)}
    (hF : IsFill G c φ i a t₀ F) (hF' : IsFill G c φ i t₀ t₁ F')
    (hext : CubeExtends G
      (c.comp ((slicePoint i).comp (.prodMk (.const _ t₀)
        ((ContinuousMap.mk _ continuous_snd).comp ⟨_, (Cube.splitAt i).continuous⟩))))) :
    ∃ K, IsFill G c φ i a t₁ K ∧ (∀ u, K (a, u) = F (a, u)) ∧
      ∀ u, K (t₁, u) = F' (t₁, u) := by
  classical
  -- a path between the two fillers at their common level
  let p : (I^N) → I^{j // j ≠ i} := fun v => ((Cube.splitAt i) v).2
  have hp : Continuous p := continuous_snd.comp (Cube.splitAt i).continuous
  let g : (I^N) → A := fun v =>
    if p v ∈ Cube.boundary _ then φ (slicePoint i (t₀, p v))
    else if v i = 0 then F (t₀, p v) else F' (t₀, p v)
  have h0 : ∀ v : I^N, v i = 0 → g v = F (t₀, p v) := fun v hv => by
    by_cases hb : p v ∈ Cube.boundary _
    · simp only [g, hb, if_true]
      exact ((hF t₀ (right_mem_Icc.2 hat) _).2 hb).symm
    · simp [g, hb, hv]
  have h1 : ∀ v : I^N, v i = 1 → g v = F' (t₀, p v) := fun v hv => by
    by_cases hb : p v ∈ Cube.boundary _
    · simp only [g, hb, if_true]
      exact ((hF' t₀ (left_mem_Icc.2 ht.le) _).2 hb).symm
    · simp [g, hb, hv]
  have hs : ∀ v : I^N, p v ∈ Cube.boundary _ → g v = φ (slicePoint i (t₀, p v)) :=
    fun v hv => if_pos hv
  have hgc : ContinuousOn g (Cube.boundary N) := by
    have e : Cube.boundary N =
        {v | v i = 0} ∪ ({v | v i = 1} ∪ p ⁻¹' Cube.boundary _) :=
      Set.ext (mem_boundary_iff i)
    rw [e]
    have c0 : IsClosed {v : I^N | v i = 0} := isClosed_eq (continuous_apply i) continuous_const
    have c1 : IsClosed {v : I^N | v i = 1} := isClosed_eq (continuous_apply i) continuous_const
    have cs : IsClosed (p ⁻¹' Cube.boundary _) := (isClosed_cubeBoundary _).preimage hp
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ c1 cs) c0
      (c1.union cs)
    · exact (F.continuous.comp (continuous_const.prodMk hp)).continuousOn.congr h0
    · exact (F'.continuous.comp (continuous_const.prodMk hp)).continuousOn.congr h1
    · exact (φ.continuous.comp ((slicePoint i).continuous.comp
        (continuous_const.prodMk hp))).continuousOn.congr hs
  obtain ⟨H, hHg, hHG⟩ := hext g hgc fun v hv => by
    show (c (slicePoint i (t₀, p v)), g v) ∈ G
    rcases (mem_boundary_iff i v).1 hv with h | h | h
    · rw [h0 v h]; exact (hF t₀ (right_mem_Icc.2 hat) _).1
    · rw [h1 v h]; exact (hF' t₀ (left_mem_Icc.2 ht.le) _).1
    · rw [hs v h, ← (hF t₀ (right_mem_Icc.2 hat) _).2 h]
      exact (hF t₀ (right_mem_Icc.2 hat) _).1
  -- the path corrected to the levels near the common one
  let M : C(ℝ × ℝ × (I^{j // j ≠ i}), A) :=
    ⟨fun z => H (slicePoint i (z.2.1, z.2.2)) + (F' (z.1, z.2.2) - F' (t₀, z.2.2)),
      by fun_prop⟩
  have hM : ∀ᶠ t in 𝓝 t₀, ∀ z : I × (I^{j // j ≠ i}),
      (c (slicePoint i (t, z.2)), M (t, (z.1 : ℝ), z.2)) ∈ G :=
    eventually_forall_mem hG (f := fun z : ℝ × (I × (I^{j // j ≠ i})) =>
      (c (slicePoint i (z.1, z.2.2)), M (z.1, (z.2.1 : ℝ), z.2.2))) (by fun_prop) fun z => by
      have h := hHG (slicePoint i ((z.1 : ℝ), z.2))
      have e : p (slicePoint i ((z.1 : ℝ), z.2)) = z.2 :=
        funext fun j => slicePoint_apply_ne i _ _ j.2
      simp only [ContinuousMap.comp_apply] at h
      simp only [M, ContinuousMap.coe_mk, sub_self, add_zero]
      convert h using 3
      exact congrArg (fun u => slicePoint i (t₀, u)) e.symm
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hM
  obtain ⟨ε, hε, hεη, hεt⟩ : ∃ ε, 0 < ε ∧ ε < η ∧ t₀ + ε < t₁ :=
    ⟨min η (t₁ - t₀) / 2, half_pos (lt_min hη (sub_pos.2 ht)),
      by linarith [min_le_left η (t₁ - t₀)], by linarith [min_le_right η (t₁ - t₀)]⟩
  let mid : ℝ × (I^{j // j ≠ i}) → A := fun z => M (z.1, (z.1 - t₀) / ε, z.2)
  have hmid0 : ∀ u, mid (t₀, u) = F (t₀, u) := fun u => by
    have e : p (slicePoint i ((0 : ℝ), u)) = u :=
      funext fun j => slicePoint_apply_ne i _ _ j.2
    have hz : slicePoint i ((0 : ℝ), u) i = 0 :=
      slicePoint_apply_self i (left_mem_Icc.2 zero_le_one) u
    simp only [mid, M, ContinuousMap.coe_mk, sub_self, zero_div, add_zero]
    rw [hHg ((mem_boundary_iff i _).2 (Or.inl hz)), h0 _ hz, e]
  have hmid1 : ∀ u, mid (t₀ + ε, u) = F' (t₀ + ε, u) := fun u => by
    have e : p (slicePoint i ((1 : ℝ), u)) = u :=
      funext fun j => slicePoint_apply_ne i _ _ j.2
    have hz : slicePoint i ((1 : ℝ), u) i = 1 :=
      slicePoint_apply_self i (right_mem_Icc.2 zero_le_one) u
    simp only [mid, M, ContinuousMap.coe_mk, add_sub_cancel_left, div_self hε.ne']
    rw [hHg ((mem_boundary_iff i _).2 (Or.inr (Or.inl hz))), h1 _ hz, e]
    abel
  let K : C(ℝ × (I^{j // j ≠ i}), A) :=
    ⟨fun z => if z.1 ≤ t₀ then F z else if z.1 ≤ t₀ + ε then mid z else F' z, by
      refine Continuous.if_le F.continuous (Continuous.if_le (by fun_prop) F'.continuous
        continuous_fst continuous_const ?_) continuous_fst continuous_const ?_
      · rintro ⟨t, u⟩ (rfl : t = _)
        exact hmid1 u
      · rintro ⟨t, u⟩ (rfl : t = _)
        rw [if_pos (by simp [hε.le]), hmid0]⟩
  refine ⟨K, fun t htI u => ?_, fun u => by simp [K, hat], fun u => by
    simp [K, ht.not_ge, hεt.not_ge]⟩
  simp only [K, ContinuousMap.coe_mk]
  split_ifs with h₀ h₁
  · exact hF t ⟨htI.1, h₀⟩ u
  · have hτ : (t - t₀) / ε ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hε.le, (div_le_one hε).2 (by linarith)⟩
    refine ⟨hball (show dist t t₀ < η from ?_) (⟨_, hτ⟩, u), fun hu => ?_⟩
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · have e : p (slicePoint i ((t - t₀) / ε, u)) = u :=
        funext fun j => slicePoint_apply_ne i _ _ j.2
      have hb := slicePoint_mem_boundary i ((t - t₀) / ε) hu
      simp only [mid, M, ContinuousMap.coe_mk]
      rw [hHg hb, hs _ (by rwa [e]), e, (hF' t₀ (left_mem_Icc.2 ht.le) u).2 hu,
        (hF' t ⟨by linarith, htI.2⟩ u).2 hu]
      abel
  · exact hF' t ⟨by linarith, htI.2⟩ u

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- An extension over the slice at a level gives values in `G` near that level that agree with
`φ` on the sides. -/
private theorem exists_fill_near [Finite N] (hG : IsOpen G) {c : C(I^N, S)} {φ : C(I^N, A)}
    (hφG : ∀ v ∈ Cube.boundary N, (c v, φ v) ∈ G) {i : N} (t : ℝ)
    (hslice : CubeExtends G
      (c.comp ((slicePoint i).comp (.prodMk (.const _ t) (.id (I^{j // j ≠ i})))))) :
    ∃ F : C(ℝ × (I^{j // j ≠ i}), A), ∀ᶠ t' in 𝓝 t, ∀ u,
      (c (slicePoint i (t', u)), F (t', u)) ∈ G ∧
      (u ∈ Cube.boundary _ → F (t', u) = φ (slicePoint i (t', u))) := by
  obtain ⟨f, hf, hfG⟩ := hslice (fun u => φ (slicePoint i (t, u)))
    (φ.continuous.comp ((slicePoint i).continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn
    fun u hu => hφG _ (slicePoint_mem_boundary i t hu)
  refine ⟨⟨fun z => f z.2 + (φ (slicePoint i z) - φ (slicePoint i (t, z.2))), by fun_prop⟩, ?_⟩
  filter_upwards [eventually_forall_mem hG (f := fun z => (c (slicePoint i z),
    f z.2 + (φ (slicePoint i z) - φ (slicePoint i (t, z.2))))) (by fun_prop) (t := t)
    fun u => by simpa using hfG u] with t' ht' u
  refine ⟨ht' u, fun hu => ?_⟩
  simp only [ContinuousMap.coe_mk, hf hu]
  abel

omit [NormedSpace ℝ A] [FiniteDimensional ℝ A] in
/-- Values near all levels and extensions over the cubes spanned by single levels give a filler
over all levels with the given values at both ends. -/
private theorem exists_fill [Finite N] (hG : IsOpen G) {c : C(I^N, S)} {φ : C(I^N, A)}
    (hφG : ∀ v ∈ Cube.boundary N, (c v, φ v) ∈ G) {i : N}
    (hlocal : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∃ F : C(ℝ × (I^{j // j ≠ i}), A),
      ∀ᶠ t' in 𝓝 t, ∀ u, (c (slicePoint i (t', u)), F (t', u)) ∈ G ∧
        (u ∈ Cube.boundary _ → F (t', u) = φ (slicePoint i (t', u))))
    (hjunction : ∀ t₀ : ℝ, CubeExtends G (c.comp ((slicePoint i).comp
      (.prodMk (.const _ t₀)
        ((ContinuousMap.mk _ continuous_snd).comp ⟨_, (Cube.splitAt i).continuous⟩))))) :
    ∃ K, IsFill G c φ i 0 1 K ∧ (∀ u, K (0, u) = φ (slicePoint i (0, u))) ∧
      ∀ u, K (1, u) = φ (slicePoint i (1, u)) := by
  choose! F hF using hlocal
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (s := Icc (0 : ℝ) 1) (c := fun t : Icc (0 : ℝ) 1 => interior {t' | ∀ u,
      (c (slicePoint i (t', u)), F t.1 (t', u)) ∈ G ∧
        (u ∈ Cube.boundary _ → F t.1 (t', u) = φ (slicePoint i (t', u)))})
    isCompact_Icc (fun _ => isOpen_interior)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hF t ht)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0 : ℝ) < n := (one_div_pos.2 hδ).trans hn
  have hnδ : (1 : ℝ) / n < δ := (one_div_lt hn0 hδ).2 hn
  -- fillers from the bottom face upwards
  have hup : ∀ a : ℕ, a ≤ n → ∃ K : C(ℝ × (I^{j // j ≠ i}), A),
      IsFill G c φ i 0 (a / n) K ∧ ∀ u, K (0, u) = φ (slicePoint i (0, u)) := by
    intro a
    induction a with
    | zero =>
      refine fun _ => ⟨φ.comp (slicePoint i), fun t ht u => ⟨?_, fun _ => rfl⟩, fun _ => rfl⟩
      obtain rfl : t = 0 := le_antisymm (by simpa using ht.2) ht.1
      exact hφG _ ⟨i, Or.inl (slicePoint_apply_self i (left_mem_Icc.2 zero_le_one) u)⟩
    | succ a iha =>
      intro han
      obtain ⟨K, hK, hK0⟩ := iha (by omega)
      have hlt : (a : ℝ) / n < ((a + 1 : ℕ) : ℝ) / n := by
        gcongr; exact_mod_cast a.lt_succ_self
      have hIcc : (a : ℝ) / n ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn0).2 (by exact_mod_cast (Nat.le_succ a).trans han)⟩
      obtain ⟨t, ht⟩ := hleb _ hIcc
      obtain ⟨K', hK', hK'0, -⟩ := hK.join hG hIcc.1 hlt (F' := F t.1)
        (fun t' ht' => interior_subset (s := {t'' | ∀ u,
          (c (slicePoint i (t'', u)), F t.1 (t'', u)) ∈ G ∧
            (u ∈ Cube.boundary _ → F t.1 (t'', u) = φ (slicePoint i (t'', u)))}) (ht (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have := ht'.2
          push_cast [add_div] at this
          constructor <;> linarith [ht'.1])))
        (hjunction _)
      exact ⟨K', hK', fun u => (hK'0 u).trans (hK0 u)⟩
  obtain ⟨K, hK, hK0⟩ := hup n le_rfl
  rw [div_self hn0.ne'] at hK
  -- join with the given values near the top face
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_forall_mem hG
    (f := fun z => (c (slicePoint i z), φ (slicePoint i z))) (by fun_prop) (t := (1 : ℝ))
    fun u => hφG _ ⟨i, Or.inr (slicePoint_apply_self i (right_mem_Icc.2 zero_le_one) u)⟩)
  obtain ⟨ε, hε, hεη, hε1⟩ : ∃ ε, 0 < ε ∧ ε < η ∧ ε < 1 :=
    ⟨min η 1 / 2, half_pos (lt_min hη one_pos), by linarith [min_le_left η 1],
      by linarith [min_le_right η 1]⟩
  obtain ⟨K', hK', hK'0, hK'1⟩ := IsFill.join hG (a := 0) (t₀ := 1 - ε) (t₁ := 1)
    (by linarith) (by linarith) (F' := φ.comp (slicePoint i))
    (fun t ht => hK t ⟨ht.1, ht.2.trans (by linarith)⟩)
    (fun t ht u => ⟨hball (show dist t 1 < η from by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]) u, fun _ => rfl⟩)
    (hjunction _)
  exact ⟨K', hK', fun u => (hK'0 u).trans (hK0 u), hK'1⟩

omit [DecidableEq N] in
/-- Extensions over constant cubes give extensions over all cubes: the cube is sliced along a
coordinate the map depends on, slices are extended, and neighbouring extensions are joined by
extending over the cube spanned by their common slice. -/
theorem cubeExtends_of_const [Fintype N] (hG : IsOpen G) {l : ℕ}
    (hconst : ∀ (s : S) (N : Type) [Fintype N], Fintype.card N ≤ l →
      CubeExtends G (ContinuousMap.const (I^N) s))
    (hN : Fintype.card N ≤ l) (c : C(I^N, S)) : CubeExtends G c := by
  classical
  suffices key : ∀ (m : ℕ) (N : Type) [Fintype N] (c : C(I^N, S)) (D : Finset N),
      Fintype.card N ≤ l → D.card ≤ m → (∀ u v : I^N, EqOn u v D → c u = c v) →
      CubeExtends G c from
    key _ N c Finset.univ hN le_rfl fun u v h => congrArg c (funext fun j => h (by simp))
  intro m
  induction m with
  | zero =>
    intro N _ c D hN hD hc
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hD)] at hc
    have : c = ContinuousMap.const _ (c 0) := ContinuousMap.ext fun u => hc u 0 (by simp)
    rw [this]
    exact hconst _ N hN
  | succ m ih =>
    intro N _ c D hN hD hc
    rcases D.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ih N c ∅ hN (by simp) hc
    intro g hg hgG
    obtain ⟨φ, hφ⟩ := ContinuousMap.exists_restrict_eq (isClosed_cubeBoundary N)
      ⟨(Cube.boundary N).domRestrict g, hg.domRestrict⟩
    replace hφ : EqOn φ g (Cube.boundary N) := fun v hv => congrArg (fun f => f.1 ⟨v, hv⟩) hφ
    have hφG : ∀ v ∈ Cube.boundary N, (c v, φ v) ∈ G := fun v hv => by
      rw [hφ hv]; exact hgG v hv
    have hDe : (D.erase i).card ≤ m := by rw [Finset.card_erase_of_mem hi]; omega
    -- extensions over the cubes spanned by single slices
    have hjunction : ∀ t₀ : ℝ, CubeExtends G (c.comp ((slicePoint i).comp
        (.prodMk (.const _ t₀)
          ((ContinuousMap.mk _ continuous_snd).comp ⟨_, (Cube.splitAt i).continuous⟩)))) := by
      refine fun t₀ => ih N _ (D.erase i) hN hDe fun u v huv => hc _ _ fun j hj => ?_
      by_cases h : j = i
      · subst h; simp [slicePoint]
      · simpa [slicePoint, h] using huv (Finset.mem_erase.2 ⟨h, hj⟩)
    have hlocal : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∃ F : C(ℝ × (I^{j // j ≠ i}), A),
        ∀ᶠ t' in 𝓝 t, ∀ u, (c (slicePoint i (t', u)), F (t', u)) ∈ G ∧
          (u ∈ Cube.boundary _ → F (t', u) = φ (slicePoint i (t', u))) :=
      fun t _ => exists_fill_near hG hφG t <|
        ih _ _ (D.subtype (· ≠ i)) ((Fintype.card_subtype_le _).trans hN)
          (by rw [Finset.card_subtype, Finset.filter_ne' D i]; exact hDe)
          fun u v huv => hc _ _ fun j hj => by
            by_cases h : j = i
            · subst h; simp [slicePoint]
            · simpa [slicePoint, h] using huv (x := ⟨j, h⟩) (by simpa using hj)
    obtain ⟨K', hK', hK'0, hK'1⟩ := exists_fill hG hφG hlocal hjunction
    refine ⟨K'.comp ⟨fun v => ((v i : ℝ), ((Cube.splitAt i) v).2), by fun_prop⟩,
      fun v hv => ?_, fun v => ?_⟩
    · rw [← hφ hv]
      have e := slicePoint_split i v
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rcases (mem_boundary_iff i v).1 hv with h | h | h
      · rw [h] at e ⊢
        rw [Icc.coe_zero, hK'0]
        exact congrArg φ e
      · rw [h] at e ⊢
        rw [Icc.coe_one, hK'1]
        exact congrArg φ e
      · exact ((hK' _ (v i).2 _).2 h).trans (congrArg φ e)
    · have := (hK' _ (v i).2 ((Cube.splitAt i) v).2).1
      rwa [slicePoint_split] at this

end CobordismLow
