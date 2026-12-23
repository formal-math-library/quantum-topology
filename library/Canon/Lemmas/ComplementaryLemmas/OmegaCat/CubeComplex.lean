import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.CWComplex

/-!
# Cell complexes made of finitely many cubes

A Hausdorff space that is covered by finitely many cubes `[-1, 1]ⁿ`, whose open cubes are embedded
and disjoint and whose boundaries lie in cubes of lower dimension, is a CW complex.

## Main definitions

* `ComplementaryLemmas.coord`: the coordinates of a point of a cube.
* `ComplementaryLemmas.IsCubeComplex`: the conditions on the cubes.
* `ComplementaryLemmas.IsCubeComplex.cwComplex`: the CW complex.
-/

universe t

open Metric Set Topology

namespace ComplementaryLemmas

/-- The coordinate `i` of a point, moved to the interval `[-1, 1]`, and `0` if there is none. -/
noncomputable def coord {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then max (-1) (min (x ⟨i, h⟩) 1) else 0

/-- The coordinates are continuous. -/
theorem continuous_coord {n : ℕ} (i : ℕ) : Continuous fun x : Fin n → ℝ => coord x i := by
  unfold coord
  split_ifs
  · exact continuous_const.max ((continuous_apply _).min continuous_const)
  · exact continuous_const

/-- The coordinates lie in the interval `[-1, 1]`. -/
theorem abs_coord_le {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : |coord x i| ≤ 1 := by
  unfold coord
  split_ifs
  · exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · rw [abs_zero]
    exact zero_le_one

/-- The coordinates of a point of the closed cube. -/
theorem coord_of_mem {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1) (i : Fin n) :
    coord x i = x i := by
  have h := abs_le.1 ((pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hx) i)
  rw [coord, dif_pos i.2, min_eq_left h.2, max_eq_right h.1]

/-- An inner coordinate of a point of the open cube. -/
theorem abs_coord_lt {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ ball 0 1) (i : ℕ) : |coord x i| < 1 := by
  by_cases h : i < n
  · rw [coord_of_mem (ball_subset_closedBall hx) ⟨i, h⟩]
    exact (pi_norm_lt_iff zero_lt_one).1 (mem_ball_zero_iff.1 hx) ⟨i, h⟩
  · rw [coord, dif_neg h, abs_zero]
    exact zero_lt_one

/-- A boundary point of a cube has a coordinate `1` or `-1`. -/
theorem exists_abs_eq_one {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ sphere 0 1) : ∃ i, |x i| = 1 := by
  by_contra h
  push Not at h
  have hx' := mem_sphere_zero_iff_norm.1 hx
  refine absurd ((pi_norm_lt_iff zero_lt_one).2 fun i => ?_) hx'.not_lt
  exact lt_of_le_of_ne ((pi_norm_le_iff_of_nonneg zero_le_one).1 hx'.le i) (h i)

/-- The coordinates of a point of a face of a cube. -/
theorem coord_snoc {n : ℕ} (t : Fin n → ℝ) (r : ℝ) :
    (∀ i < n, coord (Fin.snoc t r : Fin (n + 1) → ℝ) i = coord t i) ∧
      coord (Fin.snoc t r : Fin (n + 1) → ℝ) n = max (-1) (min r 1) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [coord, coord, dif_pos (Nat.lt_succ_of_lt hi), dif_pos hi]
    exact congrArg (fun r => max (-1) (min r 1)) (Fin.snoc_castSucc (α := fun _ => ℝ) r t ⟨i, hi⟩)
  · rw [coord, dif_pos n.lt_succ_self]
    exact congrArg (fun r => max (-1) (min r 1)) (Fin.snoc_last (α := fun _ => ℝ) r t)

/-- The maps `q n e` of cubes `[-1, 1]ⁿ` to a space `X` cut it into finitely many cells: they are
continuous, every point lies in the image of exactly one open cube and of one point of it, and
boundary points lie in cubes of lower dimension. -/
structure IsCubeComplex {X : Type t} [TopologicalSpace X] {cell : ℕ → Type t}
    (q : ∀ n, cell n → (Fin n → ℝ) → X) : Prop where
  eventually_isEmpty : ∀ᶠ n in Filter.atTop, IsEmpty (cell n)
  finite (n : ℕ) : Finite (cell n)
  continuousOn (n : ℕ) (e : cell n) : ContinuousOn (q n e) (closedBall 0 1)
  eq_of_eq {n m : ℕ} (e : cell n) (e' : cell m) : ∀ s ∈ ball 0 1, ∀ t ∈ ball 0 1,
    q n e s = q m e' t → (⟨n, e, s⟩ : Σ n, cell n × (Fin n → ℝ)) = ⟨m, e', t⟩
  boundary (n : ℕ) (e : cell n) : ∀ s ∈ sphere 0 1, ∃ m < n, ∃ e' : cell m,
    q n e s ∈ q m e' '' closedBall 0 1
  cover (x : X) : ∃ n, ∃ e : cell n, x ∈ q n e '' closedBall 0 1

namespace IsCubeComplex

variable {X : Type t} [TopologicalSpace X] {cell : ℕ → Type t} {q : ∀ n, cell n → (Fin n → ℝ) → X}
  (h : IsCubeComplex q)

include h

/-- A point of a closed cube lies in an open cube, of lower dimension if it is a boundary point. -/
theorem exists_open (n : ℕ) (e : cell n) {s : Fin n → ℝ} (hs : s ∈ closedBall 0 1) :
    ∃ m ≤ n, ∃ e' : cell m, q n e s ∈ q m e' '' ball 0 1 ∧ (s ∈ sphere 0 1 → m < n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain hs' | hs' := (mem_closedBall.1 hs).lt_or_eq
    · exact ⟨n, le_rfl, e, ⟨s, hs', rfl⟩, fun h' => absurd (mem_sphere.1 h') hs'.ne⟩
    · obtain ⟨m, hm, e', t, ht, hq⟩ := h.boundary n e s hs'
      obtain ⟨k, hk, e'', hq', -⟩ := ih m hm e' ht
      exact ⟨k, hk.trans hm.le, e'', hq ▸ hq', fun _ => hk.trans_lt hm⟩

/-- A boundary point of a cube is no interior point of it. -/
theorem mem_ball (n : ℕ) (e : cell n) : ∀ s ∈ ball 0 1, ∀ t ∈ closedBall 0 1,
    q n e s = q n e t → t ∈ ball 0 1 := fun s hs t ht hst => by
  by_contra ht'
  obtain ⟨m, -, e', ⟨t', ht₁, ht₂⟩, hm⟩ := h.exists_open n e ht
  have := congrArg Sigma.fst (h.eq_of_eq e e' s hs t' ht₁ (hst.trans ht₂.symm))
  exact (hm ((mem_closedBall.1 ht).antisymm (not_lt.1 ht'))).ne' this

/-- A cube is embedded inside. -/
theorem injOn (n : ℕ) (e : cell n) : InjOn (q n e) (ball 0 1) := fun s hs t ht hst =>
  (Prod.mk.inj (eq_of_heq (Sigma.mk.inj (h.eq_of_eq e e s hs t ht hst)).2)).2

/-- The CW complex with given cubes as cells. -/
@[instance_reducible]
noncomputable def cwComplex [T2Space X] : CWComplex (univ : Set X) :=
  CWComplex.mkFinite univ cell
    (fun n e => (h.injOn n e).bijOn_image.toPartialEquiv (q n e) (ball 0 1) (q n e '' ball 0 1))
    h.eventually_isEmpty h.finite (fun _ _ => rfl) h.continuousOn
    (fun n e => StatementNotions.KhovanovFlow.continuousOn_invFunOn (isCompact_closedBall 0 1)
      ball_subset_closedBall (h.continuousOn n e) (h.injOn n e) (h.mem_ball n e))
    (by
      rintro ⟨n, e⟩ - ⟨m, e'⟩ - hne
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
      refine hne ?_
      have := h.eq_of_eq e e' s hs t ht hst.symm
      exact congrArg (fun a : Σ n, cell n × (Fin n → ℝ) => (⟨a.1, a.2.1⟩ : Σ n, cell n)) this)
    (fun n e s hs => by
      obtain ⟨m, hm, e', hq⟩ := h.boundary n e s hs
      exact mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨e', hq⟩⟩)
    (eq_univ_of_forall fun x => by
      obtain ⟨n, e, hq⟩ := h.cover x
      exact mem_iUnion₂.2 ⟨n, e, hq⟩)

/-- The cells of the CW complex. -/
theorem cwComplex_cell [T2Space X] (n : ℕ) : h.cwComplex.cell n = cell n := rfl

/-- The characteristic maps of the CW complex. -/
theorem cwComplex_map [T2Space X] (n : ℕ) (e : cell n) (s : Fin n → ℝ) :
    h.cwComplex.map n e s = q n e s := rfl

/-- There are finitely many cells. -/
theorem finite_sigma : Finite (Σ n, cell n) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h.eventually_isEmpty
  have := h.finite
  refine Finite.of_injective (fun a : Σ n, cell n =>
    (⟨⟨a.1, not_le.1 fun ha => (hN a.1 ha).false a.2⟩, a.2⟩ : Σ n : Fin N, cell n)) ?_
  rintro ⟨n, e⟩ ⟨m, e'⟩ hab
  obtain rfl : n = m := congrArg (fun a : Σ n : Fin N, cell n => a.1.1) hab
  exact congrArg _ (eq_of_heq (Sigma.mk.inj hab).2)

variable {Y : Type*} [TopologicalSpace Y] [cw : CWComplex (univ : Set Y)]
  (f : ∀ n, cell n ≃ cw.cell n)

omit h in
/-- Points of open cells of a CW complex are equal only if the cells and the parameters are. -/
theorem map_eq_map {n m : ℕ} {e : cell n} {e' : cell m} {s : Fin n → ℝ} {t : Fin m → ℝ}
    (hs : s ∈ ball 0 1) (ht : t ∈ ball 0 1) (hst : cw.map n (f n e) s = cw.map m (f m e') t) :
    (⟨n, e, s⟩ : Σ n, cell n × (Fin n → ℝ)) = ⟨m, e', t⟩ := by
  have hne : (⟨n, f n e⟩ : Σ n, cw.cell n) = ⟨m, f m e'⟩ := by
    by_contra hne
    exact disjoint_left.1 (cw.pairwiseDisjoint' (mem_univ _) (mem_univ _) hne) ⟨s, hs, rfl⟩
      ⟨t, ht, hst.symm⟩
  obtain rfl : n = m := congrArg Sigma.fst hne
  obtain rfl : e = e' := (f n).injective (eq_of_heq (Sigma.mk.inj hne).2)
  rw [(cw.map n (f n e)).injOn (by rwa [cw.source_eq]) (by rwa [cw.source_eq]) hst]

/-- A CW complex whose cells are glued in the same way is homeomorphic to a space made of cubes. -/
theorem nonempty_homeomorph [T2Space X] [T2Space Y] (hf : ∀ n (e : cell n), ∀ s ∈ sphere 0 1,
    ∃ m < n, ∃ e' : cell m, ∃ t ∈ closedBall 0 1, q n e s = q m e' t ∧
      cw.map n (f n e) s = cw.map m (f m e') t) : Nonempty (X ≃ₜ Y) := by
  have hopen (x : X) : ∃ a : Σ n, cell n × (Fin n → ℝ), a.2.2 ∈ ball 0 1 ∧
      q a.1 a.2.1 a.2.2 = x := by
    obtain ⟨n, e, s, hs, rfl⟩ := h.cover x
    obtain ⟨m, -, e', ⟨t, ht, ht'⟩, -⟩ := h.exists_open n e hs
    exact ⟨⟨m, e', t⟩, ht, ht'⟩
  choose r hr hr' using hopen
  let F (x : X) : Y := cw.map (r x).1 (f _ (r x).2.1) (r x).2.2
  have hF (n : ℕ) : ∀ (e : cell n), ∀ s ∈ closedBall 0 1, F (q n e s) = cw.map n (f n e) s := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro e s hs
      obtain hs' | hs' := (mem_closedBall.1 hs).lt_or_eq
      · have := h.eq_of_eq _ _ _ (hr (q n e s)) s hs' (hr' (q n e s))
        exact congrArg (fun a : Σ n, cell n × (Fin n → ℝ) => cw.map a.1 (f _ a.2.1) a.2.2) this
      · obtain ⟨m, hm, e', t, ht, h₁, h₂⟩ := hf n e s hs'
        rw [h₁, h₂, ih m hm e' t ht]
  have hbij : Function.Bijective F := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · rw [← hr' x, ← hr' y]
      exact congrArg (fun a : Σ n, cell n × (Fin n → ℝ) => q a.1 a.2.1 a.2.2)
        (map_eq_map f (hr x) (hr y) hxy)
    · obtain ⟨n, j, s, hs, rfl⟩ := mem_iUnion₂.1 (cw.union'.ge (mem_univ y))
      obtain ⟨e, rfl⟩ := (f n).surjective j
      exact ⟨_, hF n e s hs⟩
  have := h.finite_sigma
  have hcont : Continuous F := continuous_iff_isClosed.2 fun C hC => by
    have e : F ⁻¹' C = ⋃ a : Σ n, cell n,
        q a.1 a.2 '' (closedBall 0 1 ∩ cw.map a.1 (f _ a.2) ⁻¹' C) := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨n, e, s, hs, rfl⟩ := h.cover x
        exact mem_iUnion.2 ⟨⟨n, e⟩, s, ⟨hs, mem_preimage.2 (mem_of_eq_of_mem (hF n e s hs).symm
          (mem_preimage.1 hx))⟩, rfl⟩
      · obtain ⟨a, s, ⟨hs, hs'⟩, rfl⟩ := mem_iUnion.1 hx
        exact mem_preimage.2 (mem_of_eq_of_mem (hF a.1 a.2 s hs) (mem_preimage.1 hs'))
    rw [e]
    refine isClosed_iUnion_of_finite fun a => IsCompact.isClosed (IsCompact.image_of_continuousOn ?_
      ((h.continuousOn a.1 a.2).mono inter_subset_left))
    exact (isCompact_closedBall 0 1).of_isClosed_subset
      ((cw.continuousOn _ _).preimage_isClosed_of_isClosed isClosed_closedBall hC) inter_subset_left
  have : CompactSpace X := ⟨by
    have e : (univ : Set X) = ⋃ a : Σ n, cell n, q a.1 a.2 '' closedBall 0 1 :=
      (eq_univ_of_forall fun x => by
        obtain ⟨n, e, hx⟩ := h.cover x
        exact mem_iUnion.2 ⟨⟨n, e⟩, hx⟩).symm
    rw [e]
    exact isCompact_iUnion fun a =>
      (isCompact_closedBall 0 1).image_of_continuousOn (h.continuousOn a.1 a.2)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hcont⟩

end IsCubeComplex

end ComplementaryLemmas
