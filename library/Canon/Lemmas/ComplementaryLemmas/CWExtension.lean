import Canon.Lemmas.Topology.Cofibred
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Maps defined cell by cell on a CW complex

A continuous function on a subcomplex extends to a CW complex as soon as it can be extended over
one cell at a time, in such a way that its values stay in prescribed sets
(`ComplementaryLemmas.exists_extension_of_cells`).  For homotopies the step over one cell is
`ComplementaryLemmas.exists_homotopy_extension_ball`.
-/

noncomputable section

open Set Metric unitInterval
open Topology Topology.CWComplex

namespace ComplementaryLemmas

variable {T : Type*} [TopologicalSpace T] [CWComplex (univ : Set T)]

/-- A point of a closed cell lies in an open cell of at most the same dimension. -/
theorem dimAt_le {n : ℕ} {i : cell (univ : Set T) n} {x : T} (hx : x ∈ closedCell n i) :
    dimAt x ≤ n := by
  obtain ⟨v, hv, rfl⟩ := hx
  rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
  · exact (dimAt_eq (mem_image_of_mem _ (mem_ball_zero_iff.2 h))).le
  · exact (dimAt_map_sphere i (mem_sphere_zero_iff_norm.2 h)).le

variable [T2Space T]

/-- A function on a CW complex that is continuous on every closed cell is continuous. -/
theorem continuous_of_closedCells {E : Type*} [TopologicalSpace E] {G : T → E}
    (h : ∀ n (i : cell (univ : Set T) n), ContinuousOn G (closedCell n i)) : Continuous G := by
  refine continuous_iff_isClosed.2 fun Z hZ => ?_
  rw [CWComplex.closed (univ : Set T) _ (subset_univ _)]
  intro n i
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 (h n i) Z hZ
  rw [hu']
  exact hu.inter isClosed_closedCell

/-- A function that is continuous on the closed cells of lower dimension is continuous on the
frontier of a cell. -/
theorem continuousOn_cellFrontier {E : Type*} [TopologicalSpace E] {g : T → E} {n : ℕ}
    (h : ∀ m < n, ∀ j : cell (univ : Set T) m, ContinuousOn g (closedCell m j))
    (i : cell (univ : Set T) n) : ContinuousOn g (cellFrontier n i) := by
  obtain ⟨J, hJ⟩ := cellFrontier_subset_finite_closedCell (C := (univ : Set T)) n i
  let κ := Σ m : Fin n, {j // j ∈ J m}
  refine ((locallyFinite_of_finite fun q : κ => closedCell (q.1 : ℕ) q.2.1).continuousOn_iUnion
    (fun q => isClosed_closedCell) fun q => h _ q.1.2 _).mono fun x hx => ?_
  have h' := hJ hx
  simp only [mem_iUnion, exists_prop] at h'
  obtain ⟨m, hm, j, hj, hxj⟩ := h'
  exact mem_iUnion.2 ⟨⟨⟨m, hm⟩, ⟨j, hj⟩⟩, hxj⟩

/-- **Extension cell by cell.** Let `h` be continuous on the subcomplex `S`, with values that are in
the relation `R` to the points. Suppose that over every cell outside `S` a continuous function on
the sphere with values in the relation `R` extends to one on the ball. Then there is a continuous
function on the whole complex that agrees with `h` on `S` and has all its values in the relation
`R` to the points. -/
theorem exists_extension_of_cells {E : Type*} [TopologicalSpace E] (R : T → E → Prop)
    (S : RelCWComplex.Subcomplex (univ : Set T)) (h : T → E) (hh : ContinuousOn h S)
    (hR : ∀ x ∈ S, R x (h x))
    (hcell : ∀ n (i : cell (univ : Set T) n), i ∉ S.I n → ∀ k : (Fin n → ℝ) → E,
      ContinuousOn k (sphere 0 1) → (∀ v ∈ sphere (0 : Fin n → ℝ) 1, R (map n i v) (k v)) →
      ∃ K : (Fin n → ℝ) → E, ContinuousOn K (closedBall 0 1) ∧ EqOn K k (sphere 0 1) ∧
        ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, R (map n i v) (K v)) :
    ∃ G : C(T, E), EqOn G h S ∧ ∀ x, R x (G x) := by
  classical
  let P (n : ℕ) (g : T → E) : Prop := EqOn g h S ∧ ∀ m < n, ∀ j : cell (univ : Set T) m,
    ContinuousOn g (closedCell m j) ∧ ∀ x ∈ closedCell m j, R x (g x)
  have hstep (n : ℕ) (g : T → E) (hg : P n g) : ∃ g', P (n + 1) g' ∧
      ∀ m < n, ∀ j : cell (univ : Set T) m, EqOn g' g (closedCell m j) := by
    have hfr (i : cell (univ : Set T) n) {v : Fin n → ℝ} (hv : v ∈ sphere (0 : Fin n → ℝ) 1) :
        ∃ m < n, ∃ j : cell (univ : Set T) m, map n i v ∈ closedCell m j := by
      obtain ⟨m, j, hm, hj⟩ := exists_lower_openCell i hv
      exact ⟨m, hm, j, openCell_subset_closedCell _ _ hj⟩
    have hK (i : {i : cell (univ : Set T) n // i ∉ S.I n}) := hcell n i i.2 (g ∘ map n i)
      ((continuousOn_cellFrontier (fun m hm j => (hg.2 m hm j).1) i.1).comp
        ((continuousOn n i.1).mono sphere_subset_closedBall) fun v hv => mem_image_of_mem _ hv)
      fun v hv => by
        obtain ⟨m, hm, j, hj⟩ := hfr i.1 hv
        exact (hg.2 m hm j).2 _ hj
    choose K hKc hKk hKR using hK
    let g' (x : T) : E := if hx : ∃ i : {i : cell (univ : Set T) n // i ∉ S.I n},
      x ∈ openCell n i.1 then K hx.choose ((map n hx.choose.1).symm x) else g x
    have hlow {m : ℕ} (hm : m < n) (j : cell (univ : Set T) m) : EqOn g' g (closedCell m j) := by
      intro x hx
      refine dif_neg ?_
      rintro ⟨i, hi⟩
      exact absurd (dimAt_le hx) (by rw [dimAt_eq hi]; exact hm.not_ge)
    have hS : EqOn g' h S := by
      intro x hx
      refine (dif_neg ?_).trans (hg.1 hx)
      rintro ⟨i, hi⟩
      exact disjoint_left.1
        (RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_not_mem S i.2) hi hx
    have hball (i : {i : cell (univ : Set T) n // i ∉ S.I n}) {v : Fin n → ℝ}
        (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) : g' (map n i.1 v) = K i v := by
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
      · have hb := mem_ball_zero_iff.2 hlt
        have hx : ∃ i' : {i : cell (univ : Set T) n // i ∉ S.I n}, map n i.1 v ∈ openCell n i'.1 :=
          ⟨i, mem_image_of_mem _ hb⟩
        have hi : hx.choose = i :=
          Subtype.ext (cell_eq_of_mem hx.choose_spec (mem_image_of_mem _ hb))
        refine (dif_pos hx).trans ?_
        rw [hi, symm_map i.1 hb]
      · have hs := mem_sphere_zero_iff_norm.2 heq
        obtain ⟨m, hm, j, hj⟩ := hfr i.1 hs
        exact (hlow hm j hj).trans (hKk i hs).symm
    refine ⟨g', ⟨hS, fun m hm j => ?_⟩, fun m hm j => hlow hm j⟩
    rcases (Nat.lt_succ_iff.1 hm).lt_or_eq with hlt | rfl
    · exact ⟨(hg.2 m hlt j).1.congr (hlow hlt j), fun x hx =>
        hlow hlt j hx ▸ (hg.2 m hlt j).2 x hx⟩
    by_cases hj : j ∈ S.I m
    · have hsub := RelCWComplex.Subcomplex.closedCell_subset_of_mem S hj
      exact ⟨(hh.mono hsub).congr (hS.mono hsub), fun x hx => hS (hsub hx) ▸ hR x (hsub hx)⟩
    · refine ⟨continuousOn_image_of_comp (isCompact_closedBall _ _) (continuousOn m j)
        ((hKc ⟨j, hj⟩).congr fun v hv => hball ⟨j, hj⟩ hv), ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact (hball ⟨j, hj⟩ hv).symm ▸ hKR ⟨j, hj⟩ v hv
  let F (n : ℕ) : {g // P n g} := Nat.rec ⟨h, fun _ _ => rfl, fun m hm => absurd hm m.not_lt_zero⟩
    (fun n g => ⟨(hstep n g.1 g.2).choose, (hstep n g.1 g.2).choose_spec.1⟩) n
  have hF {n m : ℕ} (hm : m < n) (j : cell (univ : Set T) m) :
      EqOn (F n).1 (F (m + 1)).1 (closedCell m j) := by
    induction n, hm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih =>
      exact ((hstep n (F n).1 (F n).2).choose_spec.2 m hmn j).trans ih
  have hG {n : ℕ} (i : cell (univ : Set T) n) :
      EqOn (fun x => (F (dimAt x + 1)).1 x) (F (n + 1)).1 (closedCell n i) := by
    intro x hx
    obtain ⟨j, hj⟩ := exists_mem_openCell_dimAt x
    exact (hF (Nat.lt_succ_iff.2 (dimAt_le hx)) j (openCell_subset_closedCell _ _ hj)).symm
  refine ⟨⟨fun x => (F (dimAt x + 1)).1 x, continuous_of_closedCells fun n i =>
    ((F (n + 1)).2.2 n n.lt_succ_self i).1.congr (hG i)⟩, fun x hx => (F (dimAt x + 1)).2.1 hx,
    fun x => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_openCell_dimAt x
  exact ((F _).2.2 _ (Nat.lt_succ_self _) j).2 x (openCell_subset_closedCell _ _ hj)

/-- The boundary of a ball is cofibred in it. -/
theorem cofibred_sphere (V : Type*) [SeminormedAddCommGroup V] [NormedSpace ℝ V] :
    Cofibred {v : closedBall (0 : V) 1 | ‖(v : V)‖ = 1} := by
  have hle (v : closedBall (0 : V) 1) : ‖(v : V)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 v.2
  let m (p : closedBall (0 : V) 1 × I) : ℝ := max ‖(p.1 : V)‖ (1 - p.2 / 2)
  have hpos (p) : 0 < m p := lt_max_of_lt_right (by linarith [p.2.2.2])
  have hm : Continuous m := by fun_prop
  have hnorm (p : closedBall (0 : V) 1 × I) :
      ‖(m p)⁻¹ • (p.1 : V)‖ = ‖(p.1 : V)‖ / m p := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos p).le, inv_mul_eq_div]
  refine ⟨⟨fun v => clampI (2 * (1 - ‖(v : V)‖)), continuous_clampI.comp (by fun_prop)⟩,
    ⟨fun p => ⟨(m p)⁻¹ • (p.1 : V), mem_closedBall_zero_iff.2 ?_⟩, ?_⟩,
    fun v => ?_, fun v hv t => ?_, fun v => ?_, fun v t ht => ?_⟩
  · rw [hnorm, div_le_one (hpos p)]
    exact le_max_left _ _
  · exact ((hm.inv₀ fun p => (hpos p).ne').smul (by fun_prop)).subtype_mk _
  · refine Subtype.ext ?_
    have : m (v, 0) = 1 := by simp [m, hle]
    simp [this]
  · refine Subtype.ext ?_
    have : m (v, t) = 1 := by
      have := t.2.1
      simp only [m, show ‖(v : V)‖ = 1 from hv]
      exact max_eq_left (by linarith)
    simp [this]
  · rw [ContinuousMap.coe_mk, clampI_eq_zero_iff]
    exact ⟨fun h => le_antisymm (hle v) (by linarith),
      fun h => by linarith [show ‖(v : V)‖ = 1 from h]⟩
  · change ‖(m (v, t))⁻¹ • (v : V)‖ = 1
    have h1 : 2 * (1 - ‖(v : V)‖) < t := by
      have h : max 0 (min 1 (2 * (1 - ‖(v : V)‖))) < (t : ℝ) := ht
      rcases min_lt_iff.1 ((le_max_right _ _).trans_lt h) with h | h
      · exact absurd t.2.2 h.not_ge
      · exact h
    have : m (v, t) = ‖(v : V)‖ := max_eq_left (by linarith)
    rw [hnorm, this, div_self]
    rw [← this]
    exact (hpos _).ne'

/-- A map on a ball and a homotopy of its restriction to the sphere extend to a homotopy on the
ball, whose values are values of the map or of the given homotopy. -/
theorem exists_homotopy_extension_ball {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    {f : (Fin n → ℝ) → Y} (hf : ContinuousOn f (closedBall 0 1)) {k : (Fin n → ℝ) → C(I, Y)}
    (hk : ContinuousOn k (sphere 0 1)) (hkf : ∀ v ∈ sphere (0 : Fin n → ℝ) 1, k v 0 = f v) :
    ∃ K : (Fin n → ℝ) → C(I, Y), ContinuousOn K (closedBall 0 1) ∧ EqOn K k (sphere 0 1) ∧
      ∀ v ∈ closedBall (0 : Fin n → ℝ) 1, K v 0 = f v ∧ ∀ t,
        (∃ w ∈ closedBall (0 : Fin n → ℝ) 1, K v t = f w) ∨
          ∃ w ∈ sphere (0 : Fin n → ℝ) 1, ∃ s, K v t = k w s := by
  classical
  let A : Set (closedBall (0 : Fin n → ℝ) 1) := {v | ‖(v : Fin n → ℝ)‖ = 1}
  have hkc : Continuous fun p : A × I => k p.1.1 p.2 :=
    ContinuousMap.continuous_uncurry_of_continuous ⟨fun v : A => k v.1,
      hk.comp_continuous (by fun_prop) fun v => mem_sphere_zero_iff_norm.2 v.2⟩
  obtain ⟨G, hG0, hG1, hG⟩ := (cofibred_sphere (Fin n → ℝ)).exists_extension
    ⟨_, hf.domRestrict⟩ ⟨_, hkc⟩ fun v => hkf _ (mem_sphere_zero_iff_norm.2 v.2)
  let K (v : Fin n → ℝ) : C(I, Y) := if hv : v ∈ closedBall 0 1 then G.curry ⟨v, hv⟩ else k v
  have hK {v : Fin n → ℝ} (hv : v ∈ closedBall (0 : Fin n → ℝ) 1) : K v = G.curry ⟨v, hv⟩ :=
    dif_pos hv
  refine ⟨K, ?_, fun v hv => ?_, fun v hv => ⟨?_, fun t => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact G.curry.continuous.congr fun v => (hK v.2).symm
  · refine (hK (sphere_subset_closedBall hv)).trans (ContinuousMap.ext fun t => ?_)
    exact hG1 ⟨⟨v, sphere_subset_closedBall hv⟩, mem_sphere_zero_iff_norm.1 hv⟩ t
  · rw [hK hv]
    exact hG0 ⟨v, hv⟩
  · rw [hK hv]
    rcases hG (⟨v, hv⟩, t) with ⟨w, hw⟩ | ⟨w, s, hw⟩
    · exact Or.inl ⟨w, w.2, hw⟩
    · exact Or.inr ⟨w, mem_sphere_zero_iff_norm.2 w.2, s, hw⟩

end ComplementaryLemmas
