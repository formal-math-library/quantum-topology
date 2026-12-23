/-
Charts along the edges of glued tetrahedra.
-/
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.EdgePoints
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.Neighbourhoods
import Canon.Lemmas.ComparisonTheorems.IdealTriangulation.SameFibres

/-!
# Charts along an edge

If an edge of glued truncated tetrahedra is not glued to itself with its ends exchanged, its
neighbourhood is laid out around a line: the tetrahedra around it are sectors of equal angles.  So
each point of the edge has a chart in the half-space, which takes the ends of the edge, where the
tetrahedra are truncated, to the bounding plane.

## Main results

* `ComparisonTheorems.IdealTriangulation.exists_planar_eq`: the sectors cover the plane.
* `ComparisonTheorems.IdealTriangulation.exists_chart_of_axis`: the charts.
* `ComparisonTheorems.IdealTriangulation.exists_chart_of_not_eqvGen`: the charts for a triangulation.
-/

open Equiv TuraevViro Complex Topology
open scoped Real

noncomputable section

namespace ComparisonTheorems.IdealTriangulation

/-- Every point of the plane lies in one of `N` equal sectors. -/
theorem exists_planar_eq {N : ℕ} (hN : N ≠ 0) (z : ℂ) :
    ∃ (k : ℤ) (a d : ℝ), 0 ≤ a ∧ 0 ≤ d ∧ a + d = ‖z‖ ∧ planar N k a d = z := by
  set θ : ℝ := N * arg z / (2 * π) with hθ
  refine ⟨⌊θ⌋, ‖z‖ * (1 - Int.fract θ), ‖z‖ * Int.fract θ,
    mul_nonneg (norm_nonneg z) (sub_nonneg.2 (Int.fract_lt_one θ).le),
    mul_nonneg (norm_nonneg z) (Int.fract_nonneg θ), by ring, ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp [planar]
  · have h1 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
    have h2 : ‖z‖ * (1 - Int.fract θ) + ‖z‖ * Int.fract θ = ‖z‖ := by ring
    have h3 : 2 * π * (⌊θ⌋ + Int.fract θ) / N = arg z := by
      rw [Int.floor_add_fract, hθ]
      field_simp
    rw [planar, h2, mul_div_cancel_left₀ _ h1, h3]
    exact norm_mul_exp_arg_mul_I z

/-- A whole number is one of the first `N` up to multiples of `N`. -/
theorem exists_fin {N : ℕ} (hN : N ≠ 0) (k : ℤ) : ∃ (i : Fin N) (m : ℤ), k = (i : ℕ) + m * N := by
  have h0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 := Int.emod_nonneg k h0
  have h2 := Int.emod_lt_of_pos k (show (0 : ℤ) < N by omega)
  refine ⟨⟨(k % N).toNat, by omega⟩, k / N, ?_⟩
  rw [Int.toNat_of_nonneg h1, mul_comm]
  exact (Int.emod_add_mul_ediv k N).symm

variable {Tet Face : Type} {side : Face × Bool ≃ Tet × Fin 4} {perm : Face → Perm (Fin 4)}
  (hperm : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2) (φ : Tet × Perm (Fin 4))

/-- The points of a truncated tetrahedron close to an edge, and to one of its ends or its middle. -/
def EdgeBox : Type :=
  {w : Piece // w.1 2 + w.1 3 ≤ 1 / 24 ∧ 5 / 12 ≤ w.1 0}

instance : TopologicalSpace EdgeBox :=
  inferInstanceAs (TopologicalSpace {w : Piece // w.1 2 + w.1 3 ≤ 1 / 24 ∧ 5 / 12 ≤ w.1 0})

/-- The coordinates are continuous. -/
theorem continuous_pieceCoord (i : Fin 4) : Continuous fun w : Piece => w.1 i :=
  (continuous_apply i).comp continuous_subtype_val

instance : CompactSpace EdgeBox := by
  have := compactSpace_truncatedTetrahedron fun _ => True
  exact isCompact_iff_compactSpace.1 (IsClosed.isCompact
    ((isClosed_le ((continuous_pieceCoord 2).add (continuous_pieceCoord 3)) continuous_const).inter
      (isClosed_le continuous_const (continuous_pieceCoord 0))))

/-- The half-space coordinates of a point near an edge. -/
def boxChart (N : ℕ) (a : Fin N × EdgeBox) : EuclideanHalfSpace 3 :=
  ⟨!₂[2 / 3 - a.2.1.1 0, (planar N (a.1 : ℕ) (a.2.1.1 2) (a.2.1.1 3)).re,
    (planar N (a.1 : ℕ) (a.2.1.1 2) (a.2.1.1 3)).im], by
      simpa using (mem_piece.1 a.2.1.2).2.2 0⟩

/-- The half-space coordinates are continuous. -/
theorem continuous_boxChart (N : ℕ) : Continuous (boxChart N) := by
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  have h := continuous_planar N (i : ℕ) (Y := EdgeBox)
    ((continuous_pieceCoord 2).comp continuous_subtype_val)
    ((continuous_pieceCoord 3).comp continuous_subtype_val)
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)) _
  fin_cases j
  · exact continuous_const.sub ((continuous_pieceCoord 0).comp continuous_subtype_val)
  · exact continuous_re.comp h
  · exact continuous_im.comp h

/-- The half-space coordinates of a point near an edge determine its position. -/
theorem boxChart_eq_iff {N : ℕ} {a b : Fin N × EdgeBox} :
    boxChart N a = boxChart N b ↔
      position N (a.1 : ℕ) a.2.1 = position N (b.1 : ℕ) b.2.1 := by
  constructor
  · intro h
    have h0 : 2 / 3 - a.2.1.1 0 = 2 / 3 - b.2.1.1 0 := congrArg (fun x => x.1 0) h
    have h1 : planar N (a.1 : ℕ) (a.2.1.1 2) (a.2.1.1 3) =
        planar N (b.1 : ℕ) (b.2.1.1 2) (b.2.1.1 3) :=
      Complex.ext (congrArg (fun x => x.1 1) h) (congrArg (fun x => x.1 2) h)
    have h2 := add_eq_of_planar_eq (add_nonneg' _) (add_nonneg' _) h1
    have h3 := add_eq_one a.2.1
    have h4 := add_eq_one b.2.1
    exact Prod.ext h1 (Prod.ext (by dsimp only [position]; linarith)
      (by dsimp only [position]; linarith))
  · intro h
    have h1 := congrArg (fun e => e.1) h
    have h2 := congrArg (fun e => e.2.1) h
    dsimp only [position] at h1 h2
    simp only [boxChart, h1, h2]

/-- The points on an edge that is not glued to itself with its ends exchanged have charts: the half
of the edge next to its first end. -/
theorem exists_chart_of_axis_of_lt [Finite Tet]
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ) {w : Piece} (h2 : w.1 2 = 0)
    (h3 : w.1 3 = 0) (h0 : 5 / 12 < w.1 0) :
    ∃ Φ : OpenPartialHomeomorph (GluedSpace side perm fun _ _ => True) (EuclideanHalfSpace 3),
      toGluedSpace side perm (flagPoint φ w) ∈ Φ.source ∧
        (Φ (toGluedSpace side perm (flagPoint φ w))).1 0 = 2 / 3 - w.1 0 := by
  have := GluedSpace.t2Space_of_forall_ideal (side := side) (perm := perm)
    (ideal := fun _ _ => True) fun _ _ => trivial
  set N := sectors hperm φ with hN
  have hN0 : N ≠ 0 := sectors_ne_zero hperm φ
  have hNφ : (turn hperm ^ N) φ = φ := by
    rw [← zpow_natCast]
    exact (zpow_turn_eq_iff hperm φ _).2 dvd_rfl
  let g : Fin N × EdgeBox → GluedSpace side perm fun _ _ => True := fun a =>
    edgePoint hperm φ (a.1 : ℕ) a.2.1
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have hg : Continuous g := continuous_prod_of_discrete_left.2 fun i =>
    isQuotientMap_toGluedSpace.continuous.comp
      ((continuous_flagPoint ((turn hperm ^ ((i : ℕ) : ℤ)) φ)).comp continuous_subtype_val)
  have hker : ∀ a b, g a = g b ↔ boxChart N a = boxChart N b := by
    intro a b
    rw [boxChart_eq_iff]
    refine ⟨fun h => ?_, edgePoint_eq_of_position_eq hperm hN0 hNφ⟩
    rcases position_eq_or hperm φ (a.2.2.1.trans (by norm_num)) (b.2.2.1.trans (by norm_num)) h with
      h | ⟨j, hj, -⟩
    · exact h
    · exact absurd hj (hrev j)
  let a : Fin N × EdgeBox := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, w, by rw [h2, h3]; norm_num, h0.le⟩
  have hrange : ∀ (k : ℤ) (v : Piece) (hv : v.1 2 + v.1 3 ≤ 1 / 24 ∧ 5 / 12 ≤ v.1 0),
      ∃ b : Fin N × EdgeBox, g b = edgePoint hperm φ k v ∧
        position N (b.1 : ℕ) b.2.1 = position N k v := by
    intro k v hv
    obtain ⟨i, m, rfl⟩ := exists_fin hN0 k
    exact ⟨(i, ⟨v, hv⟩), (edgePoint_add_mul hperm hNφ _ m v).symm,
      Prod.ext (planar_add_mul hN0 _ m _ _).symm rfl⟩
  have ha : Set.range g ∈ 𝓝 (g a) := by
    have hA : IsOpen {e : ℂ × ℝ × ℝ | ‖e.1‖ < 1 / 24 ∧ 5 / 12 < e.2.1} :=
      .and (isOpen_lt continuous_fst.norm continuous_const)
        (isOpen_lt continuous_const continuous_snd.fst)
    refine Filter.mem_of_superset ((isOpen_setOf_position hperm φ N hA
      fun e he => he.1.le.trans (by norm_num)).mem_nhds ⟨0, w, ⟨?_, h0⟩, rfl⟩) ?_
    · change ‖planar N 0 (w.1 2) (w.1 3)‖ < 1 / 24
      rw [norm_planar N 0 (add_nonneg' w), h2, h3]
      norm_num
    · rintro _ ⟨k, v, ⟨hv1, hv2⟩, rfl⟩
      change ‖planar N k (v.1 2) (v.1 3)‖ < 1 / 24 at hv1
      rw [norm_planar N k (add_nonneg' v)] at hv1
      obtain ⟨b, hb, -⟩ := hrange k v ⟨hv1.le, hv2.le⟩
      exact ⟨b, hb⟩
  have hb : Set.range (boxChart N) ∈ 𝓝 (boxChart N a) := by
    have hc : ∀ i, Continuous fun y : EuclideanHalfSpace 3 => y.1 i := fun i =>
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    have hB : IsOpen {y : EuclideanHalfSpace 3 |
        ‖(⟨y.1 1, y.1 2⟩ : ℂ)‖ < 1 / 24 ∧ y.1 0 < 1 / 4} := by
      refine .and (isOpen_lt ?_ continuous_const) (isOpen_lt (hc 0) continuous_const)
      exact (equivRealProdCLM.symm.continuous.comp ((hc 1).prodMk (hc 2))).norm
    refine Filter.mem_of_superset (hB.mem_nhds ⟨?_, ?_⟩) ?_
    · change ‖planar N 0 (w.1 2) (w.1 3)‖ < 1 / 24
      rw [norm_planar N 0 (add_nonneg' w), h2, h3]
      norm_num
    · change 2 / 3 - w.1 0 < 1 / 4
      linarith
    · rintro y ⟨hy1, hy2⟩
      have hy0 : 0 ≤ y.1 0 := y.2
      obtain ⟨k, c, d, hc, hd, hcd, hz⟩ := exists_planar_eq hN0 (⟨y.1 1, y.1 2⟩ : ℂ)
      rw [← hcd] at hy1
      let v : Piece := ⟨![2 / 3 - y.1 0, 1 / 3 + y.1 0 - (c + d), c, d], mem_piece.2 ⟨?_, ?_, ?_⟩⟩
      · obtain ⟨b, -, hb⟩ := hrange k v ⟨hy1.le, by change 5 / 12 ≤ 2 / 3 - y.1 0; linarith⟩
        refine ⟨b, ?_⟩
        have h1 := congrArg (fun e => e.1) hb
        have h2 : b.2.1.1 0 = 2 / 3 - y.1 0 := congrArg (fun e => e.2.1) hb
        have h3 : planar N (b.1 : ℕ) (b.2.1.1 2) (b.2.1.1 3) = ⟨y.1 1, y.1 2⟩ := h1.trans hz
        refine Subtype.ext ?_
        ext j
        fin_cases j
        · change 2 / 3 - b.2.1.1 0 = y.1 0
          rw [h2]
          ring
        · exact congrArg re h3
        · exact congrArg im h3
      · intro i
        fin_cases i
        · change 0 ≤ 2 / 3 - y.1 0
          linarith
        · change 0 ≤ 1 / 3 + y.1 0 - (c + d)
          linarith
        · exact hc
        · exact hd
      · simp only [Fin.sum_univ_four, Matrix.cons_val]
        ring
      · intro i
        fin_cases i
        · change 2 / 3 - y.1 0 ≤ 2 / 3
          linarith
        · change 1 / 3 + y.1 0 - (c + d) ≤ 2 / 3
          linarith
        · change c ≤ 2 / 3
          linarith
        · change d ≤ 2 / 3
          linarith
  obtain ⟨Φ, h4, h5⟩ := exists_chart_of_same_fibres hg (continuous_boxChart N) hker ha hb
  exact ⟨Φ, h4, by rw [show toGluedSpace side perm (flagPoint φ w) = g a from rfl, h5]; rfl⟩

/-- **Charts along an edge.**  If an edge is not glued to itself with its ends exchanged, each of
its points has a chart in the half-space, which takes exactly the ends to the bounding plane. -/
theorem exists_chart_of_axis [Finite Tet]
    (hrev : ∀ j : ℤ, (turn hperm ^ j) φ ≠ reorder Tet (swap 0 1) φ) {w : Piece} (h2 : w.1 2 = 0)
    (h3 : w.1 3 = 0) :
    ∃ Φ : OpenPartialHomeomorph (GluedSpace side perm fun _ _ => True) (EuclideanHalfSpace 3),
      toGluedSpace side perm (flagPoint φ w) ∈ Φ.source ∧
        ((Φ (toGluedSpace side perm (flagPoint φ w))).1 0 = 0 ↔ ∃ i, w.1 i = 2 / 3) := by
  have h1 := add_eq_one w
  have key : ∀ i, w.1 i = 2 / 3 → i = 0 ∨ i = 1 := by
    intro i hi
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (hi.symm.trans h2) (by norm_num)
    · exact absurd (hi.symm.trans h3) (by norm_num)
  rcases lt_or_ge (5 / 12) (w.1 0) with h0 | h0
  · obtain ⟨Φ, h4, h5⟩ := exists_chart_of_axis_of_lt hperm φ hrev h2 h3 h0
    refine ⟨Φ, h4, ?_⟩
    rw [h5]
    refine ⟨fun h => ⟨0, by linarith⟩, ?_⟩
    rintro ⟨i, hi⟩
    rcases key i hi with rfl | rfl
    · linarith
    · linarith
  · have hrev' : ∀ j : ℤ, (turn hperm ^ j) (reorder Tet (swap 0 1) φ) ≠
        reorder Tet (swap 0 1) (reorder Tet (swap 0 1) φ) := fun j h => by
      rw [← Perm.mul_apply, ← ((commute_turn hperm).zpow_right j).eq, Perm.mul_apply] at h
      exact hrev j ((reorder Tet (swap 0 1)).injective h)
    obtain ⟨Φ, h4, h5⟩ := exists_chart_of_axis_of_lt hperm _ hrev' (w := permute w (swap 0 1)) h2 h3
      (show 5 / 12 < w.1 1 by linarith)
    rw [flagPoint_reorder] at h4 h5
    refine ⟨Φ, h4, ?_⟩
    rw [h5]
    change 2 / 3 - w.1 1 = 0 ↔ _
    refine ⟨fun h => ⟨1, by linarith⟩, ?_⟩
    rintro ⟨i, hi⟩
    rcases key i hi with rfl | rfl
    · linarith
    · linarith

/-- **Charts along the edges of a triangulation.**  If all vertices are truncated and an edge is not
glued to itself with its ends exchanged, each of its points has a chart in the half-space, which
takes exactly the ends, where the tetrahedra are truncated, to the bounding plane. -/
theorem exists_chart_of_not_eqvGen {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)
    (hI : ∀ t a, T.ideal t a) {t : T.Tet} {b c : Fin 4} (hbc : b ≠ c)
    (h : ¬Relation.EqvGen T.DirectedEdgeStep (t, b, c) (t, c, b))
    (p : truncatedTetrahedron (T.ideal t)) (hp : p.1 b + p.1 c = 1) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), T.homeo (Quot.mk _ ⟨t, p⟩) ∈ Φ.source ∧
      ((Φ (T.homeo (Quot.mk _ ⟨t, p⟩))).1 0 = 0 ↔ ∃ a, p.1 a = 2 / 3) := by
  have hσ : ∀ b c : Fin 4, b ≠ c → ∃ σ : Perm (Fin 4), σ 0 = b ∧ σ 1 = c := by decide
  obtain ⟨σ, rfl, rfl⟩ := hσ b c hbc
  have hrev : ∀ j : ℤ, (turn T.perm_apex ^ j) (t, σ) ≠ reorder T.Tet (swap 0 1) (t, σ) :=
    fun j hj => h ((eqvGen_swap_iff T (t, σ)).2 ⟨j, hj⟩)
  let p' : Piece := ⟨p.1, p.2.1, fun i _ => p.2.2 i (hI t i)⟩
  have hs := add_eq_one (permute p' σ)
  have hn := p.2.1.1
  change p.1 (σ 0) + p.1 (σ 1) + (p.1 (σ 2) + p.1 (σ 3)) = 1 at hs
  have h2 : p.1 (σ 2) = 0 := by linarith [hn (σ 2), hn (σ 3)]
  have h3 : p.1 (σ 3) = 0 := by linarith [hn (σ 2), hn (σ 3)]
  obtain ⟨Φ, h4, h5⟩ := exists_chart_of_axis T.perm_apex (t, σ) hrev (w := permute p' σ) h2 h3
  obtain ⟨e, he⟩ := exists_homeomorph_of_forall_ideal T hI
  have h6 : flagPoint (t, σ) (permute p' σ) = ⟨t, p'⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i => congrArg p.1 (σ.apply_symm_apply i))))
  have h7 : e.symm (T.homeo (Quot.mk _ ⟨t, p⟩)) =
      toGluedSpace T.side T.perm (flagPoint (t, σ) (permute p' σ)) := by
    rw [h6, Homeomorph.symm_apply_eq]
    exact (he t p.1 p'.2 p.2).symm
  refine ⟨e.symm.toOpenPartialHomeomorph.trans Φ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨Set.mem_univ _, ?_⟩
    change e.symm _ ∈ Φ.source
    rwa [h7]
  · change (Φ (e.symm _)).1 0 = 0 ↔ _
    rw [h7, h5]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨a, ha⟩ => ⟨σ.symm a, by
      change p.1 (σ (σ.symm a)) = 2 / 3
      rwa [σ.apply_symm_apply]⟩⟩

end ComparisonTheorems.IdealTriangulation
