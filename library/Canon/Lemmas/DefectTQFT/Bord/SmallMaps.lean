/-
Homeomorphisms of a labelled complex that are close to the identity.
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.SmoothBord.BordismCharts
import Canon.Lemmas.DefectTQFT.SmoothSphere.NewLabels
import Canon.Lemmas.Topology.LocalDegreeConvex

/-!
# Small homeomorphisms keep orientations

A homeomorphism of a labelled complex that keeps the labels and moves no point far away from the
smallest simplex in which it lies keeps the orientations of the strata.  It takes the barycentre of
each top simplex as its value at a point of this simplex, with local degree one there.

## Main results

* `DefectTQFT.StratifiedComplex.isTopIso_of_lt_sum`: labelled complexes.
* `DefectTQFT.DefectBordism.exists_isTopIso`: decorated bordisms.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped Manifold

universe u

/-- The sign of coordinates may be read in any chart. -/
theorem MaximalAtlas.HasSign.exists_hasLocalDegree {k : ℕ} {Y : Type*}
    [TopologicalSpace Y] {G : StructureGroupoid (SignedModel (fullSpace k))} {a : MaximalAtlas G Y}
    {σ : ℤˣ} {q : Y → Fin k → ℝ} {x : Y} (hG : G ≤ degreeGroupoid (fullSpace k))
    (h : a.HasSign σ q x) {e : OpenPartialHomeomorph Y (SignedModel (fullSpace k))}
    (hem : e ∈ a.charts) (hx : x ∈ e.source) : ∃ g, HasLocalDegree (σ * (e x).1) g (e x).2 ∧
      ∀ᶠ y in 𝓝 x, q y = g (e y).2 := by
  obtain ⟨d, hdm, hxd, g, hg, hq⟩ := h
  have hp : e x ∈ (e.symm.trans d).source :=
    ⟨e.map_source hx, by change e.symm (e x) ∈ d.source; rwa [e.left_inv hx]⟩
  obtain ⟨r, hr, hrd⟩ := ((hG (a.compatible e hem d hdm)).1 (e x) hp).2 (by simp [fullSpace])
  have hex : (e.symm.trans d) (e x) = d x := congrArg d (e.left_inv hx)
  rw [one_mul, hex] at hrd
  rw [← hex, hr.apply_eq, hex] at hg
  refine ⟨g ∘ r, ?_, ?_⟩
  · have key : ∀ a b c : ℤˣ, a * b = b * c * (a * c) := by decide
    rw [key σ (e x).1 (d x).1]
    exact hrd.comp hg
  · filter_upwards [hq, (e.continuousAt hx).eventually hr, e.open_source.mem_nhds hx]
      with y h1 h2 h3
    have h4 : (e.symm.trans d) (e y) = d y := congrArg d (e.left_inv h3)
    rw [h4] at h2
    rw [h1, h2.2]
    rfl

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c k : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

section Simplex

/-- All barycentric coordinates, from those except the first. -/
private def fullCoords (v : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons (1 - ∑ i, v i) v

private theorem continuous_fullCoords (i : Fin (k + 1)) :
    Continuous fun v : Fin k → ℝ => fullCoords v i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)
  · exact continuous_apply i

private theorem fullCoords_convex (v w : Fin k → ℝ) {a b : ℝ} (hab : a + b = 1) (i : Fin (k + 1)) :
    fullCoords (a • v + b • w) i = a * fullCoords v i + b * fullCoords w i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [fullCoords, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (1 : ℝ) * (-hab)
  · simp [fullCoords]

/-- The points with coordinates in the simplex. -/
private def solidSimplex (k : ℕ) : Set (Fin k → ℝ) :=
  {v | ∀ i, 0 ≤ fullCoords v i}

private theorem convex_solidSimplex : Convex ℝ (solidSimplex k) := by
  intro v hv w hw a b ha hb hab i
  rw [fullCoords_convex v w hab]
  exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))

private theorem isClosed_solidSimplex : IsClosed (solidSimplex k) := by
  have : solidSimplex k = ⋂ i, {v | 0 ≤ fullCoords v i} := by ext; simp [solidSimplex]
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_fullCoords i)

private theorem sum_fullCoords (v : Fin k → ℝ) : ∑ i, fullCoords v i = 1 := by
  simp [fullCoords, Fin.sum_univ_succ]

private theorem isBounded_solidSimplex : Bornology.IsBounded (solidSimplex k) := by
  refine (Metric.isBounded_Icc (0 : Fin k → ℝ) 1).subset fun v hv =>
    ⟨fun i => hv i.succ, fun i => ?_⟩
  calc v i = fullCoords v i.succ := rfl
    _ ≤ ∑ j, fullCoords v j := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ _)
    _ = 1 := sum_fullCoords v

private theorem mem_interior_solidSimplex {v : Fin k → ℝ} (hv : ∀ i, 0 < fullCoords v i) :
    v ∈ interior (solidSimplex k) := by
  refine mem_interior.2 ⟨⋂ i, {v | 0 < fullCoords v i}, fun w hw i => (mem_iInter.1 hw i).le, ?_,
    mem_iInter.2 hv⟩
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_fullCoords i)

private theorem exists_eq_zero_of_mem_frontier {v : Fin k → ℝ}
    (hv : v ∈ frontier (solidSimplex k)) : ∃ i, fullCoords v i = 0 := by
  by_contra! h
  exact hv.2 (mem_interior_solidSimplex fun i =>
    (isClosed_solidSimplex.frontier_subset hv i).lt_of_ne' (h i))

variable {s : Finset ℕ} (hs : s.card = k + 1)

private theorem fullCoords_simplexCoords {x : P.Space} (hsP : s ∈ P.faces) (hx : P.support x.1 ⊆ s)
    (i : Fin (k + 1)) : fullCoords (simplexCoords hs x.1) i = x.1 (s.orderEmbOfFin hs i) := by
  refine Fin.cases ?_ (fun i => rfl) i
  have h1 : ∑ i, x.1 (s.orderEmbOfFin hs i) = 1 := by
    rw [← sum_eq_one P x (subset_vertexFinset hsP) hx]
    conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
    rfl
  rw [Fin.sum_univ_succ] at h1
  exact (eq_sub_of_add_eq h1).symm

/-- Every point of the solid simplex has the coordinates of a point of the simplex. -/
private theorem exists_simplexCoords_eq (hsP : s ∈ P.faces) : ∃ p : (Fin k → ℝ) → P.Space,
    ContinuousOn p (solidSimplex k) ∧ ∀ v ∈ solidSimplex k,
      P.support (p v).1 ⊆ s ∧ simplexCoords hs (p v).1 = v := by
  classical
  let q : (Fin k → ℝ) → ℕ → ℝ := fun v w =>
    if h : w ∈ s then fullCoords v ((s.orderIsoOfFin hs).symm ⟨w, h⟩) else 0
  have hq : ∀ v i, q v (s.orderEmbOfFin hs i) = fullCoords v i := fun v i => by
    have h1 : s.orderEmbOfFin hs i ∈ s := s.orderEmbOfFin_mem hs i
    have h2 : (⟨s.orderEmbOfFin hs i, h1⟩ : s) = s.orderIsoOfFin hs i := rfl
    simp only [q, dif_pos h1]
    rw [h2, OrderIso.symm_apply_apply]
  have hq0 : ∀ v, ∀ w ∉ s, q v w = 0 := fun v w hw => dif_neg hw
  have hqc : Continuous q := continuous_pi fun w => by
    by_cases h : w ∈ s
    · simpa only [q, dif_pos h] using continuous_fullCoords _
    · simpa only [q, dif_neg h] using continuous_const
  have hmem : ∀ v ∈ solidSimplex k, q v ∈ P.points := fun v hv => by
    refine mem_points_of_mem_faces hsP (fun w => ?_) (hq0 v) ?_
    · by_cases h : w ∈ s
      · simpa only [q, dif_pos h] using hv _
      · simp only [q, dif_neg h, le_refl]
    · rw [← sum_fullCoords v]
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ => hq v i
  obtain ⟨x₀, -⟩ := exists_support_eq hsP
  refine ⟨fun v => if h : v ∈ solidSimplex k then ⟨q v, hmem v h⟩ else x₀, ?_, fun v hv => ?_⟩
  · refine IsInducing.subtypeVal.continuousOn_iff.2 (hqc.continuousOn.congr fun v hv => ?_)
    simp only [Function.comp_apply, dif_pos hv]
  · simp only [dif_pos hv]
    refine ⟨fun w hw => by_contra fun h => (mem_support.1 hw).2 (hq0 v w h), funext fun i => ?_⟩
    exact hq v i.succ

include hs in
private theorem exists_barycentre (hsP : s ∈ P.faces) :
    ∃ b : P.Space, (∀ v ∈ s, b.1 v = (k + 1 : ℝ)⁻¹) ∧ P.support b.1 = s := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h1 : ∀ i, fullCoords (fun _ : Fin k => (k + 1 : ℝ)⁻¹) i = (k + 1 : ℝ)⁻¹ := by
    refine Fin.cases ?_ fun _ => rfl
    simp only [fullCoords, Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  obtain ⟨p, -, hp⟩ := exists_simplexCoords_eq (P := P) hs hsP
  obtain ⟨h2, h3⟩ := hp _ fun i => (h1 i).symm ▸ (inv_pos.2 hk).le
  have h4 : ∀ v ∈ s, (p fun _ => (k + 1 : ℝ)⁻¹).1 v = (k + 1 : ℝ)⁻¹ := fun v hv => by
    obtain ⟨i, rfl⟩ : v ∈ Set.range (s.orderEmbOfFin hs) := by
      rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
    rw [← fullCoords_simplexCoords hs hsP h2, h3, h1]
  exact ⟨_, h4, h2.antisymm fun v hv => (ne_zero_iff_mem_support _ v).1
    ((h4 v hv).trans_ne (inv_pos.2 hk).ne')⟩

end Simplex

/-- A simplex that contains a top simplex of its stratum is this simplex. -/
theorem IsTop.eq_of_subset {s t : Finset ℕ} (hs : P.IsTop s) (hst : s ⊆ t)
    (h : P.label t = P.label s) : t = s := by
  obtain ⟨y, hy, hyc⟩ := hs
  have := P.card_le (h.trans hy)
  exact (Finset.eq_of_subset_of_card_le hst (by omega)).symm

variable {u : P.Space ≃ₜ P.Space} (hP : P.Frontier) (hl : ∀ x, P.labelAt (u x) = P.labelAt x)
  (hu : ∀ x, (P.vertexFinset.card : ℝ) / (P.vertexFinset.card + 1) <
    ∑ v ∈ P.support x.1, (u x).1 v)

include hP hl hu

/-- A homeomorphism close to the identity has local degree one where it takes the barycentre of a
top simplex as its value. -/
theorem exists_hasLocalDegree_one {s : Finset ℕ} (hs : s.card = k + 1) (hsP : P.IsTop s)
    {x₀ : P.Space} (hb : ∀ v ∈ s, (u x₀).1 v = (k + 1 : ℝ)⁻¹) (hbs : P.support (u x₀).1 = s) :
    P.support x₀.1 = s ∧ ∃ h, HasLocalDegree 1 h (simplexCoords hs x₀.1) ∧
      ∀ᶠ y in 𝓝 x₀, P.support y.1 = s → simplexCoords hs (u y).1 = h (simplexCoords hs y.1) := by
  classical
  have hsf : s ∈ P.faces := hbs ▸ (u x₀).2.2.2.1
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hkN : (k + 1 : ℝ) ≤ P.vertexFinset.card := by
    exact_mod_cast hs ▸ Finset.card_le_card (subset_vertexFinset hsf)
  set N : ℝ := (P.vertexFinset.card : ℝ)
  have hN : 0 < N := hk.trans_le hkN
  have hx₀ : P.support x₀.1 = s := by
    refine hsP.eq_of_subset (fun v hv => by_contra fun hvx => ?_) ?_
    · have h1 := hu x₀
      have h2 : ∑ w ∈ P.support x₀.1, (u x₀).1 w + (u x₀).1 v ≤ 1 := by
        rw [← sum_eq_one P (u x₀) subset_rfl (Finset.filter_subset _ _), add_comm,
          ← Finset.sum_insert hvx]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset
          (subset_vertexFinset hsf hv) (Finset.filter_subset _ _)) fun w _ _ => (u x₀).2.1 w
      rw [hb v hv] at h2
      have h3 : (N + 1)⁻¹ ≤ (k + 1 : ℝ)⁻¹ := inv_anti₀ hk (by linarith)
      have h4 : N / (N + 1) = 1 - (N + 1)⁻¹ := by field_simp; ring
      linarith
    · have h1 := hl x₀
      rw [labelAt, labelAt, hbs] at h1
      exact h1.symm
  refine ⟨hx₀, ?_⟩
  obtain ⟨p, hpc, hp⟩ := exists_simplexCoords_eq (P := P) hs hsf
  have hpx : ∀ x : P.Space, P.support x.1 = s → simplexCoords hs x.1 ∈ solidSimplex k :=
    fun x hx i => by
      rw [fullCoords_simplexCoords hs hsf hx.subset]
      exact x.2.1 _
  have hpp : ∀ x : P.Space, P.support x.1 = s → p (simplexCoords hs x.1) = x := fun x hx =>
    eq_of_simplexCoords_eq hs (hp _ (hpx x hx)).1 hx.subset hsf (hp _ (hpx x hx)).2
  let S : P.Space → ℝ := fun z => ∑ w ∈ s, z.1 w
  have hSc : Continuous S := continuous_finsetSum _ fun w _ =>
    (continuous_apply w).comp continuous_subtype_val
  have hS : ∀ v ∈ solidSimplex k, N / (N + 1) < S (u (p v)) := fun v hv =>
    (hu (p v)).trans_le (Finset.sum_le_sum_of_subset_of_nonneg (hp v hv).1
      fun w _ _ => (u (p v)).2.1 w)
  have hS0 : ∀ v ∈ solidSimplex k, 0 < S (u (p v)) := fun v hv =>
    (div_nonneg hN.le (by linarith)).trans_lt (hS v hv)
  let h : (Fin k → ℝ) → Fin k → ℝ := fun v i =>
    (u (p v)).1 (s.orderEmbOfFin hs i.succ) / S (u (p v))
  have hfull : ∀ v ∈ solidSimplex k, ∀ i,
      fullCoords (h v) i = (u (p v)).1 (s.orderEmbOfFin hs i) / S (u (p v)) := fun v hv i => by
    refine Fin.cases ?_ (fun i => rfl) i
    have h1 : S (u (p v)) = ∑ i, (u (p v)).1 (s.orderEmbOfFin hs i) := by
      conv_lhs => rw [show S (u (p v)) = ∑ w ∈ s, (u (p v)).1 w from rfl,
        ← Finset.map_orderEmbOfFin_univ s hs, Finset.sum_map]
      rfl
    rw [Fin.sum_univ_succ] at h1
    have h2 := (hS0 v hv).ne'
    simp only [fullCoords, Fin.cons_zero, h, ← Finset.sum_div]
    rw [eq_div_iff h2, sub_mul, div_mul_cancel₀ _ h2]
    linarith
  have hSone : ∀ z : P.Space, P.support z.1 = s → S z = 1 := fun z hz =>
    sum_eq_one P z (subset_vertexFinset hsf) hz.subset
  set x := simplexCoords hs x₀.1
  have hxC : x ∈ solidSimplex k := hpx x₀ hx₀
  have hpxx : p x = x₀ := hpp x₀ hx₀
  have hpos : ∀ z : P.Space, P.support z.1 = s → ∀ v ∈ s, 0 < z.1 v := fun z hz v hv =>
    (z.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support z v).2 (hz ▸ hv))
  have hmem : ∀ i, s.orderEmbOfFin hs i ∈ s := s.orderEmbOfFin_mem hs
  have hfx : ∀ i, fullCoords (h x) i = (k + 1 : ℝ)⁻¹ := fun i => by
    rw [hfull x hxC, hpxx, hSone _ hbs, div_one, hb _ (hmem i)]
  have hdeg : IsOrientationPreservingAt h x := by
    refine isOrientationPreservingAt_of_frontier convex_solidSimplex isBounded_solidSimplex
      isClosed_solidSimplex ?_ (mem_interior_solidSimplex fun i => ?_)
      (mem_interior_solidSimplex fun i => ?_) (fun y hy hyx => ?_) fun y hy hyx => ?_
    · refine continuousOn_pi.2 fun i => ContinuousOn.div ?_ ?_ fun v hv => (hS0 v hv).ne'
      · exact ((continuous_apply _).comp
          (continuous_subtype_val.comp u.continuous)).comp_continuousOn hpc
      · exact (hSc.comp u.continuous).comp_continuousOn hpc
    · rw [fullCoords_simplexCoords hs hsf hx₀.subset]
      exact hpos x₀ hx₀ _ (hmem i)
    · rw [hfx]
      exact inv_pos.2 hk
    · have h1 : ∀ i, (u (p y)).1 (s.orderEmbOfFin hs i) = (k + 1 : ℝ)⁻¹ * S (u (p y)) := fun i => by
        rw [← hfx i, ← hyx, hfull y hy, div_mul_cancel₀ _ (hS0 y hy).ne']
      have h2 : s ⊆ P.support (u (p y)).1 := fun v hv => by
        obtain ⟨i, rfl⟩ : v ∈ Set.range (s.orderEmbOfFin hs) := by
          rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
        rw [← ne_zero_iff_mem_support, h1]
        exact (mul_pos (inv_pos.2 hk) (hS0 y hy)).ne'
      have h3 : P.support (u (p y)).1 = s := by
        refine hsP.eq_of_subset h2 ?_
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (mem_faces.1 (u (p y)).2.2.2.1)
        obtain ⟨b, hb', -⟩ := id hsP
        have h4 : P.label (P.support (p y).1) = some a := (hl (p y)).symm.trans ha
        rw [ha, hb']
        rcases hP hb' (hp y hy).1 h4 with rfl | h5
        · rfl
        · rcases hP ha h2 hb' with rfl | h6
          · rfl
          · exact absurd h5 h6.not_gt
      have h4 : u (p y) = u x₀ := by
        refine eq_of_simplexCoords_eq hs h3.subset hbs.subset hsf (funext fun i => ?_)
        change (u (p y)).1 _ = (u x₀).1 _
        rw [h1, hSone _ h3, mul_one, hb _ (hmem _)]
      rw [← (hp y hy).2, u.injective h4]
    · obtain ⟨i, hi⟩ := exists_eq_zero_of_mem_frontier hy
      have hyC := isClosed_solidSimplex.frontier_subset hy
      obtain ⟨a, b, ha, hb', hab, he⟩ := hyx
      have h1 := hfx i
      rw [← he, fullCoords_convex _ _ hab, hi, mul_zero, zero_add, hfull y hyC] at h1
      set w := s.orderEmbOfFin hs i
      have h2 : w ∉ P.support (p y).1 := fun hw => (ne_zero_iff_mem_support (p y) w).2 hw (by
        rw [← fullCoords_simplexCoords hs hsf (hp y hyC).1, (hp y hyC).2, hi])
      have h3 : ∑ v ∈ P.support (p y).1, (u (p y)).1 v + (u (p y)).1 w ≤ 1 := by
        rw [← sum_eq_one P (u (p y)) subset_rfl (Finset.filter_subset _ _), add_comm,
          ← Finset.sum_insert h2]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset (subset_vertexFinset hsf
          (hmem i)) (Finset.filter_subset _ _)) fun v _ _ => (u (p y)).2.1 v
      have h4 := hu (p y)
      have h5 := hS y hyC
      have h6 : (u (p y)).1 w < 1 / (N + 1) := by
        have : N / (N + 1) = 1 - 1 / (N + 1) := by field_simp; ring
        linarith
      have h7 : (u (p y)).1 w / S (u (p y)) < (k + 1 : ℝ)⁻¹ := by
        rw [div_lt_iff₀ (hS0 y hyC)]
        refine h6.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left h5.le (inv_nonneg.2 hk.le)))
        rw [inv_mul_eq_div, div_div, div_le_div_iff₀ (by linarith) (by positivity)]
        nlinarith
      have h8 : 0 ≤ (u (p y)).1 w / S (u (p y)) := div_nonneg ((u (p y)).2.1 w) (hS0 y hyC).le
      nlinarith
  refine ⟨h, ⟨.refl ℝ _, by simp [sign_one, ContinuousLinearMap.det], hdeg⟩, ?_⟩
  filter_upwards [u.continuous.continuousAt.eventually (eventually_support_subset (u x₀))]
    with y hy hys
  have h1 : P.support (u y).1 = s := hsP.eq_of_subset (hbs ▸ hy) (by
    have := hl y
    rwa [labelAt, labelAt, hys] at this)
  funext i
  change _ = (u (p (simplexCoords hs y.1))).1 _ / S (u (p (simplexCoords hs y.1)))
  rw [hpp y hys, hSone _ h1, div_one]
  rfl

/-- **Small homeomorphisms keep orientations.**  Let `u` be a homeomorphism that keeps the labels,
such that at the vertices of the simplex of `x` the coordinates of `u x` have a sum greater than
`N / (N + 1)`, where `N` is the number of all vertices.  It keeps the orientations if the points to
which it takes those of top simplices have oriented charts. -/
theorem isTopIso_of_lt_sum (hQ : ∀ k, ∀ y : P.indexSet (k + c), P.IsTop (P.support (u.symm y).1) →
      ∃ e : OpenPartialHomeomorph (P.indexSet (k + c)) (SignedModel (fullSpace k)),
        y ∈ e.source ∧ P.IsOriented Subtype.val e) : IsTopIso u where
  labelAt_eq := hl
  orientation {k s t} hs ht hsP htP x hx hxt := by
    let O : Set (P.indexSet (k + c)) :=
      {y | ∃ e : OpenPartialHomeomorph (P.indexSet (k + c)) (SignedModel (fullSpace k)),
        y ∈ e.source ∧ P.IsOriented Subtype.val e}
    have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun y ⟨d, hy, hd⟩ =>
      mem_of_superset (d.open_source.mem_nhds hy) fun z hz => ⟨d, hz, hd⟩
    have hι := hO.isOpenEmbedding_subtypeVal
    have hpart : P.IsPart (k + c) fun y : O => y.1.1 := ⟨fun y => y.1.2, hι⟩
    have hl' : ∀ y, P.labelAt (u.symm y) = P.labelAt y := fun y => by
      rw [← hl, u.apply_symm_apply]
    have hpart' : P.IsPart (k + c) fun y : O => u.symm y.1.1 := hpart.comp u.symm hl'
    let a : MaximalAtlas (degreeGroupoid (fullSpace k)) O := .generate
      {d | P.IsOriented (fun y : O => y.1.1) d}
      (fun y => by
        obtain ⟨d, hy, hd⟩ := y.2
        have : Nonempty O := ⟨y⟩
        exact ⟨_, IsOriented.comp_isOpenEmbedding hd hι, trivial, hy⟩)
      fun d hd d' hd' => IsOriented.symm_trans_mem hpart hd hd' fun p _ =>
        iff_of_true (by simp [fullSpace]) (by simp [fullSpace])
    have hsf : s ∈ P.faces := hx ▸ x.2.2.2.1
    let q : O → Fin k → ℝ := fun y => simplexCoords hs (u.symm y.1.1).1
    let U : Set O := {y | P.support (u.symm y.1.1).1 = s}
    have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun y hy => by
      filter_upwards [hpart'.eventually_support_eq (z := y) (hy.symm ▸ hsP)] with z hz
      exact hz.trans hy
    have hc : Continuous q := continuous_pi fun i => (continuous_apply _).comp
      (continuous_subtype_val.comp hpart'.continuous)
    have hi : InjOn q U := fun y hy z hz h => hpart'.injective
      (eq_of_simplexCoords_eq hs hy.subset hz.subset hsf h)
    -- the points of the open simplex have charts after the homeomorphism
    have hmem : ∀ z : P.Space, P.support z.1 = s → ∃ y : O, y.1.1 = u z := fun z hz => by
      obtain ⟨b, hb, hbc⟩ := id hsP
      have h1 : u z ∈ P.indexSet (k + c) := ⟨b, by rw [hl, labelAt, hz, hb], by omega⟩
      exact ⟨⟨⟨u z, h1⟩, hQ k ⟨u z, h1⟩ (by rwa [u.symm_apply_apply, hz])⟩, rfl⟩
    have hp : IsPreconnected U := by
      have hind : IsInducing fun y : O => y.1.1 := IsInducing.subtypeVal.comp IsInducing.subtypeVal
      rw [← hind.isPreconnected_image]
      convert (isPreconnected_support_eq P s).image u u.continuous.continuousOn using 1
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, u.apply_symm_apply _⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨y, hy⟩ := hmem z hz
        refine ⟨y, ?_, hy⟩
        change P.support (u.symm y.1.1).1 = s
        rw [hy, u.symm_apply_apply]
        exact hz
    obtain ⟨σ, hσ⟩ :=
      MaximalAtlas.exists_hasSign_of_isPreconnected (a := a) hU hc.continuousOn hi le_rfl hp
    -- the sign of a top simplex in the charts is its own
    have hchart : ∀ {e}, P.IsOriented (fun y : O => y.1.1) e → e ∈ a.charts := fun he =>
      MaximalAtlas.subset_generate (G := degreeGroupoid (fullSpace k)) _ _ he
    have hsign : ∀ y : O, P.support y.1.1.1 = s →
        a.HasSign (P.orient s) (fun y => simplexCoords hs y.1.1.1) y := fun y hy => by
      obtain ⟨d, hyd, hd⟩ := y.2
      have : Nonempty O := ⟨y⟩
      have hd' := IsOriented.comp_isOpenEmbedding hd hι
      obtain ⟨g, hg, hgy⟩ := hd' hs hsP y ⟨trivial, hyd⟩ hy (by simp [fullSpace])
      exact ⟨_, hchart hd', ⟨trivial, hyd⟩, g, hg, hgy⟩
    -- at the barycentre
    obtain ⟨b, hb, hbs⟩ := exists_barycentre (P := P) hs hsf
    obtain ⟨hbx, h, hh, hhy⟩ := exists_hasLocalDegree_one hP hl hu hs hsP (x₀ := u.symm b)
      (by simpa using hb) (by simpa using hbs)
    obtain ⟨y₀, hy₀⟩ := hmem (u.symm b) hbx
    rw [u.apply_symm_apply] at hy₀
    obtain rfl : P.orient s = σ := by
      have h1 := (hσ y₀ (by change P.support (u.symm y₀.1.1).1 = s; rw [hy₀]; exact hbx)).comp
        (τ := 1) (r := h) (by
          change HasLocalDegree 1 h (simplexCoords hs (u.symm y₀.1.1).1)
          rwa [hy₀])
      rw [mul_one] at h1
      refine (hsign y₀ (by rw [hy₀]; exact hbs)).unique le_rfl (h1.congr ?_)
      have h2 : ContinuousAt (fun y : O => u.symm y.1.1) y₀ := hpart'.continuous.continuousAt
      rw [← hy₀] at hhy hbx
      filter_upwards [h2.eventually hhy, hU.mem_nhds hbx] with y h3 h4
      rw [Function.comp_apply]
      refine Eq.trans ?_ (h3 h4)
      rw [u.apply_symm_apply]
    -- at the given point
    obtain ⟨y, hy⟩ := hmem x hx
    obtain ⟨d, hyd, hd⟩ := y.2
    have : Nonempty O := ⟨y⟩
    have hd' := IsOriented.comp_isOpenEmbedding hd hι
    let e := (hι.toOpenPartialHomeomorph _ ≫ₕ d).restrOpen U hU
    have hyU : y ∈ U := by
      change P.support (u.symm y.1.1).1 = s
      rw [hy, u.symm_apply_apply, hx]
    have he : P.IsOriented (fun y : O => u.symm y.1.1) e := fun s' hs' _ z hz hzs _ => by
      obtain rfl : s = s' := hz.2.symm.trans hzs
      have h1 := (hσ z hz.2).exists_hasLocalDegree le_rfl (hchart hd') hz.1
      exact h1
    have he' : P.IsOriented (u ∘ fun y : O => u.symm y.1.1) e := by
      have h1 : (u ∘ fun y : O => u.symm y.1.1) = fun y => y.1.1 :=
        funext fun y => u.apply_symm_apply _
      rw [h1]
      exact fun s' hs' hs'P z hz => hd' hs' hs'P z hz.1
    have h1 := exists_hasLocalDegree_of_isOriented hpart' he he' ⟨⟨trivial, hyd⟩, hyU⟩ hs ht hsP htP
      hyU (by rw [hy, u.symm_apply_apply, hxt])
    rwa [show u.symm y.1.1 = x by rw [hy, u.symm_apply_apply]] at h1

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- The points inside top simplices lie off the ends. -/
theorem notMem_ends_of_isTop {W : DefectBordism M N} {x : W.complex.Space}
    (hx : W.complex.IsTop (W.complex.support x.1)) : x ∉ W.ends := by
  obtain ⟨y, hy, hc⟩ := hx
  rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
  · rw [h, Finset.card_image_of_injOn (W.injOn_in.mono (coe_subset_vertices hs))] at hc
    rw [h, W.label_in s hs] at hy
    have := M.complex.card_le hy
    omega
  · rw [h, Finset.card_image_of_injOn (W.injOn_out.mono (coe_subset_vertices hs))] at hc
    rw [h, W.label_out s hs] at hy
    have := N.complex.card_le hy
    omega

/-- **Small homeomorphisms of a bordism** keep orientations: the simplices have neighbourhoods `U`
such that every homeomorphism that keeps the labels, moves no other points to the ends, and maps
each simplex into its neighbourhood keeps the orientations. -/
theorem exists_isTopIso (W : DefectBordism M N) : ∃ U : Finset ℕ → Set W.complex.Space,
    (∀ s, IsOpen (U s)) ∧ (∀ s x, W.complex.support x.1 ⊆ s → x ∈ U s) ∧
      ∀ u : W.complex.Space ≃ₜ W.complex.Space,
        (∀ x, W.complex.labelAt (u x) = W.complex.labelAt x) → (∀ x, u x ∈ W.ends → x ∈ W.ends) →
          (∀ x, u x ∈ U (W.complex.support x.1)) → IsTopIso u := by
  set m : ℝ := (W.complex.vertexFinset.card : ℝ)
  refine ⟨fun s => {y | m / (m + 1) < ∑ v ∈ s, y.1 v}, fun s => ?_, fun s x hx => ?_,
    fun u hl hends hu => isTopIso_of_lt_sum W.frontier hl hu fun k y hy => ?_⟩
  · exact isOpen_lt continuous_const (continuous_finsetSum _ fun v _ =>
      (continuous_apply v).comp continuous_subtype_val)
  · have h1 : ∑ v ∈ s, x.1 v = 1 := by
      rw [← Finset.sum_subset hx fun v _ hv => eq_zero_of_support_subset x subset_rfl hv]
      exact sum_eq_one _ x (Finset.filter_subset _ _) subset_rfl
    have hm : 0 ≤ m := Nat.cast_nonneg _
    rw [mem_ofPred_eq, h1, div_lt_one (by linarith)]
    linarith
  · exact W.exists_isOriented fun h => notMem_ends_of_isTop hy
      (hends _ (by rwa [u.apply_symm_apply]))

end DefectBordism

end DefectTQFT
