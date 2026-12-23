import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFraming

/-!
# The smoothing step of the framed functions

A family of labelled surfaces whose members over the boundary have critical data in an open class
deforms, keeping these members in the class, to a family whose frame extends smoothly along fibres
at every critical point of the last time.  The frames change by little: as the class is open in
families, it contains all frames near the given ones at the compact set of critical points over
the boundary, tested on the family of all small changes of the frame, over a larger simplex.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.offsetFrame`: a frame changed by coefficients.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_smoothing_step`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField pullFamily pullPoint continuous_pullPoint
  fibre_total_pullFamily)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open scoped Topology unitInterval

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

/-- A simplex with `q` more vertices covers a simplex and a cube. -/
theorem exists_simplex_cover (p q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : C(stdSimplex ℝ (Fin (p + 1 + q)), stdSimplex ℝ (Fin (p + 1))))
      (ψ : C(stdSimplex ℝ (Fin (p + 1 + q)), Fin q → ℝ)),
      (∀ s i, |ψ s i| ≤ δ) ∧ ∀ u v, (∀ i, |v i| ≤ δ) → ∃ s, φ s = u ∧ ψ s = v := by
  set K : ℝ := 4 * q
  let base : stdSimplex ℝ (Fin (p + 1 + q)) → ℝ := fun s ↦ ∑ i : Fin (p + 1), s (Fin.castAdd q i)
  have hbase : Continuous base := continuous_finsetSum _ fun i _ ↦
    (continuous_apply _).comp continuous_subtype_val
  let den : stdSimplex ℝ (Fin (p + 1 + q)) → ℝ := fun s ↦ max (base s) (1 / 2)
  have hden : ∀ s, 0 < den s := fun s ↦ lt_max_of_lt_right one_half_pos
  let φ : C(stdSimplex ℝ (Fin (p + 1 + q)), stdSimplex ℝ (Fin (p + 1))) :=
    ⟨fun s ↦ ⟨fun j ↦ s (Fin.castAdd q j) / den s + (1 - base s / den s) / (p + 1),
      fun j ↦ add_nonneg (div_nonneg (s.2.1 _) (hden s).le)
        (div_nonneg (sub_nonneg.2 ((div_le_one (hden s)).2 (le_max_left _ _))) (by positivity)), by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]
      ring⟩,
    (continuous_pi fun j ↦ (((continuous_apply _).comp continuous_subtype_val).div
      (hbase.max continuous_const) fun s ↦ (hden s).ne').add ((continuous_const.sub
        (hbase.div (hbase.max continuous_const) fun s ↦ (hden s).ne')).div_const _)).subtype_mk _⟩
  let ψ : C(stdSimplex ℝ (Fin (p + 1 + q)), Fin q → ℝ) :=
    ⟨fun s i ↦ max (-δ) (min δ (δ * (K * s (Fin.natAdd (p + 1) i) - 1))),
      continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_const.mul
        ((continuous_const.mul ((continuous_apply _).comp continuous_subtype_val)).sub
          continuous_const)))⟩
  refine ⟨φ, ψ, fun s i ↦ abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
    fun u v hv ↦ ?_⟩
  let e : Fin q → ℝ := fun i ↦ (v i / δ + 1) / K
  have hq : ∀ i : Fin q, 0 < K := fun i ↦ by
    have : (1 : ℝ) ≤ q := mod_cast Fin.pos i
    simp only [K]
    linarith
  have he : ∀ i, 0 ≤ e i ∧ e i ≤ 2 / K := fun i ↦ by
    obtain ⟨h₀, h₁⟩ := abs_le.1 (hv i)
    have h₀' : -1 ≤ v i / δ := by rw [le_div_iff₀ hδ]; linarith
    have h₁' : v i / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
    exact ⟨div_nonneg (by linarith) (hq i).le,
      div_le_div_of_nonneg_right (by linarith) (hq i).le⟩
  have hσ : ∑ i, e i ≤ 1 / 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ (he i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos q with rfl | h
    · norm_num
    · simp only [K]
      field_simp
      norm_num
  let s₀ : Fin (p + 1 + q) → ℝ := Fin.append (fun j ↦ (1 - ∑ i, e i) * u j) e
  have hs₀ : s₀ ∈ stdSimplex ℝ (Fin (p + 1 + q)) := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
      · simp only [s₀, Fin.append_left]
        exact mul_nonneg (by linarith) (u.2.1 j)
      · simp only [s₀, Fin.append_right]
        exact (he j).1
    · rw [Fin.sum_univ_add]
      simp only [s₀, Fin.append_left, Fin.append_right, ← Finset.mul_sum]
      rw [show ∑ j, u j = 1 from u.2.2]
      ring
  have hb : base ⟨s₀, hs₀⟩ = 1 - ∑ i, e i := by
    show ∑ j : Fin (p + 1), s₀ (Fin.castAdd q j) = _
    simp only [s₀, Fin.append_left, ← Finset.mul_sum]
    rw [show ∑ j, u j = 1 from u.2.2, mul_one]
  have hd : den ⟨s₀, hs₀⟩ = 1 - ∑ i, e i := by
    show max (base ⟨s₀, hs₀⟩) (1 / 2) = _
    rw [hb]
    exact max_eq_left (by linarith)
  refine ⟨⟨s₀, hs₀⟩, Subtype.ext (funext fun j ↦ ?_), funext fun i ↦ ?_⟩
  · show s₀ (Fin.castAdd q j) / den ⟨s₀, hs₀⟩ +
      (1 - base ⟨s₀, hs₀⟩ / den ⟨s₀, hs₀⟩) / (p + 1) = u j
    have hne : (1 - ∑ i, e i) ≠ 0 := by linarith
    rw [hd, hb, div_self hne, sub_self, zero_div, add_zero]
    simp only [s₀, Fin.append_left]
    exact mul_div_cancel_left₀ _ hne
  · show max (-δ) (min δ (δ * (K * s₀ (Fin.natAdd (p + 1) i) - 1))) = v i
    simp only [s₀, Fin.append_right, e]
    obtain ⟨h₀, h₁⟩ := abs_le.1 (hv i)
    have := (hq i).ne'
    rw [show δ * (K * ((v i / δ + 1) / K) - 1) = v i by field_simp; ring, min_eq_right h₁,
      max_eq_right h₀]

section Offsets

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A frame changed by coefficients in itself. -/
def offsetFrame (w : Fin 2 → V) (M : Fin 2 × Fin 2 → ℝ) : Fin 2 → V :=
  fun i ↦ w i + ∑ j, M (i, j) • w j

/-- Small coefficients keep a frame independent. -/
theorem linearIndependent_offsetFrame {w : Fin 2 → V} (hw : LinearIndependent ℝ w)
    {M : Fin 2 × Fin 2 → ℝ} (hM : ∀ ij, |M ij| ≤ 1 / 4) :
    LinearIndependent ℝ (offsetFrame w M) := by
  refine Fintype.linearIndependent_iff.2 fun g hg ↦ ?_
  have h := Fintype.linearIndependent_iff.1 hw (fun j ↦ g j + ∑ i, g i * M (i, j)) (by
    rw [← hg]
    simp only [offsetFrame, Fin.sum_univ_two]
    module)
  have h₀ := h 0
  have h₁ := h 1
  simp only [Fin.sum_univ_two] at h₀ h₁
  obtain ⟨a₀, a₁⟩ := abs_le.1 (hM (0, 0))
  obtain ⟨b₀, b₁⟩ := abs_le.1 (hM (0, 1))
  obtain ⟨c₀, c₁⟩ := abs_le.1 (hM (1, 0))
  obtain ⟨d₀, d₁⟩ := abs_le.1 (hM (1, 1))
  have hdet : 0 < (1 + M (0, 0)) * (1 + M (1, 1)) - M (0, 1) * M (1, 0) := by nlinarith
  have e₀ : g 0 * ((1 + M (0, 0)) * (1 + M (1, 1)) - M (0, 1) * M (1, 0)) = 0 := by
    linear_combination (1 + M (1, 1)) * h₀ - M (1, 0) * h₁
  have e₁ : g 1 * ((1 + M (0, 0)) * (1 + M (1, 1)) - M (0, 1) * M (1, 0)) = 0 := by
    linear_combination (1 + M (0, 0)) * h₁ - M (0, 1) * h₀
  exact Fin.forall_fin_two.2 ⟨(mul_eq_zero.1 e₀).resolve_right hdet.ne',
    (mul_eq_zero.1 e₁).resolve_right hdet.ne'⟩

/-- Tuples in the span of a frame are changes of it. -/
theorem exists_offsetFrame_eq {w v : Fin 2 → V}
    (hv : ∀ i, v i ∈ Submodule.span ℝ (range w)) (hw : ∀ i, w i ∈ Submodule.span ℝ (range w)) :
    ∃ M, offsetFrame w M = v := by
  choose c hc using fun i ↦ Submodule.mem_span_range_iff_exists_fun ℝ |>.1
    (Submodule.sub_mem _ (hv i) (hw i))
  exact ⟨fun ij ↦ c ij.1 ij.2, funext fun i ↦ by simp [offsetFrame, hc i]⟩

end Offsets

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}

/-- A family over a larger simplex with the frame changed by coefficients varying over it. -/
theorem exists_offsetFamily (x : StructuredFamily (fieldStructure labelType) m k b)
    {L : SimplexCategory} (φ : C(TopologicalSimplex L.len, TopologicalSimplex b.len))
    (ν : C(TopologicalSimplex L.len, Fin 2 × Fin 2 → ℝ)) (hν : ∀ s ij, |ν s ij| ≤ 1 / 4) :
    ∃ X : StructuredFamily (fieldStructure labelType) m k L, X.family = pullFamily φ x.family ∧
      ∀ (p : Point 2 L.len) (hp : p ∈ X.family.total) (hp' : p ∈ (pullFamily φ x.family).total),
        value X ⟨p, hp⟩ = ((offsetFrame (value x (pullPoint φ x.family ⟨p, hp'⟩)).1 (ν p.2),
          (value x (pullPoint φ x.family ⟨p, hp'⟩)).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) := by
  refine ⟨⟨pullFamily φ x.family, ({
    value := fun p ↦ ((offsetFrame (value x (pullPoint φ x.family p)).1 (ν p.1.2),
      (value x (pullPoint φ x.family p)).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ))
    continuous_value := by
      have h := (x.str : TangentField labelType x.family.total).continuous_value.comp
        (continuous_pullPoint φ x.family)
      have hn : Continuous fun p : (pullFamily φ x.family).total ↦ ν p.1.2 :=
        ν.continuous.comp (continuous_snd.comp continuous_subtype_val)
      refine Continuous.prodMk (continuous_pi fun i ↦ ((continuous_apply i).comp h.fst).add
        (continuous_finsetSum _ fun j _ ↦ ?_)) h.snd
      exact ((continuous_apply (i, j)).comp hn).smul ((continuous_apply j).comp h.fst)
    isAdmissible := fun p ↦ by
      obtain ⟨hi, hmem⟩ := (x.str : TangentField labelType x.family.total).isAdmissible
        (pullPoint φ x.family p)
      rw [show verticalTangent (pullFamily φ x.family).total p.1 =
          verticalTangent x.family.total (pullPoint φ x.family p).1 by
        simp only [verticalTangent, fibre_total_pullFamily]
        rfl]
      exact ⟨linearIndependent_offsetFrame hi (hν p.1.2), fun i ↦ Submodule.add_mem _ (hmem i)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j))⟩ } :
    TangentField labelType (pullFamily φ x.family).total)⟩, rfl, fun _ _ _ ↦ rfl⟩

variable {Q : CriticalData → Prop}

/-- Coordinates of frames tangent to a member determine them. -/
theorem eq_of_projLinear_eq (x : StructuredFamily (fieldStructure labelType) m k b) {N : ℕ}
    (hN : Generic.IsChartBound x.family N) (q : x.family.total) {v v' : Fin 2 → Ambient 2}
    (hv : ∀ i, v i ∈ verticalTangent x.family.total q.1)
    (hv' : ∀ i, v' i ∈ verticalTangent x.family.total q.1)
    (h : (fun i ↦ projLinear 2 N (v i)) = fun i ↦ projLinear 2 N (v' i)) : v = v' := by
  obtain ⟨y, hy⟩ := exists_inclPoint (hN.zero q.1 q.2)
  funext i
  have hv₂ := hv i
  have hv'₂ := hv' i
  rw [← hy, verticalTangent_inclPoint hN.zero] at hv₂ hv'₂
  obtain ⟨z, -, hz⟩ := hv₂
  obtain ⟨z', -, hz'⟩ := hv'₂
  have h₂ := congrFun h i
  simp only [← hz, ← hz', ContinuousLinearMap.coe_coe, projLinear_inclLinear] at h₂
  rw [← hz, ← hz', h₂]

/-- Over a simplex covering the parameters and small coefficients, each point and change of its
frame lie under a point with that frame. -/
theorem exists_point_offsetFamily {x : StructuredFamily (fieldStructure labelType) m k b}
    {L : SimplexCategory} {φ : C(TopologicalSimplex L.len, TopologicalSimplex b.len)}
    {ψ : C(TopologicalSimplex L.len, Fin 4 → ℝ)}
    (hcover : ∀ u v, (∀ i, |v i| ≤ (1 / 4 : ℝ)) → ∃ s, φ s = u ∧ ψ s = v)
    {X : StructuredFamily (fieldStructure labelType) m k L}
    (hXf : X.family = pullFamily φ x.family)
    (hXv : ∀ (p : Point 2 L.len) (hp : p ∈ X.family.total)
      (hp' : p ∈ (pullFamily φ x.family).total), value X ⟨p, hp⟩ =
        ((offsetFrame (value x (pullPoint φ x.family ⟨p, hp'⟩)).1
          (fun ij ↦ ψ p.2 (finProdFinEquiv ij)),
          (value x (pullPoint φ x.family ⟨p, hp'⟩)).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ)))
    (q : x.family.total) (M : Fin 2 × Fin 2 → ℝ) (hM : ∀ ij, |M ij| ≤ 1 / 4) :
    ∃ p : X.family.total, p.1.1 = q.1.1 ∧ φ p.1.2 = q.1.2 ∧
      fibre X.family.total p.1.2 = fibre x.family.total q.1.2 ∧
      value X p = ((offsetFrame (value x q).1 M, (value x q).2) :
        (Fin 2 → Ambient 2) × (ℝ × ℝ)) ∧ (q.1 ∈ criticalPoints x.family 1 →
          p.1 ∈ criticalPoints X.family 1) := by
  let eqv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  obtain ⟨s, hsφ, hsψ⟩ := hcover q.1.2 (fun i ↦ M (eqv.symm i)) fun i ↦ hM _
  have hp' : ((q.1.1, s) : Point 2 _) ∈ (pullFamily φ x.family).total := by
    change q.1.1 ∈ fibre (pullFamily φ x.family).total s
    rw [fibre_total_pullFamily, hsφ]
    exact q.2
  have hfib : fibre X.family.total s = fibre x.family.total q.1.2 := by
    rw [hXf, fibre_total_pullFamily, hsφ]
  have he : pullPoint φ x.family ⟨_, hp'⟩ = q := Subtype.ext (Prod.ext rfl hsφ)
  have hp₀ : ((q.1.1, s) : Point 2 _) ∈ X.family.total := by
    rw [hXf]
    exact hp'
  refine ⟨⟨(q.1.1, s), hp₀⟩, rfl, hsφ, hfib, ?_, fun hq ↦ ⟨hp₀, fun h ↦ hq.2 ?_⟩⟩
  · rw [hXv _ _ hp', he]
    refine Prod.ext ?_ rfl
    exact congrArg (offsetFrame (value x q).1)
      (funext fun ij ↦ (congrFun hsψ (eqv ij)).trans (by simp))
  · simpa [verticalTangent, hfib] using h

/-- Where a family is in the class, its frames differ from all those of critical points with data
outside the class of a family of changed frames. -/
theorem notMem_frameGraph {x : StructuredFamily (fieldStructure labelType) m k b} {N : ℕ}
    (hN : Generic.IsChartBound x.family N) {L : SimplexCategory}
    {φ : C(TopologicalSimplex L.len, TopologicalSimplex b.len)}
    {ν : C(TopologicalSimplex L.len, Fin 2 × Fin 2 → ℝ)}
    {X : StructuredFamily (fieldStructure labelType) m k L}
    (hXf : X.family = pullFamily φ x.family)
    (hXv : ∀ (p : Point 2 L.len) (hp : p ∈ X.family.total)
      (hp' : p ∈ (pullFamily φ x.family).total), value X ⟨p, hp⟩ =
        ((offsetFrame (value x (pullPoint φ x.family ⟨p, hp'⟩)).1 (ν p.2),
          (value x (pullPoint φ x.family ⟨p, hp'⟩)).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ)))
    (q : x.family.total) (hxS : HasCriticalPointsIn Q (atParam x q.1.2)) (p : X.family.total)
    (hp : ¬ IsCriticalIn Q X p) :
    (((projLinear 2 N p.1.1, φ p.1.2), fun i ↦ projLinear 2 N ((value X p).1 i)) :
        (Coords N × TopologicalSimplex b.len) × (Fin 2 → Coords N)) ≠
      ((projLinear 2 N q.1.1, q.1.2), fun i ↦ projLinear 2 N ((value x q).1 i)) := by
  intro he
  obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
  obtain ⟨he₁, hes⟩ := Prod.ext_iff.1 he₁
  have hp' : p.1 ∈ (pullFamily φ x.family).total := hXf ▸ p.2
  have hqp : pullPoint φ x.family ⟨p.1, hp'⟩ = q := by
    refine Subtype.ext (Prod.ext ?_ hes)
    obtain ⟨y, hy⟩ := exists_inclPoint (hN.zero q.1 q.2)
    obtain ⟨y', hy'⟩ := exists_inclPoint (hN.zero _ (pullPoint φ x.family ⟨p.1, hp'⟩).2)
    have h₁ : inclLinear 2 N y.1 = q.1.1 := (congrArg Prod.fst (inclPoint_eq y)).symm.trans
      (congrArg Prod.fst hy)
    have h₂ : inclLinear 2 N y'.1 = p.1.1 := (congrArg Prod.fst (inclPoint_eq y')).symm.trans
      (congrArg Prod.fst hy')
    change projLinear 2 N p.1.1 = projLinear 2 N q.1.1 at he₁
    rw [← h₁, ← h₂, projLinear_inclLinear, projLinear_inclLinear] at he₁
    show p.1.1 = q.1.1
    rw [← h₁, ← h₂, he₁]
  have hfib : fibre X.family.total p.1.2 = fibre x.family.total q.1.2 := by
    refine (congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total p.1.2) hXf).trans ?_
    rw [fibre_total_pullFamily]
    exact congrArg (fun z : x.family.total ↦ fibre x.family.total z.1.2) hqp
  have hv : value X p = value x q := by
    have hX := hXv p.1 p.2 hp'
    rw [hqp] at hX
    refine hX.trans (Prod.ext ?_ rfl)
    refine eq_of_projLinear_eq x hN q (fun i ↦ ?_) (fun i ↦ ?_)
      ((congrArg (fun v : Fin 2 → Ambient 2 ↦ fun i ↦ projLinear 2 N (v i))
        (congrArg Prod.fst hX)).symm.trans he₂)
    all_goals have hmem := ((x.str : TangentField labelType x.family.total).isAdmissible q).2
    · exact Submodule.add_mem _ (hmem i)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j))
    · exact hmem i
  refine hp fun c hc hcr ↦ ?_
  rw [hv] at hc ⊢
  rw [hfib, show p.1.1 = q.1.1 from congrArg (fun z : x.family.total ↦ z.1.1) hqp] at hc
  have hq₀ : ((q.1.1, (stdSimplex.vertex 0 : TopologicalSimplex 0)) : Point 2 0) ∈
      (atParam x q.1.2).family.total := by
    change q.1.1 ∈ fibre (pullFamily _ x.family).total _
    rw [fibre_total_pullFamily]
    exact q.2
  refine hxS ⟨_, hq₀⟩ c ?_ hcr
  change IsFrameChart (fibre (pullFamily _ x.family).total _) _ _ c
  rw [fibre_total_pullFamily]
  exact hc

/-- At a compact set of points a change of the frame with small coordinates has coefficients at
most a quarter. -/
theorem exists_offset_bound (x : StructuredFamily (fieldStructure labelType) m k b) {N : ℕ}
    (hN : Generic.IsChartBound x.family N) {T : Set x.family.total} (hT : IsCompact T) :
    ∃ r > 0, ∀ q ∈ T, ∀ M : Fin 2 × Fin 2 → ℝ,
      dist (fun i ↦ projLinear 2 N (offsetFrame (value x q).1 M i))
        (fun i ↦ projLinear 2 N ((value x q).1 i)) < r → ‖M‖ ≤ 1 / 4 := by
  let co : (Fin 2 → Ambient 2) → Fin 2 → Coords N := fun v i ↦ projLinear 2 N (v i)
  let off : x.family.total × (Fin 2 × Fin 2 → ℝ) → Fin 2 → Coords N := fun z i ↦
    ∑ j, z.2 (i, j) • projLinear 2 N ((value x z.1).1 j)
  have hoff : Continuous off := continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply (i, j)).comp continuous_snd).smul ((projLinear 2 N).continuous.comp
      ((continuous_apply j).comp
        ((x.str : TangentField labelType x.family.total).continuous_value.fst.comp continuous_fst)))
  let sph : Set (x.family.total × (Fin 2 × Fin 2 → ℝ)) := T ×ˢ Metric.sphere 0 (1 / 4)
  have hsph : IsCompact sph := hT.prod (isCompact_sphere _ _)
  have hzero : (0 : Fin 2 → Coords N) ∉ off '' sph := by
    rintro ⟨⟨q, M⟩, ⟨-, hM⟩, h0⟩
    have hmem := ((x.str : TangentField labelType x.family.total).isAdmissible q).2
    have hM4 : ∀ ij, |M ij| ≤ 1 / 4 := fun ij ↦ by
      simpa [mem_sphere_zero_iff_norm.1 hM] using norm_le_pi_norm M ij
    have h : offsetFrame (value x q).1 M = (value x q).1 := by
      refine eq_of_projLinear_eq x hN q (fun i ↦ Submodule.add_mem _ (hmem i)
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j))) hmem (funext fun i ↦ ?_)
      have h₁ : ∑ j, M (i, j) • projLinear 2 N ((value x q).1 j) = 0 := congrFun h0 i
      simp only [offsetFrame, map_add, map_sum, map_smul, h₁, add_zero]
    have hM0 : M = 0 := funext fun ij ↦ by
      have h₁ := congrFun h ij.1
      simp only [offsetFrame, add_eq_left] at h₁
      exact Fintype.linearIndependent_iff.1
        ((x.str : TangentField labelType x.family.total).isAdmissible q).1 _ h₁ ij.2
    rw [hM0, mem_sphere_zero_iff_norm, norm_zero] at hM
    norm_num at hM
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (hsph.image hoff).isClosed.isOpen_compl 0 hzero
  refine ⟨r, hr, fun q hqT M hd ↦ ?_⟩
  have hcoM : ∀ i, co (offsetFrame (value x q).1 M) i - co (value x q).1 i = off (q, M) i :=
      fun i ↦ by
    simp [co, off, offsetFrame]
  have hdist : dist (off (q, M)) 0 =
      dist (co (offsetFrame (value x q).1 M)) (co (value x q).1) := by
    rw [dist_zero_right, dist_eq_norm]
    exact congrArg _ (funext fun i ↦ (hcoM i).symm)
  by_contra hlt
  push Not at hlt
  have ht : (1 / 4 : ℝ) / ‖M‖ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith [norm_nonneg M])).2 hlt.le⟩
  refine hrsub ?_ ⟨(q, ((1 / 4 : ℝ) / ‖M‖) • M), ⟨hqT, mem_sphere_zero_iff_norm.2 ?_⟩, rfl⟩
  · have hlin : off (q, ((1 / 4 : ℝ) / ‖M‖) • M) = ((1 / 4 : ℝ) / ‖M‖) • off (q, M) :=
      funext fun i ↦ by simp [off, smul_smul]
    rw [Metric.mem_ball, dist_zero_right, hlin, norm_smul, Real.norm_of_nonneg ht.1,
      ← dist_zero_right (off (q, M)), hdist]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hd
  · rw [norm_smul, Real.norm_of_nonneg ht.1, div_mul_cancel₀ _ (by linarith [norm_nonneg M])]

/-- **Nearby frames stay in an open class.** When a class of critical data is open in families,
every frame near enough to that of a family at its critical points over a closed set of parameters
at which the members are in the class has data in the class. -/
theorem exists_frame_tolerance
    (hQ : IsOpenCondition Q)
    (x : StructuredFamily (fieldStructure labelType) m k b) {N : ℕ}
    (hN : Generic.IsChartBound x.family N) {S : Set (TopologicalSimplex b.len)} (hS : IsClosed S)
    (hxS : ∀ s ∈ S, HasCriticalPointsIn Q (atParam x s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : x.family.total), q.1.2 ∈ S → ∀ v : Fin 2 → Ambient 2,
      LinearIndependent ℝ v → (∀ i, v i ∈ verticalTangent x.family.total q.1) →
      dist (fun i ↦ projLinear 2 N (v i)) (fun i ↦ projLinear 2 N ((value x q).1 i)) < ε →
      ∀ c, IsFrameChart (fibre x.family.total q.1.2) q.1.1 v c →
        fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 → Q (criticalData c (value x q).2) := by
  classical
  obtain ⟨φ, ψ, hψ, hcover⟩ := exists_simplex_cover b.len 4 (δ := 1 / 4) (by norm_num)
  let eqv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  let ν : C(TopologicalSimplex (SimplexCategory.mk (b.len + 4)).len, Fin 2 × Fin 2 → ℝ) :=
    ⟨fun s ij ↦ ψ s (eqv ij), continuous_pi fun ij ↦ (continuous_apply _).comp ψ.continuous⟩
  obtain ⟨X, hXf, hXv⟩ :=
    exists_offsetFamily x (L := SimplexCategory.mk (b.len + 4)) φ ν fun s ij ↦ hψ s _
  -- the compact sets: critical points over `S`, the bad frames, the sphere of coefficients
  have hcrit := isCompact_criticalPoints x.family (i₀ := (1 : Fin 2))
    (fun i ↦ Fin.le_last i)
  let T : Set x.family.total := {q | q.1 ∈ criticalPoints x.family 1 ∧ q.1.2 ∈ S}
  have hT : IsCompact T := by
    refine Subtype.isCompact_iff.2 ?_
    convert hcrit.inter_right (hS.preimage continuous_snd) using 1
    exact subset_antisymm (by rintro _ ⟨q, ⟨h, h'⟩, rfl⟩; exact ⟨h, h'⟩)
      fun p hp ↦ ⟨⟨p, hp.1.1⟩, ⟨hp.1, hp.2⟩, rfl⟩
  let bad : Set X.family.total :=
    {p | p.1 ∈ criticalPoints X.family 1} \ {p | IsCriticalIn Q X p}
  have hbad : IsCompact bad := by
    refine IsCompact.diff ?_ ((isPointProperty_isCriticalIn hQ).isOpen X)
    refine Subtype.isCompact_iff.2 ?_
    convert isCompact_criticalPoints X.family (i₀ := (1 : Fin 2)) (fun i ↦ Fin.le_last i) using 1
    exact subset_antisymm (by rintro _ ⟨q, h, rfl⟩; exact h) fun p hp ↦ ⟨⟨p, hp.1⟩, hp, rfl⟩
  let co : (Fin 2 → Ambient 2) → Fin 2 → Coords N := fun v i ↦ projLinear 2 N (v i)
  have hco : Continuous co :=
    continuous_pi fun i ↦ (projLinear 2 N).continuous.comp (continuous_apply i)
  let κ : x.family.total → (Coords N × TopologicalSimplex b.len) × (Fin 2 → Coords N) := fun q ↦
    ((projLinear 2 N q.1.1, q.1.2), co (value x q).1)
  have hκ : Continuous κ := (((projLinear 2 N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).prodMk
        (hco.comp (x.str : TangentField labelType x.family.total).continuous_value.fst)
  let κ' : X.family.total → (Coords N × TopologicalSimplex b.len) × (Fin 2 → Coords N) := fun p ↦
    ((projLinear 2 N p.1.1, φ p.1.2), co (value X p).1)
  have hκ' : Continuous κ' := (((projLinear 2 N).continuous.comp
    (continuous_fst.comp continuous_subtype_val)).prodMk
      (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        (hco.comp (X.str : TangentField labelType X.family.total).continuous_value.fst)
  obtain ⟨δ, hδ, hδsub⟩ := (hT.image hκ).exists_thickening_subset_open
    (hbad.image hκ').isClosed.isOpen_compl (by
      rintro _ ⟨q, ⟨-, hqS⟩, rfl⟩ ⟨p, hp, he⟩
      exact notMem_frameGraph hN hXf hXv q (hxS _ hqS) p hp.2 he)
  obtain ⟨r, hr, hbound⟩ := exists_offset_bound x hN hT
  refine ⟨min δ r, lt_min hδ hr, fun q hqS v hvi hv hd c hc hcr ↦ ?_⟩
  have hw := ((x.str : TangentField labelType x.family.total).isAdmissible q).2
  obtain ⟨M, hM⟩ := exists_offsetFrame_eq (w := (value x q).1) (v := v)
    (fun i ↦ (Slices.span_frame_eq x q).ge (hv i)) fun i ↦ Submodule.subset_span (mem_range_self i)
  have hqT : q ∈ T := by
    refine ⟨(mem_criticalPoints_iff q).2 fun i ↦ ?_, hqS⟩
    obtain ⟨hd₂, hfin⟩ := x.family.finrank_verticalTangent_total q.2
    have hspan : Submodule.span ℝ (range v) = verticalTangent x.family.total q.1 :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hv))
        (by rw [finrank_span_eq_card hvi, hd₂, Fintype.card_fin])
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan.ge (hw i))
    rw [← hg]
    simp [Fin.sum_univ_two, (Slices.fderiv_lastTime_eq_zero_iff hc).1 hcr]
  have hM4 : ‖M‖ ≤ 1 / 4 := hbound q hqT M (by rw [hM]; exact hd.trans_le (min_le_right _ _))
  obtain ⟨p, hp₁, hp₂, hpfib, hpv, hpcrit⟩ := exists_point_offsetFamily hcover hXf hXv q M fun ij ↦
    (norm_le_pi_norm M ij).trans hM4
  by_contra hQc
  refine hδsub (Metric.mem_thickening_iff.2 ⟨κ q, mem_image_of_mem κ hqT, ?_⟩)
    ⟨p, ⟨hpcrit hqT.1, fun hgood ↦ hQc ?_⟩, rfl⟩
  · show dist ((projLinear 2 N p.1.1, φ p.1.2), co (value X p).1)
      ((projLinear 2 N q.1.1, q.1.2), co (value x q).1) < δ
    rw [hpv, hp₁, hp₂, hM]
    simpa [Prod.dist_eq, hδ] using hd.trans_le (min_le_left _ _)
  · have := hgood c
    rw [hpv, hpfib, hp₁, hM] at this
    exact this hc hcr

/-- **The smoothing step.** A family whose members over a closed set of parameters have critical
data in an open class deforms, keeping them there, to one with an extended frame. -/
theorem exists_smoothing_step
    (hQ : IsOpenCondition Q)
    (x : StructuredFamily (fieldStructure labelType) m k b) {S : Set (TopologicalSimplex b.len)}
    (hS : IsClosed S) (hxS : ∀ s ∈ S, HasCriticalPointsIn Q (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.KeepsOver (HasCriticalPointsIn Q) S ∧ ∃ N, HasExtendedFrame y N := by
  obtain ⟨N, hN⟩ := Generic.exists_isChartBound x.family
  obtain ⟨ε, hε, htol⟩ := exists_frame_tolerance hQ x hN hS hxS
  have hC := isCompact_criticalSet hN
  obtain ⟨G, hnat, hfam, hlab, hdist, hfix, hext⟩ := exists_smooth_framing x hN hC
    criticalSet_subset (A := (∅ : Set (TopologicalSimplex b.len))) isClosed_empty
    (fun q _ h ↦ h.elim) (ε := fun _ ↦ ε) continuousOn_const fun _ _ ↦ hε
  let y := G b (ContinuousMap.id _) (ContinuousMap.const _ 1)
  let D : Tower.Deformation x y := {
    family := G
    natural := hnat
    start := fun u r hr ↦ hfix u r fun t ↦ Or.inl (hr t)
    finish := fun u r hr ↦ by
      rw [hnat]
      exact congrArg₂ (G _) (ContinuousMap.id_comp u).symm (ContinuousMap.ext hr) }
  refine ⟨y, D, fun s hs t ↦ ?_, N, ?_⟩
  swap
  · have hyN : Generic.IsChartBound y.family N := (hfam (ContinuousMap.id _) _).symm ▸ hN.pull _
    have hcrit : criticalSet y N = criticalSet x N := by
      have htot : y.family.total = x.family.total := by
        rw [hfam (ContinuousMap.id _) _]
        exact Set.ext fun p ↦ by
          change p.1 ∈ fibre (pullFamily _ x.family).total p.2 ↔ _
          rw [fibre_total_pullFamily]
          rfl
      rw [criticalSet_eq_image hyN, criticalSet_eq_image hN]
      exact congrArg _ (by simp only [criticalPoints, htot])
    obtain ⟨W, f, hW, hCW, hf, he⟩ := exists_smooth_extension hC (w := frameCoords y N)
      (S := inclPoint N ⁻¹' y.family.total) fun q hq ↦
        let ⟨_, _, hf', hqW'⟩ :=
          hext (ContinuousMap.id _) (ContinuousMap.const _ 1) (fun _ ↦ rfl) q (Or.inl hq)
        hf'.isSmoothableAt_frameCoords hqW'
    refine ⟨hyN, W, f, ⟨hW, hf, fun z hz h i ↦ ?_⟩, hcrit ▸ hCW⟩
    rw [← congrFun (he ⟨hz, h⟩) i, inclLinear_frameCoords hyN h]
  intro p c hc hcr
  let u : C(TopologicalSimplex (SimplexCategory.mk 0).len, TopologicalSimplex b.len) :=
    ContinuousMap.const _ s
  have hp : p.1 ∈ (pullFamily u x.family).total := hfam u _ ▸ p.2
  have hfib : fibre (D.member s t).family.total p.1.2 = fibre x.family.total s := by
    refine (congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total p.1.2)
      (hfam u (ContinuousMap.const _ t))).trans ?_
    rw [fibre_total_pullFamily]
    rfl
  have hadm := ((D.member s t).str : TangentField labelType _).isAdmissible p
  have hT : verticalTangent (D.member s t).family.total p.1 =
      verticalTangent x.family.total (pullPoint u x.family ⟨p.1, hp⟩).1 := by
    simp only [verticalTangent, hfib]
    rfl
  have hlab' : (value (D.member s t) p).2 = (value x (pullPoint u x.family ⟨p.1, hp⟩)).2 :=
    hlab u _ p.1 p.2 hp
  rw [hlab']
  rw [hfib] at hc
  exact htol (pullPoint u x.family ⟨p.1, hp⟩) hs _ hadm.1 (fun i ↦ hT ▸ hadm.2 i)
    (hdist u _ p.1 p.2 hp) c hc hcr

end CobordismLow.DimensionTwo.Framed
