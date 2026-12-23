import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Model
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.ExistenceRotation
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.HalfTwist

/-!
# Tests for the standard punctured spheres `Q_n` and their labellings

* Existence of `Q_n` for every `n ≥ 1`, and general properties: the number of boundary circles,
  compactness, the Lagrangian, the marked points and the symmetry of the boundary
  parametrisations.
* Uniqueness: the identification of the circles and the numbering are determined by the chart,
  and two standard surfaces with `n` boundary circles are homeomorphic by a homeomorphism that
  respects the charts and the numbered, parametrised boundary circles.
* The disc `Q_1`, the annulus `Q_2` and the pair of pants `Q_3`, with their chart images and
  boundary parametrisations. The disc is an extended disc (`ExtendedSurface.IsDisk`), and the
  annulus is an extended annulus (`ExtendedSurface.IsAnnulus`), homeomorphic to the annulus
  `1 ≤ |x| ≤ 2` of the plane.
* The labelled surfaces `D_a`, `A_ab`, `P_abc`, and the morphisms that mapping classes induce
  between them: the framing shift, and the types of the morphisms induced by an exchange of two
  boundary circles and by a rotation of the three boundary circles of the pair of pants.
* A rotation, built: the standard surface of `StandardSurfaceConstruction.exists_chart_rotation`
  has a mapping class that moves each boundary circle to the next one. It induces `A_ab → A_ba`
  and `P_abc → P_cab`, and every morphism of labelled surfaces over it carries the labels along
  in this direction: there is none `A_ab → A_ab` or `P_abc → P_bca` over it when `a ≠ b`.
* The Dehn twist `T_1` and the braiding `B_12` of the pair of pants, built on a surface of
  `StandardSurfaceConstruction`: they induce `P_abc → P_abc` and `P_abc → P_bac`, and no morphism
  over either of them interchanges these two targets when `a ≠ b`.
* Seams: their ends on the disc, the annulus and the pair of pants, the range of the angle, their
  existence for every number of circles and on the disc for every admissible angle, and two kinds
  of arcs that are no seams: one arc used twice, and an arc that touches the boundary.
-/

namespace ModularFunctor.StandardSurface

open Complex ComplexConjugate Set

variable {n : ℕ}

/-- For every `n ≥ 1` there is a standard surface with `n` boundary circles: the charted surface
of `StandardSurfaceConstruction.exists_chart`. -/
theorem nonempty_succ (n : ℕ) : Nonempty (StandardSurface (n + 1)) := by
  obtain ⟨Y, κ, e, ν, hv, hr, hp, hf, -⟩ :=
    StandardSurfaceConstruction.exists_chart (n + 1) n.succ_pos
  exact ⟨⟨Y, κ, hv, hr, e, ν, hp, hf⟩⟩

/-- The chart is onto the plane model: its values are exactly the points of `modelSurface n`. -/
theorem range_chart (Q : StandardSurface n) :
    Set.range (fun x => (Q.chart x : ℂ)) = modelSurface n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact (Q.chart x).2
  · intro hz
    exact ⟨Q.chart.symm ⟨z, hz⟩, by simp⟩

/-- A standard surface `Q_n` has exactly `n` boundary circles. -/
theorem card_boundaryIndex (Q : StandardSurface n) : Nat.card Q.boundaryIndex = n := by
  rw [← Nat.card_congr Q.numbering]
  simp

/-- The index is determined by the surface: a disc is not an annulus. -/
theorem toExtendedSurface_ne (Q₁ : StandardSurface 1) (Q₂ : StandardSurface 2) :
    Q₁.toExtendedSurface ≠ Q₂.toExtendedSurface := by
  intro h
  have h' := congrArg (fun Y : ExtendedSurface => Nat.card Y.boundaryIndex) h
  simp only [card_boundaryIndex] at h'
  omega

/-- A standard surface is compact. -/
theorem compactSpace_carrier (Q : StandardSurface n) : CompactSpace Q.carrier := by
  have hc : IsCompact (modelSurface n) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
      have h2 : IsClosed {z : ℂ | ∀ j : Fin n, (j : ℕ) ≠ 0 →
          modelRadius n ≤ ‖z - modelCentre n j‖} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
      simpa using hz.1
  have : CompactSpace (modelSurface n) := isCompact_iff_compactSpace.mp hc
  exact Q.chart.symm.compactSpace

/-- The form of a standard surface is zero, so its Lagrangian is the whole first homology. -/
theorem lagrangian_eq_top (Q : StandardSurface n) : Q.lagrangian = ⊤ :=
  top_le_iff.mp (Q.maximal_isotropic.2 (y := ⊤)
    (fun x _ y _ => by rw [Q.form_eq_zero]; rfl) le_top)

/-- The outer boundary circle is charted onto the unit circle. -/
theorem norm_chart_param_zero (Q : StandardSurface (n + 1)) (t : stdPLCircle) :
    ‖(Q.chart (Q.param (Q.numbering 0) t) : ℂ)‖ = 1 := by
  rw [Q.chart_param 0 t]
  simp [modelParam, Circle.norm_coe]

/-- The three vertices of the outer boundary circle are charted to the cube roots of unity, in
the counterclockwise order: the `k`-th vertex goes to the point of angle `2 π k / 3`. -/
theorem chart_param_zero_vertex (Q : StandardSurface (n + 1)) (k : Fin (2 + 1))
    (x : stdPLCircle) (hx : (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1) :
    (Q.chart (Q.param (Q.numbering 0) x) : ℂ) = Circle.exp (2 * Real.pi * (k : ℕ) / 3) := by
  rw [Q.chart_param 0 x, Q.circle_vertex x k hx]
  simp [modelParam]

/-- The reflection of a boundary circle is complex conjugation in the chart. -/
theorem chart_param_reflect (Q : StandardSurface n) (j : Fin n) (t : stdPLCircle) :
    (Q.chart (Q.param (Q.numbering j) (stdPLCircle.reflect t)) : ℂ) =
      conj (Q.chart (Q.param (Q.numbering j) t) : ℂ) := by
  have hc : conj (modelCentre n j) = modelCentre n j := Complex.conj_ofReal _
  rw [Q.chart_param, Q.chart_param, Q.circle_reflect]
  unfold modelParam
  split_ifs
  · rfl
  · rw [map_add, map_mul, hc, Complex.conj_ofReal]

/-! ### The data of a standard surface are determined by its chart -/

/-- The identification of the standard PL circle with the unit circle is no further choice: it is
the chart on the boundary circle numbered `0`. -/
theorem coe_circle (Q : StandardSurface (n + 1)) (t : stdPLCircle) :
    (Q.circle t : ℂ) = Q.chart (Q.param (Q.numbering 0) t) := by
  rw [Q.chart_param 0 t]
  simp [modelParam]

/-- Different boundary circles of the plane model are disjoint. -/
theorem modelParam_injective_left {j k : Fin n} {u w : Circle}
    (h : modelParam n j u = modelParam n k w) : j = k := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => by subst h0; exact j.elim0)
  -- an inner circle lies in the open unit disc
  have hin : ∀ (i : Fin n) (v : Circle), (i : ℕ) ≠ 0 → ‖modelParam n i v‖ < 1 := by
    intro i v hi
    have hi1 : (1 : ℝ) ≤ (i : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
    have hi2 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hc : ‖modelCentre n i‖ ≤ 1 - 2 / n := by
      rw [modelCentre, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor
      · rw [le_div_iff₀ hn]
        have : (1 - 2 / (n : ℝ)) * n = n - 2 := by field_simp
        nlinarith
      · rw [div_le_iff₀ hn]
        have : (1 - 2 / (n : ℝ)) * n = n - 2 := by field_simp
        nlinarith
    have hr : ‖(modelRadius n : ℂ) * conj (v : ℂ)‖ = 1 / (2 * n) := by
      rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, modelRadius, abs_of_pos (by positivity)]
    have h2 : (2 : ℝ) / n = 4 * (1 / (2 * n)) := by field_simp; ring
    have h3 : (0 : ℝ) < 1 / (2 * n) := by positivity
    calc ‖modelParam n i v‖ = ‖modelCentre n i + (modelRadius n : ℂ) * conj (v : ℂ)‖ := by
          simp [modelParam, hi]
      _ ≤ ‖modelCentre n i‖ + ‖(modelRadius n : ℂ) * conj (v : ℂ)‖ := norm_add_le _ _
      _ < 1 := by rw [hr]; linarith
  have hout : ∀ (i : Fin n) (v : Circle), (i : ℕ) = 0 → ‖modelParam n i v‖ = 1 := by
    intro i v hi
    rw [modelParam, if_pos hi, Circle.norm_coe]
  by_cases hj : (j : ℕ) = 0
  · by_cases hk : (k : ℕ) = 0
    · exact Fin.ext (hj.trans hk.symm)
    · have := hin k w hk
      rw [← h, hout j u hj] at this
      exact absurd this (lt_irrefl _)
  · by_cases hk : (k : ℕ) = 0
    · have := hin j u hj
      rw [h, hout k w hk] at this
      exact absurd this (lt_irrefl _)
    · -- two inner circles with different centres are further apart than their diameter
      by_contra hjk
      have hjk' : (j : ℕ) ≠ (k : ℕ) := fun h' => hjk (Fin.ext h')
      have hd : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by
        have : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (k : ℕ)| :=
          Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hjk'))
        exact_mod_cast this
      have hc : ‖modelCentre n j - modelCentre n k‖ = 2 * |((j : ℕ) : ℝ) - (k : ℕ)| / n := by
        rw [modelCentre, modelCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : (2 * ((j : ℕ) : ℝ) - n) / n - (2 * ((k : ℕ) : ℝ) - n) / n =
            2 * (((j : ℕ) : ℝ) - (k : ℕ)) / n := by field_simp; ring
        rw [this, abs_div, abs_mul, abs_of_pos hn, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hr : ∀ v : Circle, ‖(modelRadius n : ℂ) * conj (v : ℂ)‖ = 1 / (2 * n) := fun v => by
        rw [norm_mul, RCLike.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs, modelRadius, abs_of_pos (by positivity)]
      have h1 : modelCentre n j - modelCentre n k =
          (modelRadius n : ℂ) * conj (w : ℂ) - (modelRadius n : ℂ) * conj (u : ℂ) := by
        have h' := h
        simp only [modelParam, hj, hk, if_false] at h'
        linear_combination h'
      have h2 := norm_sub_le ((modelRadius n : ℂ) * conj (w : ℂ))
        ((modelRadius n : ℂ) * conj (u : ℂ))
      rw [← h1, hc, hr, hr] at h2
      have h3 : 2 * |((j : ℕ) : ℝ) - (k : ℕ)| / n ≥ 2 / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        linarith
      have h4 : (2 : ℝ) / n = 4 * (1 / (2 * n)) := by field_simp; ring
      have h5 : (0 : ℝ) < 1 / (2 * n) := by positivity
      linarith

/-- The numbering is no further choice: the boundary circle numbered `j` is the only one that
the chart takes to the `j`-th boundary circle of the plane model. -/
theorem eq_numbering_of_chart_param (Q : StandardSurface n) {j : Fin n} {i : Q.boundaryIndex}
    {t : stdPLCircle} {w : Circle} (h : (Q.chart (Q.param i t) : ℂ) = modelParam n j w) :
    i = Q.numbering j := by
  obtain ⟨k, rfl⟩ := Q.numbering.surjective i
  rw [Q.chart_param k t] at h
  rw [modelParam_injective_left h]

/-- A standard surface with `n` boundary circles is unique up to homeomorphism: between two of
them there is a homeomorphism that commutes with the charts and takes the boundary circle
numbered `j`, with its parametrisation, to the boundary circle numbered `j`. -/
theorem exists_homeomorph (Q Q' : StandardSurface n) :
    ∃ h : Q.carrier ≃ₜ Q'.carrier, (∀ x, (Q'.chart (h x) : ℂ) = Q.chart x) ∧
      ∀ j t, h (Q.param (Q.numbering j) t) =
        Q'.param (Q'.numbering j) (Q'.circle.symm (Q.circle t)) := by
  refine ⟨Q.chart.trans Q'.chart.symm, fun x => by simp, fun j t => ?_⟩
  apply Q'.chart.injective
  apply Subtype.ext
  rw [Q'.chart_param, Equiv.apply_symm_apply, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply, Q.chart_param]

/-! ### The disc, the annulus and the pair of pants -/

/-- The standard disc `Q_1`: charted onto the closed unit disc, with one boundary circle, whose
vertices go to the cube roots of unity in the counterclockwise order. -/
theorem exists_disc : ∃ Q : StandardSurface 1,
    Set.range (fun x => (Q.chart x : ℂ)) = Metric.closedBall 0 1 ∧
    Nat.card Q.boundaryIndex = 1 ∧
    ∀ (k : Fin (2 + 1)) (x : stdPLCircle), (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 →
      (Q.chart (Q.param (Q.numbering 0) x) : ℂ) = Circle.exp (2 * Real.pi * (k : ℕ) / 3) := by
  obtain ⟨Q⟩ := nonempty_succ 0
  refine ⟨Q, ?_, card_boundaryIndex Q, fun k x hx => chart_param_zero_vertex Q k x hx⟩
  rw [range_chart]
  ext z
  simp [modelSurface]

/-- The plane model of the annulus is the annulus `1/4 ≤ |z| ≤ 1`. -/
theorem modelSurface_two : modelSurface 2 = {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} := by
  ext z
  simp [modelSurface, modelRadius, modelCentre, Fin.forall_fin_two, and_comm]
  norm_num

/-- The standard annulus `Q_2`: charted onto the annulus `1/4 ≤ |z| ≤ 1`, with two boundary
circles; the vertices of the outer one go to the cube roots of unity counterclockwise, those of
the inner one to the points `exp (-2 π i k / 3) / 4`, clockwise. -/
theorem exists_annulus : ∃ Q : StandardSurface 2,
    Set.range (fun x => (Q.chart x : ℂ)) = {z | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ∧
    Nat.card Q.boundaryIndex = 2 ∧
    ∀ (k : Fin (2 + 1)) (x : stdPLCircle), (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 →
      (Q.chart (Q.param (Q.numbering 0) x) : ℂ) = Circle.exp (2 * Real.pi * (k : ℕ) / 3) ∧
      (Q.chart (Q.param (Q.numbering 1) x) : ℂ) =
        1 / 4 * (Circle.exp (-(2 * Real.pi * (k : ℕ) / 3)) : ℂ) := by
  obtain ⟨Q⟩ := nonempty_succ 1
  refine ⟨Q, ?_, card_boundaryIndex Q, fun k x hx => ⟨chart_param_zero_vertex Q k x hx, ?_⟩⟩
  · rw [range_chart, modelSurface_two]
  · have h1 : ∀ w : ℂ, modelParam (1 + 1) 1 w = 1 / 4 * conj w := fun w => by
      simp [modelParam, modelRadius, modelCentre]
      norm_num
    rw [Q.chart_param 1 x, Q.circle_vertex x k hx, h1, Circle.exp_neg, Circle.coe_inv_eq_conj]

/-- The standard pair of pants `Q_3`: charted onto the unit disc without the open discs of radius
`1/6` about `-1/3` and `1/3`, with three boundary circles. -/
theorem exists_pants : ∃ Q : StandardSurface 3,
    Set.range (fun x => (Q.chart x : ℂ)) =
      {z | ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z + 1 / 3‖ ∧ 1 / 6 ≤ ‖z - 1 / 3‖} ∧
    Nat.card Q.boundaryIndex = 3 := by
  obtain ⟨Q⟩ := nonempty_succ 2
  refine ⟨Q, ?_, card_boundaryIndex Q⟩
  rw [range_chart]
  ext z
  simp [modelSurface, modelRadius, modelCentre, Fin.forall_fin_succ]
  norm_num

/-! ### The disc and the annulus among the extended surfaces -/

/-- The standard disc `Q_1` is an extended disc: the chart, read in the Euclidean plane, is a
homeomorphism onto the closed unit disc that takes the only boundary circle onto the unit
circle. -/
theorem isDisk (Q : StandardSurface 1) : Q.toExtendedSurface.IsDisk := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hmem : ∀ z : ℂ, z ∈ modelSurface 1 ↔
      ι.toHomeomorph z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro z
    simp [modelSurface]
  refine ⟨Q.chart.trans (Homeomorph.subtype ι.toHomeomorph hmem), Q.numbering 0, fun j => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := Q.numbering.surjective j
    rw [Subsingleton.elim k 0]
  · ext v
    simp only [Set.mem_range, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨t, rfl⟩
      show ‖ι (Q.chart (Q.param (Q.numbering 0) t) : ℂ)‖ = 1
      rw [ι.norm_map]
      exact norm_chart_param_zero (n := 0) Q t
    · intro hv
      have hz : ‖ι.symm v‖ = 1 := by rw [ι.symm.norm_map]; exact hv
      obtain ⟨w, hw⟩ : ∃ w : Circle, (w : ℂ) = ι.symm v :=
        ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
      refine ⟨Q.circle.symm w, ?_⟩
      show ι (Q.chart (Q.param (Q.numbering 0) _) : ℂ) = v
      rw [Q.chart_param 0, Equiv.apply_symm_apply]
      simp [modelParam, hw]

/-- The annulus `1/4 ≤ |z| ≤ 1` is homeomorphic to the annulus `1 ≤ |z| ≤ 2`, by the map that
stretches the radius `r` to `(4 r + 2) / 3`. -/
noncomputable def annulusHomeomorph :
    {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ≃ₜ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} where
  toFun z := ⟨((4 * ‖(z : ℂ)‖ + 2) / (3 * ‖(z : ℂ)‖)) • (z : ℂ), by
    obtain ⟨z, h1, h2⟩ := z
    have h0 : 0 < ‖z‖ := by linarith
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, mul_div_mul_right _ _ h0.ne']
    constructor <;> linarith⟩
  invFun w := ⟨((3 * ‖(w : ℂ)‖ - 2) / (4 * ‖(w : ℂ)‖)) • (w : ℂ), by
    obtain ⟨w, h1, h2⟩ := w
    have h0 : 0 < ‖w‖ := by linarith
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (by linarith) (by positivity)), div_mul_eq_mul_div,
      mul_div_mul_right _ _ h0.ne']
    constructor <;> linarith⟩
  left_inv z := by
    obtain ⟨z, h1, h2⟩ := z
    have h0 : 0 < ‖z‖ := by linarith
    refine Subtype.ext ?_
    simp only [norm_smul, Real.norm_eq_abs, smul_smul]
    rw [abs_of_pos (by positivity)]
    have h3 : (3 * ((4 * ‖z‖ + 2) / (3 * ‖z‖) * ‖z‖) - 2) /
        (4 * ((4 * ‖z‖ + 2) / (3 * ‖z‖) * ‖z‖)) * ((4 * ‖z‖ + 2) / (3 * ‖z‖)) = 1 := by
      field_simp
      ring
    rw [h3, one_smul]
  right_inv w := by
    obtain ⟨w, h1, h2⟩ := w
    have h0 : 0 < ‖w‖ := by linarith
    have h4 : 0 < 3 * ‖w‖ - 2 := by linarith
    refine Subtype.ext ?_
    simp only [norm_smul, Real.norm_eq_abs, smul_smul]
    rw [abs_of_pos (div_pos h4 (by positivity))]
    have h3 : (4 * ((3 * ‖w‖ - 2) / (4 * ‖w‖) * ‖w‖) + 2) /
        (3 * ((3 * ‖w‖ - 2) / (4 * ‖w‖) * ‖w‖)) * ((3 * ‖w‖ - 2) / (4 * ‖w‖)) = 1 := by
      field_simp
      ring
    rw [h3, one_smul]
  continuous_toFun := by
    have h : Continuous fun z : {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} =>
        ((4 * ‖(z : ℂ)‖ + 2) / (3 * ‖(z : ℂ)‖)) • (z : ℂ) := by
      have hn : Continuous fun z : {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} => ‖(z : ℂ)‖ :=
        continuous_norm.comp continuous_subtype_val
      refine (((continuous_const.mul hn).add continuous_const).div (continuous_const.mul hn)
        fun z => ?_).smul continuous_subtype_val
      have h1 : 1 / 4 ≤ ‖(z : ℂ)‖ := z.2.1
      have h0 : 0 < ‖(z : ℂ)‖ := by linarith
      exact (mul_pos (by norm_num) h0).ne'
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous fun w : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} =>
        ((3 * ‖(w : ℂ)‖ - 2) / (4 * ‖(w : ℂ)‖)) • (w : ℂ) := by
      have hn : Continuous fun w : {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} => ‖(w : ℂ)‖ :=
        continuous_norm.comp continuous_subtype_val
      refine (((continuous_const.mul hn).sub continuous_const).div (continuous_const.mul hn)
        fun w => ?_).smul continuous_subtype_val
      have h1 : 1 ≤ ‖(w : ℂ)‖ := w.2.1
      have h0 : 0 < ‖(w : ℂ)‖ := by linarith
      exact (mul_pos (by norm_num) h0).ne'
    exact h.subtype_mk _

/-- The standard annulus `Q_2` is homeomorphic to the annulus `1 ≤ |x| ≤ 2` of the plane. -/
theorem nonempty_homeomorph_annulus (Q : StandardSurface 2) :
    Nonempty (Q.carrier ≃ₜ {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) :=
  ⟨Q.chart.trans ((Homeomorph.setCongr modelSurface_two).trans annulusHomeomorph)⟩

/-- The annulus `1/4 ≤ |z| ≤ 1` as the product of the unit circle of the Euclidean plane and
the unit interval: `z` goes to its direction `z / |z|` and to the height `4 (1 - |z|) / 3`, which
is `0` on the outer circle and `1` on the inner one. -/
noncomputable def annulusProd : {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval where
  toFun z :=
    (⟨Complex.orthonormalBasisOneI.repr ((‖(z : ℂ)‖⁻¹ : ℝ) • (z : ℂ)), by
        have h1 : 1 / 4 ≤ ‖(z : ℂ)‖ := z.2.1
        have h0 : ‖(z : ℂ)‖ ≠ 0 := by linarith
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_smul, norm_inv,
          norm_norm, inv_mul_cancel₀ h0]⟩,
      ⟨4 / 3 * (1 - ‖(z : ℂ)‖), by
        have h1 : 1 / 4 ≤ ‖(z : ℂ)‖ := z.2.1
        have h2 : ‖(z : ℂ)‖ ≤ 1 := z.2.2
        constructor <;> linarith⟩)
  invFun p :=
    ⟨(1 - 3 / 4 * (p.2 : ℝ)) • Complex.orthonormalBasisOneI.repr.symm (p.1 : _), by
      have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have h2 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      have h3 : ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
      simp only [Set.mem_ofPred_eq]
      rw [norm_smul, LinearIsometryEquiv.norm_map, h3, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      constructor <;> linarith⟩
  left_inv z := by
    have h1 : 1 / 4 ≤ ‖(z : ℂ)‖ := z.2.1
    have h0 : ‖(z : ℂ)‖ ≠ 0 := by linarith
    refine Subtype.ext ?_
    simp only [LinearIsometryEquiv.symm_apply_apply, smul_smul]
    have h3 : (1 - 3 / 4 * (4 / 3 * (1 - ‖(z : ℂ)‖))) * ‖(z : ℂ)‖⁻¹ = 1 := by
      field_simp
      ring
    rw [h3, one_smul]
  right_inv p := by
    have h1 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have h2 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    have h3 : ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
    have h4 : ‖(1 - 3 / 4 * (p.2 : ℝ)) • Complex.orthonormalBasisOneI.repr.symm (p.1 : _)‖ =
        1 - 3 / 4 * (p.2 : ℝ) := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, h3, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp only [h4, smul_smul]
      rw [inv_mul_cancel₀ (by linarith), one_smul, LinearIsometryEquiv.apply_symm_apply]
    · simp only [h4]
      ring
  continuous_toFun := by
    have hn : Continuous fun z : {z : ℂ | 1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} => ‖(z : ℂ)‖ :=
      continuous_norm.comp continuous_subtype_val
    refine Continuous.prodMk (Continuous.subtype_mk
      (Complex.orthonormalBasisOneI.repr.continuous.comp
        ((hn.inv₀ fun z => ?_).smul continuous_subtype_val)) _)
      (Continuous.subtype_mk (continuous_const.mul (continuous_const.sub hn)) _)
    have h1 : 1 / 4 ≤ ‖(z : ℂ)‖ := z.2.1
    linarith
  continuous_invFun := by
    have h : Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval =>
        (1 - 3 / 4 * (p.2 : ℝ)) • Complex.orthonormalBasisOneI.repr.symm (p.1 : _) :=
      (continuous_const.sub (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd))).smul
        (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
          (continuous_subtype_val.comp continuous_fst))
    exact h.subtype_mk _

/-- The standard annulus `Q_2` is an extended annulus: the chart, read as a direction and a
height, is a homeomorphism onto the product of the unit circle and the unit interval that takes
the outer boundary circle to height `0` and the inner one to height `1`, and at mirror points
the two boundary circles have the same direction. -/
theorem isAnnulus (Q : StandardSurface 2) : Q.toExtendedSurface.IsAnnulus := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let e : Q.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval :=
    Q.chart.trans ((Homeomorph.setCongr modelSurface_two).trans annulusProd)
  have he1 : ∀ x, ((e x).1 : EuclideanSpace ℝ (Fin 2)) =
      ι ((‖(Q.chart x : ℂ)‖⁻¹ : ℝ) • (Q.chart x : ℂ)) := by
    intro x
    rfl
  have he2 : ∀ x, ((e x).2 : ℝ) = 4 / 3 * (1 - ‖(Q.chart x : ℂ)‖) := by
    intro x
    rfl
  -- the chart on the two boundary circles
  have hp0 : ∀ t, (Q.chart (Q.param (Q.numbering 0) t) : ℂ) = Q.circle t := fun t => by
    rw [Q.chart_param 0 t]
    simp [modelParam]
  have hp1 : ∀ t, (Q.chart (Q.param (Q.numbering 1) t) : ℂ) = 1 / 4 * conj (Q.circle t : ℂ) :=
    fun t => by
      rw [Q.chart_param 1 t]
      simp [modelParam, modelRadius, modelCentre]
      norm_num
  have h0 : ∀ t, ((e (Q.param (Q.numbering 0) t)).1 : EuclideanSpace ℝ (Fin 2)) =
      ι (Q.circle t) ∧ ((e (Q.param (Q.numbering 0) t)).2 : ℝ) = 0 := fun t => by
    rw [he1, he2, hp0, Circle.norm_coe]
    simp
  have h1 : ∀ t, ((e (Q.param (Q.numbering 1) t)).1 : EuclideanSpace ℝ (Fin 2)) =
      ι (conj (Q.circle t : ℂ)) ∧ ((e (Q.param (Q.numbering 1) t)).2 : ℝ) = 1 := fun t => by
    have hn : ‖(1 / 4 * conj (Q.circle t : ℂ) : ℂ)‖ = 1 / 4 := by
      rw [norm_mul, RCLike.norm_conj, Circle.norm_coe]
      norm_num
    rw [he1, he2, hp1, hn]
    constructor
    · congr 1
      rw [Complex.real_smul]
      push_cast
      ring
    · norm_num
  -- every direction is the direction of a point of the unit circle
  have hw : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ∃ w : Circle, ι (w : ℂ) = u := fun u => by
    have hz : ‖ι.symm (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [ι.symm.norm_map]
      exact mem_sphere_zero_iff_norm.1 u.2
    exact ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, ι.apply_symm_apply _⟩
  refine ⟨e, Q.numbering 0, Q.numbering 1, fun h => ?_, fun j => ?_, ?_, ?_, fun s t hst => ?_⟩
  · exact absurd (Q.numbering.injective h) (by decide)
  · obtain ⟨k, rfl⟩ := Q.numbering.surjective j
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  · ext p
    simp only [Set.mem_range, Function.comp_apply, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact Subtype.ext (h0 t).2
    · intro hp
      obtain ⟨w, hw⟩ := hw p.1
      refine ⟨Q.circle.symm w, Prod.ext (Subtype.ext ?_) ?_⟩
      · rw [(h0 _).1, Equiv.apply_symm_apply, hw]
      · rw [hp]
        exact Subtype.ext (h0 _).2
  · ext p
    simp only [Set.mem_range, Function.comp_apply, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact Subtype.ext (h1 t).2
    · intro hp
      obtain ⟨w, hw⟩ := hw p.1
      refine ⟨Q.circle.symm w⁻¹, Prod.ext (Subtype.ext ?_) ?_⟩
      · rw [(h1 _).1, Equiv.apply_symm_apply, Circle.coe_inv_eq_conj, Complex.conj_conj, hw]
      · rw [hp]
        exact Subtype.ext (h1 _).2
  · have ht : t = stdPLCircle.reflect s := Subtype.ext (by
      rw [hst]
      exact (stdPLCircle.reflectLinear_apply _).symm)
    refine Subtype.ext ?_
    rw [(h1 t).1, (h0 s).1, ht, Q.circle_reflect, Complex.conj_conj]

/-! ### Labelled standard surfaces and the morphisms induced by mapping classes -/

variable {L : Type} [ModularFunctor.LabelSet L]

/-- The underlying extended surface of `Q.labeled l` is `Q`. -/
theorem labeled_toExtendedSurface (Q : StandardSurface n) (l : Fin n → L) :
    (Q.labeled l).toExtendedSurface = Q.toExtendedSurface :=
  rfl

/-- In `Q.labeled l` the boundary circle numbered `j` receives the label `l j`. -/
theorem labeled_label_numbering (Q : StandardSurface n) (l : Fin n → L) (j : Fin n) :
    (Q.labeled l).label (Q.numbering j) = l j := by
  simp [labeled]

/-- Different labellings of the numbered boundary circles give different labelled surfaces. -/
theorem labeled_injective (Q : StandardSurface n) :
    Function.Injective (Q.labeled : (Fin n → L) → LabeledExtendedSurface L) := by
  intro l l' h
  simp only [labeled, LabeledExtendedSurface.mk.injEq, heq_eq_eq, true_and] at h
  funext j
  simpa using congrFun h (Q.numbering j)

/-- The labelled disc `D_a`: its only boundary circle is labelled `a`. -/
theorem labeled_disc (D : StandardSurface 1) (a : L) (i : D.boundaryIndex) :
    (D.labeled ![a]).label i = a := by
  obtain ⟨j, rfl⟩ := D.numbering.surjective i
  rw [labeled_label_numbering]
  simp [Subsingleton.elim j 0]

/-- The labelled annulus `A_ab`: the circles `1` and `2` of the source, here numbered `0` and
`1`, are labelled `a` and `b`. -/
theorem labeled_annulus (A : StandardSurface 2) (a b : L) :
    (A.labeled ![a, b]).label (A.numbering 0) = a ∧
      (A.labeled ![a, b]).label (A.numbering 1) = b :=
  ⟨labeled_label_numbering A _ 0, labeled_label_numbering A _ 1⟩

/-- The labelled pair of pants `P_abc`: the circles `1`, `2`, `3` of the source, here numbered
`0`, `1`, `2`, are labelled `a`, `b`, `c`. -/
theorem labeled_pants (P : StandardSurface 3) (a b c : L) :
    (P.labeled ![a, b, c]).label (P.numbering 0) = a ∧
      (P.labeled ![a, b, c]).label (P.numbering 1) = b ∧
      (P.labeled ![a, b, c]).label (P.numbering 2) = c :=
  ⟨labeled_label_numbering P _ 0, labeled_label_numbering P _ 1, labeled_label_numbering P _ 2⟩

/-- Exchanging two different labels gives a different labelled pair of pants: `P_abc ≠ P_bac`
when `a ≠ b`. -/
theorem labeled_pants_ne (P : StandardSurface 3) {a b : L} (c : L) (hab : a ≠ b) :
    P.labeled ![a, b, c] ≠ P.labeled ![b, a, c] := fun h =>
  hab (by simpa using congrFun (labeled_injective P h) 0)

/-- The morphism induced by a mapping class `g` has `g`, with its framing, as its underlying
morphism of extended surfaces. -/
theorem labeledHom_toExtendedMorphism (Q : StandardSurface n) (g : Q.MappingClassGroup)
    (σ : Equiv.Perm (Fin n)) (hg : ∃ h : ExtendedSurface.Homeo Q.toExtendedSurface
      Q.toExtendedSurface, (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) = Q.param (Q.numbering (σ j)) t)
    {l l' : Fin n → L} (hl : ∀ j, l' (σ j) = l j) :
    (Q.labeledHom g σ hg hl).toExtendedMorphism = g :=
  rfl

/-- The framing shift of `Q` has a representative that fixes every boundary circle, and the
endomorphism that it induces on a labelling of `Q` has framing `1`. -/
theorem labeledHom_framingShift (Q : StandardSurface n) (l : Fin n → L) :
    ∃ hg : ∃ h : ExtendedSurface.Homeo Q.toExtendedSurface Q.toExtendedSurface,
        (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = Q.framingShift.mappingClass ∧
        ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) =
          Q.param (Q.numbering ((1 : Equiv.Perm (Fin n)) j)) t,
      ∀ hl : ∀ j, l ((1 : Equiv.Perm (Fin n)) j) = l j,
        (Q.labeledHom Q.framingShift 1 hg hl).toExtendedMorphism.framing = 1 :=
  ⟨⟨ExtendedSurface.Homeo.refl _, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- A mapping class `g` of the pair of pants that exchanges the circles `1` and `2` of the
source, here numbered `0` and `1`, induces a morphism `P_abc → P_bac` over `g`, as the braiding
`B_12` does: the labels `b`, `a`, `c` are those that the exchange carries along. -/
theorem labeledHom_swap (P : StandardSurface 3) (g : P.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (P.param (P.numbering j) t) =
        P.param (P.numbering (Equiv.swap 0 1 j)) t) (a b c : L) :
    ∃ hl : ∀ j, ![b, a, c] (Equiv.swap 0 1 j) = ![a, b, c] j,
      (P.labeledHom g (Equiv.swap 0 1) hg hl).toExtendedMorphism = g :=
  ⟨fun j => by fin_cases j <;> rfl, rfl⟩

/-- A mapping class `g` of the pair of pants that moves each boundary circle to the next one
induces a morphism `P_abc → P_cab` over `g`, as the rotation `R` does: the labels `c`, `a`, `b`
are those that the rotation carries along. -/
theorem labeledHom_rotate (P : StandardSurface 3) (g : P.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (P.param (P.numbering j) t) =
        P.param (P.numbering (finRotate 3 j)) t) (a b c : L) :
    ∃ hl : ∀ j, ![c, a, b] (finRotate 3 j) = ![a, b, c] j,
      (P.labeledHom g (finRotate 3) hg hl).toExtendedMorphism = g :=
  ⟨fun j => by fin_cases j <;> rfl, rfl⟩

/-! ### A rotation of the boundary circles, and the morphisms that it induces -/

/-- Isotopic homeomorphisms of a standard surface move each boundary circle to the same boundary
circle. -/
theorem numbering_eq_of_isotopic (Q : StandardSurface n)
    {f g : ExtendedSurface.Homeo Q.toExtendedSurface Q.toExtendedSurface}
    (h : ExtendedSurface.Isotopic f g) {i j k : Fin n}
    (hf : ∀ t, f.toHomeomorph (Q.param (Q.numbering i) t) = Q.param (Q.numbering j) t)
    (hg : ∀ t, g.toHomeomorph (Q.param (Q.numbering i) t) = Q.param (Q.numbering k) t) :
    j = k := by
  obtain ⟨H, hH⟩ := h
  set t₀ : stdPLCircle := Q.circle.symm 1
  set x₀ : Q.carrier := Q.param (Q.numbering i) t₀
  -- the points that the chart takes to the `m`-th boundary circle of the plane model
  have hC : ∀ m : Fin n, IsClosed {x : Q.carrier | ∃ w : Circle,
      (Q.chart x : ℂ) = modelParam n m w} := by
    intro m
    have hψ : Continuous fun w : Circle => modelParam n m (w : ℂ) := by
      unfold modelParam
      by_cases hm : (m : ℕ) = 0
      · simp only [hm, if_true]; exact continuous_subtype_val
      · simp only [hm, if_false]
        exact continuous_const.add (continuous_const.mul
          (Complex.continuous_conj.comp continuous_subtype_val))
    have hcl : IsClosed (Set.range fun w : Circle => modelParam n m (w : ℂ)) :=
      (isCompact_range hψ).isClosed
    have hφ : Continuous fun x : Q.carrier => (Q.chart x : ℂ) :=
      continuous_subtype_val.comp Q.chart.continuous
    have : {x : Q.carrier | ∃ w : Circle, (Q.chart x : ℂ) = modelParam n m w} =
        (fun x : Q.carrier => (Q.chart x : ℂ)) ⁻¹'
          Set.range fun w : Circle => modelParam n m (w : ℂ) := by
      ext x
      exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
    rw [this]
    exact hcl.preimage hφ
  have hpath : Continuous fun s : unitInterval => H (s, x₀) :=
    (map_continuous H).comp (continuous_id.prodMk continuous_const)
  have hS : ∀ m : Fin n, IsClosed {s : unitInterval | ∃ w : Circle,
      (Q.chart (H (s, x₀)) : ℂ) = modelParam n m w} := fun m => (hC m).preimage hpath
  -- every slice of the isotopy takes the boundary circle `i` to some boundary circle
  have hcover : ∀ s : unitInterval, ∃ m : Fin n, ∃ w : Circle,
      (Q.chart (H (s, x₀)) : ℂ) = modelParam n m w := by
    intro s
    obtain ⟨k', hk'⟩ := hH s
    obtain ⟨j', hj'⟩ := k'.map_param (Q.numbering i)
    obtain ⟨m, rfl⟩ := Q.numbering.surjective j'
    exact ⟨m, Q.circle t₀, by rw [hk', hj', Q.chart_param]⟩
  have h0 : ∃ w : Circle, (Q.chart (H (0, x₀)) : ℂ) = modelParam n j w :=
    ⟨Q.circle t₀, by
      rw [show H (0, x₀) = f.toHomeomorph x₀ from H.apply_zero x₀, hf, Q.chart_param]⟩
  have h1 : ∃ w : Circle, (Q.chart (H (1, x₀)) : ℂ) = modelParam n k w :=
    ⟨Q.circle t₀, by
      rw [show H (1, x₀) = g.toHomeomorph x₀ from H.apply_one x₀, hg, Q.chart_param]⟩
  -- the parameters whose slice takes the circle `i` to the circle `j` form a clopen set
  have hopen : IsOpen {s : unitInterval | ∃ w : Circle,
      (Q.chart (H (s, x₀)) : ℂ) = modelParam n j w} := by
    have : {s : unitInterval | ∃ w : Circle, (Q.chart (H (s, x₀)) : ℂ) = modelParam n j w} =
        (⋃ m ∈ {m : Fin n | m ≠ j}, {s : unitInterval | ∃ w : Circle,
          (Q.chart (H (s, x₀)) : ℂ) = modelParam n m w})ᶜ := by
      ext s
      rw [Set.mem_compl_iff, Set.mem_iUnion₂]
      constructor
      · rintro ⟨w, hw⟩ ⟨m, hm, w', hw'⟩
        exact hm (modelParam_injective_left (hw'.symm.trans hw))
      · intro hs
        obtain ⟨m, w, hw⟩ := hcover s
        by_cases hm : m = j
        · subst hm
          exact ⟨w, hw⟩
        · exact absurd ⟨m, hm, w, hw⟩ hs
    rw [this]
    exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun m _ => hS m).isOpen_compl
  have huniv := IsClopen.eq_univ ⟨hS j, hopen⟩ ⟨0, h0⟩
  obtain ⟨w, hw⟩ : (1 : unitInterval) ∈ {s : unitInterval | ∃ w : Circle,
      (Q.chart (H (s, x₀)) : ℂ) = modelParam n j w} := huniv ▸ Set.mem_univ _
  obtain ⟨w', hw'⟩ := h1
  exact modelParam_injective_left (hw.symm.trans hw')

/-- The target of a morphism of labelled surfaces over a mapping class is determined: if a
representative carries the circle `j` to the circle `σ j`, then the morphism carries the label of
`j` to `σ j`. -/
theorem label_apply_of_hom (Q : StandardSurface n) (g : Q.MappingClassGroup)
    (σ : Equiv.Perm (Fin n)) (hg : ∃ h : ExtendedSurface.Homeo Q.toExtendedSurface
      Q.toExtendedSurface, (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) = Q.param (Q.numbering (σ j)) t)
    {L : Type} [ModularFunctor.LabelSet L] {l l' : Fin n → L}
    (φ : (Q.labeled l).Hom (Q.labeled l')) (hφ : φ.toExtendedMorphism = g) (j : Fin n) :
    l' (σ j) = l j := by
  obtain ⟨ρ, hρc, hρ⟩ := hg
  -- homeomorphisms in one mapping class move each boundary circle to the same boundary circle
  have key : ∀ f' g' : ExtendedSurface.Homeo Q.toExtendedSurface Q.toExtendedSurface,
      Relation.EqvGen ExtendedSurface.Isotopic f' g' → ∀ i a b,
      (∀ t, f'.toHomeomorph (Q.param (Q.numbering i) t) = Q.param (Q.numbering a) t) →
      (∀ t, g'.toHomeomorph (Q.param (Q.numbering i) t) = Q.param (Q.numbering b) t) →
      a = b := by
    intro f' g' hfg
    induction hfg with
    | rel x y h => exact fun i a b ha hb => numbering_eq_of_isotopic Q h ha hb
    | refl x =>
      intro i a b ha hb
      have h1 := Q.chart_param a (Q.circle.symm 1)
      rw [← ha, hb] at h1
      exact (Q.numbering.injective (eq_numbering_of_chart_param Q h1)).symm
    | symm x y _ ih => exact fun i a b ha hb => (ih i b a hb ha).symm
    | trans x y z _ _ ih₁ ih₂ =>
      intro i a c ha hc
      obtain ⟨j', hj'⟩ := y.map_param (Q.numbering i)
      obtain ⟨b, rfl⟩ := Q.numbering.surjective j'
      exact (ih₁ i a b ha hj').trans (ih₂ i b c hj' hc)
  obtain ⟨f, hfg, hpres⟩ := φ.exists_preservesLabels
  rw [hφ, ← hρc] at hfg
  obtain ⟨j', hj', hlab⟩ := hpres (Q.numbering j)
  obtain ⟨b, rfl⟩ := Q.numbering.surjective j'
  have hb : b = σ j := key f ρ (Quot.eqvGen_exact hfg) j b _ hj' (hρ j)
  rw [labeled_label_numbering, labeled_label_numbering] at hlab
  rw [← hb, hlab]

/-- A rotation, built: for every `n` there are a standard surface `Q` with `n + 1` boundary
circles and a mapping class `g` of `Q`, represented by a homeomorphism that moves each boundary
circle to the next one. It induces a morphism from every labelling `l` of `Q` to the labelling
that the rotation carries along, and this is the only direction: every morphism of labelled
surfaces over `g`, from `l` to `l'`, has `l' (j + 1) = l j`. -/
theorem exists_labeledHom_finRotate (n : ℕ) : ∃ (Q : StandardSurface (n + 1))
    (g : Q.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo Q.toExtendedSurface Q.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (Q.param (Q.numbering j) t) =
        Q.param (Q.numbering (finRotate (n + 1) j)) t),
    (∀ {L : Type} [ModularFunctor.LabelSet L] (l : Fin (n + 1) → L),
      ∃ hl : ∀ j, l ((finRotate (n + 1)).symm (finRotate (n + 1) j)) = l j,
        (Q.labeledHom g (finRotate (n + 1)) hg (l' := l ∘ (finRotate (n + 1)).symm)
          hl).toExtendedMorphism = g) ∧
    ∀ {L : Type} [ModularFunctor.LabelSet L] (l l' : Fin (n + 1) → L)
      (φ : (Q.labeled l).Hom (Q.labeled l')), φ.toExtendedMorphism = g →
      ∀ j, l' (finRotate (n + 1) j) = l j := by
  obtain ⟨Y, κ, e, ν, hv, hr, hp, hf, ρ, hρ⟩ :=
    StandardSurfaceConstruction.exists_chart_rotation (n + 1) n.succ_pos
  let Q : StandardSurface (n + 1) := ⟨Y, κ, hv, hr, e, ν, hp, hf⟩
  refine ⟨Q, ⟨Quot.mk _ ρ, 0⟩, ⟨ρ, rfl, hρ⟩,
    fun l => ⟨fun j => by rw [Equiv.symm_apply_apply], rfl⟩, ?_⟩
  intro L _ l l' φ hφ j
  exact label_apply_of_hom Q _ (finRotate (n + 1)) ⟨ρ, rfl, hρ⟩ φ hφ j

/-- The rotation of the annulus exchanges its two boundary circles: it induces a morphism
`A_ab → A_ba`, and there is no morphism `A_ab → A_ab` over it when `a ≠ b`. -/
theorem exists_labeledHom_annulus : ∃ (A : StandardSurface 2) (g : A.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo A.toExtendedSurface A.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (A.param (A.numbering j) t) =
        A.param (A.numbering (finRotate 2 j)) t),
    ∀ {L : Type} [ModularFunctor.LabelSet L] (a b : L),
      (∃ hl : ∀ j, ![b, a] (finRotate 2 j) = ![a, b] j,
        (A.labeledHom g (finRotate 2) hg hl).toExtendedMorphism = g) ∧
      (a ≠ b → ¬ ∃ φ : (A.labeled ![a, b]).Hom (A.labeled ![a, b]),
        φ.toExtendedMorphism = g) := by
  obtain ⟨A, g, hg, -, h2⟩ := exists_labeledHom_finRotate 1
  refine ⟨A, g, hg, fun a b => ⟨⟨fun j => by fin_cases j <;> rfl, rfl⟩, ?_⟩⟩
  rintro hab ⟨φ, hφ⟩
  exact hab (by simpa using h2 ![a, b] ![a, b] φ hφ 1)

/-- The rotation of the pair of pants moves each boundary circle to the next one: it induces a
morphism `P_abc → P_cab`, the labels being carried along, and there is no morphism
`P_abc → P_bca` over it when `a ≠ b`. -/
theorem exists_labeledHom_pants : ∃ (P : StandardSurface 3) (g : P.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (P.param (P.numbering j) t) =
        P.param (P.numbering (finRotate 3 j)) t),
    ∀ {L : Type} [ModularFunctor.LabelSet L] (a b c : L),
      (∃ hl : ∀ j, ![c, a, b] (finRotate 3 j) = ![a, b, c] j,
        (P.labeledHom g (finRotate 3) hg hl).toExtendedMorphism = g) ∧
      (a ≠ b → ¬ ∃ φ : (P.labeled ![a, b, c]).Hom (P.labeled ![b, c, a]),
        φ.toExtendedMorphism = g) := by
  obtain ⟨P, g, hg, -, h2⟩ := exists_labeledHom_finRotate 2
  refine ⟨P, g, hg, fun a b c => ⟨⟨fun j => by fin_cases j <;> rfl, rfl⟩, ?_⟩⟩
  rintro hab ⟨φ, hφ⟩
  exact hab (by simpa using (h2 ![a, b, c] ![b, c, a] φ hφ 1))

/-- The Dehn twist `T_1` of the pair of pants, built: in the chart it is the model twist at the
first circle, and it fixes every boundary circle. It induces `P_abc → P_abc`, and there is no
morphism `P_abc → P_bac` over it when `a ≠ b`. -/
theorem exists_labeledHom_twist : ∃ (P : StandardSurface 3) (g : P.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (P.param (P.numbering j) t) =
        P.param (P.numbering ((1 : Equiv.Perm (Fin 3)) j)) t),
    P.IsTwist 0 g.mappingClass ∧
    ∀ {L : Type} [ModularFunctor.LabelSet L] (a b c : L),
      (∃ hl : ∀ j, ![a, b, c] ((1 : Equiv.Perm (Fin 3)) j) = ![a, b, c] j,
        (P.labeledHom g 1 hg hl).toExtendedMorphism = g) ∧
      (a ≠ b → ¬ ∃ φ : (P.labeled ![a, b, c]).Hom (P.labeled ![b, a, c]),
        φ.toExtendedMorphism = g) := by
  obtain ⟨hR, hP, -, hmodel, -⟩ := StandardSurfaceConstruction.profFacts 3 0
  obtain ⟨⟨h, hh, hfix⟩, -⟩ := StandardSurfaceConstruction.profEx
    (StandardSurfaceConstruction.idIso StandardSurfaceConstruction.IsoLaws_h)
    3 (StandardSurfaceConstruction.Q 2) 0 _ _ 1 _ hR hP
  refine ⟨StandardSurfaceConstruction.Q 2, ⟨Quot.mk _ h, 0⟩,
    ⟨h, rfl, fun j t => hfix _ t⟩, ⟨h, rfl, fun x => (hh x).trans (hmodel _)⟩,
    fun a b c => ⟨⟨fun _ => rfl, rfl⟩, ?_⟩⟩
  rintro hab ⟨φ, hφ⟩
  have := label_apply_of_hom _ _ (1 : Equiv.Perm (Fin 3)) ⟨h, rfl, fun j t => hfix _ t⟩ φ hφ 0
  exact hab (by simpa using this.symm)

/-- The braiding `B_12` of the pair of pants, built: the model half twist, which exchanges the
last two circles, conjugated by a rotation `ρ` of order three so that it exchanges the first two.
It induces `P_abc → P_bac`, and there is no morphism `P_abc → P_abc` over it when `a ≠ b`. -/
theorem exists_labeledHom_braid : ∃ (P : StandardSurface 3) (g : P.MappingClassGroup)
    (hg : ∃ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface,
      (Quot.mk _ h : ExtendedSurface.MappingClass _ _) = g.mappingClass ∧
      ∀ j t, h.toHomeomorph (P.param (P.numbering j) t) =
        P.param (P.numbering (Equiv.swap 0 1 j)) t)
    (ρ h : ExtendedSurface.Homeo P.toExtendedSurface P.toExtendedSurface),
    P.PermutesBoundary (finRotate 3) ρ ∧
    (∀ x, ρ.toHomeomorph (ρ.toHomeomorph (ρ.toHomeomorph x)) = x) ∧
    (∀ x, (P.chart (h.toHomeomorph x) : ℂ) = modelHalfTwist (P.chart x)) ∧
    g.mappingClass = Quot.mk _ (ρ.trans (h.trans (ρ.trans ρ))) ∧
    ∀ {L : Type} [ModularFunctor.LabelSet L] (a b c : L),
      (∃ hl : ∀ j, ![b, a, c] (Equiv.swap 0 1 j) = ![a, b, c] j,
        (P.labeledHom g (Equiv.swap 0 1) hg hl).toExtendedMorphism = g) ∧
      (a ≠ b → ¬ ∃ φ : (P.labeled ![a, b, c]).Hom (P.labeled ![a, b, c]),
        φ.toExtendedMorphism = g) := by
  obtain ⟨ρ, hρ⟩ := StandardSurfaceConstruction.rotEx
    (StandardSurfaceConstruction.simpPos StandardSurfaceConstruction.RealFacts_h)
    StandardSurfaceConstruction.RealFacts_h StandardSurfaceConstruction.KnGood_h
    StandardSurfaceConstruction.Raw.ModelCover_h 3 (StandardSurfaceConstruction.family 2)
    (Nat.succ_pos 2)
  obtain ⟨h, hh, hswap⟩ := StandardSurfaceConstruction.exists_halfTwist
    StandardSurfaceConstruction.IsoLaws_h StandardSurfaceConstruction.Shrink_h
    (StandardSurfaceConstruction.mapCrit StandardSurfaceConstruction.IsoLaws_h
      StandardSurfaceConstruction.Shrink_h)
    (StandardSurfaceConstruction.clauseOP StandardSurfaceConstruction.Shrink_h)
    StandardSurfaceConstruction.TameEx_h StandardSurfaceConstruction.KnGood_h
    (StandardSurfaceConstruction.family 2)
  have hperm : ∀ (j : Fin 3) (t : stdPLCircle),
      (ρ.trans (h.trans (ρ.trans ρ))).toHomeomorph
          ((StandardSurfaceConstruction.Q 2).param
            ((StandardSurfaceConstruction.Q 2).numbering j) t) =
        (StandardSurfaceConstruction.Q 2).param
          ((StandardSurfaceConstruction.Q 2).numbering (Equiv.swap 0 1 j)) t := by
    intro j t
    show ρ.toHomeomorph (ρ.toHomeomorph (h.toHomeomorph (ρ.toHomeomorph _))) = _
    rw [hρ.boundary, hswap, hρ.boundary, hρ.boundary]
    fin_cases j <;> rfl
  refine ⟨StandardSurfaceConstruction.Q 2, ⟨Quot.mk _ (ρ.trans (h.trans (ρ.trans ρ))), 0⟩,
    ⟨_, rfl, hperm⟩, ρ, h, hρ.boundary, hρ.iterate, hh, rfl,
    fun a b c => ⟨⟨fun j => by fin_cases j <;> rfl, rfl⟩, ?_⟩⟩
  rintro hab ⟨φ, hφ⟩
  have := label_apply_of_hom _ _ (Equiv.swap 0 1) ⟨_, rfl, hperm⟩ φ hφ 0
  exact hab (by simpa using this.symm)

/-! ### Seams -/

/-- The model seam starts at the point of angle `ε` of the circle `j` and ends at the point of
angle `-ε` of the next circle. -/
theorem modelSeam_ends (n : ℕ) (ε : ℝ) (j : Fin n) :
    modelSeam n ε j 0 = modelParam n j (Circle.exp ε) ∧
      modelSeam n ε j 1 = modelParam n (finRotate n j) (Circle.exp (-ε)) := by
  constructor
  · simp [modelSeam]
  · simp only [modelSeam]
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    congr 3
    ring

/-- The angle of a system of seams lies strictly between `0` and `π`, so its two ends on a
circle are different points, with `exp (i ε)` in the upper half plane. -/
theorem seams_angle_pos (Q : StandardSurface n) (S : Q.Seams) :
    0 < S.angle ∧ S.angle < Real.pi ∧ 0 < (Circle.exp S.angle : ℂ).im := by
  refine ⟨S.angle_mem.1, S.angle_mem.2, ?_⟩
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_mem_Ioo S.angle_mem

/-- For every `n ≥ 1` some standard surface has a system of seams. -/
theorem exists_seams (n : ℕ) : ∃ Q : StandardSurface (n + 1), Nonempty Q.Seams := by
  obtain ⟨S, -, -⟩ := StandardSurfaceConstruction.seamsEx StandardSurfaceConstruction.RealFacts_h
    StandardSurfaceConstruction.KnGood_h StandardSurfaceConstruction.CircLaws_h
    StandardSurfaceConstruction.Raw.ModelCover_h (n + 1) (StandardSurfaceConstruction.family n)
    n.succ_pos
  exact ⟨StandardSurfaceConstruction.Q n, ⟨S⟩⟩

theorem continuous_modelSeam_one (ε : ℝ) : Continuous (modelSeam 1 ε 0) := by
  have hexp : Continuous fun x : ℝ => (Circle.exp x : ℂ) :=
    continuous_subtype_val.comp Circle.exp.continuous
  have h : modelSeam 1 ε 0 = fun t : ℝ =>
      if t ≤ 1 / 3 then (Circle.exp (ε + 3 * t * (Real.pi - ε)) : ℂ)
      else if t ≤ 2 / 3 then (Circle.exp Real.pi : ℂ) + ((3 * t - 1 : ℝ) : ℂ) *
        ((Circle.exp 0 : ℂ) - (Circle.exp Real.pi : ℂ))
      else (Circle.exp (0 + (3 * t - 2) * (-ε - 0)) : ℂ) := by
    funext t
    simp [modelSeam, modelParam]
  rw [h]
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
    intro t ht
    rw [show t = 2 / 3 from ht]
    norm_num
  · intro t ht
    rw [show t = 1 / 3 from ht, if_pos (by norm_num)]
    norm_num

theorem modelSeam_one_mem (ε t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    modelSeam 1 ε 0 t ∈ modelSurface 1 := by
  obtain ⟨ht0, ht1⟩ := ht
  refine ⟨?_, fun j hj => absurd (by omega) hj⟩
  have h0 : finRotate 1 (0 : Fin 1) = 0 := Subsingleton.elim _ _
  simp only [modelSeam, modelParam, h0, Fin.val_zero, if_true]
  split_ifs with h1 h2
  · rw [Circle.norm_coe]
  · have e : (Circle.exp Real.pi : ℂ) + ((3 * t - 1 : ℝ) : ℂ) *
        ((Circle.exp 0 : ℂ) - (Circle.exp Real.pi : ℂ)) = ((6 * t - 3 : ℝ) : ℂ) := by
      simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [Circle.norm_coe]

/-- A disc has a seam for every admissible angle: in the chart, the chord from `exp (i ε)` to
`exp (-i ε)`. -/
theorem exists_seams_disc (Q : StandardSurface 1) (ε : ℝ) (hε : ε ∈ Ioo 0 Real.pi) :
    ∃ S : Q.Seams, S.angle = ε := by
  let z : ℝ → ℂ := fun t => ((Real.cos ε : ℝ) : ℂ) + (((1 - 2 * t) * Real.sin ε : ℝ) : ℂ) * I
  have hs : 0 < Real.sin ε := Real.sin_pos_of_mem_Ioo hε
  have hre : ∀ t, (z t).re = Real.cos ε := fun t => by
    simp [z, Complex.cos_ofReal_re]
  have him : ∀ t, (z t).im = (1 - 2 * t) * Real.sin ε := fun t => by
    simp [z, Complex.sin_ofReal_re]
  have hlt : ∀ t : ℝ, (z t).re * (z t).re + (z t).im * (z t).im =
      1 - 4 * t * (1 - t) * Real.sin ε ^ 2 := fun t => by
    rw [hre, him]
    linear_combination Real.sin_sq_add_cos_sq ε
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, z t ∈ modelSurface 1 := fun t ht => by
    refine ⟨?_, fun j hj => absurd (by omega) hj⟩
    rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply, hlt]
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg (Real.sin ε))]
  let s : C(unitInterval, Q.carrier) := ⟨fun t => Q.chart.symm ⟨z t, hz t t.2⟩,
    Q.chart.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hend : ∀ (t : unitInterval) (a : ℝ), z t = Circle.exp a →
      s t = Q.param (Q.numbering 0) (Q.circle.symm (Circle.exp a)) := fun t a h => by
    apply Q.chart.injective
    apply Subtype.ext
    simp [s, Q.chart_param, modelParam, h]
  have h0 : z 0 = Circle.exp ε := by
    apply Complex.ext <;> simp [hre, him, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  have h1 : z 1 = Circle.exp (-ε) := by
    rw [Circle.coe_exp]
    apply Complex.ext
    · rw [hre, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [him, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have : T2Space Q.carrier := Q.chart.symm.t2Space
  refine ⟨{
    angle := ε
    angle_mem := hε
    seam := fun _ => s
    isEmbedding := fun _ => (s.continuous.isClosedEmbedding fun t u h => ?inj).isEmbedding
    seam_zero := fun j => Subsingleton.elim 0 j ▸ hend 0 ε h0
    seam_one := fun j => Subsingleton.elim 0 (finRotate 1 j) ▸ hend 1 (-ε) h1
    seam_interior := fun _ t i u h => ?int
    pairwise_disjoint := fun j k h => absurd (Subsingleton.elim j k) h
    homotopic_modelSeam := fun j => ?hom }, rfl⟩
  case inj =>
    have h' := congrArg (fun x => (Q.chart x : ℂ).im) h
    simp [s, him, hs.ne'] at h'
    exact Subtype.ext (by linarith)
  case int =>
    obtain ⟨m, rfl⟩ := Q.numbering.surjective i
    have e : z t = (Q.circle u : ℂ) := by
      simpa [s, Q.chart_param, modelParam, Subsingleton.elim m 0] using
        congrArg (fun x => (Q.chart x : ℂ)) h
    have h' := congrArg Complex.normSq e
    rw [Complex.normSq_apply, hlt, Circle.normSq_coe] at h'
    have : (t : ℝ) * (1 - t) * Real.sin ε ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 this with h'' | h''
    · rcases mul_eq_zero.1 h'' with h3 | h3
      · exact Or.inl (Subtype.ext h3)
      · exact Or.inr (Subtype.ext (sub_eq_zero.1 h3).symm)
    · exact absurd h'' (pow_ne_zero 2 hs.ne')
  case hom =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have hcz : ∀ t : unitInterval, (Q.chart (s t) : ℂ) = z t := fun t => by simp [s]
    have he := modelSeam_ends 1 ε 0
    refine ⟨⟨⟨fun t => ⟨modelSeam 1 ε 0 t, modelSeam_one_mem ε t t.2⟩,
      ((continuous_modelSeam_one ε).comp continuous_subtype_val).subtype_mk _⟩, ?_, ?_⟩,
      fun t => rfl, ?_⟩
    · apply Subtype.ext
      simp [hcz, h0, he.1, modelParam]
    · apply Subtype.ext
      simp [hcz, h1, he.2, modelParam]
    · refine ⟨⟨⟨⟨fun p => ⟨(1 - (p.1 : ℝ)) • z p.2 + (p.1 : ℝ) • modelSeam 1 ε 0 p.2, ?_⟩,
        ?_⟩, fun t => Subtype.ext (by simp [hcz]), fun t => Subtype.ext (by simp)⟩, ?_⟩⟩
      · refine ⟨?_, fun j hj => absurd (by omega) hj⟩
        have := convex_closedBall (0 : ℂ) 1 (x := z p.2) (by simpa using (hz _ p.2.2).1)
          (y := modelSeam 1 ε 0 p.2) (by simpa using (modelSeam_one_mem ε _ p.2.2).1)
          (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)
        simpa using this
      · refine Continuous.subtype_mk ?_ _
        have := continuous_modelSeam_one ε
        fun_prop
      · intro u t ht
        apply Subtype.ext
        rcases ht with rfl | rfl <;> simp [hcz, h0, h1, he.1, he.2, modelParam] <;> ring

/-- In the chart, seam `j` runs from the point of angle `ε` of the circle `j` to the point of
angle `-ε` of the following circle. -/
theorem chart_seam_ends (Q : StandardSurface n) (S : Q.Seams) (j : Fin n) :
    (Q.chart (S.seam j 0) : ℂ) = modelParam n j (Circle.exp S.angle) ∧
      (Q.chart (S.seam j 1) : ℂ) = modelParam n (finRotate n j) (Circle.exp (-S.angle)) := by
  constructor
  · rw [S.seam_zero, Q.chart_param, Equiv.apply_symm_apply]
  · rw [S.seam_one, Q.chart_param, Equiv.apply_symm_apply]

/-- On the disc the seam starts in the upper half plane and ends in the lower one. -/
theorem seam_disc_ends (Q : StandardSurface 1) (S : Q.Seams) :
    0 < (Q.chart (S.seam 0 0) : ℂ).im ∧ (Q.chart (S.seam 0 1) : ℂ).im < 0 := by
  have hs : 0 < Real.sin S.angle := Real.sin_pos_of_mem_Ioo S.angle_mem
  have h0 : finRotate 1 (0 : Fin 1) = 0 := Subsingleton.elim _ _
  rw [(chart_seam_ends Q S 0).1, (chart_seam_ends Q S 0).2, h0]
  simp only [modelParam, Fin.val_zero, if_true, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg]
  exact ⟨hs, by linarith⟩

theorem norm_modelParam_annulus (w : Circle) :
    ‖modelParam 2 0 w‖ = 1 ∧ ‖modelParam 2 1 w‖ = 1 / 4 := by
  constructor
  · simp [modelParam, Circle.norm_coe]
  · simp [modelParam, modelCentre, modelRadius, Circle.norm_coe]
    norm_num

/-- On the annulus the seam `0` runs from the outer circle to the inner one and the seam `1` runs
back. -/
theorem seam_annulus_ends (Q : StandardSurface 2) (S : Q.Seams) :
    ‖(Q.chart (S.seam 0 0) : ℂ)‖ = 1 ∧ ‖(Q.chart (S.seam 0 1) : ℂ)‖ = 1 / 4 ∧
      ‖(Q.chart (S.seam 1 0) : ℂ)‖ = 1 / 4 ∧ ‖(Q.chart (S.seam 1 1) : ℂ)‖ = 1 := by
  have h0 : finRotate 2 (0 : Fin 2) = 1 := by decide
  have h1 : finRotate 2 (1 : Fin 2) = 0 := by decide
  rw [(chart_seam_ends Q S 0).1, (chart_seam_ends Q S 0).2, (chart_seam_ends Q S 1).1,
    (chart_seam_ends Q S 1).2, h0, h1]
  exact ⟨(norm_modelParam_annulus _).1, (norm_modelParam_annulus _).2,
    (norm_modelParam_annulus _).2, (norm_modelParam_annulus _).1⟩

/-- On the pair of pants the seam `2` returns to the outer circle. -/
theorem seam_pants_end (Q : StandardSurface 3) (S : Q.Seams) :
    ‖(Q.chart (S.seam 2 1) : ℂ)‖ = 1 := by
  rw [(chart_seam_ends Q S 2).2, show finRotate 3 (2 : Fin 3) = 0 by decide]
  simp [modelParam]

/-- A point lies on one seam only, and is met once by it. -/
theorem seam_injective (Q : StandardSurface n) (S : Q.Seams) {j k : Fin n}
    {t u : unitInterval} (h : S.seam j t = S.seam k u) : j = k ∧ t = u := by
  have hjk : j = k := by
    by_contra hne
    exact Set.disjoint_left.1 (S.pairwise_disjoint hne) ⟨t, rfl⟩ ⟨u, h.symm⟩
  subst hjk
  exact ⟨rfl, (S.isEmbedding j).injective h⟩

/-- One arc used twice is not a system of seams of the annulus. -/
theorem seam_annulus_ne (Q : StandardSurface 2) (S : Q.Seams) : S.seam 0 ≠ S.seam 1 := fun h =>
  absurd (seam_injective Q S (congrArg (fun s => s 0) h)).1 (by decide)

/-- A seam of the disc lies in the open disc except for its ends; in particular no arc of the
boundary circle is a seam. -/
theorem norm_chart_seam_lt (Q : StandardSurface 1) (S : Q.Seams) (t : unitInterval)
    (h0 : t ≠ 0) (h1 : t ≠ 1) : ‖(Q.chart (S.seam 0 t) : ℂ)‖ < 1 := by
  refine lt_of_le_of_ne (Q.chart (S.seam 0 t)).2.1 fun hn => ?_
  let w : Circle := ⟨(Q.chart (S.seam 0 t) : ℂ), mem_sphere_zero_iff_norm.2 hn⟩
  have e : S.seam 0 t = Q.param (Q.numbering 0) (Q.circle.symm w) := by
    apply Q.chart.injective
    apply Subtype.ext
    rw [Q.chart_param, Equiv.apply_symm_apply]
    simp [modelParam, w]
  exact (S.seam_interior 0 t _ _ e).elim h0 h1

end ModularFunctor.StandardSurface
