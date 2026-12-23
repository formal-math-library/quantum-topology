/-
Local models of bent diagrams.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Marks
import Canon.Lemmas.DefectTQFT.Gray.Bend.Levels
import Canon.Lemmas.DefectTQFT.Gray.Drawing.FlatMargins
import Canon.Lemmas.DefectTQFT.Gray.Realise.ProductModel

/-!
# Local models of bent diagrams

Near each point the arch and the valley over a diagram are the image of a product picture under a
prism over a piecewise affine map of the plane that keeps marks: on a leg a shear, turned by a half
on the reversed one, and at the top of a bend a quarter turn after a fold. So they have local
models everywhere.

## Main results

* `DefectTQFT.hasLocalModel_evMark`, `DefectTQFT.hasLocalModel_coevMark`.
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

/-- The prism over a homeomorphism of the plane that is somewhere affine with positive determinant
follows maps of positive determinant everywhere. -/
theorem det_planePrism_pos_of_affine {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hQ : IsPiecewiseAffine Q)
    {m₁₁ m₁₂ m₂₁ m₂₂ c₁ c₂ : ℝ} (hm : 0 < m₁₁ * m₂₂ - m₁₂ * m₂₁) {U₀ : Set (ℝ × ℝ)}
    (hU₀ : IsOpen U₀) (hne₀ : U₀.Nonempty)
    (h₀ : ∀ w ∈ U₀, Q w = (m₁₁ * w.1 + m₁₂ * w.2 + c₁, m₂₁ * w.1 + m₂₂ * w.2 + c₂))
    (A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (hA : EqOn (planePrism Q) A U) : 0 < LinearMap.det A.linear := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, m₁₁, m₁₂; 0, m₂₁, m₂₂]
  set A₀ : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ :=
    (Matrix.toLin' M).toAffineMap + AffineMap.const ℝ _ ![0, c₁, c₂]
  have hA₀ : EqOn (planePrism Q) A₀ {r | (r 1, r 2) ∈ U₀} := fun r hr => by
    funext i
    show ![r 0, (Q (r 1, r 2)).1, (Q (r 1, r 2)).2] i = _
    rw [h₀ _ hr]
    fin_cases i <;> simp [A₀, M, dotProduct, Fin.sum_univ_three]
  obtain ⟨w, hw⟩ := hne₀
  have h := det_mul_det_pos (isPiecewiseAffine_planePrism hQ) (planePrism Q).injective hU hne hA
    (hU₀.preimage (by fun_prop : Continuous fun r : Fin 3 → ℝ => (r 1, r 2)))
    ⟨![0, w.1, w.2], hw⟩ hA₀
  have hd : LinearMap.det A₀.linear = m₁₁ * m₂₂ - m₁₂ * m₂₁ := by
    simp [A₀, M, Matrix.det_fin_three]
  rw [hd] at h
  nlinarith

variable {f g : SurfaceWord A.data a b} (X : FoldedSequence f g)

/-- A diagram read along levels has a local model at a point, if there it agrees with one whose
levels are straightened by a homeomorphism of the plane that, along each straight level, rises
exactly where the picture is upright. -/
theorem hasLocalModel_levelMark {r r' : ℝ × ℝ → ℝ} {up up' : Set (ℝ × ℝ)}
    {Q : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hQ : IsPiecewiseAffine Q) (hQ' : IsPiecewiseAffine Q.symm)
    (hdet : ∀ (A : (Fin 3 → ℝ) →ᵃ[ℝ] Fin 3 → ℝ) (U : Set (Fin 3 → ℝ)), IsOpen U → U.Nonempty →
      EqOn (planePrism Q) A U → 0 < LinearMap.det A.linear)
    (hr' : ∀ w, r' w = (Q.symm w).1)
    (hdir : ∀ v z z' : ℝ, z < z' →
      (∀ t ∈ Icc (0 : ℝ) 1, (Q (v, (1 - t) * z + t * z')).2 =
        (1 - t) * (Q (v, z)).2 + t * (Q (v, z')).2) →
      (Q (v, z)).2 ≠ (Q (v, z')).2 ∧
        ((Q (v, z)).2 < (Q (v, z')).2 ↔ Q (v, (z + z') / 2) ∈ up'))
    (hapex : ∀ w, r' w ∈ Ioo (0 : ℝ) 1 → w ∈ frontier up' →
      w.1 ∈ Ioo (0 : ℝ) 1 ∧ w.2 ∈ Ioo (0 : ℝ) 1 ∧
        ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ w' in 𝓝 w, r' w' = r' w → 0 ≤ σ * (w'.2 - w.2))
    (hfin : ∀ z, ∀ ρ ∈ Ioo (0 : ℝ) 1, {y | r' (y, z) = ρ}.Finite)
    {p : Fin 3 → ℝ}
    (hnear : ∀ᶠ w in 𝓝 (p 1, p 2), r' w = r w ∧ (w ∈ up' ↔ w ∈ up)) :
    HasLocalModel (levelMark (X.drawing FoldedLabel.glyph) r up) p := by
  have hreg := X.isRegularPicture FoldedLabel.glyph FoldedLabel.isLineOrTurn_glyph
  obtain ⟨η₀, hη0, hη1, hη⟩ := X.exists_margin FoldedLabel.glyph
  set draw := X.drawing FoldedLabel.glyph with hdraw
  have hclamp : ∀ x v, draw x (max η₀ (min (1 - η₀) v)) = draw x v := fun x v => by
    refine (hη η₀ le_rfl x _).trans (Eq.trans ?_ (hη η₀ le_rfl x v).symm)
    simp only [marginClamp]
    congr 1
    grind
  have hedge : ∀ x, (draw x η₀).stratum.1 ≠ 1 ∧ (draw x (1 - η₀)).stratum.1 ≠ 1 := fun x => by
    constructor
    · rw [← show draw x 0 = draw x η₀ by rw [← hclamp x 0]; congr 1; grind]
      exact (drawing_plain X (.inr fun h => h.1.false)).1
    · rw [← show draw x 1 = draw x (1 - η₀) by rw [← hclamp x 1]; congr 1; grind]
      exact (drawing_plain X (.inr fun h => h.2.false)).1
  have hlines : {w : ℝ × ℝ | (draw w.1 w.2).stratum.1 = 1}.Finite :=
    ((hreg.finite_line 0).image fun r => (r 0, r 1)).subset
      fun w hw => ⟨![w.1, w.2, 0], ⟨trivial, rfl, hw⟩, rfl⟩
  have hkeep := keepsMarks_levels_of_det (draw := draw) (δ := η₀) (φ := id) (r' := r')
    (up := univ) (up' := up') (R := univ) hclamp (hlines.subset fun w hw => hw.1) hedge
    (hη1.trans (by norm_num)) continuous_id (injOn_id _) hQ hQ' hdet
    (fun w _ => by rw [hr', Q.symm_apply_apply]; rfl)
    (fun v _ z z' hlt _ haff => by simpa using hdir v z z' hlt haff)
  have hprod : levelMark draw (fun w => id w.1) univ = productMark FoldedLabel.glyph X :=
    funext fun s => by simp [levelMark, productMark, draw]
  rw [hprod] at hkeep
  have hbent : IsBentPicture (levelMark draw r' up') univ :=
    isBentPicture_levelMark_of_subset (subset_univ _) hreg (fun x v => drawing_plain X)
      ((continuous_fst.comp Q.symm.continuous).congr fun w => (hr' w).symm)
      (fun w _ => ⟨fun v => Q (v, (Q.symm w).2), by rw [hr']; simp,
        (Q.continuous.comp (by fun_prop)).continuousAt, .of_forall fun v => by simp [hr']⟩)
      hapex hfin
  refine hasLocalModel_of_keepsMarks FoldedLabel.isLineOrFold_glyph X
    (hkeep.mono fun _ _ => trivial) hbent.isTame.isVolume ?_
  have hc : Continuous fun s : Fin 3 → ℝ => (s 1, s 2) := by fun_prop
  filter_upwards [(hc.tendsto p).eventually hnear] with s hs
  by_cases h : (s 1, s 2) ∈ up <;> simp [levelMark, hdraw, hs.1, hs.2, h]

/-- The prism over a shear along the levels of a leg; `true` is the leg that is met upright. -/
def legShear : Bool → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)
  | true =>
    { toFun := fun w => ((1 + w.1 - bendRise w.2) / 2, w.2)
      invFun := fun w => (2 * w.1 - 1 + bendRise w.2, w.2)
      left_inv := fun w => Prod.ext (by ring) rfl
      right_inv := fun w => Prod.ext (by ring) rfl
      continuous_toFun := by have := continuous_bendRise; fun_prop
      continuous_invFun := by have := continuous_bendRise; fun_prop }
  | false =>
    { toFun := fun w => ((1 - w.1 + bendRise (1 - w.2)) / 2, 1 - w.2)
      invFun := fun w => (bendRise w.2 - (2 * w.1 - 1), 1 - w.2)
      left_inv := fun w => Prod.ext (by ring) (by ring)
      right_inv := fun w => Prod.ext (by simp; ring) (by ring)
      continuous_toFun := by have := continuous_bendRise; fun_prop
      continuous_invFun := by have := continuous_bendRise; fun_prop }

/-- The fold of straight levels over the top of a bend; `k` is `-1` for an arch and `1` for a
valley. -/
def apexFold (k : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun w := ((1 - (w.2 - 1 / 2)) / 2, (w.1 + k * |w.2 - 1 / 2|) / 2 + 1 / 4)
  invFun w := (2 * w.2 - 1 / 2 - k * |1 - 2 * w.1|, 1 - 2 * w.1 + 1 / 2)
  left_inv w := by
    refine Prod.ext ?_ (by ring)
    show 2 * ((w.1 + k * |w.2 - 1 / 2|) / 2 + 1 / 4) - 1 / 2 -
      k * |1 - 2 * ((1 - (w.2 - 1 / 2)) / 2)| = w.1
    rw [show (1 : ℝ) - 2 * ((1 - (w.2 - 1 / 2)) / 2) = w.2 - 1 / 2 by ring]
    ring
  right_inv w := by
    refine Prod.ext (by ring) ?_
    show (2 * w.2 - 1 / 2 - k * |1 - 2 * w.1| + k * |1 - 2 * w.1 + 1 / 2 - 1 / 2|) / 2 + 1 / 4 = w.2
    rw [show 1 - 2 * w.1 + 1 / 2 - 1 / 2 = 1 - 2 * w.1 by ring]
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The rise of a bend along a piecewise affine function is piecewise affine. -/
theorem isPiecewiseAffine_bendRise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : IsPiecewiseAffine F) : IsPiecewiseAffine fun w => bendRise (F w) :=
  (IsPiecewiseAffine.const (0 : ℝ)).max ((IsPiecewiseAffine.const (1 : ℝ)).min
    ((hF.const_mul 2).sub (IsPiecewiseAffine.const _)))

variable {X}

/-- A leg of a bend: near a point of it the picture has a local model. -/
theorem hasLocalModel_leg (c : Bool) {r : ℝ × ℝ → ℝ} {up : Set (ℝ × ℝ)} {p : Fin 3 → ℝ}
    (hnear : ∀ᶠ w in 𝓝 (p 1, p 2),
      r w = ((legShear c).symm w).1 ∧ (w ∈ up ↔ c = true)) :
    HasLocalModel (levelMark (X.drawing FoldedLabel.glyph) r up) p := by
  have hfst : IsPiecewiseAffine (Prod.fst : ℝ × ℝ → ℝ) := IsPiecewiseAffine.fst
  have hsnd : IsPiecewiseAffine (Prod.snd : ℝ × ℝ → ℝ) := IsPiecewiseAffine.snd
  have one : IsPiecewiseAffine fun _ : ℝ × ℝ => (1 : ℝ) := IsPiecewiseAffine.const _
  have hrise := isPiecewiseAffine_bendRise hsnd
  have hrise' := isPiecewiseAffine_bendRise (one.sub hsnd)
  cases c
  · have hQ : IsPiecewiseAffine (legShear false) := by
      refine IsPiecewiseAffine.prodMk ?_ (one.sub hsnd)
      simpa only [div_eq_inv_mul] using ((one.sub hfst).add hrise').const_mul (2 : ℝ)⁻¹
    refine hasLocalModel_levelMark X (Q := legShear false)
      (r' := fun w => ((legShear false).symm w).1) (up' := ∅) hQ
      ((hrise.sub ((hfst.const_mul 2).sub one)).prodMk (one.sub hsnd)) ?_ (fun _ => rfl)
      (fun v z z' hlt _ => ?_) (fun w _ hw => by simp at hw) (fun z ρ _ => ?_)
      (hnear.mono fun w hw => ⟨hw.1.symm, by simp [hw.2]⟩)
    · refine det_planePrism_pos_of_affine (m₁₁ := -1 / 2) (m₁₂ := 0) (c₁ := 1) (m₂₁ := 0)
        (m₂₂ := -1) (c₂ := 1) hQ (by norm_num)
        (isOpen_lt continuous_snd (continuous_const (y := (1 / 4 : ℝ)))) ⟨(0, 0), by norm_num⟩
        fun w hw => ?_
      have : bendRise (1 - w.2) = 1 := by
        simp only [bendRise, innerCoord, mem_ofPred_eq] at hw ⊢
        grind
      refine Prod.ext ?_ (by show 1 - w.2 = _; ring)
      show (1 - w.1 + bendRise (1 - w.2)) / 2 = _
      rw [this]; ring
    · refine ⟨fun (e : 1 - z = 1 - z') => ?_, iff_of_false (fun (e : 1 - z < 1 - z') => ?_) id⟩ <;>
        linarith
    · exact (finite_singleton ((1 + bendRise z - ρ) / 2)).subset fun y (hy : _ - _ = ρ) => by
        simp only [mem_singleton_iff]; linarith
  · have hQ : IsPiecewiseAffine (legShear true) := by
      refine IsPiecewiseAffine.prodMk ?_ hsnd
      simpa only [div_eq_inv_mul] using ((one.add hfst).sub hrise).const_mul (2 : ℝ)⁻¹
    refine hasLocalModel_levelMark X (Q := legShear true)
      (r' := fun w => ((legShear true).symm w).1) (up' := univ) hQ
      ((((hfst.const_mul 2).sub one).add hrise).prodMk hsnd) ?_ (fun _ => rfl)
      (fun v z z' hlt _ => ⟨ne_of_lt (show z < z' from hlt), iff_of_true hlt trivial⟩)
      (fun w _ hw => by simp at hw) (fun z ρ _ => ?_)
      (hnear.mono fun w hw => ⟨hw.1.symm, by simp [hw.2]⟩)
    · refine det_planePrism_pos_of_affine (m₁₁ := 1 / 2) (m₁₂ := 0) (c₁ := 0) (m₂₁ := 0)
        (m₂₂ := 1) (c₂ := 0) hQ (by norm_num)
        (isOpen_lt (continuous_const (y := (3 / 4 : ℝ))) continuous_snd) ⟨(0, 1), by norm_num⟩
        fun w hw => ?_
      have : bendRise w.2 = 1 := by
        simp only [bendRise, innerCoord, mem_ofPred_eq] at hw ⊢
        grind
      refine Prod.ext ?_ (by show w.2 = _; ring)
      show (1 + w.1 - bendRise w.2) / 2 = _
      rw [this]; ring
    · exact (finite_singleton ((1 + ρ - bendRise z) / 2)).subset fun y (hy : _ + _ = ρ) => by
        simp only [mem_singleton_iff]; linarith

/-- The top of a bend, `k = -1` for an arch and `k = 1` for a valley: near a point of it the
picture has a local model. -/
theorem hasLocalModel_apex {k : ℝ} (hk : k = 1 ∨ k = -1) {r : ℝ × ℝ → ℝ} {up : Set (ℝ × ℝ)}
    {p : Fin 3 → ℝ}
    (hnear : ∀ᶠ w in 𝓝 (p 1, p 2),
      r w = ((apexFold k).symm w).1 ∧ (w ∈ up ↔ 0 ≤ k * (1 - 2 * w.1))) :
    HasLocalModel (levelMark (X.drawing FoldedLabel.glyph) r up) p := by
  have hfst : IsPiecewiseAffine (Prod.fst : ℝ × ℝ → ℝ) := IsPiecewiseAffine.fst
  have hsnd : IsPiecewiseAffine (Prod.snd : ℝ × ℝ → ℝ) := IsPiecewiseAffine.snd
  have one : ∀ c : ℝ, IsPiecewiseAffine fun _ : ℝ × ℝ => c := fun _ => IsPiecewiseAffine.const _
  have habs : ∀ {F : ℝ × ℝ → ℝ}, IsPiecewiseAffine F → IsPiecewiseAffine fun w => |F w| :=
    fun hF => hF.max hF.neg
  have hdn := (hsnd.sub (one (1 / 2)))
  have hQ : IsPiecewiseAffine (apexFold k) := by
    refine IsPiecewiseAffine.prodMk ?_ ?_
    · simpa only [div_eq_inv_mul] using ((one 1).sub hdn).const_mul (2 : ℝ)⁻¹
    · simpa only [div_eq_inv_mul] using
        ((hfst.add ((habs hdn).const_mul k)).const_mul (2 : ℝ)⁻¹).add (one (1 / 4))
  have hy := (one 1).sub (hfst.const_mul 2)
  refine hasLocalModel_levelMark X (Q := apexFold k) (r' := fun w => ((apexFold k).symm w).1)
    (up' := {w | 0 ≤ k * (1 - 2 * w.1)}) hQ
    ((((hsnd.const_mul 2).sub (one (1 / 2))).sub ((habs hy).const_mul k)).prodMk
      (hy.add (one (1 / 2))))
    (det_planePrism_pos_of_affine hQ (m₁₁ := 0) (m₁₂ := -1 / 2) (c₁ := 3 / 4) (m₂₁ := 1 / 2)
      (m₂₂ := k / 2) (c₂ := 1 / 4 - k / 4) (by norm_num)
      (isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_snd) ⟨(0, 2), by norm_num⟩
      fun w (hw : 1 < w.2) => ?_)
    (fun _ => rfl) (fun v z z' hlt haff => ?_) (fun w hw hfr => ?_)
    (fun z ρ _ => ?_)
    (hnear.mono fun w hw => ⟨hw.1.symm, hw.2.symm⟩)
  · refine Prod.ext ?_ ?_
    · show (1 - (w.2 - 1 / 2)) / 2 = _; ring
    · show (w.1 + k * |w.2 - 1 / 2|) / 2 + 1 / 4 = _
      rw [abs_of_pos (by linarith)]; ring
  · have hm := haff (1 / 2) ⟨by norm_num, by norm_num⟩
    change (v + k * |(1 - 1 / 2) * z + 1 / 2 * z' - 1 / 2|) / 2 + 1 / 4 =
      (1 - 1 / 2) * ((v + k * |z - 1 / 2|) / 2 + 1 / 4) +
        1 / 2 * ((v + k * |z' - 1 / 2|) / 2 + 1 / 4) at hm
    show (v + k * |z - 1 / 2|) / 2 + 1 / 4 ≠ (v + k * |z' - 1 / 2|) / 2 + 1 / 4 ∧
      ((v + k * |z - 1 / 2|) / 2 + 1 / 4 < (v + k * |z' - 1 / 2|) / 2 + 1 / 4 ↔
        0 ≤ k * (1 - 2 * ((1 - ((z + z') / 2 - 1 / 2)) / 2)))
    rcases hk with rfl | rfl <;> grind
  · have e : k * (1 - 2 * w.1) = 0 :=
      (frontier_le_subset_eq continuous_const (by fun_prop) hfr).symm
    have e1 : w.1 = 1 / 2 := by rcases hk with rfl | rfl <;> linarith
    change 2 * w.2 - 1 / 2 - k * |1 - 2 * w.1| ∈ Ioo (0 : ℝ) 1 at hw
    simp [e1] at hw
    refine ⟨by norm_num [e1], ⟨by linarith [hw.1], by linarith [hw.2]⟩, k, ?_, .of_forall ?_⟩
    · rcases hk with rfl | rfl <;> norm_num
    intro w' (he : 2 * w'.2 - 1 / 2 - k * |1 - 2 * w'.1| = 2 * w.2 - 1 / 2 - k * |1 - 2 * w.1|)
    simp [e1] at he
    have := abs_nonneg (1 - 2 * w'.1)
    rcases hk with rfl | rfl <;> linarith
  · refine ((finite_singleton ((1 - |2 * z - 1 / 2 - ρ|) / 2)).union
      (finite_singleton ((1 + |2 * z - 1 / 2 - ρ|) / 2))).subset
      fun y (hy : 2 * z - 1 / 2 - k * |1 - 2 * y| = ρ) => ?_
    simp only [mem_union, mem_singleton_iff]
    rcases hk with rfl | rfl <;> grind

variable (X)

/-- Where the level is near an end a bent diagram shows straight surfaces and has a local model. -/
theorem hasLocalModel_levelEnd {r : ℝ × ℝ → ℝ} (hr : Continuous r) {up : Set (ℝ × ℝ)}
    {p : Fin 3 → ℝ} (h : r (p 1, p 2) ≤ 0 ∨ 1 ≤ r (p 1, p 2)) :
    HasLocalModel (levelMark (X.drawing FoldedLabel.glyph) r up) p := by
  obtain ⟨η, hη0, -, hη⟩ := X.exists_margin FoldedLabel.glyph
  have hc : Continuous fun s : Fin 3 → ℝ => r (s 1, s 2) := hr.comp (by fun_prop)
  rcases h with h | h
  · refine hasLocalModel_of_keepsMarks FoldedLabel.isLineOrFold_glyph
      (StepSequence.nil (G := FoldedLabel) (f := g)) (.refl (μ := productMark _ _) fun _ _ => rfl)
      (isTame_productMark _ FoldedLabel.isLineOrTurn_glyph _ univ).isVolume ?_
    filter_upwards [(hc.tendsto p).eventually_lt_const (h.trans_lt hη0)] with s hs
    have e : X.drawing FoldedLabel.glyph (s 0) (r (s 1, s 2)) = g.drawing (s 0) := by
      rw [hη η le_rfl, ← X.drawing_of_nonpos FoldedLabel.glyph (le_refl (0 : ℝ)) (s 0),
        hη η le_rfl (s 0) 0]
      simp only [marginClamp]
      congr 1
      grind
    simp only [levelMark, e, SurfaceWord.reverseLine_drawing_eq, ite_self]
    rfl
  · refine hasLocalModel_of_keepsMarks FoldedLabel.isLineOrFold_glyph
      (StepSequence.nil (G := FoldedLabel) (f := f)) (.refl (μ := productMark _ _) fun _ _ => rfl)
      (isTame_productMark _ FoldedLabel.isLineOrTurn_glyph _ univ).isVolume ?_
    filter_upwards [(hc.tendsto p).eventually_const_lt
      ((sub_lt_self 1 hη0).trans_le h)] with s hs
    have e : X.drawing FoldedLabel.glyph (s 0) (r (s 1, s 2)) = f.drawing (s 0) := by
      rw [hη η le_rfl, ← X.drawing_of_one_le FoldedLabel.glyph (le_refl (1 : ℝ)) (s 0),
        hη η le_rfl (s 0) 1]
      simp only [marginClamp]
      congr 1
      grind
    simp only [levelMark, e, SurfaceWord.reverseLine_drawing_eq, ite_self]
    rfl

/-- An arch has a local model at each point. -/
theorem hasLocalModel_evMark (p : Fin 3 → ℝ) :
    HasLocalModel (evMark X) p := by
  rw [evMark_eq_levelMark]
  rcases lt_trichotomy (p 1) (1 / 2) with h | h | h
  · refine hasLocalModel_leg false ?_
    filter_upwards [(continuous_fst.tendsto (p 1, p 2)).eventually_lt_const h] with w hw
    refine ⟨?_, by simp; linarith⟩
    show |2 * w.1 - 1| + bendRise w.2 = bendRise w.2 - (2 * w.1 - 1)
    rw [abs_of_neg (by linarith)]; ring
  · by_cases hI : archLevel (p 1, p 2) ∈ Ioo (0 : ℝ) 1
    swap
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hI
      exact hasLocalModel_levelEnd X
        (Continuous.add (by fun_prop) (continuous_bendRise.comp continuous_snd)) hI
    have hh : bendRise (p 2) ∈ Ioo (0 : ℝ) 1 := by simpa [archLevel, h] using hI
    refine hasLocalModel_apex (k := -1) (.inr rfl) ?_
    filter_upwards [((continuous_bendRise.comp continuous_snd).tendsto (p 1, p 2)).eventually_mem
      (Ioo_mem_nhds hh.1 hh.2)] with w hw
    obtain ⟨-, e⟩ := bendRise_of_mem hw
    refine ⟨?_, ?_⟩
    · show |2 * w.1 - 1| + bendRise w.2 = 2 * w.2 - 1 / 2 - (-1) * |1 - 2 * w.1|
      rw [abs_sub_comm (1 : ℝ), e]; ring
    · constructor <;> intro hu <;> simp at hu ⊢ <;> linarith
  · refine hasLocalModel_leg true ?_
    filter_upwards [(continuous_fst.tendsto (p 1, p 2)).eventually_const_lt h] with w hw
    refine ⟨?_, by simp; linarith⟩
    show |2 * w.1 - 1| + bendRise w.2 = 2 * w.1 - 1 + bendRise w.2
    rw [abs_of_pos (by linarith)]

/-- A valley has a local model at each point. -/
theorem hasLocalModel_coevMark (p : Fin 3 → ℝ) :
    HasLocalModel (coevMark X) p := by
  rw [coevMark_eq_levelMark]
  rcases lt_trichotomy (p 1) (1 / 2) with h | h | h
  · refine hasLocalModel_leg true ?_
    filter_upwards [(continuous_fst.tendsto (p 1, p 2)).eventually_lt_const h] with w hw
    refine ⟨?_, by simp; linarith⟩
    show bendRise w.2 - |2 * w.1 - 1| = 2 * w.1 - 1 + bendRise w.2
    rw [abs_of_neg (by linarith)]; ring
  · by_cases hI : valleyLevel (p 1, p 2) ∈ Ioo (0 : ℝ) 1
    swap
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hI
      exact hasLocalModel_levelEnd X
        ((continuous_bendRise.comp continuous_snd).sub (by fun_prop)) hI
    have hh : bendRise (p 2) ∈ Ioo (0 : ℝ) 1 := by simpa [valleyLevel, h] using hI
    refine hasLocalModel_apex (k := 1) (.inl rfl) ?_
    filter_upwards [((continuous_bendRise.comp continuous_snd).tendsto (p 1, p 2)).eventually_mem
      (Ioo_mem_nhds hh.1 hh.2)] with w hw
    obtain ⟨-, e⟩ := bendRise_of_mem hw
    refine ⟨?_, ?_⟩
    · show bendRise w.2 - |2 * w.1 - 1| = 2 * w.2 - 1 / 2 - 1 * |1 - 2 * w.1|
      rw [abs_sub_comm (1 : ℝ), e]; ring
    · constructor <;> intro hu <;> simp at hu ⊢ <;> linarith
  · refine hasLocalModel_leg false ?_
    filter_upwards [(continuous_fst.tendsto (p 1, p 2)).eventually_const_lt h] with w hw
    refine ⟨?_, by simp; linarith⟩
    show bendRise w.2 - |2 * w.1 - 1| = bendRise w.2 - (2 * w.1 - 1)
    rw [abs_of_pos (by linarith)]

end DefectTQFT

end
