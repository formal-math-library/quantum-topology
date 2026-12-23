/-
Moves of the planes of heights that keep the values of diagrams.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamCylinder
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Straighten

/-!
# Moves of horizontal planes

A displacement of the plane that stays a displacement of an orientation preserving injection in
every proportion, and vanishes outside the open square, moves diagrams without changing their
values, in a proportion that depends on the height and vanishes at the faces.  Displacements of
one coordinate by increasing maps of the line, cut off by the other coordinate, are examples, and
increasing maps of the line take any values at finitely many points.

## Main definitions

* `FieldTheoryResults.Orbifold.IsPlaneShift`: the displacements.
* `FieldTheoryResults.Orbifold.planeMove`: the moves.
* `FieldTheoryResults.Orbifold.plateauStep`: cut off functions of the line.

## Main results

* `FieldTheoryResults.Orbifold.exists_planeMove`: the moves keep the values.
* `FieldTheoryResults.Orbifold.isPlaneShift_fst`, `FieldTheoryResults.Orbifold.isPlaneShift_snd`: the examples.
* `FieldTheoryResults.Orbifold.exists_increasing_nodes`: increasing maps with given values.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- A displacement of the plane, zero outside the open square, that in every proportion of
`[0, 1]` moves injectively and with positive determinant. -/
structure IsPlaneShift (D : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ D
  zero_out : ∀ q ∉ openSquare, D q = 0
  injective : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective fun q => q + s • D q
  det_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q,
    0 < (1 + s * (fderiv ℝ D q (1, 0)).1) * (1 + s * (fderiv ℝ D q (0, 1)).2) -
      s * (fderiv ℝ D q (1, 0)).2 * (s * (fderiv ℝ D q (0, 1)).1)

/-- The move of space by the displacement `D` of the planes, in the proportion `t * σ z` at the
height `z`. -/
def planeMove (D : ℝ × ℝ → ℝ × ℝ) (σ : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + (t * σ p.2.2) • ((D (p.1, p.2.1)).1, (D (p.1, p.2.1)).2, 0)

variable {D : ℝ × ℝ → ℝ × ℝ} {σ : ℝ → ℝ}

/-- The moves are smooth in the proportion and the point. -/
theorem contDiff_planeMove (hD : ContDiff ℝ ∞ D) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => planeMove D σ z.1 z.2 := by
  have hq : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => D (z.2.1, z.2.2.1) :=
    hD.comp (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  exact contDiff_snd.add ((contDiff_fst.mul (hσ.comp contDiff_snd.snd.snd)).smul
    (hq.fst.prodMk (hq.snd.prodMk contDiff_const)))

/-- The derivative of a move. -/
theorem fderiv_planeMove (hD : ContDiff ℝ ∞ D) (hσ : ContDiff ℝ ∞ σ) (t : ℝ)
    (p u : ℝ × ℝ × ℝ) :
    fderiv ℝ (planeMove D σ t) p u = u +
      ((t * σ p.2.2) • (((fderiv ℝ D (p.1, p.2.1)) (u.1, u.2.1)).1,
        ((fderiv ℝ D (p.1, p.2.1)) (u.1, u.2.1)).2, (0 : ℝ)) +
      (t * (fderiv ℝ σ p.2.2 u.2.2)) • ((D (p.1, p.2.1)).1, (D (p.1, p.2.1)).2, (0 : ℝ))) := by
  have hπ : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
  have hz : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have hd := ((hD.differentiable (by simp)) (p.1, p.2.1)).hasFDerivAt.comp p hπ
  have hs := ((((hσ.differentiable (by simp)) p.2.2).hasFDerivAt.comp p hz).const_mul t)
  rw [((hasFDerivAt_id p).add (hs.smul (hd.fst.prodMk (hd.snd.prodMk
    (hasFDerivAt_const (0 : ℝ) p))))).fderiv (f := planeMove D σ t)]
  simp

/-- A move fixes the points where the displacement or the proportion vanishes. -/
theorem planeMove_of_eq_zero {t : ℝ} {p : ℝ × ℝ × ℝ} (h : D (p.1, p.2.1) = 0 ∨ σ p.2.2 = 0) :
    planeMove D σ t p = p := by
  rcases h with h | h <;> simp [planeMove, h]

/-- Where the proportion is `1`, the move at the time `1` displaces the plane. -/
theorem planeMove_one {p : ℝ × ℝ × ℝ} (h : σ p.2.2 = 1) :
    planeMove D σ 1 p = (p.1 + (D (p.1, p.2.1)).1, p.2.1 + (D (p.1, p.2.1)).2, p.2.2) := by
  simp [planeMove, h, Prod.ext_iff]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- **A move keeps the values of all diagrams.** -/
theorem exists_planeMove {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (hD : IsPlaneShift D)
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ z, σ z ∈ Icc (0 : ℝ) 1)
    (hends : ∃ η > 0, ∀ z, (z ≤ η ∨ 1 - η ≤ z) → σ z = 0) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) (X : Diagram A B) :
    ∃ E : Diagram A B, E.figure = X.figure.map (planeMove D σ 1) ∧
      E.presentedVal hθ hA hB = X.presentedVal hθ hA hB := by
  obtain ⟨η, hη, hends⟩ := hends
  have hH := contDiff_planeMove hD.smooth hσ
  have hface : ∀ t, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → planeMove D σ t p = p :=
    fun t p hp => planeMove_of_eq_zero (Or.inr (hends _ hp))
  have hout : ∀ t, ∀ p ∉ openCube, planeMove D σ t p = p := by
    intro t p hp
    by_cases hz : p.2.2 ∈ Ioo (0 : ℝ) 1
    · exact planeMove_of_eq_zero (Or.inl (hD.zero_out _ fun h => hp ⟨h, hz⟩))
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
      exact hface t p (hz.imp (fun h => by linarith) fun h => by linarith)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (planeMove D σ t) ∧
      ∀ p, (∀ u, (fderiv ℝ (planeMove D σ t) p u).2.2 = u.2.2) ∧
        Function.Injective (fderiv ℝ (planeMove D σ t) p) ∧
        0 < det3 (fderiv ℝ (planeMove D σ t) p (1, 0, 0))
          (fderiv ℝ (planeMove D σ t) p (0, 1, 0)) (fderiv ℝ (planeMove D σ t) p (0, 0, 1)) := by
    intro t ht
    have hts : ∀ z, t * σ z ∈ Icc (0 : ℝ) 1 := fun z =>
      ⟨mul_nonneg ht.1 (hσ' z).1, mul_le_one₀ ht.2 (hσ' z).1 (hσ' z).2⟩
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · simp only [planeMove, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul, mul_zero, add_zero] at h
      obtain ⟨h₁, h₂, h₃⟩ := h
      rw [← h₃] at h₁ h₂
      have e := hD.injective _ (hts p.2.2) (a₁ := (p.1, p.2.1)) (a₂ := (q.1, q.2.1))
        (Prod.ext h₁ h₂)
      simp only [Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2 h₃)
    have hu := fderiv_planeMove hD.smooth hσ t p
    set A := fderiv ℝ D (p.1, p.2.1) with hAdef
    set s := t * σ p.2.2
    have hpos := hD.det_pos _ (hts p.2.2) (p.1, p.2.1)
    rw [← hAdef] at hpos
    change 0 < (1 + s * (A (1, 0)).1) * _ - _ at hpos
    have hA : ∀ a b : ℝ, A (a, b) = a • A (1, 0) + b • A (0, 1) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    refine ⟨fun u => by rw [hu u]; simp, (injective_iff_map_eq_zero _).2 fun u h0 => ?_, ?_⟩
    · obtain ⟨a, b, c⟩ := u
      rw [hu, hA] at h0
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, mul_zero, add_zero, Prod.fst_zero, Prod.snd_zero] at h0
      obtain ⟨h₁, h₂, rfl⟩ := h0
      simp only [map_zero, mul_zero, zero_mul, add_zero] at h₁ h₂
      have ha : a * ((1 + s * (A (1, 0)).1) * (1 + s * (A (0, 1)).2) -
          s * (A (1, 0)).2 * (s * (A (0, 1)).1)) = 0 := by
        linear_combination (1 + s * (A (0, 1)).2) * h₁ - s * (A (0, 1)).1 * h₂
      have hb : b * ((1 + s * (A (1, 0)).1) * (1 + s * (A (0, 1)).2) -
          s * (A (1, 0)).2 * (s * (A (0, 1)).1)) = 0 := by
        linear_combination (1 + s * (A (1, 0)).1) * h₂ - s * (A (1, 0)).2 * h₁
      rw [(mul_eq_zero.1 ha).resolve_right hpos.ne', (mul_eq_zero.1 hb).resolve_right hpos.ne']
      rfl
    · have h00 : A ((0 : ℝ), (0 : ℝ)) = 0 := map_zero A
      simp only [hu, det3, h00, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, map_zero, mul_zero, zero_mul, add_zero, zero_add, Prod.fst_zero,
        Prod.snd_zero]
      linarith
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (planeMove D σ t) X.support ∧
      (∃ η > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → planeMove D σ t p = p) ∧
      (∀ p ∈ X.support, p ∈ openCube → planeMove D σ t p ∈ openCube) ∧
      (∀ z ∈ X.figure.1, LinearIndependent ℝ ![fderiv ℝ (planeMove D σ t) z.1 z.2.1,
        fderiv ℝ (planeMove D σ t) z.1 z.2.2.1]) ∧
      (∀ c, ∀ q ∈ unitSquare, 0 < det3
        (fderiv ℝ (planeMove D σ t) (X.plaque c q) (1, 0, 0))
        (fderiv ℝ (planeMove D σ t) (X.plaque c q) (0, 1, 0))
        (fderiv ℝ (planeMove D σ t) (X.plaque c q) (0, 0, 1))) ∧
      ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (planeMove D σ t) (X.plaque c q)
        (fderiv ℝ (X.plaque c) q (0, 1))).2.2 := by
    intro t ht
    obtain ⟨hinj, hder⟩ := key t ht
    refine ⟨hinj.injOn, ⟨η, hη, hface t⟩, fun p _ hp => ?_, fun z hz => ?_,
      fun c q _ => (hder _).2.2, fun c q hq => by
        rw [(hder _).1]
        exact X.plaque_upward c q hq⟩
    · by_contra h
      rw [hinj (hout t _ h)] at h
      exact h hp
    · obtain ⟨h2, h3⟩ := X.ne_of_mem_figure hz
      have h := ((LinearIndependent.pair_iff' h2).2 fun a ha => h3 a ha.symm).map'
        (fderiv ℝ (planeMove D σ t) z.1).toLinearMap
        (LinearMap.ker_eq_bot.2 (hder z.1).2.1)
      rw [linearIndependent_fin2] at h
      exact linearIndependent_fin2.2 (by simpa using h)
  obtain ⟨hinj, hf, hcube, hstrand, hdet, hup⟩ := hd 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨E, hE⟩ := X.exists_map (contDiff_slice hH 1) hinj hf hcube hstrand hdet hup
  exact ⟨E, hE, ((Diagram.isotopic_of_maps hH (fun p => by simp [planeMove]) hout hd
    hE).presentedVal_eq hθ hA hB).symm⟩

omit [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C] in
/-- A move keeps the straight ribbons over the places where the displacement vanishes and keeps
the first direction up to a positive factor. -/
theorem map_planeMove_lineFigure (hD : IsPlaneShift D) (hσ : ContDiff ℝ ∞ σ)
    (hσ' : ∀ z, σ z ∈ Icc (0 : ℝ) 1) {a : ℝ × ℝ} (ha : D a = 0)
    (ha' : (fderiv ℝ D a (1, 0)).2 = 0) (τ : ℝ) (X : C) :
    (lineFigure (fun _ => a) τ X).map (planeMove D σ 1) = lineFigure (fun _ => a) τ X := by
  refine DefectTQFT.SurgeryHQFT.OpenBook.map_curveFigureOn_eqOn zero_lt_one (by fun_prop)
    (by fun_prop)
    (fun s _ => ((contDiff_slice (contDiff_planeMove hD.smooth hσ) 1).differentiable (by simp)) _)
    (fun s _ => planeMove_of_eq_zero (Or.inl ha)) (fun s _ => ?_) τ X
  refine ⟨1 + σ s * (fderiv ℝ D a (1, 0)).1, ?_, 0, ?_⟩
  · have h := hD.det_pos _ (hσ' s) a
    have h0 := hD.det_pos 0 ⟨le_rfl, zero_le_one⟩ a
    rw [ha', mul_zero, zero_mul, sub_zero] at h
    by_contra hle
    push Not at hle
    -- the factor is positive along the proportion, since it never vanishes
    have hc : ContinuousOn (fun r : ℝ => 1 + r * (fderiv ℝ D a (1, 0)).1) (Icc 0 (σ s)) := by
      fun_prop
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' (hσ' s).1 hc ⟨hle, by simp⟩
    simp only at hr0
    have h' := hD.det_pos r ⟨hr.1, hr.2.trans (hσ' s).2⟩ a
    rw [ha', mul_zero, zero_mul, sub_zero, hr0, zero_mul] at h'
    exact lt_irrefl _ h'
  · rw [fderiv_planeMove hD.smooth hσ]
    simp [ha, ha']

/-- A cut off function of the line: `1` on `[b, c]` and `0` outside `(a, d)`. -/
def plateauStep (a b c d t : ℝ) : ℝ :=
  smoothStep a b t * (1 - smoothStep c d t)

/-- The cut off function is smooth. -/
theorem contDiff_plateauStep (a b c d : ℝ) : ContDiff ℝ ∞ (plateauStep a b c d) :=
  (contDiff_smoothStep a b).mul (contDiff_const.sub (contDiff_smoothStep c d))

/-- The values of the cut off function are in `[0, 1]`. -/
theorem plateauStep_mem (a b c d t : ℝ) : plateauStep a b c d t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothStep_nonneg _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _)),
    mul_le_one₀ (smoothStep_le_one _ _ _) (sub_nonneg.2 (smoothStep_le_one _ _ _))
      (sub_le_self _ (smoothStep_nonneg _ _ _))⟩

/-- The cut off function is `1` on the middle interval. -/
theorem plateauStep_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t ∈ Icc b c) :
    plateauStep a b c d t = 1 := by
  simp [plateauStep, smoothStep_of_ge hab ht.1, smoothStep_of_le hcd ht.2]

/-- The cut off function vanishes outside. -/
theorem plateauStep_zero {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (ht : t ≤ a ∨ d ≤ t) :
    plateauStep a b c d t = 0 := by
  rcases ht with ht | ht
  · simp [plateauStep, smoothStep_of_le hab ht]
  · simp [plateauStep, smoothStep_of_ge hcd ht]

variable {g β : ℝ → ℝ}

/-- An increasing map of the line that fixes the complement of the unit interval, in any
proportion, is increasing. -/
theorem strictMono_shift (hg' : ∀ t, 0 < deriv g t) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : StrictMono fun t => t + s * (g t - t) := by
  refine fun x y hxy => ?_
  have h := strictMono_of_deriv_pos hg' hxy
  rcases eq_or_lt_of_le hs.1 with e | e
  · simp [← e, hxy]
  · have h₁ := mul_pos e (sub_pos.2 h)
    have h₂ := mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hxy.le)
    linarith

/-- The derivative of a cut off displacement of a coordinate. -/
theorem hasFDerivAt_cutShift (hg : ContDiff ℝ ∞ g) (hβ : ContDiff ℝ ∞ β) (x y : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => β q.1 * (g q.2 - q.2))
      ((deriv β x * (g y - y)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (β x * (deriv g y - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hb : HasFDerivAt (fun q : ℝ × ℝ => β q.1)
      (deriv β x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    ((hβ.differentiable (by simp)) x).hasDerivAt.comp_hasFDerivAt (x, y)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₀ : HasDerivAt (fun t => g t - t) (deriv g y - 1) y :=
    ((hg.differentiable (by simp)) y).hasDerivAt.sub (hasDerivAt_id y)
  have hh : HasFDerivAt (fun q : ℝ × ℝ => g q.2 - q.2)
      ((deriv g y - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t => g t - t) (f := fun q : ℝ × ℝ => q.2) (x, y) h₀
      hasFDerivAt_snd
  refine (hb.mul hh).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp
  ring

/-- **A cut off displacement of the second coordinate.** -/
theorem isPlaneShift_snd (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hg0 : ∀ t ∉ Ioo (0 : ℝ) 1, g t = t) (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ x ∉ Ioo (0 : ℝ) 1, β x = 0) :
    IsPlaneShift fun q => (0, β q.1 * (g q.2 - q.2)) where
  smooth := contDiff_const.prodMk ((hβ.comp contDiff_fst).mul
    ((hg.comp contDiff_snd).sub contDiff_snd))
  zero_out q hq := by
    rcases not_and_or.1 hq with h | h
    · simp [hβ0 _ h]
    · simp [hg0 _ h]
  injective s hs q r h := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₁, ← mul_assoc, ← mul_assoc] at h₂
    exact Prod.ext h₁ ((strictMono_shift hg' (s := s * β q.1)
      ⟨mul_nonneg hs.1 (hβ' _).1, mul_le_one₀ hs.2 (hβ' _).1 (hβ' _).2⟩).injective h₂)
  det_pos s hs q := by
    rw [((hasFDerivAt_const (0 : ℝ) q).prodMk (hasFDerivAt_cutShift hg hβ q.1 q.2)).fderiv]
    simp only [ContinuousLinearMap.prod_apply, zero_apply, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, mul_one,
      add_zero, zero_add, sub_zero, one_mul]
    have h₁ := mul_le_one₀ hs.2 (hβ' q.1).1 (hβ' q.1).2
    rcases eq_or_lt_of_le (mul_nonneg hs.1 (hβ' q.1).1) with e | e
    · rw [← mul_assoc, ← e]; simp
    · nlinarith [mul_pos e (hg' q.2)]

/-- **A cut off displacement of the first coordinate.** -/
theorem isPlaneShift_fst (hg : ContDiff ℝ ∞ g) (hg' : ∀ t, 0 < deriv g t)
    (hg0 : ∀ t ∉ Ioo (0 : ℝ) 1, g t = t) (hβ : ContDiff ℝ ∞ β) (hβ' : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hβ0 : ∀ x ∉ Ioo (0 : ℝ) 1, β x = 0) :
    IsPlaneShift fun q => (β q.2 * (g q.1 - q.1), 0) where
  smooth := ((hβ.comp contDiff_snd).mul
    ((hg.comp contDiff_fst).sub contDiff_fst)).prodMk contDiff_const
  zero_out q hq := by
    rcases not_and_or.1 hq with h | h
    · simp [hg0 _ h]
    · simp [hβ0 _ h]
  injective s hs q r h := by
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_zero, add_zero] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [← h₂, ← mul_assoc, ← mul_assoc] at h₁
    exact Prod.ext ((strictMono_shift hg' (s := s * β q.2)
      ⟨mul_nonneg hs.1 (hβ' _).1, mul_le_one₀ hs.2 (hβ' _).1 (hβ' _).2⟩).injective h₁) h₂
  det_pos s hs q := by
    have hsw := (hasFDerivAt_cutShift hg hβ q.2 q.1).comp q
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt
    rw [(hsw.prodMk (hasFDerivAt_const (0 : ℝ) q)).fderiv
      (f := fun q : ℝ × ℝ => ((β q.2 * (g q.1 - q.1), 0) : ℝ × ℝ))]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, zero_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    have h₁ := mul_le_one₀ hs.2 (hβ' q.2).1 (hβ' q.2).2
    rcases eq_or_lt_of_le (mul_nonneg hs.1 (hβ' q.2).1) with e | e
    · rw [← mul_assoc, ← e]; simp
    · nlinarith [mul_pos e (hg' q.1)]

/-- **Increasing maps of the line with given values** at increasing points of the unit interval,
the identity outside it. -/
theorem exists_increasing_nodes {m : ℕ} (x y : Fin m → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hx' : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hy' : ∀ i, y i ∈ Ioo (0 : ℝ) 1) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, g t = t) ∧
      ∀ i, g (x i) = y i := by
  suffices H : ∀ k ≤ m, ∃ (g : ℝ → ℝ) (b : ℝ), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ t ≤ 0, g t = t) ∧ 0 ≤ b ∧ b < 1 ∧ g b < 1 ∧
      (∀ i : Fin m, (i : ℕ) < k → g (x i) = y i ∧ x i ≤ b) ∧
      ∀ i : Fin m, k ≤ (i : ℕ) → b < x i ∧ g b < y i by
    obtain ⟨g, b, hg, hg', hg0, hb0, hb1, hgb, hin, -⟩ := H m le_rfl
    obtain ⟨h, hh, hh', hl, hr⟩ := exists_smooth_increasing_glue hg contDiff_id hg'
      (fun t => by simp) hb1 hgb
    refine ⟨h, hh, hh', fun t ht => ?_, fun i => ?_⟩
    · rcases not_and_or.1 ht with ht | ht
      · rw [hl t ((not_lt.1 ht).trans hb0), hg0 t (not_lt.1 ht)]
      · exact hr t (not_lt.1 ht)
    · rw [hl _ (hin i i.2).2, (hin i i.2).1]
  intro k hk
  induction k with
  | zero =>
    exact ⟨id, 0, contDiff_id, fun t => by simp, fun t _ => rfl, le_rfl, zero_lt_one, zero_lt_one,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => ⟨(hx' i).1, (hy' i).1⟩⟩
  | succ k ih =>
    obtain ⟨g, b, hg, hg', hg0, hb0, hb1, hgb, hin, hout⟩ := ih (Nat.le_of_succ_le hk)
    let i₀ : Fin m := ⟨k, hk⟩
    obtain ⟨h, hh, hh', hl, hr⟩ := exists_smooth_increasing_glue hg
      (contDiff_id.add (contDiff_const (c := y i₀ - x i₀))) hg' (fun t => by simp)
      (hout i₀ le_rfl).1 (by simpa using (hout i₀ le_rfl).2)
    have hi₀ : h (x i₀) = y i₀ := by simp [hr _ le_rfl]
    refine ⟨h, x i₀, hh, hh', fun t ht => (hl t (ht.trans hb0)).trans (hg0 t ht),
      (hx' i₀).1.le, (hx' i₀).2, hi₀.trans_lt (hy' i₀).2, fun i hi => ?_, fun i hi => ?_⟩
    · rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h' | h'
      · exact ⟨(hl _ (hin i h').2).trans (hin i h').1, hx.monotone (le_of_lt (by exact h'))⟩
      · obtain rfl : i = i₀ := Fin.ext h'
        exact ⟨hi₀, le_rfl⟩
    · have h' : i₀ < i := hi
      exact ⟨hx h', hi₀.trans_lt (hy h')⟩

end FieldTheoryResults.Orbifold

end
