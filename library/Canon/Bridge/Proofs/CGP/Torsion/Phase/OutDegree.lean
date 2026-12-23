/-
The degree on a disc of a field of vectors which points outwards on the rim.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Disc

/-!
# Degrees of outward fields on a disc

A field of coordinates on the disc which on the rim has positive radial part is joined on the rim
to the radial vectors by segments, and so has a degree.  It is unchanged by homotopies that stay
outward on the rim, and for a field constant in the turned frame on the rim it is the degree on
the disc.

## Main definitions

* `Canon.FieldDegree.radialPart`, `Canon.FieldDegree.IsOutward`,
  `Canon.FieldDegree.HasOutDegree`

## Main results

* `Canon.FieldDegree.exists_hasOutDegree`
* `Canon.FieldDegree.HasOutDegree.congr`, `Canon.FieldDegree.hasOutDegree_iff`
* `Canon.FieldDegree.discClass_sub_eq_inner`: fields equal off a smaller disc.
-/

noncomputable section

open Set

namespace Canon.FieldDegree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The radial part of a vector at the point `a` of the rim. -/
def radialPart (a : Circle) : E3 →L[ℝ] ℝ :=
  (Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ((a⁻¹ : Circle) : ℂ))).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (UnknotTube.splitEquiv : E3 →L[ℝ] ℝ × ℂ))

theorem radialPart_vec (a : Circle) (t : ℝ) (z : ℂ) :
    radialPart a (vec t z) = (((a⁻¹ : Circle) : ℂ) * z).re := by
  simp [radialPart, vec]

theorem radialPart_rot (a : Circle) (t : ℝ) (z : ℂ) :
    radialPart a (rot (a, vec t z)) = z.re := by
  rw [rot_vec, radialPart_vec, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
    one_mul]

/-- The radial unit vector at the point one. -/
def outVec : E3 := vec 0 1

theorem outVec_ne_zero : outVec ≠ 0 := fun h => one_ne_zero (vec_eq_zero.1 h).2

theorem radialPart_rot_outVec (a : Circle) : radialPart a (rot (a, outVec)) = 1 := by
  rw [outVec, radialPart_rot, Complex.one_re]

/-- The coordinates point outwards on the rim. -/
def IsOutward (W : C(ℂ, E3)) : Prop := ∀ a : Circle, 0 < radialPart a (W a)

private def unitClampMap : C(ℝ, ℝ) :=
  ⟨fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ),
    continuous_subtype_val.comp continuous_projIcc⟩

private theorem unitClampMap_mem (t : ℝ) : unitClampMap t ∈ Icc (0 : ℝ) 1 :=
  (projIcc (0 : ℝ) 1 zero_le_one t).2

private theorem unitClampMap_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : unitClampMap t = t := by
  simp [unitClampMap, projIcc_of_mem _ ht]

private theorem combination_pos {t u v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : 0 < u) (hv : 0 < v) :
    0 < (1 - t) * u + t * v := by
  rcases ht.2.lt_or_eq with h | rfl
  · nlinarith [mul_pos (sub_pos.2 h) hu, mul_nonneg ht.1 hv.le]
  · simpa using hv

private theorem segment_ne_zero {a : Circle} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : E3}
    (hv : 0 < radialPart a v) : (1 - t) • rot (a, outVec) + t • v ≠ 0 := fun h => by
  have h' := congrArg (radialPart a) h
  rw [map_add, map_smul, map_smul, radialPart_rot_outVec, map_zero, smul_eq_mul, smul_eq_mul] at h'
  exact (combination_pos ht one_pos hv).ne' h'

variable {A : C(Circle × E3, E3)}

/-- The segments from the radial vectors to the coordinates on the rim. -/
def outLine (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) : C(Circle × ℝ, E3) :=
  ⟨fun p => A (p.1, (1 - unitClampMap p.2) • rot (p.1, outVec) + unitClampMap p.2 • W p.1),
    by fun_prop⟩

/-- The class of outward coordinates on the disc. -/
def outClass (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) : DegreeClass :=
  discClass A W - cylinderClass (outLine A W) circleCycle -
    arcClass (twisted A) axis outVec circleCycle

/-- The outward coordinates `W` have the degree `n`. -/
def HasOutDegree (A : C(Circle × E3, E3)) (W : C(ℂ, E3)) (n : ℤ) : Prop :=
  HasDegree (outClass A W) n

theorem outLine_ne_zero (hA : IsFrame A) {W : C(ℂ, E3)} (h : IsOutward W) (p : Circle × ℝ) :
    outLine A W p ≠ 0 :=
  hA.ne_zero _ _ (segment_ne_zero (unitClampMap_mem _) (h p.1))

/-- Outward coordinates without zeros have a degree. -/
theorem exists_hasOutDegree (hA : IsFrame A) {W : C(ℂ, E3)} (h0 : ∀ z, W z ≠ 0)
    (h : IsOutward W) : ∃ n, HasOutDegree A W n := by
  have hT := isFrame_twisted hA
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_path_ne_zero axis_ne_zero (h0 0)
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_path_ne_zero axis_ne_zero outVec_ne_zero
  have hz := singularBoundary_circleCycle
  let P : C(Circle × ℝ, E3) → singularChains E3 2 := fun G =>
    pushChain G 2 (prismChain Circle 1 1 circleCycle)
  have hd : ∀ p, discFamily A W p ≠ 0 := fun p => hA.ne_zero _ _ (h0 _)
  refine ⟨sphereDegree (P (discFamily A W) + P (frameFamily A γ) - P (outLine A W) -
      P (frameFamily (twisted A) δ)), _,
    sub_mem (sub_mem (add_mem (pushChain_mem_punctured hd _)
      (pushChain_mem_punctured (fun p => hA.ne_zero _ _ (hγ _)) _))
      (pushChain_mem_punctured (outLine_ne_zero hA h) _))
      (pushChain_mem_punctured (fun p => hT.ne_zero _ _ (hδ _)) _), ?_, rfl, ?_⟩
  · simp only [map_sub, map_add, singularBoundary_pushChain_prismChain, hz, map_zero, sub_zero]
    rw [show timeSlice (discFamily A W) 1 = timeSlice (outLine A W) 1 from
        ContinuousMap.ext fun a => by
          simp [timeSlice, discFamily, outLine, unitClampMap_of_mem (right_mem_Icc.2 zero_le_one)],
      show timeSlice (discFamily A W) 0 = timeSlice (frameFamily A γ) 1 from
        ContinuousMap.ext fun a => by simp [timeSlice, discFamily, frameFamily, hγ1],
      show timeSlice (frameFamily A γ) 0 = timeSlice (frameFamily (twisted A) δ) 0 from
        ContinuousMap.ext fun a => by
          simp [timeSlice, frameFamily, hγ0, hδ0, twisted_apply, rot_axis],
      show timeSlice (outLine A W) 0 = timeSlice (frameFamily (twisted A) δ) 1 from
        ContinuousMap.ext fun a => by
          simp [timeSlice, frameFamily, outLine, hδ1, twisted_apply,
            unitClampMap_of_mem (left_mem_Icc.2 zero_le_one)]]
    abel
  · rw [outClass, discClass,
      ← cylinderClass_eq_arcClass hA (G := frameFamily A γ) γ (fun _ _ _ => rfl)
        (fun t _ => hγ t) hγ0 hγ1 hz,
      ← cylinderClass_eq_arcClass hT (G := frameFamily (twisted A) δ) δ (fun _ _ _ => rfl)
        (fun t _ => hδ t) hδ0 hδ1 hz]
    rfl

/-- **Homotopies that stay outward on the rim keep the degree.** -/
theorem HasOutDegree.congr (hA : IsFrame A) {H : C(ℝ × ℂ, E3)} (hH : ∀ p, H p ≠ 0)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : Circle, 0 < radialPart a (H (t, a))) {W W' : C(ℂ, E3)}
    (h0 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (0, z) = W z) (h1 : ∀ z : ℂ, ‖z‖ ≤ 1 → H (1, z) = W' z) {n : ℤ}
    (h : HasOutDegree A W n) : HasOutDegree A W' n := by
  have hn : ∀ a : Circle, ‖(a : ℂ)‖ ≤ 1 := fun a => (Circle.norm_coe a).le
  let Q : C((Circle × ℝ) × ℝ, E3) :=
    ⟨fun r => A (r.1.1, (1 - unitClampMap r.2) • rot (r.1.1, outVec) +
      unitClampMap r.2 • H (unitClampMap r.1.2, r.1.1)), by fun_prop⟩
  have hsq := cylinderClass_square (H := Q)
    (fun r => hA.ne_zero _ _
      (segment_ne_zero (unitClampMap_mem _) (hout _ (unitClampMap_mem _) _)))
    singularBoundary_circleCycle
  have e0 := unitClampMap_of_mem (left_mem_Icc.2 (zero_le_one' ℝ))
  have e1 := unitClampMap_of_mem (right_mem_Icc.2 (zero_le_one' ℝ))
  rw [cylinderClass_congr_univ (G := sideTop Q) (G' := rimFamily A H) fun a t ht => by
      simp [Q, sideTop, rimFamily, e1, unitClampMap_of_mem ht],
    cylinderClass_const (isFrame_twisted hA) (G := sideBottom Q) outVec_ne_zero
      (fun a t => by simp [Q, sideBottom, e0, twisted_apply]) singularBoundary_circleCycle,
    cylinderClass_congr_univ (G := sideRight Q) (G' := outLine A W') fun a t _ => by
      simp [Q, sideRight, outLine, e1, h1 _ (hn a)],
    cylinderClass_congr_univ (G := sideLeft Q) (G' := outLine A W) fun a t _ => by
      simp [Q, sideLeft, outLine, e0, h0 _ (hn a)],
    sub_zero, ← discClass_sub hA hH h0 h1] at hsq
  unfold HasOutDegree outClass at h ⊢
  convert h using 1
  linear_combination (norm := abel) hsq

/-- **For a rim constant in the turned frame it is the degree on the disc.** -/
theorem hasOutDegree_iff (hA : IsFrame A) {W : C(ℂ, E3)} {t : ℝ} {z : ℂ} (hz : 0 < z.re)
    (hW : ∀ a : Circle, W a = rot (a, vec t z)) {n : ℤ} :
    HasOutDegree A W n ↔ HasDiscDegree A W (vec t z) n := by
  have hρ : vec t z ≠ 0 := fun h => hz.ne' (by rw [(vec_eq_zero.1 h).2]; rfl)
  have h : cylinderClass (outLine A W) circleCycle =
      arcClass (twisted A) outVec (vec t z) circleCycle := by
    refine cylinderClass_eq_arcClass (isFrame_twisted hA)
      ⟨fun s => (1 - unitClampMap s) • outVec + unitClampMap s • vec t z, by fun_prop⟩
      (fun a s _ => ?_) (fun s _ h => ?_) ?_ ?_ singularBoundary_circleCycle
    · show A (a, _) = twisted A (a, _)
      rw [twisted_apply, hW, outVec]
      refine congrArg (fun v => A (a, v)) ?_
      simp only [rot, ContinuousMap.coe_mk, map_add, map_smul, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, mul_add, mul_smul_comm, vec,
        ContinuousLinearEquiv.apply_symm_apply]
      rw [← map_smul, ← map_smul, ← map_add]
      rfl
    · have h' : radialPart 1 ((1 - unitClampMap s) • outVec + unitClampMap s • vec t z) =
          radialPart 1 0 := congrArg (radialPart 1) h
      rw [map_add, map_smul, map_smul, outVec, radialPart_vec, radialPart_vec, map_zero] at h'
      simp only [inv_one, Circle.coe_one, one_mul, smul_eq_mul, Complex.one_re] at h'
      exact (combination_pos (unitClampMap_mem s) one_pos hz).ne' h'
    · simp [unitClampMap_of_mem (left_mem_Icc.2 (zero_le_one' ℝ))]
    · simp [unitClampMap_of_mem (right_mem_Icc.2 (zero_le_one' ℝ))]
  rw [HasOutDegree, HasDiscDegree, outClass, h,
    ← arcClass_trans (isFrame_twisted hA) axis_ne_zero outVec_ne_zero hρ
      singularBoundary_circleCycle]
  exact iff_of_eq (congrArg (fun x => HasDegree x n) (by abel))

/-- Two fields equal off the disc of radius `c` differ as on that disc. -/
theorem discClass_sub_eq_inner (hA : IsFrame A) {W W' : C(ℂ, E3)} (hW : ∀ z, W z ≠ 0)
    (hW' : ∀ z, W' z ≠ 0) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (h : ∀ z : ℂ, c ≤ ‖z‖ → ‖z‖ ≤ 1 → W z = W' z) {Wc Wc' : C(ℂ, E3)}
    (hWc : ∀ z : ℂ, ‖z‖ ≤ 1 → Wc z = W ((c : ℂ) * z))
    (hWc' : ∀ z : ℂ, ‖z‖ ≤ 1 → Wc' z = W' ((c : ℂ) * z)) :
    discClass A W' - discClass A W = discClass A Wc' - discClass A Wc := by
  let H : C(ℂ, E3) → C(ℝ × ℂ, E3) := fun V =>
    ⟨fun p => V ((((1 - unitClampMap p.1) * c + unitClampMap p.1 : ℝ) : ℂ) * p.2), by fun_prop⟩
  have e0 := unitClampMap_of_mem (left_mem_Icc.2 (zero_le_one' ℝ))
  have e1 := unitClampMap_of_mem (right_mem_Icc.2 (zero_le_one' ℝ))
  have h1 := discClass_sub hA (H := H W) (fun p => hW _) (W := Wc) (W' := W)
    (fun z hz => by simp [H, e0, hWc z hz]) (fun z hz => by simp [H, e1])
  have h1' := discClass_sub hA (H := H W') (fun p => hW' _) (W := Wc') (W' := W')
    (fun z hz => by simp [H, e0, hWc' z hz]) (fun z hz => by simp [H, e1])
  have he : cylinderClass (rimFamily A (H W')) circleCycle =
      cylinderClass (rimFamily A (H W)) circleCycle := by
    refine cylinderClass_congr_univ fun a t _ => congrArg (fun v => A (a, v)) (h _ ?_ ?_).symm
    all_goals
      have ht := unitClampMap_mem t
      have h0 : 0 ≤ (1 - unitClampMap t) * c + unitClampMap t := by nlinarith [ht.1, ht.2]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, Circle.norm_coe, mul_one]
      nlinarith [ht.1, ht.2]
  rw [he, ← h1] at h1'
  linear_combination (norm := abel) h1'

end Canon.FieldDegree
