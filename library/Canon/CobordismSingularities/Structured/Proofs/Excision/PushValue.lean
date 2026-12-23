import Canon.CobordismSingularities.Proofs.Excision.ConfigPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.Config

/-!
# Stretching the top radial components of structured values

A move of the top radial coordinate stretches the vectors of a representative in this coordinate
and keeps its frame and its walls: the walls do not use the coordinate.  So it passes to classes,
and the products with the links of the lower codimensions commute with it.

## Main definitions

* `CobordismSingularities.Structured.Excision.pushRep c r`, `pushStratum c q`, `pushValue c v`:
  representatives, classes and values with the top radial components stretched.
* `CobordismSingularities.Structured.Excision.OffsetsVanish r`: walls avoiding the top radial.

## Main results

* `CobordismSingularities.Structured.Excision.continuous_pushStratum`, `continuous_pushValue`.
* `CobordismSingularities.Structured.Excision.IsOver.pushRep`, `push_mem_productSet`,
  `push_mem_coneSet`: the products commute with the stretching.
-/

open Set Filter Canon Canon.Bordism
open CobordismSingularities.Excision (coordPart fold pushVector)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n c : ℕ} {P : Type}

/-- The stretching of the top radial component as a linear map. -/
def pushVectorₗ (t : ℝ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun := pushVector t
  map_add' u v := Prod.ext (funext fun q ↦ by
    by_cases hq : q = 0
    · subst hq; simp [pushVector, mul_add]
    · simp [pushVector, hq]) rfl
  map_smul' u v := Prod.ext (funext fun q ↦ by
    by_cases hq : q = 0
    · subst hq; simp [pushVector, mul_left_comm]
    · simp [pushVector, hq]) rfl

/-- Stretching by `1` does nothing to a vector. -/
theorem pushVector_one (e : Ambient n) : pushVector 1 e = e :=
  Prod.ext (by simp [pushVector]) rfl

/-- Successive stretchings of a vector multiply. -/
theorem pushVector_pushVector (t t' : ℝ) (e : Ambient n) :
    pushVector t (pushVector t' e) = pushVector (t * t') e :=
  Prod.ext (by simp [pushVector, mul_assoc]) rfl

/-- A vector without the top radial component is not changed. -/
theorem pushVector_of_zero (t : ℝ) {e : Ambient n} (h : e.1 0 = 0) : pushVector t e = e := by
  refine Prod.ext (funext fun q ↦ ?_) rfl
  by_cases hq : q = 0
  · subst hq
    simp [pushVector, h]
  · simp [pushVector, hq]

/-- Stretching by a nonzero number is injective. -/
theorem injective_pushVectorₗ {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (pushVectorₗ (n := n) t) := fun e e' he ↦ by
  have h := congrArg (pushVector t⁻¹) (show pushVector t e = pushVector t e' from he)
  rwa [pushVector_pushVector, pushVector_pushVector, inv_mul_cancel₀ ht, pushVector_one,
    pushVector_one] at h

/-- A linear map applied to a combination of box vectors. -/
theorem map_boxComb (L : Ambient n →ₗ[ℝ] Ambient n) (v : Fin n → Ambient n) (a : Fin n → ℝ) :
    boxComb c (fun d ↦ L (v d)) a = L (boxComb c v a) := by
  simp only [boxComb, map_sum, map_smul]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg _ ?_
  unfold boxFrame
  split_ifs <;> simp

/-- Rotations commute with linear maps of the vectors. -/
theorem padSMul_map {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (L : V →ₗ[ℝ] V') (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (v : Fin n → V) :
    padSMul g (fun d ↦ L (v d)) = fun d ↦ L (padSMul g v d) := by
  funext d
  unfold padSMul
  split_ifs
  · simp only [frameSMul, map_sum, map_smul]
  · rfl

/-- The offsets of the walls of a representative avoid the top radial coordinate. -/
def OffsetsVanish (r : Rep P n c) : Prop :=
  ∀ j, ∀ w ∈ r.walls j, w.2.1 0 = 0 ∧ w.2.2 0 = 0

/-- The representative with the top radial components of its vectors stretched. -/
def pushRep (t : ℝ) (r : Rep P n c) : Rep P n c :=
  ⟨r.frame, fun d ↦ pushVector t (r.vec d), r.walls⟩

/-- Stretching by `1` keeps a representative. -/
theorem pushRep_one (r : Rep P n c) : pushRep 1 r = r :=
  Rep.ext rfl (funext fun d ↦ pushVector_one (r.vec d)) rfl

/-- Successive stretchings of a representative multiply. -/
theorem pushRep_pushRep (t t' : ℝ) (r : Rep P n c) :
    pushRep t (pushRep t' r) = pushRep (t * t') r :=
  Rep.ext rfl (funext fun d ↦ pushVector_pushVector t t' (r.vec d)) rfl

/-- Stretched representatives rotate along. -/
theorem smul_pushRep [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P] (t : ℝ)
    (g : Matrix.orthogonalGroup (Fin (n - c)) ℝ) (r : Rep P n c) :
    g • pushRep t r = pushRep t (g • r) :=
  Rep.ext rfl (padSMul_map (pushVectorₗ t) g r.vec) rfl

/-- Rotations of representatives are continuous. -/
instance [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - c)) ℝ) P] :
    ContinuousConstSMul (Matrix.orthogonalGroup (Fin (n - c)) ℝ) (Rep P n c) := by
  refine ⟨fun g ↦ Rep.continuous_iff.2
    ⟨(Rep.continuous_frame_vec.fst).const_smul g, continuous_pi fun d ↦ ?_⟩⟩
  have h : ∀ q, Continuous fun r : Rep P n c ↦ r.vec q :=
    fun q ↦ (continuous_apply q).comp Rep.continuous_frame_vec.snd
  show Continuous fun r : Rep P n c ↦ padSMul g r.vec d
  unfold padSMul
  split_ifs
  · exact continuous_finsetSum _ fun q _ ↦ (h (q.castLE (Nat.sub_le n c))).const_smul (_ : ℝ)
  · exact h d

/-- Stretching is continuous in the amount and the representative. -/
theorem continuous_pushRep [TopologicalSpace P] :
    Continuous fun q : ℝ × Rep P n c ↦ pushRep q.1 q.2 := by
  refine Rep.continuous_iff.2 ⟨Rep.continuous_frame_vec.fst.comp continuous_snd,
    continuous_pi fun d ↦ ?_⟩
  have h : Continuous fun q : ℝ × Rep P n c ↦ q.2.vec d :=
    (continuous_apply d).comp (Rep.continuous_frame_vec.snd.comp continuous_snd)
  exact (h.fst.update 0 (continuous_fst.mul ((continuous_apply 0).comp h.fst))).prodMk h.snd

variable {k : ℕ}

/-- The radial vector of a lower codimension is not stretched. -/
theorem withRadial_pushVector {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (t : ℝ)
    (v : Fin n → Ambient n) :
    withRadial (k + 1) j (fun d ↦ pushVector t (v d)) =
      fun d ↦ pushVector t (withRadial (k + 1) j v d) := by
  have h0 : (0 : ℕ) ≠ radialCoord (k + 1) (j - 1) := by unfold radialCoord; omega
  funext d
  unfold withRadial
  split_ifs
  · exact (pushVector_of_zero t (by simp [h0])).symm
  · rfl

/-- Stretching commutes with putting in the radial vector of a lower codimension. -/
theorem addRadial_pushRep {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) (t : ℝ) (r : Rep P n j) :
    (pushRep t r).addRadial (k + 1) = pushRep t (r.addRadial (k + 1)) :=
  Rep.ext rfl (withRadial_pushVector hj hjk t r.vec) rfl

/-- **A value over a stretched representative is stretched.** -/
theorem IsOver.pushRep {Q : Type} {j : ℕ} {β : Rep P n c} {e : ℕ → ℝ} {r r' : Rep Q n j}
    {pt : ℕ → ℝ} (h : IsOver β e r pt r') (hβ : OffsetsVanish β) (t : ℝ) :
    IsOver (Excision.pushRep t β) e r pt (Excision.pushRep t r') where
  offset := h.offset
  frame := h.frame
  vec d := by
    obtain ⟨V, hV, he⟩ := h.vec d
    refine ⟨V, hV, ?_⟩
    show pushVector t (r'.vec d) = (V, 0) + boxComb c (fun q ↦ pushVectorₗ t (β.vec q)) _
    rw [map_boxComb, he]
    show pushVectorₗ t ((V, 0) + boxComb c β.vec (r.vec d).2) = _
    rw [map_add]
    exact congrArg (· + _) (pushVector_of_zero t (hβ _ _ hV).2)
  walls := h.walls

variable {X : ConfigShape n k}

/-- The class of a stretched representative. -/
def pushStratum {j : Fin (k + 1)} (t : ℝ) : StratumValue X j → StratumValue X j :=
  Quotient.map (pushRep t) fun _ b ⟨g, hg⟩ ↦ ⟨g, by
    show g • pushRep t b = _
    rw [smul_pushRep]
    exact congrArg (pushRep t) hg⟩

/-- The class of a stretched representative, computed. -/
@[simp]
theorem pushStratum_mk {j : Fin (k + 1)} (t : ℝ) (r : StratumRep X j) :
    pushStratum t (Quotient.mk _ r : StratumValue X j) = Quotient.mk _ (pushRep t r) :=
  rfl

/-- Stretching by `1` keeps a class. -/
theorem pushStratum_one {j : Fin (k + 1)} (q : StratumValue X j) : pushStratum 1 q = q :=
  Quotient.inductionOn q fun r ↦ congrArg (Quotient.mk _) (pushRep_one r)

/-- Successive stretchings of a class multiply. -/
theorem pushStratum_pushStratum {j : Fin (k + 1)} (t t' : ℝ) (q : StratumValue X j) :
    pushStratum t (pushStratum t' q) = pushStratum (t * t') q :=
  Quotient.inductionOn q fun r ↦ congrArg (Quotient.mk _) (pushRep_pushRep t t' r)

/-- A value with the top radial components stretched. -/
def pushValue (t : ℝ) (v : ConfigValue X) : ConfigValue X :=
  ⟨v.1, pushStratum t v.2⟩

/-- Stretching keeps the codimension. -/
theorem codim_pushValue (t : ℝ) (v : ConfigValue X) : codim (pushValue t v) = codim v :=
  rfl

/-- The stretched value of a representative. -/
@[simp]
theorem pushValue_mkValue (t : ℝ) (j : Fin (k + 1)) (r : StratumRep X j) :
    pushValue t (mkValue j r) = mkValue j (pushRep t r) :=
  rfl

/-- Stretching by `1` keeps a value. -/
theorem pushValue_one (v : ConfigValue X) : pushValue 1 v = v :=
  Sigma.ext rfl (heq_of_eq (pushStratum_one v.2))

/-- Successive stretchings of a value multiply. -/
theorem pushValue_pushValue (t t' : ℝ) (v : ConfigValue X) :
    pushValue t (pushValue t' v) = pushValue (t * t') v :=
  Sigma.ext rfl (heq_of_eq (pushStratum_pushStratum t t' v.2))

/-- The representatives of a stretched value are the stretched representatives. -/
theorem exists_rep_of_pushValue {t : ℝ} (ht : t ≠ 0) {v : ConfigValue X} {j : Fin (k + 1)}
    {r : StratumRep X j} (h : pushValue t v = mkValue j r) :
    v = mkValue j (pushRep t⁻¹ r) := by
  rw [← pushValue_mkValue, ← h, pushValue_pushValue, inv_mul_cancel₀ ht, pushValue_one]

/-- Stretching classes is continuous in the amount and the class. -/
theorem continuous_pushStratum (j : Fin (k + 1)) :
    Continuous fun q : ℝ × StratumValue X j ↦ pushStratum q.1 q.2 := by
  have hq : IsOpenQuotientMap (Quotient.mk _ : StratumRep X j → StratumValue X j) :=
    MulAction.isOpenQuotientMap_quotientMk
  rw [← ((IsOpenQuotientMap.id (X := ℝ)).prodMap hq).continuous_comp_iff]
  exact hq.continuous.comp continuous_pushRep

/-- Stretching values is continuous in the amount and the value. -/
theorem continuous_pushValue : Continuous fun q : ℝ × ConfigValue X ↦ pushValue q.1 q.2 := by
  have hs : Continuous fun q : (Σ j, StratumValue X j) × ℝ ↦ pushValue (X := X) q.2 q.1 := by
    rw [← Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff']
    exact continuous_sigma fun j ↦
      continuous_sigmaMk.comp ((continuous_pushStratum j).comp continuous_swap)
  exact hs.comp continuous_swap

variable {l : ℕ} {i : Fin k}

/-- The offsets of walls avoid the top radial coordinate. -/
theorem IsWalls.offsetsVanish {β : StratumRep X i.succ} (h : IsWalls i β) : OffsetsVanish β :=
  fun j w hw ↦ h.support j w hw 0 (by
    rintro ⟨q, hq⟩
    have := i.isLt
    simp only [linkCoord] at hq
    split_ifs at hq <;> omega)

/-- The walls, and so their clauses, do not depend on the vectors. -/
theorem IsWalls.congr {β β' : StratumRep X i.succ} (h : IsWalls i β)
    (hf : β'.frame = β.frame) (hw : β'.walls = β.walls) : IsWalls i β' := by
  obtain ⟨f, v, w⟩ := β
  obtain ⟨f', v', w'⟩ := β'
  subst hf hw
  cases h
  constructor <;> assumption

/-- Stretching keeps the clauses of walls. -/
theorem IsWalls.pushRep {β : StratumRep X i.succ} (h : IsWalls i β) (t : ℝ) :
    IsWalls i (Excision.pushRep t β) :=
  h.congr rfl rfl

/-- **Products with the links commute with changes of the top radial.** -/
theorem push_mem_productSet (f g : ℝ → TopologicalSimplex l → ℝ)
    {W W' : Set (Point n l × StratumRep X i.succ)}
    (hW : ∀ w ∈ W, OffsetsVanish w.2 ∧
      ((((Function.update w.1.1.1 0 (f (w.1.1.1 0) w.1.2), w.1.1.2), w.1.2),
        pushRep (g (w.1.1.1 0) w.1.2) w.2) : Point n l × StratumRep X i.succ) ∈ W')
    {z : Point n l × ConfigValue X} (hz : z ∈ productSet i W) :
    ((((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
      pushValue (g (z.1.1.1 0) z.1.2) z.2) : Point n l × ConfigValue X) ∈ productSet i W' := by
  obtain ⟨w, hw, j, e, r, hE, pt, r', hover, h₁, h₂⟩ := hz
  obtain ⟨hβ, hw'⟩ := hW w hw
  have hpt : pt 0 = 0 := (hβ _ _ hover.offset).1
  have h0 : z.1.1.1 0 = w.1.1.1 0 := by simp [h₁, hpt]
  have hs : z.1.2 = w.1.2 := by rw [h₁]
  refine ⟨_, hw', j, e, r, hE, pt, _, hover.pushRep hβ (g (w.1.1.1 0) w.1.2), ?_, ?_⟩
  · simp only [h0, hs]
    rw [h₁]
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    by_cases hq : q = 0
    · subst hq
      simp [hpt]
    · simp [hq]
  · simp only [h0, hs, h₂, pushValue_mkValue]

variable {k : ℕ} {X : ConfigShape n (k + 1)} {i : Fin (k + 1)}

/-- **Cones below the greatest codimension commute with changes of the top radial.** -/
theorem push_mem_coneSet (hi : (i : ℕ) < k) (f g : ℝ → TopologicalSimplex l → ℝ)
    {S S' : Set (Point n l × ConfigValue X)}
    (hwalls : ∀ z ∈ S, ∀ β, z.2 = mkValue i.succ β → OffsetsVanish β)
    (hS : ∀ z ∈ S, ((((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
      pushValue (g (z.1.1.1 0) z.1.2) z.2) : Point n l × ConfigValue X) ∈ S')
    {z : Point n l × ConfigValue X} (hz : z ∈ coneSet i S) :
    ((((Function.update z.1.1.1 0 (f (z.1.1.1 0) z.1.2), z.1.1.2), z.1.2),
      pushValue (g (z.1.1.1 0) z.1.2) z.2) : Point n l × ConfigValue X) ∈ coneSet i S' := by
  have hne : (0 : ℕ) ≠ radialCoord (k + 1) i := by unfold radialCoord; omega
  refine push_mem_productSet f g ?_ hz
  rintro _ ⟨zS, hzS, β, hβ, a, ha, rfl⟩
  refine ⟨hwalls zS hzS β hβ, _, hS zS hzS, _,
    by rw [hβ]; exact pushValue_mkValue _ _ _, a, ha, Prod.ext ?_ ?_⟩
  · refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
    by_cases hq : q = 0
    · subst hq
      simp [hne]
    · simp [hq]
  · show _ = Rep.addRadial (k + 1) _
    rw [addRadial_pushRep (Nat.succ_le_succ (Nat.zero_le _)) hi]
    simp [hne]

end CobordismSingularities.Structured.Excision
