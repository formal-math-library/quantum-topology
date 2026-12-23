import Canon.CobordismSingularities.Proofs.Excision.Comparison.InnerEnds
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.AffineTime

/-!
# Smoothing the intervals of families of structured configurations

A roomy family of configurations, smooth on some faces, deforms among families of configurations
with no new codimensions to one with smooth end points, keeping it over these faces: the inner
end points are moved inside the box and then the box by affine changes of time.  The deformation
is one pullback of the family, so the walls stay regular.

## Main definitions

* `CobordismSingularities.Structured.Excision.HasCodimIn S μ`

## Main results

* `CobordismSingularities.Structured.Excision.exists_configIntervals`
-/

open Set Filter Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (timeBox exists_boxInnerEnds)
open scoped Topology unitInterval

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m l : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- All values of a member lie in strata of codimensions in a set. -/
def HasCodimIn (S : Set ℕ) (μ : ConfigMember X m K) : Prop :=
  ∀ e (v : ConfigValue X), μ.value e = some v → codim v ∈ S

/-- A moved member has the codimensions of the member. -/
theorem HasCodimIn.affineTime {S : Set ℕ} {μ : ConfigMember X m K} (h : HasCodimIn S μ)
    (a b : Fin n → ℝ) : HasCodimIn S (configAffineTime a b μ) :=
  fun e v hv ↦ by
    obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.1 hv
    obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv'
    exact h _ v₀ hv₀

/-- An affine change of time undoes the inverse one. -/
theorem affineTime_affineTime_inv {a b : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (μ : FamilyMember n m K) : (μ.affineTime a⁻¹ (-(b / a))).affineTime a b = μ := by
  have hc : ∀ i (x : ℝ), a i * ((a i)⁻¹ * x + -(b i / a i)) + b i = x := fun i x ↦ by
    field_simp [ha i]
    ring
  refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ hc i _)
    (funext fun i ↦ funext fun j ↦ hc i _) (funext fun β ↦ ?_)
  show affinePointTime a b '' (affinePointTime a⁻¹ (-(b / a)) '' μ.part β) = μ.part β
  rw [← image_comp, show affinePointTime a b ∘ affinePointTime a⁻¹ (-(b / a)) = id from
    funext fun e ↦ Prod.ext rfl (funext fun i ↦ hc i (e.2 i)), image_id]

/-- The inverse affine change of time undoes an affine one. -/
theorem affineTime_inv_affineTime {a b : Fin n → ℝ} (ha : ∀ i, a i ≠ 0)
    (μ : FamilyMember n m K) : (μ.affineTime a b).affineTime a⁻¹ (-(b / a)) = μ := by
  have hc : ∀ i (x : ℝ), (a i)⁻¹ * (a i * x + b i) + -(b i / a i) = x := fun i x ↦ by
    field_simp [ha i]
    ring
  refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ hc i _)
    (funext fun i ↦ funext fun j ↦ hc i _) (funext fun β ↦ ?_)
  show affinePointTime a⁻¹ (-(b / a)) '' (affinePointTime a b '' μ.part β) = μ.part β
  rw [← image_comp, show affinePointTime a⁻¹ (-(b / a)) ∘ affinePointTime a b = id from
    funext fun e ↦ affinePointTime_inv ha e, image_id]

/-- A roomy family of configurations, smooth on some faces, deforms to one with smooth end points,
keeping it over the hyperplanes of these faces and adding no codimension. -/
theorem exists_configIntervals (F : Finset (Fin (l + 1)))
    (v : ExtSimplex l → ConfigMember X m K) (hv : IsConfigFamily v)
    (hr : IsRoomyFamily fun s ↦ (v s).base) (hF : IsSmoothOnFaces n F fun s ↦ (v s).base) :
    ∃ W : ExtSimplex l × I → ConfigMember X m K, IsConfigFamily W ∧ (∀ s, W (s, 0) = v s) ∧
      IsRoomyFamily (fun s ↦ (W (s, 1)).base) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).base.lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).base.hi i j) ∧
      (∀ S s t, HasCodimIn S (v s) → HasCodimIn S (W (s, t))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ :=
    exists_smoothOuterEnds hv.fieldFamily.isMemberFamily hr hF
  have ha' : ∀ q i, a q i ≠ 0 := fun q i ↦ (ha q i).ne'
  let one : C(ExtSimplex l, ExtSimplex l × I) := ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨B, hB, hB0, h₂r, h₂s, hpart, hends, hBF⟩ :=
    exists_boxInnerEnds
      ((hv.fieldFamily.isMemberFamily.affineTime (a.comp one) (b.comp one) fun s ↦ ha (s, 1)))
      h₁r (hF.congr fun j hj s hs ↦ by
        show ((v s).base.affineTime (a (s, 1)) (b (s, 1))) = (v s).base
        rw [(habF j hj s 1 hs).1, (habF j hj s 1 hs).2]
        exact (v s).base.affineTime_one) h₁s
  -- the inner move read in the times of the family, then the affine changes of time
  let A₁ : C(ExtSimplex l × I, Fin n → ℝ) := ⟨fun q ↦ (a (q.1, 1))⁻¹, continuous_pi fun i ↦
    ((continuous_apply i).comp (a.continuous.comp (by fun_prop))).inv₀ fun q ↦ ha' _ i⟩
  let B₁ : C(ExtSimplex l × I, Fin n → ℝ) := ⟨fun q ↦ -(b (q.1, 1) / a (q.1, 1)),
    continuous_pi fun i ↦ (((continuous_apply i).comp (b.continuous.comp (by fun_prop))).div
      ((continuous_apply i).comp (a.continuous.comp (by fun_prop))) fun q ↦ ha' _ i).neg⟩
  have hB' : IsMemberFamily n fun q ↦ (B q).affineTime (A₁ q) (B₁ q) :=
    hB.affineTime A₁ B₁ fun q i ↦ inv_pos.2 (ha (q.1, 1) i)
  let τ₁ : C(ExtSimplex l × I, ExtSimplex l × I) :=
    ⟨fun q ↦ (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ))), by fun_prop⟩
  let τ₂ : C(ExtSimplex l × I, ExtSimplex l × I) :=
    ⟨fun q ↦ (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ) - 1)), by fun_prop⟩
  let U : ExtSimplex l × I → ConfigMember X m K :=
    fun q ↦ ⟨(B (τ₂ q)).affineTime (A₁ (τ₂ q)) (B₁ (τ₂ q)), (v q.1).value⟩
  have hpart' : ∀ q : ExtSimplex l × I,
      ((B q).affineTime (A₁ q) (B₁ q)).part = (v q.1).base.part := fun q ↦ by
    refine (funext fun β ↦ ?_).trans (congrArg FamilyMember.part
      (affineTime_inv_affineTime (b := b (q.1, 1)) (ha' (q.1, 1)) (v q.1).base))
    show affinePointTime (A₁ q) (B₁ q) '' (B q).part β = _
    rw [hpart q]
    rfl
  have hends' : ∀ (q : ExtSimplex l × I) (d : Fin n),
      ((B q).affineTime (A₁ q) (B₁ q)).lo d 0 = (v q.1).base.lo d 0 ∧
      ((B q).affineTime (A₁ q) (B₁ q)).hi d (Fin.last (K d)) =
        (v q.1).base.hi d (Fin.last (K d)) := fun q d ↦ by
    have h := affineTime_inv_affineTime (b := b (q.1, 1)) (ha' (q.1, 1)) (v q.1).base
    refine ⟨?_, ?_⟩
    · refine Eq.trans ?_ (congrFun (congrFun (congrArg FamilyMember.lo h) d) 0)
      show A₁ q d * (B q).lo d 0 + B₁ q d = _
      rw [(hends q d).1]
      rfl
    · refine Eq.trans ?_ (congrFun (congrFun (congrArg FamilyMember.hi h) d) (Fin.last (K d)))
      show A₁ q d * (B q).hi d (Fin.last (K d)) + B₁ q d = _
      rw [(hends q d).2]
      rfl
  have hU : IsConfigFamily U :=
    IsConfigFamily.congr_part (hv.comp ⟨Prod.fst, continuous_fst⟩) (hB'.comp τ₂)
      (fun q ↦ hpart' (τ₂ q)) fun q t ht d ↦ by
        have h := ht d
        change t d ∈ Ioo (((B (τ₂ q)).affineTime _ _).lo d 0) _ at h
        rw [(hends' (τ₂ q) d).1, (hends' (τ₂ q) d).2] at h
        exact h
  let W : ExtSimplex l × I → ConfigMember X m K :=
    fun q ↦ configAffineTime (a (τ₁ q)) (b (τ₁ q)) (U q)
  have hW1 : ∀ s, (W (s, 1)).base = B (s, 1) := fun s ↦ by
    have e₁ : τ₁ (s, 1) = (s, 1) := Prod.ext rfl (by simp [τ₁, projIcc_of_right_le])
    have e₂ : τ₂ (s, 1) = (s, 1) := Prod.ext rfl (by simp [τ₂]; norm_num)
    show ((B (τ₂ (s, 1))).affineTime _ _).affineTime (a (τ₁ (s, 1))) (b (τ₁ (s, 1))) = _
    rw [e₁, e₂]
    exact affineTime_affineTime_inv (ha' (s, 1)) _
  have hcore : ∀ q : ExtSimplex l × I, B (τ₂ q) = (v q.1).base.affineTime (a (q.1, 1)) (b (q.1, 1))
      → a (τ₁ q) = 1 → b (τ₁ q) = 0 → W q = v q.1 := fun q hq h₁ h₀ ↦ by
    have hbase : U q = v q.1 := FieldMember.ext (by
      show (B (τ₂ q)).affineTime _ _ = _
      rw [hq]
      exact affineTime_inv_affineTime (ha' (q.1, 1)) _) rfl
    show configAffineTime (a (τ₁ q)) (b (τ₁ q)) (U q) = v q.1
    rw [h₁, h₀, configAffineTime_one, hbase]
  refine ⟨W, hU.affineTime (a.comp τ₁) (b.comp τ₁) fun q ↦ ha (τ₁ q), fun s ↦ ?_,
    by simpa only [hW1] using h₂r, by simpa only [hW1] using h₂s,
    fun S s t hS ↦ ?_, fun j hj s t hs ↦ ?_⟩
  · have e₁ : τ₁ (s, 0) = (s, 0) := Prod.ext rfl (by simp [τ₁])
    have e₂ : τ₂ (s, 0) = (s, 0) := Prod.ext rfl (by simp [τ₂, projIcc_of_le_left])
    exact hcore (s, 0) ((congrArg B e₂).trans (hB0 s)) ((congrArg a e₁).trans (hab0 s).1)
      ((congrArg b e₁).trans (hab0 s).2)
  · exact HasCodimIn.affineTime (μ := U (s, t)) hS _ _
  · exact hcore (s, t) (hBF j hj s _ hs) (habF j hj s _ hs).1 (habF j hj s _ hs).2

end CobordismSingularities.Structured.Excision
