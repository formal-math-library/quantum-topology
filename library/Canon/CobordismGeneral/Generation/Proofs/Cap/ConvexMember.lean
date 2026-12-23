import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthCritical
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# Models whose last time is convex

When the last time of a profile model agrees over the box with a function of all coordinates with
positive second derivatives, the families of the model have the form of minima, their critical
points are minima and they are allowed at the step of minima.  A model over one vector, with a
profile convex in the time before the last, is of this kind.

## Main results

* `CobordismGeneral.Generation.fibreDeriv_fibreDeriv_mem_morseForms_zero`: a convex profile plus
  the square of the rest is convex.
* `CobordismGeneral.Generation.IsProfileModel.morseFormPart_zero`: the form.
* `CobordismGeneral.Generation.IsProfileModel.hasCriticalPointsIn_isMorse_zero`: the minima.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat Matrix
open CobordismLow
open CobordismLow.Opens (fieldBord value)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {j : ℕ} {P : Type} [TopologicalSpace P]

/-- The form without negative vectors is the square orthogonal to the framing. -/
theorem modelBilin_zero_nonneg {k n : ℕ} (F : FramingSpace k n) (v : Coord n) :
    0 ≤ modelBilin 0 F.1 v v := by
  have hs : (v - frameProjection F.1 v) ⬝ᵥ frameProjection F.1 v = 0 := by
    rw [← dotProduct_frameProjection, map_sub, frameProjection_idempotent F.2, sub_self,
      zero_dotProduct]
  have e : modelBilin 0 F.1 v v =
      (v - frameProjection F.1 v) ⬝ᵥ (v - frameProjection F.1 v) := by
    rw [dotProduct_sub (v - frameProjection F.1 v) v, hs, sub_zero, modelBilin_apply]
    simp
  rw [e]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- **A convex profile of the time of one vector plus the square orthogonal to it** has positive
second derivatives along the fibres. -/
theorem fibreDeriv_fibreDeriv_mem_morseForms_zero (B : C(P, FramingSpace 1 (j + 2)))
    {G : ℝ × P → ℝ} (hG : IsSmoothAlongFibres G univ)
    (hpos : ∀ X p, 0 < deriv (deriv fun x ↦ G (x, p)) X) (q : Coord (j + 2) × P) :
    fibreDeriv (fibreDeriv (profileLast (timedRows B) (foldProfile j G) (modelForm B 0))) q ∈
      morseForms 0 := by
  refine ⟨fun v hv hz ↦ absurd (funext fun i ↦ hz i i.1.zero_le) hv, fun v hv _ ↦ ?_⟩
  obtain ⟨u, p⟩ := q
  change 0 < fderiv ℝ (fderiv ℝ fun w ↦ profileLast (timedRows B) (foldProfile j G) (modelForm B 0)
    (w, p)) u v v
  rw [fderiv_fderiv_profileLast (isSmoothAlongFibres_foldProfile hG),
    fderiv_fderiv_foldProfile hG]
  simp only [timedRows_apply, modelForm_apply]
  set z := timedRow (B p).1 u
  set w := timedRow (B p).1 v
  have hnn := modelBilin_zero_nonneg (B p) v
  have h₂ := hpos (z (Fin.last j)) p
  rcases eq_or_ne (w (Fin.last j)) 0 with h0 | h0
  · have hne : modelBilin 0 (B p).1 v v ≠ 0 := fun hf ↦ hv <| by
      refine modelForm_nondeg B (c := 0) (by omega) (by omega) p v (funext fun i ↦ ?_) hf
      rw [timedRows_apply]
      by_cases hi : (i : ℕ) + 1 < j + 1
      · exact timedRow_apply_untimed _ _ hi
      · obtain rfl : i = Fin.last j := Fin.ext (by simp only [Fin.val_last]; omega)
        exact h0
    rw [h0, zero_mul, mul_zero, zero_add]
    linarith [hnn.lt_of_ne' hne]
  · nlinarith [mul_self_pos.2 h0]

/-- A minimum is allowed at the step of minima. -/
theorem isMorseStepData_zero {n : ℕ} {J : CriticalData (n + 1)} (h : J.IsMorse 0) :
    IsMorseStepData 0 J := by
  refine ⟨Or.inl ⟨0, le_rfl, h⟩, fun _ _ _ u hu hle ↦ absurd hle ?_⟩
  obtain ⟨-, P, hP, hpos, -⟩ := h
  exact (hpos u (by simp [LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 hP.finrank_range)])
    hu).not_ge

variable {d m : ℕ} {k : Fin (d + 1) → ℕ} [T2Space P] {D : MovingGrid P k} {R : Rows P d}
  {μ : Coord d × P → ℝ} {Bf : Forms P d}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}
  {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}

namespace IsProfileModel

variable (h : IsProfileModel D R μ Bf F o)
  (ha : ContinuousOn tag {q | profileTimes R μ Bf q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) (G : Coord (d + 1) × P → ℝ)
  (hG : IsSmoothAlongFibres G univ)
  (hB : ∀ q, fibreDeriv (fibreDeriv G) q ∈ morseForms 0)
  (hGeq : ∀ u s, profileTimes R μ Bf (u, g s) ∈ D.span (g s) →
    profileLast R μ Bf (u, g s) = G (u, g s))

include hG hB hGeq in
/-- **The families of a convex model have the form of minima.** -/
theorem morseFormPart_zero (ho : o.isSome) : morseFormPart d 0 (h.family ha g) univ := by
  obtain ⟨β, rfl⟩ := Option.isSome_iff_exists.1 ho
  refine ⟨d + 1 + 1, _, _, fun q ↦ G (q.1, g q.2),
    Sites.isPatchOf_labelled h.isPlaced (fun _ ↦ ha) g (0 : Fin 1)
      fun i ↦ Subsingleton.elim (α := Fin 1) i 0,
    (hG.pullback g.continuous).mono fun _ _ ↦ trivial, fun q ↦ hB (q.1, g q.2),
    fun q hq ↦ ⟨?_, fun _ i ↦ i.elim0⟩⟩
  exact (profileTimes_last R μ Bf _).trans (hGeq q.1 q.2 hq)

include hB hGeq in
/-- **The critical points of a convex model are minima.** -/
theorem hasCriticalPointsIn_isMorse_zero :
    HasCriticalPointsIn (fun J ↦ J.IsMorse 0) (h.family ha g) := by
  intro p c hc hcrit
  obtain ⟨i, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p.1).1 p.2
  obtain ⟨-, -, hJ, -⟩ := h.data_of_criticalChart (fun _ ↦ ha) g p hc hcrit hu he
  refine ⟨Nat.zero_le _, 0, ?_, fun x _ hx ↦ ?_, linearIndependent_empty_type⟩
  · refine ⟨fun _ ↦ rfl, fun _ _ ↦ by simp, by simp, fun u w ↦ ?_, fun u hu ↦ absurd rfl hu⟩
    simp only [LinearMap.zero_apply, sub_zero]
    exact ⟨(hJ _ _).trans (by simp), (hJ _ _).trans (by simp)⟩
  · have hev : (fun w ↦ profileLast R μ Bf (w, g p.1.2)) =ᶠ[𝓝 u] fun w ↦ G (w, g p.1.2) := by
      have hs : Continuous fun w : Coord (d + 1) ↦ (w, g p.1.2) :=
        continuous_id.prodMk continuous_const
      filter_upwards [(h.isOpen_dom.preimage hs).mem_nhds hu] with w hw
      exact hGeq w p.1.2 hw
    refine lt_of_lt_of_eq ?_ (hJ x x).symm
    rw [← fderiv_fderiv_profileLast h.smooth, hev.fderiv.fderiv_eq]
    refine (hB (u, g p.1.2)).2 _ (fun h0 ↦ hx ?_) fun i hi ↦ absurd hi i.1.not_lt_zero
    exact funext (Fintype.linearIndependent_iff.1 (h.frame_indep _ hu) x
      ((frameMap_apply (F (u, g p.1.2)) x).symm.trans h0))

end IsProfileModel

end CobordismGeneral.Generation
