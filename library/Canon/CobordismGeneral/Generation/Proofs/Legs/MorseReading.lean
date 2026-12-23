import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentre
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseScale
import Canon.CobordismGeneral.Generation.Proofs.Legs.PointCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseShape
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets

/-!
# The times read in the coordinates about a Morse centre

In a family with a Morse form and its centre in each member, the last time and the times of the
rows at the points over vectors, from those of the centre, form rows and a function about a
critical point at the origin, with the sign of the step on the kernel of the rows.  They depend on
the members and the centres alone.

## Main definitions

* `CobordismGeneral.Generation.heightAt`, `lowerAt`, `timedAt`: the times read in the coordinates.
* `CobordismGeneral.Generation.HasMorseCentre k σ c`.

## Main results

* `CobordismGeneral.Generation.HasMorseCentre.isRowCriticalFamily`.
* `CobordismGeneral.Generation.IsPatchedAround.heightAt_piece`, `lowerAt_piece`.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n : ℕ} {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- The directions of the timed lower times of a step. -/
abbrev TimedDir (n k : ℕ) : Type := {j : Fin n // morseStart n k ≤ (j : ℕ)}

/-- The first timed direction up to the number of lower times. -/
theorem morseStart_of_le {k : ℕ} (hk : k ≤ n) : morseStart n k = n - k :=
  if_pos hk

/-- No lower time is timed at the top index. -/
theorem isEmpty_timedDir {k : ℕ} (hk : ¬ k ≤ n) : IsEmpty (TimedDir n k) :=
  ⟨fun j ↦ ((if_neg hk : morseStart n k = n).symm.le.trans j.2).not_gt j.1.isLt⟩

section Reading

variable (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a)
  (c : Canon.TopologicalSimplex a.len → Ambient (n + 1))

/-- The last time at the point over a vector, from that of the chosen point. -/
def heightAt (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) : ℝ :=
  (coordPoint σ c q).2 (Fin.last n) - (c q.2).2 (Fin.last n)

/-- The lower times at the point over a vector, from those of the chosen point. -/
def lowerAt (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) : Coord n :=
  fun j ↦ (coordPoint σ c q).2 j.castSucc - (c q.2).2 j.castSucc

/-- The times of the rows. -/
def timedAt (k : ℕ) (q : Coord (n + 1) × Canon.TopologicalSimplex a.len) : TimedDir n k → ℝ :=
  fun j ↦ lowerAt σ c q j

/-- A Morse form of a whole family and its centre in each member. -/
structure HasMorseCentre (k : ℕ) : Prop where
  /-- The family has the form. -/
  form : IsMorseForm k σ.family.total univ
  /-- The chosen points move continuously. -/
  continuous : Continuous c
  /-- They are centres. -/
  isCentre : ∀ s, IsCentre σ (c s) s

variable {σ c}

/-- Such a family is one patch about its centres. -/
theorem HasMorseCentre.isPatchedAround {k : ℕ} (h : HasMorseCentre σ c k) :
    IsPatchedAround σ c where
  continuous := h.continuous
  mem s := (h.isCentre s).1
  exists_patch := by
    obtain ⟨N, dom, φ, _, hφ, -⟩ := h.form
    exact ⟨N, dom, φ, hφ⟩

variable (hσ : IsPatchedAround σ c)
include hσ

/-- The lower times at the chosen point. -/
theorem IsPatchedAround.lowerAt_zero (s : Canon.TopologicalSimplex a.len) :
    lowerAt σ c (0, s) = 0 := by
  funext j
  simp [lowerAt, hσ.coordPoint_zero]

/-- The last time at the chosen point. -/
theorem IsPatchedAround.heightAt_zero (s : Canon.TopologicalSimplex a.len) :
    heightAt σ c (0, s) = 0 := by
  simp [heightAt, hσ.coordPoint_zero]

/-- The times read in the coordinates are smooth along fibres. -/
theorem IsPatchedAround.isSmoothAlongFibres_time (i : Fin (n + 1)) : IsSmoothAlongFibres
    (fun q ↦ (coordPoint σ c q).2 i - (c q.2).2 i) (coordDomain σ c) := by
  have hc : IsSmoothAlongFibres
      (fun q : Coord (n + 1) × Canon.TopologicalSimplex a.len ↦ -(c q.2).2 i) univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (n + 1) × ℝ ↦ -z.2) contDiff_snd.neg
      ((continuous_apply i).comp (continuous_snd.comp hσ.continuous)) univ
  exact ((hσ.isSmoothAlongFibres_coordPoint.comp_left
    ((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))).add
      (hc.mono (subset_univ _))).congr hσ.isOpen_coordDomain fun q _ ↦ sub_eq_add_neg _ _

/-- The last time read in the coordinates is smooth along fibres. -/
theorem IsPatchedAround.isSmoothAlongFibres_heightAt :
    IsSmoothAlongFibres (heightAt σ c) (coordDomain σ c) :=
  hσ.isSmoothAlongFibres_time (Fin.last n)

/-- The lower times read in the coordinates are smooth along fibres. -/
theorem IsPatchedAround.isSmoothAlongFibres_lowerAt :
    IsSmoothAlongFibres (lowerAt σ c) (coordDomain σ c) :=
  IsSmoothAlongFibres.pi fun j ↦ hσ.isSmoothAlongFibres_time j.castSucc

/-- The times of the rows are smooth along fibres. -/
theorem IsPatchedAround.isSmoothAlongFibres_timedAt (k : ℕ) :
    IsSmoothAlongFibres (timedAt σ c k) (coordDomain σ c) :=
  IsSmoothAlongFibres.pi fun j ↦ hσ.isSmoothAlongFibres_time j.1.castSucc

variable {m' : ℕ} {k' : Fin (n + 1) → ℕ} {b : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b} {i : ℕ}
  {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
  (hτ : Stage.IsPiece i σ τ u) {s : Canon.TopologicalSimplex b.len}
  {c' : Canon.TopologicalSimplex b.len → Ambient (n + 1)}
  (hτe : IsPatchedAround τ c') (hc : c' s = c (u s))
  (hall : ∀ e, (e, u s) ∈ σ.family.total → (e, s) ∈ τ.family.total)
include hτ hτe hc hall

/-- A piece with the members of the family has its last time in the coordinates. -/
theorem IsPatchedAround.heightAt_piece (y : Coord (n + 1)) :
    heightAt τ c' (y, s) = heightAt σ c (y, u s) := by
  simp only [heightAt, hσ.coordPoint_piece hτ hτe hc hall, hc]

/-- A piece with the members of the family has its lower times in the coordinates. -/
theorem IsPatchedAround.lowerAt_piece (y : Coord (n + 1)) :
    lowerAt τ c' (y, s) = lowerAt σ c (y, u s) := by
  funext j
  simp only [lowerAt, hσ.coordPoint_piece hτ hτe hc hall, hc]

end Reading

variable {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)} {k : ℕ}

/-- Near the centre the times are those of a Morse form along an invertible change of
coordinates. -/
theorem HasMorseCentre.exists_reading (h : HasMorseCentre σ c k)
    (s : Canon.TopologicalSimplex a.len) :
    ∃ (A : Coord (n + 1) →L[ℝ] Coord (n + 1)) (H : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ),
      Injective A ∧ H ∈ morseForms k ∧ (∀ v w, H v w = H w v) ∧
      fibreDeriv (heightAt σ c) (0, s) = 0 ∧
      (∀ v w, fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v w = H (A v) (A w)) ∧
      ∀ (j : TimedDir n k) (i : Fin (n + 1)), k ≤ n → (i : ℕ) + (n - k) = j.1 →
        ∀ v, fibreDeriv (timedAt σ c k) (0, s) v j = A v i := by
  have hσ := h.isPatchedAround
  obtain ⟨N, dom, φ, F, hp, hF, hB, ht⟩ := h.form
  obtain ⟨V, θ, hV, h0V, hθ, hall⟩ := hσ.exists_local_inverse hp (hσ.zero_mem_coordDomain s)
  obtain ⟨-, hx, hxc, hA⟩ := hall _ h0V
  set x := θ (0, s) with hxdef
  rw [hσ.coordPoint_zero] at hxc
  have hVs : ∀ᶠ y in 𝓝 (0 : Coord (n + 1)), (y, s) ∈ V :=
    (Continuous.prodMk_left s).continuousAt.preimage_mem_nhds (hV.mem_nhds h0V)
  have hcrit : fibreDeriv F (x, s) = 0 :=
    (isCentre_inclLinear_iff hp hF (fun q hq ↦ (ht q hq).1) hx).1 (hxc.symm ▸ h.isCentre s)
  have hev : (fun y ↦ heightAt σ c (y, s)) =ᶠ[𝓝 0]
      fun y ↦ F (θ (y, s), s) - (c s).2 (Fin.last n) := by
    filter_upwards [hVs] with y hy
    obtain ⟨-, hd, he, -⟩ := hall _ hy
    change (coordPoint σ c (y, s)).2 _ - _ = _
    rw [← he, ← (ht _ hd).1]
    rfl
  have hFd : HasFDerivAt (fun z ↦ F (z, s)) (fibreDeriv F (x, s)) x :=
    hF.hasFDerivAt (q := (x, s)) trivial
  have hFθ : HasFDerivAt (fun y ↦ F (θ (y, s), s))
      ((fibreDeriv F (x, s)).comp (fibreDeriv θ (0, s))) 0 :=
    HasFDerivAt.comp (g := fun z ↦ F (z, s)) 0 hFd (hθ.hasFDerivAt (q := (0, s)) h0V)
  have hθd : HasFDerivAt (fun y ↦ θ (y, s)) (fibreDeriv θ (0, s)) 0 := hθ.hasFDerivAt h0V
  refine ⟨fibreDeriv θ (0, s), fibreDeriv (fibreDeriv F) (x, s), hA, hB _, fun v w ↦
    ((hF.1 (x, s) trivial).isSymmSndFDerivAt (by simp; decide)).eq v w, ?_, fun v w ↦ ?_,
    fun j i hk hij v ↦ ?_⟩
  · change fderiv ℝ (fun y ↦ heightAt σ c (y, s)) 0 = 0
    rw [hev.fderiv_eq, fderiv_sub_const, hFθ.fderiv, hcrit, ContinuousLinearMap.zero_comp]
  · change fderiv ℝ (fderiv ℝ fun y ↦ heightAt σ c (y, s)) 0 v w = _
    rw [hev.fderiv.fderiv_eq,
      show (fderiv ℝ fun y ↦ F (θ (y, s), s) - (c s).2 (Fin.last n)) =
        fderiv ℝ ((fun z ↦ F (z, s)) ∘ fun y ↦ θ (y, s)) from funext fun y ↦ fderiv_sub_const _]
    exact DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
      (t := fun z ↦ F (z, s)) (ψ := fun y ↦ θ (y, s))
      ((hF.1 (x, s) trivial).of_le (WithTop.coe_le_coe.2 le_top))
      ((hθ.1 (0, s) h0V).of_le (WithTop.coe_le_coe.2 le_top)) hcrit v w
  · have hi : (i : ℕ) < k := by
      have := (morseStart_of_le hk).symm.le.trans j.2
      have := j.1.isLt
      omega
    have hrow : (rowDir (⟨i, hi⟩ : Fin k) : Fin (n + 1)) = j.1.castSucc := Fin.ext (by
      simp only [val_rowDir, Fin.val_castSucc]
      omega)
    have hevT : (fun y ↦ timedAt σ c k (y, s) j) =ᶠ[𝓝 0]
        fun y ↦ θ (y, s) i - (c s).2 j.1.castSucc := by
      filter_upwards [hVs] with y hy
      obtain ⟨-, hd, he, -⟩ := hall _ hy
      change (coordPoint σ c (y, s)).2 _ - _ = _
      rw [← he, ← hrow]
      change (φ (θ (y, s), s)).2 (rowDir _) - _ = _
      rw [(ht _ hd).2 hk ⟨i, hi⟩]
      rfl
    have hd : HasFDerivAt (fun y ↦ θ (y, s) i - (c s).2 j.1.castSucc)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).comp
          (fibreDeriv θ (0, s))) 0 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt.comp
        (0 : Coord (n + 1)) hθd).sub_const _
    have hT : HasFDerivAt (fun y ↦ timedAt σ c k (y, s))
        (fibreDeriv (timedAt σ c k) (0, s)) 0 :=
      (hσ.isSmoothAlongFibres_timedAt k).hasFDerivAt (hσ.zero_mem_coordDomain s)
    have hTj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TimedDir n k ↦ ℝ) j).hasFDerivAt
      |>.comp (0 : Coord (n + 1)) hT
    exact congrArg (fun L : Coord (n + 1) →L[ℝ] ℝ ↦ L v)
      (hTj.unique (hd.congr_of_eventuallyEq hevT))

/-- **The reading about a Morse centre is a function and rows about a critical point.** -/
theorem HasMorseCentre.isRowCriticalFamily (h : HasMorseCentre σ c k) :
    IsRowCriticalFamily (kernelSign n k) (heightAt σ c) (timedAt σ c k) (coordDomain σ c) := by
  have hσ := h.isPatchedAround
  refine
    { isOpen := hσ.isOpen_coordDomain
      star := fun q hq u hu ↦ smul_mem_coordDomain hq (by rw [abs_of_nonneg hu.1]; exact hu.2)
      zero_mem := hσ.zero_mem_coordDomain
      smooth := hσ.isSmoothAlongFibres_heightAt
      smooth_rows := hσ.isSmoothAlongFibres_timedAt k
      apply_zero := hσ.heightAt_zero
      rows_zero := fun s ↦ funext fun j ↦ congrFun (hσ.lowerAt_zero s) j
      critical := fun s ↦ (h.exists_reading s).choose_spec.choose_spec.2.2.2.1
      surjective := fun s g ↦ ?_
      pos := fun s v hv hv0 ↦ ?_
      orth := fun s v hv0 horth ↦ ?_ }
  all_goals
    obtain ⟨A, H, hA, hH, hsymm, -, hd₂, hrow⟩ := h.exists_reading s
    have hAs : Surjective A := (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA
  · by_cases hk : k ≤ n
    · obtain ⟨v, hv⟩ := hAs fun i ↦ if hi : (i : ℕ) < k then
        g ⟨⟨(i : ℕ) + (n - k), by omega⟩, by simp only [morseStart_of_le hk]; simp⟩ else 0
      refine ⟨v, funext fun j ↦ ?_⟩
      have hj := j.2
      simp only [morseStart_of_le hk] at hj
      rw [hrow j ⟨j.1 - (n - k), by omega⟩ hk (by simp only; omega), hv]
      simp only
      rw [dif_pos (by omega)]
      exact congrArg g (Subtype.ext (Fin.ext (by simp only; omega)))
    · exact ⟨0, funext fun j ↦ (isEmpty_timedDir hk).elim j⟩
  · rw [hd₂]
    have hAv : A v ≠ 0 := fun e ↦ hv0 (hA (e.trans (map_zero A).symm))
    by_cases hk : k ≤ n
    · rw [kernelSign, if_pos hk, one_mul]
      refine hH.2 _ hAv fun i hi ↦ ?_
      rw [← hrow ⟨⟨(i : ℕ) + (n - k), by omega⟩, by simp only [morseStart_of_le hk]; simp⟩ i hk rfl,
        hv]
      rfl
    · rw [kernelSign, if_neg hk, neg_one_mul, neg_pos]
      exact hH.1 _ hAv fun i hi ↦ absurd i.isLt (by omega)
  · rw [hd₂]
    have hAv : A v ≠ 0 := fun e ↦ hv0 (hA (e.trans (map_zero A).symm))
    refine (ne_of_lt ?_)
    by_cases hk : k ≤ n
    · set w : Coord (n + 1) := fun i ↦ if (i : ℕ) < k then A v i else 0
      obtain ⟨z, hz⟩ := hAs (A v - w)
      have hzw : ∀ i : Fin (n + 1), (i : ℕ) < k → A z i = 0 := fun i hi ↦ by
        rw [hz]; simp [w, hi]
      have h₀ := horth z <| funext fun j ↦ by
        have hj := j.2
        simp only [morseStart_of_le hk] at hj
        rw [hrow j ⟨j.1 - (n - k), by omega⟩ hk (by simp only; omega)]
        exact hzw _ (by simp only; omega)
      rw [hd₂, hz] at h₀
      have hwz : ∀ i : Fin (n + 1), k ≤ i.1 → w i = 0 := fun i hi ↦ by simp [w, hi.not_gt]
      set r := A v - w
      have e : A v = w + r := (add_sub_cancel w (A v)).symm
      rw [e] at h₀ ⊢
      simp only [map_add, add_apply, hsymm r w] at h₀ ⊢
      have hrr : 0 ≤ H r r := by
        rcases eq_or_ne r 0 with hr | hr
        · simp [hr]
        · exact (hH.2 r hr fun i hi ↦ by simp [r, w, hi]).le
      rcases eq_or_ne w 0 with hw | hw
      · exfalso
        have hr : r ≠ 0 := fun hr ↦ hAv (by rw [e, hw, hr, add_zero])
        have := hH.2 r hr fun i hi ↦ by simp [r, w, hi]
        simp only [hw, map_zero, zero_apply, zero_add] at h₀
        linarith
      · linarith [hH.1 w hw hwz]
    · exact hH.1 _ hAv fun i hi ↦ absurd i.isLt (by omega)

end CobordismGeneral.Generation
