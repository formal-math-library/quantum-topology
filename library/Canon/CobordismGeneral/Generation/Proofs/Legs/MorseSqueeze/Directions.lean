import Canon.CobordismGeneral.Generation.Proofs.Forms.Morse
import Canon.CobordismGeneral.Generation.Proofs.Models.MorseShape
import Canon.CobordismGeneral.Generation.Proofs.Steps.Centred
import Canon.Lemmas.CobordismGeneral.Sites.SaddleSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional

/-!
# Rows, untimed directions and the signed last time of a Morse patch

A Morse form of index `k` times the directions from the fold direction on as rows.  With the sign
which makes it least along the other coordinates the last time is a saddle function; a fold point
is one at which the member does not submerse onto the times from the first row on, so one at which
this function is critical along the other coordinates.  Over compact sets of rows, untimed times
and values inside the box a patch is compact, and at a cut of an untimed direction the signed last
time has no local minimum.

## Main definitions

* `CobordismGeneral.Generation.foldDir`, `rowAxis`, `untimedDir`, `signedLast`.
* `CobordismGeneral.Generation.IsFoldPoint`, `lowerLevel`, `upperLevel`: fold points, the window.
* `CobordismGeneral.Generation.zoomedRows`, `AllowsRows`: rows above the level.

## Main results

* `CobordismGeneral.Generation.isFoldPoint_iff_of_range`.
* `CobordismGeneral.Generation.isCompact_patch_over`, `not_localMin_at_cut`.
-/

open Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- The first timed direction is at most the last. -/
theorem morseStart_le (n k : ℕ) : morseStart n k ≤ n := by
  unfold morseStart
  split_ifs <;> omega

/-- The number of timed rows. -/
abbrev rowCount (n k : ℕ) : ℕ := n - morseStart n k

/-- There are at most as many rows as coordinates. -/
theorem rowCount_le (n k : ℕ) : rowCount n k ≤ n + 1 := (Nat.sub_le _ _).trans n.le_succ

/-- The direction from which a fold point does not submerse. -/
def foldDir (n k : ℕ) : Fin (n + 1) := ⟨morseStart n k, Nat.lt_succ_of_le (morseStart_le n k)⟩

/-- The direction of a timed row. -/
def rowAxis (n k : ℕ) (i : Fin (rowCount n k)) : Fin (n + 1) :=
  ⟨morseStart n k + i, by have h : (i : ℕ) < n - morseStart n k := i.isLt; omega⟩

/-- An untimed direction. -/
def untimedDir (n k : ℕ) (j : Fin (morseStart n k)) : Fin (n + 1) :=
  j.castLE ((morseStart_le n k).trans n.le_succ)

/-- The timed rows are the directions from the fold on, before the last. -/
theorem rowAxis_mem {n k : ℕ} (i : Fin (rowCount n k)) :
    foldDir n k ≤ rowAxis n k i ∧ rowAxis n k i < Fin.last n := by
  have h : (i : ℕ) < n - morseStart n k := i.isLt
  simp only [foldDir, rowAxis, Fin.le_def, Fin.lt_def, Fin.val_last]
  omega

/-- Each direction from the fold on is a timed row or the last. -/
theorem exists_rowAxis {n k : ℕ} {d : Fin (n + 1)} (h : foldDir n k ≤ d) (h' : d ≠ Fin.last n) :
    ∃ i, rowAxis n k i = d := by
  have h₁ : morseStart n k ≤ d := h
  have h₂ : (d : ℕ) < n := Fin.val_lt_last h'
  exact ⟨⟨d - morseStart n k, show (d : ℕ) - _ < n - _ by omega⟩,
    Fin.ext (show morseStart n k + ((d : ℕ) - morseStart n k) = d by omega)⟩

/-- The last time with the sign of the form on the kernel of the rows. -/
def signedLast (n k : ℕ) (x : Coord (n + 1)) : ℝ := kernelSign n k * x (Fin.last n)

/-- The square of the sign is one. -/
theorem kernelSign_mul_self (n k : ℕ) : kernelSign n k * kernelSign n k = 1 := by
  unfold kernelSign
  split_ifs <;> norm_num

section

variable {n m : ℕ} {k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  (σ : StructuredFamily (fieldStructure D) m k₀ a) (s : Canon.TopologicalSimplex a.len)

/-- A point at which the member does not submerse onto the times from the first row on. -/
def IsFoldPoint (k : ℕ) (e : Ambient (n + 1)) : Prop :=
  (e, s) ∈ σ.family.total ∧
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total (e, s)) (foldDir n k)

/-- The lower end of the window of the signed last time. -/
def lowerLevel (k : ℕ) : ℝ :=
  if k ≤ n then (σ.family.intervals (Fin.last n)).lo 0 s
    else -(σ.family.intervals (Fin.last n)).hi (Fin.last _) s

/-- The upper end of the window of the signed last time. -/
def upperLevel (k : ℕ) : ℝ :=
  if k ≤ n then (σ.family.intervals (Fin.last n)).hi (Fin.last _) s
    else -(σ.family.intervals (Fin.last n)).lo 0 s

/-- The times whose timed rows are in the spans zoomed by `r` about those of `x`. -/
def zoomedRows (k : ℕ) (x : Coord (n + 1)) (r : ℝ) : Set (Coord (n + 1)) :=
  {t | ∀ i, foldDir n k ≤ i → i < Fin.last n →
    t i ∈ Icc (x i + r * ((σ.family.intervals i).lo 0 s - x i))
      (x i + r * ((σ.family.intervals i).hi (Fin.last _) s - x i))}

/-- Over each of the zoomed rows there is a fold point above the lower end of the window. -/
def AllowsRows (k : ℕ) (x : Coord (n + 1)) (r : ℝ) : Prop :=
  ∀ t ∈ zoomedRows σ s k x r, ∃ e, IsFoldPoint σ s k e ∧ lowerLevel σ s k < signedLast n k e.2 ∧
    ∀ i, foldDir n k ≤ i → i < Fin.last n → e.2 i = t i

/-- The signed window. -/
theorem signedLast_mem_window {x : Coord (n + 1)}
    (hx : x (Fin.last n) ∈ Ioo ((σ.family.intervals (Fin.last n)).lo 0 s)
      ((σ.family.intervals (Fin.last n)).hi (Fin.last _) s)) :
    signedLast n k x ∈ Ioo (lowerLevel σ s k) (upperLevel σ s k) := by
  unfold signedLast kernelSign lowerLevel upperLevel
  split_ifs
  · simpa using hx
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

end

section Signs

variable {n k : ℕ} {B : Coord (n + 1) →L[ℝ] Coord (n + 1) →L[ℝ] ℝ}

/-- The signed form is negative on the rows and positive on the other coordinates. -/
theorem kernelSign_mul_of_mem_morseForms (hB : B ∈ morseForms k) {v : Coord (n + 1)} (hv : v ≠ 0) :
    ((∀ i : Fin (n + 1), rowCount n k ≤ i → v i = 0) → kernelSign n k * B v v < 0) ∧
      ((∀ i : Fin (n + 1), (i : ℕ) < rowCount n k → v i = 0) → 0 < kernelSign n k * B v v) := by
  by_cases hk : k ≤ n
  · have hr : rowCount n k = k := by simp only [rowCount, morseStart, if_pos hk]; omega
    simp only [hr, kernelSign, if_pos hk, one_mul]
    exact ⟨hB.1 v hv, hB.2 v hv⟩
  · have hr : rowCount n k = 0 := by simp [rowCount, morseStart, hk]
    refine ⟨fun h ↦ absurd (funext fun i ↦ h i (by omega)) hv, fun _ ↦ ?_⟩
    have := hB.1 v hv fun i hi ↦ absurd hi (by have := i.isLt; omega)
    simp only [kernelSign, if_neg hk]
    linarith

/-- With the sign, a function whose second derivatives are Morse forms is a saddle. -/
theorem isCoordSaddle_kernelSign_mul {f : Coord (n + 1) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hB : ∀ x, fderiv ℝ (fderiv ℝ f) x ∈ morseForms k) :
    IsCoordSaddle (fun x ↦ kernelSign n k * f x) (rowCount n k) := by
  have hd : ∀ x v, fderiv ℝ (fderiv ℝ fun x ↦ kernelSign n k * f x) x v v =
      kernelSign n k * fderiv ℝ (fderiv ℝ f) x v v := fun x v ↦ by
    have h₁ : (fderiv ℝ fun x ↦ kernelSign n k * f x) = fun y ↦ kernelSign n k • fderiv ℝ f y :=
      funext fun y ↦ fderiv_const_mul ((hf.differentiable (by simp)) y) _
    have h₂ : HasFDerivAt (fun y ↦ kernelSign n k • fderiv ℝ f y)
        (kernelSign n k • fderiv ℝ (fderiv ℝ f) x) x :=
      (((hf.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)) x).hasFDerivAt
        |>.const_smul (kernelSign n k)
    rw [h₁, h₂.fderiv]
    rfl
  exact ⟨((contDiff_const (c := kernelSign n k)).mul hf).of_le (by norm_cast),
    fun x v hv hz ↦ hd x v ▸ (kernelSign_mul_of_mem_morseForms (hB x) hv).1 hz,
    fun x v hv hz ↦ hd x v ▸ (kernelSign_mul_of_mem_morseForms (hB x) hv).2 hz⟩

end Signs

section Coordinates

variable {n m k : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory} {D : FieldType (n + 1)}
  {σ : StructuredFamily (fieldStructure D) m k₀ a}

/-- Where the tangent vectors have given rows and signed last time, a point is a fold point
exactly when the latter vanishes on the vectors without rows. -/
theorem isFoldPoint_iff_of_range {s : Canon.TopologicalSimplex a.len} {e : Ambient (n + 1)}
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (hmem : (e, s) ∈ σ.family.total)
    (L : (Fin (rowCount n k) → ℝ) × Y →ₗ[ℝ] Ambient (n + 1))
    (htan : verticalTangent σ.family.total (e, s) = LinearMap.range L)
    (ℓ : (Fin (rowCount n k) → ℝ) × Y →ₗ[ℝ] ℝ)
    (hrow : ∀ v i, (L v).2 (rowAxis n k i) = v.1 i)
    (hlast : ∀ v, signedLast n k (L v).2 = ℓ v) :
    IsFoldPoint σ s k e ↔ ∀ w, ℓ (0, w) = 0 := by
  have hε := left_ne_zero_of_mul_eq_one (kernelSign_mul_self n k)
  rw [IsFoldPoint, and_iff_right hmem, htan]
  refine ⟨fun h w ↦ by_contra fun hw ↦ h fun y ↦ ?_, fun h hs ↦ ?_⟩
  · set r : Fin (rowCount n k) → ℝ := fun i ↦ y (rowAxis n k i)
    set z : (Fin (rowCount n k) → ℝ) × Y :=
      (r, 0) + ((signedLast n k y - ℓ (r, 0)) / ℓ (0, w)) • (0, w)
    refine ⟨L z, LinearMap.mem_range_self _ _, fun d hd ↦ ?_⟩
    by_cases hdl : d = Fin.last n
    · subst hdl
      have e := hlast z
      rw [show ℓ z = signedLast n k y by
        simp only [z, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]; ring] at e
      exact mul_left_cancel₀ hε e
    · obtain ⟨i, rfl⟩ := exists_rowAxis hd hdl
      rw [hrow]
      simp [z, r]
  · obtain ⟨_, ⟨z, rfl⟩, hv⟩ := hs (Pi.single (Fin.last n) 1)
    have h1 : z.1 = 0 := funext fun i ↦ by
      rw [← hrow z i, hv _ (rowAxis_mem i).1, Pi.single_eq_of_ne (rowAxis_mem i).2.ne]
      rfl
    have e' := hlast z
    rw [signedLast, hv _ (Fin.le_last _), Pi.single_eq_same, mul_one, ← Prod.mk.eta (p := z), h1,
      h] at e'
    exact hε e'

section Patch

variable {N : ℕ} {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex a.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × Coord (n + 1)}
  (hφ : IsPatchOf σ.family.total univ dom φ) {s : Canon.TopologicalSimplex a.len}
include hφ

/-- The points of a patch over compact sets of rows, untimed times and values inside the box form
a compact set. -/
theorem isCompact_patch_over {P : Set (Fin (rowCount n k) → ℝ)}
    {T : Set (Fin (morseStart n k) → ℝ)} {V : Set ℝ} (hP : IsCompact P) (hT : IsCompact T)
    (hV : IsCompact V)
    (hPb : ∀ p ∈ P, ∀ i, p i ∈ Ioo ((σ.family.intervals (rowAxis n k i)).lo 0 s)
      ((σ.family.intervals (rowAxis n k i)).hi (Fin.last _) s))
    (hTb : ∀ x ∈ T, ∀ j, x j ∈ Ioo ((σ.family.intervals (untimedDir n k j)).lo 0 s)
      ((σ.family.intervals (untimedDir n k j)).hi (Fin.last _) s))
    (hVb : V ⊆ Ioo (lowerLevel σ s k) (upperLevel σ s k)) :
    IsCompact {y : Coord (n + 1) | (y, s) ∈ dom ∧
      (fun i ↦ (φ (y, s)).2 (rowAxis n k i)) ∈ P ∧
      (fun j ↦ (φ (y, s)).2 (untimedDir n k j)) ∈ T ∧ signedLast n k (φ (y, s)).2 ∈ V} := by
  have hrow : ∀ i (h : ((rowAxis n k i : Fin (n + 1)) : ℕ) - morseStart n k < rowCount n k),
      (⟨_, h⟩ : Fin (rowCount n k)) = i := fun i _ ↦ Fin.ext (Nat.add_sub_cancel_left _ _)
  set g : ((Fin (rowCount n k) → ℝ) × (Fin (morseStart n k) → ℝ)) × ℝ →
      Coord (n + 1) × Canon.TopologicalSimplex a.len := fun z ↦ (fun d ↦
    if h : (d : ℕ) < morseStart n k then z.1.2 ⟨d, h⟩
    else if h' : d = Fin.last n then kernelSign n k * z.2
    else z.1.1 ⟨d - morseStart n k, show (d : ℕ) - _ < n - _ by
      have := Fin.val_lt_last h'; omega⟩, s)
  have hg : Continuous g := by
    refine (continuous_pi fun d ↦ ?_).prodMk continuous_const
    split_ifs <;> fun_prop
  have hbox : g '' ((P ×ˢ T) ×ˢ V) ⊆ σ.family.intervals.box := by
    rintro _ ⟨⟨⟨p, x⟩, v⟩, ⟨⟨hp, hx⟩, hv⟩, rfl⟩ d
    dsimp only [g]
    split_ifs with h h'
    · exact hTb x hx ⟨d, h⟩
    · subst h'
      have := hVb hv
      unfold kernelSign lowerLevel upperLevel at *
      split_ifs at this ⊢
      · simpa using this
      · exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · obtain ⟨i, rfl⟩ := exists_rowAxis (k := k) (not_lt.1 h : foldDir n k ≤ d) h'
      rw [hrow i _]
      exact hPb p hp i
  have hC := hφ.isCompact_inter σ.family.isBordismFamily_total
    (((hP.prod hT).prod hV).image hg) hbox
  convert hC.image continuous_fst using 1
  ext y
  refine ⟨fun ⟨hy, hyp, hyt, hyv⟩ ↦
    ⟨(y, s), ⟨hy, ((_, _), _), ⟨⟨hyp, hyt⟩, hyv⟩, ?_⟩, rfl⟩, ?_⟩
  · refine Prod.ext (funext fun d ↦ ?_) rfl
    dsimp only [g]
    split_ifs with h h'
    · rfl
    · subst h'
      rw [← mul_assoc, kernelSign_mul_self, one_mul]
    · obtain ⟨i, rfl⟩ := exists_rowAxis (k := k) (not_lt.1 h : foldDir n k ≤ d) h'
      rw [hrow i _]
  · rintro ⟨⟨y, s'⟩, ⟨hy, ⟨⟨p, x⟩, v⟩, ⟨⟨hp, hx⟩, hv⟩, hgy⟩, rfl⟩
    obtain ⟨hgy₁, hgy₂⟩ := Prod.ext_iff.1 hgy
    simp only [g] at hgy₁ hgy₂
    subst hgy₂
    refine ⟨hy, ?_, ?_, ?_⟩
    · convert hp using 1
      funext i
      rw [← congrFun hgy₁ (rowAxis n k i), dif_neg (by simp [rowAxis]),
        dif_neg (rowAxis_mem i).2.ne, hrow i _]
    · convert hx using 1
      funext j
      rw [← congrFun hgy₁ (untimedDir n k j),
        dif_pos (show ((untimedDir n k j : Fin (n + 1)) : ℕ) < _ from j.isLt)]
      rfl
    · convert hv using 1
      rw [signedLast, ← congrFun hgy₁ (Fin.last n),
        dif_neg (show ¬ ((Fin.last n : Fin (n + 1)) : ℕ) < _ from (morseStart_le n k).not_gt),
        dif_pos rfl, ← mul_assoc, kernelSign_mul_self, one_mul]

/-- At a cut of an untimed direction the signed last time has no local minimum along the rows and
the untimed times from that direction on: the member submerses onto the times from there. -/
theorem not_localMin_at_cut {u : Coord (n + 1)} (hu : (u, s) ∈ dom) (j : Fin (morseStart n k))
    (hj : ¬ Sites.IsBetween (σ.family.intervals (untimedDir n k j))
      ((φ (u, s)).2 (untimedDir n k j)) s)
    (hev : ∀ᶠ y in 𝓝 u, (∀ i, (φ (y, s)).2 (rowAxis n k i) = (φ (u, s)).2 (rowAxis n k i)) →
      (∀ j', j ≤ j' → (φ (y, s)).2 (untimedDir n k j') = (φ (u, s)).2 (untimedDir n k j')) →
        signedLast n k (φ (u, s)).2 ≤ signedLast n k (φ (y, s)).2) : False := by
  have hopen : IsOpen {y | (y, s) ∈ dom} := hφ.isOpen.preimage (Continuous.prodMk_left s)
  simp only [Sites.IsBetween, not_forall, not_not] at hj
  obtain ⟨j₁, hj₁⟩ := hj
  have hsnd : ∀ v, (inclLinear (n + 1) N v).2 = v.2 := fun v ↦ by simp [inclLinear]
  have hmem := (hφ.mem_inter (q := (u, s)) hu).2
  rw [inclPoint_eq] at hmem
  have hs := σ.family.isBordismFamily_total.submersive _ hmem (untimedDir n k j) j₁
    (by rw [hsnd]; exact hj₁)
  have htan := hφ.verticalTangent_eq (q := (u, s)) hu
  rw [inclPoint_eq] at htan
  rw [htan] at hs
  set Φ := fun y ↦ fun d : {d : Fin (n + 1) // untimedDir n k j ≤ d} ↦ (φ (y, s)).2 d
  set L := (ContinuousLinearMap.pi fun d : {d : Fin (n + 1) // untimedDir n k j ≤ d} ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) d.1).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1)))
  have hΦ : HasStrictFDerivAt Φ (L.comp (fibreDeriv φ (u, s))) u :=
    (L.contDiff.contDiffAt.comp u (hφ.smooth.1 (u, s) hu)).hasStrictFDerivAt'
      (L.hasFDerivAt.comp u (hφ.smooth.hasFDerivAt (q := (u, s)) hu)) (by simp)
  have hsurj : LinearMap.range (L.comp (fibreDeriv φ (u, s))).toLinearMap = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y ↦ ?_
    obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs fun d ↦
      if h : untimedDir n k j ≤ d then y ⟨d, h⟩ else 0
    refine ⟨v, funext fun d ↦ ?_⟩
    have e := hv d.1 d.2
    change (inclLinear (n + 1) N (fibreDeriv φ (u, s) v)).2 _ = _ at e
    rw [hsnd, dif_pos d.2] at e
    simpa [L] using e
  have hnhds : Φ '' {y | (y, s) ∈ dom ∧
      ((∀ i, (φ (y, s)).2 (rowAxis n k i) = (φ (u, s)).2 (rowAxis n k i)) →
      (∀ j', j ≤ j' → (φ (y, s)).2 (untimedDir n k j') = (φ (u, s)).2 (untimedDir n k j')) →
        signedLast n k (φ (u, s)).2 ≤ signedLast n k (φ (y, s)).2)} ∈ 𝓝 (Φ u) :=
    hΦ.map_nhds_eq_of_surj hsurj ▸ image_mem_map ((hopen.eventually_mem hu).and hev)
  set γ := fun δ : ℝ ↦ fun d : {d : Fin (n + 1) // untimedDir n k j ≤ d} ↦
    if d.1 = Fin.last n then Φ u d - kernelSign n k * δ else Φ u d
  have hγ : Continuous γ := continuous_pi fun d ↦ by simp only [γ]; split_ifs <;> fun_prop
  have hγ0 : γ 0 = Φ u := funext fun d ↦ by simp [γ]
  obtain ⟨δ, ⟨v, ⟨-, hvle⟩, hve⟩, hδ⟩ :=
    (((hγ.continuousAt.eventually_mem (hγ0.symm ▸ hnhds :
      Φ '' _ ∈ 𝓝 (γ 0))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
        self_mem_nhdsWithin).exists
  have hd : ∀ d, untimedDir n k j ≤ d → d ≠ Fin.last n → (φ (v, s)).2 d = (φ (u, s)).2 d :=
    fun d hd hne ↦ by simpa [γ, Φ, hne] using congrFun hve ⟨d, hd⟩
  have he : (φ (v, s)).2 (Fin.last n) = (φ (u, s)).2 (Fin.last n) - kernelSign n k * δ := by
    simpa [γ, Φ] using congrFun hve ⟨Fin.last n, Fin.le_last _⟩
  have hle := hvle (fun i ↦ hd _ ?_ (rowAxis_mem i).2.ne) fun j' hj' ↦ hd _ hj' fun h ↦ ?_
  · rw [signedLast, signedLast, he, mul_sub, ← mul_assoc, kernelSign_mul_self, one_mul] at hle
    linarith [show (0 : ℝ) < δ from hδ]
  · have := j.isLt
    simp only [untimedDir, rowAxis, Fin.le_def, Fin.val_castLE]
    omega
  · have h' := congrArg Fin.val h
    have := j'.isLt
    have := morseStart_le n k
    simp only [untimedDir, Fin.val_castLE, Fin.val_last] at h'
    omega

end Patch

end Coordinates

end CobordismGeneral.Generation
