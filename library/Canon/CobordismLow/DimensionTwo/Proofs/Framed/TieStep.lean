import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalSet
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Deformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ExtensionData
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Lifting
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Position
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothFrames
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.LieDeriv
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Ties at saddles are broken along orbits

Let the frame of a family of labelled surfaces extend smoothly near the critical points, and let
these be framed over a closed set of parameters.  Adding to the second vector of the frame a
multiple of the first one, which vanishes at the critical points, leaves all critical data as they
are and makes the family valid along the orbits of the second vector over that set.

## Main results

* `CobordismLow.DimensionTwo.Framed.orbitThird_addFirst`: the third derivative along new orbits.
* `CobordismLow.DimensionTwo.Framed.HasCriticalPointsIn.of_value_eq`: only the values at critical
  points matter.
* `CobordismLow.DimensionTwo.Framed.exists_tieMultiplier`: the multiple which breaks the ties.
* `CobordismLow.DimensionTwo.Framed.exists_addFirst_deformation`: the deformation to a valid
  extension, from sign conditions at the critical points.
* `CobordismLow.DimensionTwo.Framed.exists_tieStep`: framed families with extended frames become
  valid along orbits.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Generic (atParam)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {P : Type} [TopologicalSpace P]

/-- The time component of a vector of a frame extension. -/
abbrev frameTime (f : Coords N × P → Fin 2 → Coords N) (i : Fin 2) (q : Coords N × P) : ℝ :=
  (f q i).2 1

/-- A frame extension with a multiple of the time component of the first vector times the first
vector added to the second one. -/
def addFirst (f : Coords N × P → Fin 2 → Coords N) (ψ : Coords N × P → ℝ) (q : Coords N × P) :
    Fin 2 → Coords N :=
  ![f q 0, f q 1 + (ψ q * frameTime f 0 q) • f q 0]

variable {W : Set (Coords N × P)} {f : Coords N × P → Fin 2 → Coords N}
  {ψ : Coords N × P → ℝ}

/-- The time component of a vector of a smooth extension is smooth. -/
theorem isSmoothAlongFibres_frameTime (hf : IsSmoothAlongFibres f W) (i : Fin 2) :
    IsSmoothAlongFibres (frameTime f i) W :=
  hf.comp_left ((lastTimeLinear N).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) i))

/-- The second derivative along the new orbits near a point: it differs from the old one by a
multiple of the time component of the first vector. -/
theorem orbitSecond_addFirst (hf : IsSmoothAlongFibres f W)
    (hψ : IsSmoothAlongFibres ψ W) {p : Coords N × P} (hp : p ∈ W) :
    orbitSecond (addFirst f ψ) p = orbitSecond f p + frameTime f 0 p *
      (ψ p * fibreDeriv (frameTime f 1) p (f p 0) +
        (frameTime f 0 p * fibreDeriv ψ p (addFirst f ψ p 1) +
          2 * ψ p * fibreDeriv (frameTime f 0) p (addFirst f ψ p 1))) := by
  have h₁ := (isSmoothAlongFibres_frameTime hf 1).hasFDerivAt hp
  have h₀ := (isSmoothAlongFibres_frameTime hf 0).hasFDerivAt hp
  have hd := h₁.add (((hψ.hasFDerivAt hp).mul h₀).mul h₀)
  have e : (fun z ↦ (addFirst f ψ (z, p.2) 1).2 1) = fun z ↦ frameTime f 1 (z, p.2) +
      ψ (z, p.2) * frameTime f 0 (z, p.2) * frameTime f 0 (z, p.2) := funext fun z ↦ by
    simp [addFirst, frameTime]
  rw [orbitSecond, e]
  erw [hd.fderiv]
  simp only [orbitSecond, addFirst, fibreDeriv, Matrix.cons_val_one, Matrix.cons_val_zero,
    Pi.mul_apply, Prod.mk.eta, add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
  ring!

/-- **The third derivative along the new orbits.** Where the first vector has no time component
the second derivative is kept, and the third gains a multiple of the mixed derivatives. -/
theorem orbitThird_addFirst (hW : IsOpen W) (hf : IsSmoothAlongFibres f W)
    (hψ : IsSmoothAlongFibres ψ W) {p : Coords N × P} (hp : p ∈ W) (h : frameTime f 0 p = 0) :
    orbitThird (addFirst f ψ) p = orbitThird f p + ψ p * fibreDeriv (frameTime f 0) p (f p 1) *
      (fibreDeriv (frameTime f 1) p (f p 0) + 2 * fibreDeriv (frameTime f 0) p (f p 1)) := by
  have hX := isSmoothAlongFibres_frameTime hf 0
  have hY := isSmoothAlongFibres_frameTime hf 1
  have hcomp : ∀ i, IsSmoothAlongFibres (fun q ↦ f q i) W := fun i ↦
    hf.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) i)
  have hdiff : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Coords N × P → F},
      IsSmoothAlongFibres g W → DifferentiableAt ℝ (fun z ↦ g (z, p.2)) p.1 := fun hg ↦
    (hg.hasFDerivAt hp).differentiableAt
  let M : Coords N → ℝ := fun z ↦ ψ (z, p.2) * fibreDeriv (frameTime f 1) (z, p.2) (f (z, p.2) 0) +
    (frameTime f 0 (z, p.2) * fibreDeriv ψ (z, p.2) (addFirst f ψ (z, p.2) 1) +
      2 * ψ (z, p.2) * fibreDeriv (frameTime f 0) (z, p.2) (addFirst f ψ (z, p.2) 1))
  have hne : DifferentiableAt ℝ (fun z ↦ addFirst f ψ (z, p.2) 1) p.1 := by
    simp only [addFirst, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hdiff (hcomp 1)).add (((hdiff hψ).mul (hdiff hX)).smul (hdiff (hcomp 0)))
  have hM : DifferentiableAt ℝ M p.1 :=
    ((hdiff hψ).mul ((hdiff (hY.fibreDeriv hW)).clm_apply (hdiff (hcomp 0)))).add
      (((hdiff hX).mul ((hdiff (hψ.fibreDeriv hW)).clm_apply hne)).add
        (((differentiableAt_const _).mul (hdiff hψ)).mul
          ((hdiff (hX.fibreDeriv hW)).clm_apply hne)))
  have hs : DifferentiableAt ℝ (fun z ↦ orbitSecond f (z, p.2)) p.1 :=
    (hdiff (hY.fibreDeriv hW)).clm_apply (hdiff (hcomp 1))
  have e : (fun z ↦ orbitSecond (addFirst f ψ) (z, p.2)) =ᶠ[𝓝 p.1]
      fun z ↦ orbitSecond f (z, p.2) + frameTime f 0 (z, p.2) * M z :=
    ((hW.preimage (Continuous.prodMk_left p.2)).eventually_mem hp).mono fun z hz ↦
      orbitSecond_addFirst hf hψ hz
  have hnew : addFirst f ψ p 1 = f p 1 := by simp [addFirst, h]
  rw [orbitThird, e.fderiv_eq, fderiv_fun_add hs ((hdiff hX).fun_mul hM),
    fderiv_fun_mul (hdiff hX) hM, hnew]
  simp only [add_apply, smul_apply, smul_eq_mul, h, zero_mul, zero_add]
  refine congrArg (orbitThird f p + ·) ?_
  change M p.1 * fibreDeriv (frameTime f 0) p (f p 1) = _
  simp only [M, Prod.mk.eta, h, hnew, zero_mul, zero_add]
  ring

/-- Critical data only depend on the values at the critical points. -/
theorem HasCriticalPointsIn.of_value_eq {Q : CriticalData → Prop}
    {σ τ : StructuredFamily (fieldStructure labelType) m k a} (h : HasCriticalPointsIn Q σ)
    (hfam : τ.family = σ.family) (hval : ∀ p (hp : p ∈ τ.family.total),
      (∀ i, ((value τ ⟨p, hp⟩).1 i).2 1 = 0) → value τ ⟨p, hp⟩ = value σ ⟨p, hfam ▸ hp⟩) :
    HasCriticalPointsIn Q τ := by
  rintro ⟨p, hp⟩ c hc hcrit
  have he := hval p hp ((Slices.fderiv_lastTime_eq_zero_iff hc).1 hcrit)
  rw [he] at hc ⊢
  exact h ⟨p, hfam ▸ hp⟩ c
    { hc with eventually_mem := hc.eventually_mem.mono fun ξ hξ ↦
        show (c ξ, p.2) ∈ σ.family.total from hfam ▸ (hξ : (c ξ, p.2) ∈ τ.family.total) } hcrit

/-- The sign conditions under which adding a multiple of the first vector to the second one makes a
critical point valid along orbits. -/
def IsTieable (f : Coords N × P → Fin 2 → Coords N) (q : Coords N × P) (g : ℝ) : Prop :=
  0 < orbitSecond f q ∨ (orbitSecond f q < 0 ∧ g ≠ 0) ∨ (orbitSecond f q = 0 ∧
    fibreDeriv (frameTime f 1) q (f q 0) = fibreDeriv (frameTime f 0) q (f q 1) ∧
      (0 < g * orbitThird f q ∨ (g ≠ 0 ∧ fibreDeriv (frameTime f 0) q (f q 1) ≠ 0)))

/-- A function of compact parameters and a point, smooth along fibres, which nowhere has the sign
opposite to a continuous function and has its sign on a compact set where that has no zero. -/
theorem exists_signed [T2Space P] [CompactSpace P] {S B : Set (Coords N × P)}
    {g : Coords N × P → ℝ} (hg : ContinuousOn g S) (hB : IsCompact B) (hBS : B ⊆ S)
    (hne : ∀ q ∈ B, g q ≠ 0) :
    ∃ ζ : Coords N × P → ℝ, IsSmoothAlongFibres ζ univ ∧
      (∀ p ∈ S, 0 ≤ g p * ζ p) ∧ ∀ p ∈ B, 0 < g p * ζ p := by
  classical
  have hloc : ∀ q : B, ∃ (χ : Coords N × P → ℝ) (V : Set (Coords N × P)),
      IsSmoothAlongFibres χ univ ∧ IsOpen V ∧ q.1 ∈ V ∧
        (∀ p ∈ S, 0 ≤ g p * χ p) ∧ ∀ p ∈ V ∩ S, 0 < g p * χ p := by
    rintro ⟨q, hq⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, 0 < g q * σ := ⟨g q, mul_self_pos.2 (hne q hq)⟩
    have hev : ∀ᶠ p in 𝓝[S] q, 0 < g p * σ :=
      (((hg q (hBS hq)).mul continuousWithinAt_const).tendsto).eventually_const_lt hσ
    obtain ⟨U, hU, hqU, hUS⟩ := mem_nhdsWithin.1 hev
    obtain ⟨χ, V, hχ, hχ01, hχU, hV, hqV, hχV⟩ := exists_bump hU hqU
    refine ⟨fun p ↦ σ * χ p, V, hχ.comp_left (σ • ContinuousLinearMap.id ℝ ℝ), hV, hqV,
      fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · by_cases hps : p ∈ tsupport χ
      · show 0 ≤ g p * (σ * χ p)
        rw [← mul_assoc]
        exact mul_nonneg (le_of_lt (hUS ⟨hχU hps, hp⟩)) (hχ01 p).1
      · simp [image_eq_zero_of_notMem_tsupport hps]
    · have hps : p ∈ tsupport χ :=
        subset_tsupport _ (show χ p ≠ 0 by rw [hχV hp.1]; exact one_ne_zero)
      show 0 < g p * (σ * χ p)
      rw [hχV hp.1, Pi.one_apply, mul_one]
      exact hUS ⟨hχU hps, hp.2⟩
  choose χ V hχ hV hqV hχ0 hχpos using hloc
  obtain ⟨t, ht⟩ := hB.elim_finite_subcover V hV fun q hq ↦ mem_iUnion.2 ⟨⟨q, hq⟩, hqV _⟩
  refine ⟨fun p ↦ ∑ i ∈ t, χ i p, HigherBord.isSmoothAlongFibres_sum _ fun i _ ↦ hχ i,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ ↦ hχ0 i p hp
  · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hp)
    rw [Finset.mul_sum]
    exact Finset.sum_pos' (fun j _ ↦ hχ0 j p (hBS hp)) ⟨i, hi, hχpos i p ⟨hpi, hBS hp⟩⟩

/-- On a compact set a large multiple of a positive continuous function makes the sum with a given
continuous function positive. -/
theorem exists_nonneg_forall_pos_add_mul {X : Type*} [TopologicalSpace X] {B : Set X}
    (hB : IsCompact B) {u v : X → ℝ} (hu : ContinuousOn u B) (hv : ContinuousOn v B)
    (hpos : ∀ q ∈ B, 0 < v q) : ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ B, 0 < u q + L * v q := by
  obtain ⟨L, hL⟩ := (hB.image_of_continuousOn (((continuousOn_const (c := (1 : ℝ))).sub hu).div hv
    fun q hq ↦ (hpos q hq).ne')).bddAbove
  refine ⟨max L 0, le_max_right _ _, fun q hq ↦ ?_⟩
  have h := (div_le_iff₀ (hpos q hq)).1 ((hL ⟨q, hq, rfl⟩).trans (le_max_left L 0))
  simp only [Pi.sub_apply] at h
  linarith

/-- A smooth multiplier for the first vector which makes the label times the new third derivative
positive at the points of a compact set where the second derivative vanishes, when at such points
with a tie neither the label nor the mixed derivative vanishes. -/
theorem exists_tieMultiplier [T2Space P] [CompactSpace P] (hW : IsOpen W)
    (hf : IsSmoothAlongFibres f W) {S C : Set (Coords N × P)} {g : Coords N × P → ℝ}
    (hg : ContinuousOn g S) (hC : IsCompact C) (hCW : C ⊆ W) (hCS : C ⊆ S)
    (hne : ∀ q ∈ C, orbitSecond f q = 0 → g q * orbitThird f q ≤ 0 →
      g q ≠ 0 ∧ fibreDeriv (frameTime f 0) q (f q 1) ≠ 0) :
    ∃ ψ : Coords N × P → ℝ, IsSmoothAlongFibres ψ univ ∧ ∀ q ∈ C, orbitSecond f q = 0 →
      0 < g q * (orbitThird f q + 3 * ψ q * fibreDeriv (frameTime f 0) q (f q 1) ^ 2) := by
  let bm : Coords N × P → ℝ := fun q ↦ fibreDeriv (frameTime f 0) q (f q 1)
  have hf1 := hf.comp_left
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) 1)
  have hbm : ContinuousOn bm W :=
    ((isSmoothAlongFibres_frameTime hf 0).fibreDeriv hW).continuousOn.clm_apply hf1.continuousOn
  have hsec : ContinuousOn (orbitSecond f) W :=
    ((isSmoothAlongFibres_frameTime hf 1).fibreDeriv hW).continuousOn.clm_apply hf1.continuousOn
  have hthird : ContinuousOn (orbitThird f) W :=
    ((DimensionTwo.isSmoothAlongFibres_clm_apply
      ((isSmoothAlongFibres_frameTime hf 1).fibreDeriv hW) hf1 hW).fibreDeriv
        hW).continuousOn.clm_apply hf1.continuousOn
  have hgT : ContinuousOn (fun q ↦ g q * orbitThird f q) C :=
    (hg.mono hCS).mul (hthird.mono hCW)
  -- the points with a tie
  let B : Set (Coords N × P) :=
    (C ∩ orbitSecond f ⁻¹' {0}) ∩ (fun q ↦ g q * orbitThird f q) ⁻¹' Iic 0
  have hsub : B ⊆ C := fun q hq ↦ hq.1.1
  have hB : IsCompact B := hC.of_isClosed_subset
    ((hgT.mono inter_subset_left).preimage_isClosed_of_isClosed
      ((hsec.mono hCW).preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton) isClosed_Iic)
    hsub
  have hBne : ∀ q ∈ B, g q ≠ 0 ∧ bm q ≠ 0 := fun q hq ↦ hne q hq.1.1 hq.1.2 hq.2
  obtain ⟨ζ, hζ, hζ0, hζB⟩ :=
    exists_signed hg hB (hsub.trans hCS) fun q hq ↦ (hBne q hq).1
  obtain ⟨L, hL0, hL⟩ := exists_nonneg_forall_pos_add_mul hB (hgT.mono hsub)
    (v := fun q ↦ 3 * (g q * ζ q * bm q ^ 2))
    (continuousOn_const.mul (((hg.mono (hsub.trans hCS)).mul
      (hζ.continuousOn.mono (subset_univ _))).mul ((hbm.mono (hsub.trans hCW)).pow 2)))
    fun q hq ↦ mul_pos three_pos (mul_pos (hζB q hq) (pow_two_pos_of_ne_zero (hBne q hq).2))
  refine ⟨fun p ↦ L * ζ p, hζ.comp_left (L • ContinuousLinearMap.id ℝ ℝ), fun q hq h₀ ↦ ?_⟩
  change 0 < g q * (orbitThird f q + 3 * (L * ζ q) * bm q ^ 2)
  by_cases hpos : 0 < g q * orbitThird f q
  · have := mul_nonneg hL0 (mul_nonneg (hζ0 q (hCS hq)) (sq_nonneg (bm q)))
    linarith
  · have := hL q ⟨⟨hq, h₀⟩, not_lt.1 hpos⟩
    linarith

/-- A frame extension with a multiple of the first vector added to the second one is smooth. -/
theorem isSmoothAlongFibres_addFirst (hW : IsOpen W) (hf : IsSmoothAlongFibres f W)
    (hψ : IsSmoothAlongFibres ψ W) : IsSmoothAlongFibres (addFirst f ψ) W := by
  have hcomp : ∀ i, IsSmoothAlongFibres (fun q ↦ f q i) W := fun i ↦
    hf.comp_left (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Coords N) i)
  have h₁ : IsSmoothAlongFibres (fun p ↦ f p 1 + (ψ p * frameTime f 0 p) • f p 0) W :=
    (hcomp 1).add (HigherBord.isSmoothAlongFibres_smul hW
      (HigherBord.isSmoothAlongFibres_smul (F := ℝ) hW hψ (isSmoothAlongFibres_frameTime hf 0))
      (hcomp 0))
  refine ((isSmoothAlongFibres_iff_forall.2 fun j ↦
    ((hcomp 0).contDiffAlongFibres j).prodMk (h₁.contDiffAlongFibres j)).comp_left
    (ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℝ (Coords N) (Coords N),
      ContinuousLinearMap.snd ℝ (Coords N) (Coords N)])).congr hW fun p _ ↦ funext fun i ↦ ?_
  fin_cases i <;> rfl

/-- Adding to the second vector of a family of labelled surfaces a continuous multiple of the time
component of the first vector times that vector is a deformation keeping all critical data. -/
theorem exists_addFirst_valueDeformation (x : StructuredFamily (fieldStructure labelType) m k b)
    {ψ : Coords N × Canon.TopologicalSimplex b.len → ℝ} (hψ : Continuous ψ) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ Q, G.KeepsOver (HasCriticalPointsIn Q) {s | HasCriticalPointsIn Q (atParam x s)}) ∧
      ∃ hy : y.family = x.family, ∀ p (hp : p ∈ y.family.total),
        value y ⟨p, hp⟩ = (![(value x ⟨p, hy ▸ hp⟩).1 0, (value x ⟨p, hy ▸ hp⟩).1 1 +
          (ψ (projLinear 2 N p.1, p.2) * ((value x ⟨p, hy ▸ hp⟩).1 0).2 1) •
            (value x ⟨p, hy ▸ hp⟩).1 0], (value x ⟨p, hy ▸ hp⟩).2) := by
  let co : x.family.total → Coords N × Canon.TopologicalSimplex b.len :=
    fun p ↦ (projLinear 2 N p.1.1, p.1.2)
  have hcoc : Continuous co :=
    ((projLinear 2 N).continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  have hvc : Continuous fun p : x.family.total ↦ ((value x p) : (Fin 2 → Ambient 2) × (ℝ × ℝ)) :=
    (x.str : TangentField labelType x.family.total).continuous_value
  let φ : x.family.total → ℝ := fun p ↦ ψ (co p) * ((value x p).1 0).2 1
  have hφ : Continuous φ := (hψ.comp hcoc).mul
    ((continuous_apply 1).comp ((continuous_apply 0).comp hvc.fst).snd)
  let fr : x.family.total → unitInterval → Fin 2 → Ambient 2 := fun p r ↦
    ![(value x p).1 0, (value x p).1 1 + ((r : ℝ) * φ p) • (value x p).1 0]
  let w : C(x.family.total × unitInterval, labelType.Value) :=
    ⟨fun z ↦ ((fr z.1 z.2, (value x z.1).2) : (Fin 2 → Ambient 2) × (ℝ × ℝ)), by
      have h₀ : Continuous fun z : x.family.total × unitInterval ↦ (value x z.1).1 0 :=
        (continuous_apply 0).comp (hvc.fst.comp continuous_fst)
      have h₁ : Continuous fun z : x.family.total × unitInterval ↦ (value x z.1).1 1 :=
        (continuous_apply 1).comp (hvc.fst.comp continuous_fst)
      refine (continuous_pi fun i ↦ ?_).prodMk (hvc.snd.comp continuous_fst)
      fin_cases i
      · simpa [fr] using h₀
      · simp only [fr, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact h₁.add (((continuous_subtype_val.comp continuous_snd).mul
          (hφ.comp continuous_fst)).smul h₀)⟩
  have hw : ∀ p r, labelType.IsAdmissible (verticalTangent x.family.total p.1) (w (p, r)) :=
    fun p r ↦ by
      obtain ⟨hi, hT⟩ : (frameType 2 2).IsAdmissible (verticalTangent x.family.total p.1)
        (value x p).1 := (x.str : TangentField labelType x.family.total).isAdmissible p
      show (frameType 2 2).IsAdmissible _ (fr p r)
      refine ⟨Fintype.linearIndependent_iff.2 fun c hc ↦ ?_, fun i ↦ ?_⟩
      · have h := Fintype.linearIndependent_iff.1 hi ![c 0 + c 1 * ((r : ℝ) * φ p), c 1] (by
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← hc, Fin.sum_univ_two]
          simp only [fr, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_add, add_smul, smul_smul]
          abel)
        have h₀ := h 0
        have h₁ : c 1 = 0 := h 1
        simp [h₁] at h₀
        exact Fin.forall_fin_two.2 ⟨h₀, h₁⟩
      · fin_cases i
        · exact hT 0
        · exact Submodule.add_mem _ (hT 1) (Submodule.smul_mem _ _ (hT 0))
  have hw₀ : ∀ p, w (p, 0) = (x.str : TangentField labelType x.family.total).value p := fun p ↦
    Prod.ext (funext fun i ↦ show fr p 0 i = (value x p).1 i by fin_cases i <;> simp [fr]) rfl
  have hwcrit : ∀ p r, (∀ i, ((w (p, r)).1 i).2 1 = 0) → w (p, r) = value x p := fun p r h ↦ by
    have h0 : ((value x p).1 0).2 1 = 0 := h 0
    refine Prod.ext (funext fun i ↦ ?_) rfl
    show fr p r i = (value x p).1 i
    fin_cases i <;> simp [fr, φ, h0]
  obtain ⟨y, G, hy, hyv, hG⟩ := Tower.exists_valueDeformation (x := x) w hw hw₀
  refine ⟨y, G, fun Q s hs r ↦ ?_, hy, fun p hp ↦ ?_⟩
  · obtain ⟨hfam, hval⟩ := hG (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
    refine HasCriticalPointsIn.of_value_eq (σ := atParam x s) hs hfam fun p hp h ↦ ?_
    have e : value (G.member s r) ⟨p, hp⟩ = _ := hval p hp
    simp only [e] at h
    exact e.trans (hwcrit _ _ h)
  · refine (hyv p hp).trans (Prod.ext (funext fun i ↦ ?_) rfl)
    show fr ⟨p, hy ▸ hp⟩ 1 i = _
    fin_cases i <;> simp [fr, φ, co]

/-- **Breaking ties.** An extension of the frame which is tieable at the critical points over a
closed set deforms, with all critical data kept, to one valid along orbits there. -/
theorem exists_addFirst_deformation (x : StructuredFamily (fieldStructure labelType) m k b)
    (hN : Generic.IsChartBound x.family N)
    {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
    {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
    (hf : IsFrameExtension x W f) (hcov : criticalSet x N ⊆ W)
    {A : Set (Canon.TopologicalSimplex b.len)} (hA : IsClosed A)
    (htie : ∀ q ∈ criticalSet x N, q.2 ∈ A → ∀ h : inclPoint N q ∈ x.family.total,
      IsTieable f q (value x ⟨inclPoint N q, h⟩).2.2) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ Q, G.KeepsOver (HasCriticalPointsIn Q) {s | HasCriticalPointsIn Q (atParam x s)}) ∧
      IsOrbitValidOver y N A := by
  classical
  obtain ⟨hW, hfs, hfv⟩ := hf
  let S : Set (Coords N × Canon.TopologicalSimplex b.len) := inclPoint N ⁻¹' x.family.total
  let g : Coords N × Canon.TopologicalSimplex b.len → ℝ := fun q ↦
    if h : inclPoint N q ∈ x.family.total then (value x ⟨inclPoint N q, h⟩).2.2 else 0
  have hgS : ∀ q (h : inclPoint N q ∈ x.family.total), g q = (value x ⟨inclPoint N q, h⟩).2.2 :=
    fun q h ↦ dif_pos h
  have hgc : ContinuousOn g S := continuousOn_iff_continuous_domRestrict.2 <| by
    refine Continuous.congr ?_ fun q : S ↦ (dif_pos q.2).symm
    exact ((x.str : TangentField labelType x.family.total).continuous_value.comp
      (((continuous_inclPoint N).comp continuous_subtype_val).subtype_mk _)).snd.snd
  have hC := isCompact_criticalSet hN
  let C : Set (Coords N × Canon.TopologicalSimplex b.len) := criticalSet x N ∩ Prod.snd ⁻¹' A
  have hCS : C ⊆ S := fun q hq ↦ criticalSet_subset hq.1
  obtain ⟨ψ, hψ, hψpos⟩ := exists_tieMultiplier hW hfs hgc
    (hC.inter_right (hA.preimage continuous_snd)) (fun q hq ↦ hcov hq.1) hCS fun q hq h₀ hle ↦ by
      have hmem := criticalSet_subset hq.1
      rcases htie q hq.1 hq.2 hmem with h | ⟨h, -⟩ | ⟨-, -, h | ⟨h, h'⟩⟩
      · exact absurd h₀ h.ne'
      · exact absurd h₀ h.ne
      · exact absurd hle (not_le.2 (show 0 < g q * orbitThird f q by rw [hgS q hmem]; exact h))
      · exact ⟨by rwa [hgS q hmem], h'⟩
  -- the new values
  obtain ⟨y, G, hkeep, hy, hyvalue⟩ :=
    exists_addFirst_valueDeformation x (continuousOn_univ.1 hψ.continuousOn)
  refine ⟨y, G, hkeep, ?_⟩
  have hyN : Generic.IsChartBound y.family N := by rwa [hy]
  have hmem : ∀ {p : Point 2 b.len}, p ∈ y.family.total → p ∈ x.family.total :=
    fun hp ↦ hy ▸ hp
  have hcrit : ∀ q ∈ criticalSet y N, ∃ h : inclPoint N q ∈ x.family.total,
      (∀ i, ((value x ⟨_, h⟩).1 i).2 1 = 0) ∧
        ∀ h' : inclPoint N q ∈ y.family.total, value y ⟨_, h'⟩ = value x ⟨_, h⟩ := by
    rintro q ⟨hq, hz⟩
    simp only [hyvalue] at hz
    have h0 := hz 0
    simp only [Matrix.cons_val_zero] at h0
    refine ⟨hmem hq, fun i ↦ ?_,
      fun h' ↦ (hyvalue _ h').trans (Prod.ext (funext fun i ↦ ?_) rfl)⟩
    · have h := hz i
      fin_cases i <;> simp_all
    · fin_cases i <;> simp [h0]
  refine ⟨hyN, W, addFirst f ψ, ⟨hW, ?_, fun q hq h i ↦ ?_⟩,
    fun q hq ↦ hcov ⟨(hcrit q hq).1, (hcrit q hq).2.1⟩, fun q hq hqA h ↦ ?_⟩
  · exact isSmoothAlongFibres_addFirst hW hfs (hψ.mono (subset_univ _))
  · have hc : ((projLinear 2 N) (inclPoint N q).1, (inclPoint N q).2) = q :=
      Prod.ext (by simp [inclPoint_eq, projLinear_inclLinear]) (by simp [inclPoint_eq])
    rw [hyvalue, hc]
    fin_cases i
    · exact hfv q hq (hmem h) 0
    · simp [addFirst, hfv q hq (hmem h), map_add, map_smul, frameTime, inclLinear]
  · obtain ⟨hx, hz, hval⟩ := hcrit q hq
    rw [hval h, ← hgS q hx]
    have hqW : q ∈ W := hcov ⟨hx, hz⟩
    have hX : frameTime f 0 q = 0 := by
      have h₀ := hz 0
      rw [hfv q hqW hx 0] at h₀
      simpa [frameTime, inclLinear] using h₀
    rw [orbitSecond_addFirst hfs (hψ.mono (subset_univ _)) hqW, hX, zero_mul, add_zero]
    rcases htie q ⟨hx, hz⟩ hqA hx with ht' | ⟨ht', hne⟩ | ⟨h₀, hsym, -⟩
    · exact Or.inr (Or.inl ht')
    · exact Or.inr (Or.inr (Or.inl ⟨ht', by rwa [hgS q hx]⟩))
    rw [h₀, isGoodJet_zero_zero, orbitThird_addFirst hW hfs (hψ.mono (subset_univ _)) hqW hX, hsym]
    refine (hψpos q ⟨⟨hx, hz⟩, hqA⟩ h₀).trans_le (le_of_eq ?_)
    ring

/-- At a framed critical point a frame extension is tieable. -/
theorem IsFrameExtension.isTieable {x : StructuredFamily (fieldStructure labelType) m k b}
    {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
    {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
    (hf : IsFrameExtension x W f) (hN : Generic.IsChartBound x.family N)
    {q : Coords N × Canon.TopologicalSimplex b.len} (hq : q ∈ W)
    (hx : inclPoint N q ∈ x.family.total) (hcrit : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = 0)
    {c : ℝ × ℝ → Ambient 2} (hc : IsFrameChart (fibre x.family.total (inclPoint N q).2)
      (inclPoint N q).1 (value x ⟨_, hx⟩).1 c)
    (h : (criticalData c (value x ⟨_, hx⟩).2).IsFramed) :
    IsTieable f q (value x ⟨_, hx⟩).2.2 := by
  set J := criticalData c (value x ⟨_, hx⟩).2 with hJ
  have hV : J.hessVV = orbitSecond f q := hf.hessVV_eq hN hq hx hcrit hc _
  obtain ⟨hX₁, hX₂⟩ : J.hessXV = fibreDeriv (frameTime f 1) q (f q 0) ∧
      J.hessXV = fibreDeriv (frameTime f 0) q (f q 1) := hf.hessXV_eq hN hq hx hcrit hc _
  have hC : J.hessVV = 0 → J.hessXV = 0 → J.cubic (0, 1) = orbitThird f q :=
    hf.cubic_eq_orbitThird hN hq hx hcrit hc _
  have hlab : J.label.2 = (value x ⟨_, hx⟩).2.2 := rfl
  unfold IsTieable
  rw [← hV, ← hX₁, ← hX₂, ← hlab]
  rcases lt_trichotomy J.hessVV 0 with hneg | h0 | hpos
  · refine .inr (.inl ⟨hneg, ?_⟩)
    rcases h with ⟨hp, -⟩ | ⟨-, ⟨-, hg⟩ | ⟨hp, -⟩⟩ | ⟨-, -, hg, -⟩ |
      ⟨-, ⟨hp, -⟩ | ⟨h0, -⟩⟩ | ⟨-, -, hg, -⟩
    exacts [absurd hp hneg.not_gt, hg, absurd hp hneg.not_gt, hg, absurd hp hneg.not_gt,
      absurd h0 hneg.ne, hg]
  · refine .inr (.inr ⟨h0, rfl, ?_⟩)
    rcases h with ⟨hp, -⟩ | ⟨hd, ⟨-, hg⟩ | ⟨hp, -⟩⟩ | ⟨hp, -⟩ |
      ⟨hd, ⟨hp, -⟩ | ⟨-, -, hg⟩⟩ | ⟨-, hp, -⟩
    · exact absurd h0 hp.ne'
    · refine .inr ⟨hg, fun hb ↦ ?_⟩
      simp [CriticalData.det, h0, hb] at hd
    · exact absurd h0 hp.ne'
    · exact absurd h0 hp.ne
    · exact absurd h0 hp.ne'
    · refine .inl ?_
      rwa [← hC h0 (by simpa [CriticalData.det, h0] using hd)]
    · exact absurd h0 hp.ne
  · exact .inl hpos

/-- **The tie step.** A family with an extended frame whose critical points over a closed set are
framed deforms, keeping all critical data, to one valid along orbits there. -/
theorem exists_tieStep {x : StructuredFamily (fieldStructure labelType) m k b}
    (hx : HasExtendedFrame x N) {A : Set (Canon.TopologicalSimplex b.len)} (hA : IsClosed A)
    (hfr : ∀ s ∈ A, HasCriticalPointsIn CriticalData.IsFramed (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ Q, G.KeepsOver (HasCriticalPointsIn Q) {s | HasCriticalPointsIn Q (atParam x s)}) ∧
      IsOrbitValidOver y N A := by
  obtain ⟨hN, W, f, hf, hcov⟩ := hx
  refine exists_addFirst_deformation x hN hf hcov hA fun q hq hqA hmem ↦ ?_
  obtain ⟨c, hc⟩ := Slices.exists_isFrameChart x ⟨_, hmem⟩
  have hcrit : ∀ i, ((value x ⟨_, hmem⟩).1 i).2 1 = 0 := hq.2
  refine hf.isTieable hN (hcov hq) hmem hcrit hc ?_
  refine criticalData_of_atParam ?_ hc ((Slices.fderiv_lastTime_eq_zero_iff hc).2 hcrit)
  simpa [inclPoint_eq] using hfr q.2 hqA

end CobordismLow.DimensionTwo.Framed
