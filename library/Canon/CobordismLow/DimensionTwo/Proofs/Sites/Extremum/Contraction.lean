import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Disc
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Shrink
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Squeeze

/-!
# The patches contracting a squeezed extremum to a quadratic model

Over a simplex and the interval the disc of a squeezed family with an extremum is one moving
patch.  In the first half of the interval its positions move linearly two coordinates up; in the
second half the disc is scaled down, its positions shrink while the coordinates of the plane take
their place, and the last time becomes the rescaled height.  The patches are placed in the squeezed
intervals.

## Main definitions

* `CobordismLow.Sites.contractPatches`, `contractTag`: the moving patch.
* `CobordismLow.Sites.IsExtremum.contractGrid`: its intervals.

## Main results

* `CobordismLow.Sites.IsExtremum.isPlaced_contractPatches`.
-/

open CategoryTheory Set Filter Function Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a) (ε : ℝ)
  (ρ : Canon.TopologicalSimplex a.len → ℝ)

/-- The points over the plane in the coordinates of the family. -/
abbrev coordParam (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :
    (Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ) :=
  projLinear 2 (coordBound σ) (coordPoint σ q)

/-- The point of the plane whose data are used at a point of the moving patch. -/
abbrev scaledPoint (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len :=
  (shrinkRate q.2.2 • q.1, q.2.1)

/-- The positions of the moving patch. -/
def contractPosition (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin (coordBound σ + 2) → ℝ :=
  shrinkRate q.2.2 • moveCoords (coordBound σ) (firstHalf q.2.2) (coordParam σ (scaledPoint q)).1 +
    (1 - shrinkRate q.2.2) • Patches.padCoords 2 (coordBound σ + 2) q.1

/-- The times of the moving patch. -/
def contractTimes (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) :
    Fin 2 → ℝ :=
  ![(coordParam σ (scaledPoint q)).2 0, (centre σ q.2.1).2 1 + contractHeight σ ρ q]

/-- The moving patch, with the frame of the family read in the coordinates. -/
abbrev contractPatches (β : Fin m) :
    Patches (Canon.TopologicalSimplex a.len × unitInterval) 2 m where
  num := 1
  coords := coordBound σ + 2
  label _ := β
  dom _ := contractDomain σ ε ρ
  param _ q := (contractPosition σ q, contractTimes σ ρ q)
  frame _ q := coordinateFrame σ (coordParam σ) (scaledPoint q)

/-- The label of the moving patch. -/
def contractTag (_ : Fin 1)
    (q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)) : ℝ × ℝ :=
  coordinateTag σ (coordParam σ) 0 (scaledPoint q)

/-- The rates of the squeeze at a margin. -/
def cubeRate (ρ : C(Canon.TopologicalSimplex a.len, ℝ)) : C(Canon.TopologicalSimplex a.len, ℝ) :=
  ρ ^ 3

variable {σ ε}

/-- The cube of a margin is a rate. -/
theorem cubeRate_mem {ρ : C(Canon.TopologicalSimplex a.len, ℝ)}
    (hρ : ∀ s, AllowsMargin σ ε s (ρ s)) (s : Canon.TopologicalSimplex a.len) :
    cubeRate ρ s ∈ Ioc (0 : ℝ) 1 :=
  ⟨pow_pos (hρ s).1 3, pow_le_one₀ (hρ s).1.le (hρ s).2.1.le⟩

/-- The points of a member have heights of the sign. -/
theorem IsExtremum.height_nonneg (hσ : IsExtremum σ ε) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total) :
    0 ≤ ε * (e.2 1 - (centre σ s).2 1) := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  obtain ⟨x₀, hx₀⟩ := hσ.exists_coords h hF hsign ht
  obtain ⟨x, hx, rfl⟩ := exists_param h he
  rw [← (hx₀ s).2.2]
  show 0 ≤ ε * ((φ (x, s)).2 1 - (φ (x₀ s, s)).2 1)
  rw [ht _ hx, ht _ (hx₀ s).1, mul_sub, sub_nonneg]
  rcases eq_or_ne x (x₀ s) with rfl | hne
  · exact le_rfl
  · exact (extremum_lt hF hsign (hx₀ s).2.1 hne).le

/-- The first time of a member is in no interval of the first direction. -/
theorem IsExtremum.firstTime_notMem (hσ : IsExtremum σ ε) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total) (j : Fin (k 0 + 1)) :
    e.2 0 ∉ Icc ((σ.family.intervals 0).lo j s) ((σ.family.intervals 0).hi j s) := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  obtain ⟨x₀, hx₀⟩ := hσ.exists_coords h hF hsign ht
  obtain ⟨x, hx, rfl⟩ := exists_param h he
  exact h.notMem_interval_of_extremum hF hsign ht (hx₀ s).1 (hx₀ s).2.1 hx j

/-- A height of the sign is in the squeezed interval exactly when it is below the squeezed
width. -/
theorem height_lt_iff (hε : ε = 1 ∨ ε = -1) {v δ z : ℝ} {s : Canon.TopologicalSimplex a.len}
    (hv : v = (centre σ s).2 1) (hδ : 0 < δ)
    (hb : v ∈ Ioo ((σ.family.intervals 1).lo 0 s) ((σ.family.intervals 1).hi (Fin.last _) s))
    (hz : 0 ≤ ε * z) :
    v + z ∈ Ioo (v + δ * ((σ.family.intervals 1).lo 0 s - v))
        (v + δ * ((σ.family.intervals 1).hi (Fin.last _) s - v)) ↔
      ε * z < δ * outerWidth σ ε s := by
  have h₁ := mul_pos hδ (sub_pos.2 hb.1)
  have h₂ := mul_pos hδ (sub_pos.2 hb.2)
  rcases hε with rfl | rfl
  · simp only [outerWidth, ← hv, if_true, one_mul] at hz ⊢
    exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩
  · have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp only [outerWidth, ← hv, hne, if_false] at hz ⊢
    exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by linarith⟩⟩

variable {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hσ : IsExtremum σ ε) (hε : ε = 1 ∨ ε = -1)
  (hρ : ∀ s, AllowsMargin σ ε s (ρ s))

/-- The intervals of the moving patch: squeezed by the cube of the margin. -/
def IsExtremum.contractGrid :
    MovingGrid (Canon.TopologicalSimplex a.len × unitInterval) k :=
  (hσ.squeezeGrid (cubeRate ρ) (cubeRate_mem hρ)).comap
    (ContinuousMap.fst.prodMk (ContinuousMap.const _ 1))

/-- The intervals of the first direction are those of the family. -/
theorem IsExtremum.contractGrid_zero (j : Fin (k 0 + 1))
    (p : Canon.TopologicalSimplex a.len × unitInterval) :
    (hσ.contractGrid hρ).lo 0 j p = (σ.family.intervals 0).lo j p.1 ∧
      (hσ.contractGrid hρ).hi 0 j p = (σ.family.intervals 0).hi j p.1 := by
  simp [contractGrid, squeezeGrid, MovingGrid.comap, MovingGrid.zoom, gridOf, squeezeFactor]

/-- Those of the second direction are squeezed about the time of the centre. -/
theorem IsExtremum.contractGrid_one (j : Fin (k 1 + 1))
    (p : Canon.TopologicalSimplex a.len × unitInterval) :
    (hσ.contractGrid hρ).lo 1 j p = (centre σ p.1).2 1 +
        ρ p.1 ^ 3 * ((σ.family.intervals 1).lo j p.1 - (centre σ p.1).2 1) ∧
      (hσ.contractGrid hρ).hi 1 j p = (centre σ p.1).2 1 +
        ρ p.1 ^ 3 * ((σ.family.intervals 1).hi j p.1 - (centre σ p.1).2 1) := by
  simp [contractGrid, squeezeGrid, MovingGrid.comap, MovingGrid.zoom, gridOf, squeezeFactor,
    centreTime, cubeRate]

include hσ hρ

/-- The points used by the moving patch are in the disc of the squeezed family. -/
theorem IsExtremum.scaledPoint_mem
    {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : q ∈ contractDomain σ ε ρ) : scaledPoint q ∈ discDomain σ ε ρ :=
  (AllowsMargin.mem_disc_of_contractHeight_le hσ hρ ρ.continuous hq.le).2.2.trans_lt hq

/-- The disc is a patch of the family on the region of small heights. -/
theorem IsExtremum.isPatchOf_discRegion (hε : ε = 1 ∨ ε = -1) :
    IsPatchOf σ.family.total
      {p | ε * (p.1.2 1 - (centre σ p.2).2 1) < ρ p.2 ^ 3 * outerWidth σ ε p.2}
      (discDomain σ ε ρ) (coordParam σ) := by
  have h := hσ.isPatchOf_disc hρ ρ.continuous hε (M := {p | p ∈ σ.family.total ∧
    ε * (p.1.2 1 - (centre σ p.2).2 1) < ρ p.2 ^ 3 * outerWidth σ ε p.2}) fun _ ↦ Iff.rfl
  exact ⟨h.isOpen, h.smooth, h.injOn, h.injective_fibreDeriv, h.image_eq.trans (by
    ext p
    exact ⟨fun hp ↦ ⟨hp.2.2, hp.2.1⟩, fun hp ↦ ⟨trivial, hp.2, hp.1⟩⟩)⟩

/-- The domain of the moving patch is open. -/
theorem IsExtremum.isOpen_contractDomain : IsOpen (contractDomain σ ε ρ) :=
  isOpen_lt (continuous_const.mul (continuousOn_univ.1
      (AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous).continuousOn))
      (((ρ.continuous.pow 3).mul hσ.continuous_outerWidth).comp continuous_snd.fst)

/-- The moving patch is smooth along fibres where the points used are in the domain of the
coordinates. -/
theorem IsExtremum.isSmoothAlongFibres_contractParam :
    IsSmoothAlongFibres (fun q ↦ (contractPosition σ q, contractTimes σ ρ q))
      (contractDomain σ ε ρ) := by
  have hD : IsOpen (contractDomain σ ε ρ) := hσ.isOpen_contractDomain hρ
  have hs : IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) ×
      (Canon.TopologicalSimplex a.len × unitInterval) ↦ shrinkRate q.2.2 • q.1)
      (contractDomain σ ε ρ) :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin 2 → ℝ) × ℝ ↦ z.2 • z.1)
      (contDiff_snd.smul contDiff_fst) (shrinkRate.continuous.comp continuous_snd) _
  have hP : IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) ×
      (Canon.TopologicalSimplex a.len × unitInterval) ↦ coordParam σ (scaledPoint q))
      (contractDomain σ ε ρ) :=
    ((hσ.isSmoothAlongFibres_coordPoint).pullback
      (g := fun p : Canon.TopologicalSimplex a.len × unitInterval ↦ p.1) continuous_fst).comp hs
      hD (hσ.isOpen_coordDomain.preimage (by fun_prop)) fun q hq ↦
        (hσ.discDomain_spec hρ ρ.continuous (hσ.scaledPoint_mem hρ hq)).2.1
  have hc : Continuous fun p : Canon.TopologicalSimplex a.len × unitInterval ↦
      (shrinkRate p.2, (firstHalf p.2 : ℝ), (centre σ p.1).2 1) :=
    (shrinkRate.continuous.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp (firstHalf.continuous.comp continuous_snd)).prodMk
        (((continuous_apply 1).comp hσ.continuous_centre.snd).comp continuous_fst))
  let A : (Fin (coordBound σ) → ℝ) →L[ℝ] (Fin (coordBound σ + 2) → ℝ) :=
    Patches.padCoords (coordBound σ) (coordBound σ + 2)
  let B := moveCoords (coordBound σ) 1
  let g : (((Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ)) × ℝ) × ((Fin 2 → ℝ) × ℝ × ℝ × ℝ) →
      (Fin (coordBound σ + 2) → ℝ) × (Fin 2 → ℝ) := fun z ↦
    (z.2.2.1 • ((1 - z.2.2.2.1) • A z.1.1.1 + z.2.2.2.1 • B z.1.1.1) +
      (1 - z.2.2.1) • Patches.padCoords 2 (coordBound σ + 2) z.2.1,
      ![z.1.1.2 0, z.2.2.2.2 + z.1.2])
  have hg : ContDiff ℝ ∞ g := by
    refine ContDiff.prodMk (by fun_prop) (contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simp only [Matrix.cons_val_zero]
      exact (contDiff_apply ℝ ℝ (0 : Fin 2)).comp
        ((contDiff_snd.comp contDiff_fst).comp contDiff_fst)
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      fun_prop
  refine (IsSmoothAlongFibres.comp_contDiff hg ((hP.prodMk
    ((AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous).mono
      (subset_univ _))).prodMk
    (IsSmoothAlongFibres.of_contDiff_param (g := id) contDiff_id hc _)) hD).congr hD fun q _ ↦ ?_
  simp [g, A, B, contractPosition, contractTimes, moveCoords]

/-- Where the rate is less than one the plane is read in the first two coordinates; where it is
one the patch is the disc moved linearly. -/
theorem IsExtremum.contractParam_cases
    {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : q ∈ contractDomain σ ε ρ) :
    (shrinkRate q.2.2 ≠ 1 ∧ ∀ i : Fin 2,
        contractPosition σ q ⟨i, by omega⟩ = (1 - shrinkRate q.2.2) * q.1 i) ∨
      (shrinkRate q.2.2 = 1 ∧ (contractPosition σ q, contractTimes σ ρ q) =
        (moveCoords (coordBound σ) (firstHalf q.2.2) (coordParam σ (q.1, q.2.1)).1,
          (coordParam σ (q.1, q.2.1)).2)) := by
  rcases eq_or_ne (shrinkRate q.2.2) 1 with hr | hr
  · refine Or.inr ⟨hr, Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))⟩
    · simp [contractPosition, scaledPoint, hr]
    · simp [contractTimes, scaledPoint, hr]
    · have hmem := hσ.scaledPoint_mem hρ hq
      simp only [scaledPoint, hr, one_smul] at hmem
      have hf := (AllowsMargin.heightAt_facts hσ hρ ρ.continuous)
      have e := DimensionTwo.sq_mul_zoom hf.1 (hf.2.2 q.2.1).2 q.1 1
      rw [(hf.2.2 q.2.1).1, one_pow, one_mul, one_smul, sub_zero] at e
      show (centre σ q.2.1).2 1 + DimensionTwo.zoom _ _ = _
      rw [hr, e]
      exact (hσ.discDomain_spec hρ ρ.continuous hmem).2.2.symm
  · refine Or.inl ⟨hr, fun i ↦ ?_⟩
    have hi := i.2
    simp [contractPosition, moveCoords, (shrinkRate_eq_one_or q.2.2).resolve_left hr,
      Patches.padCoords, show ¬ (2 : ℕ) ≤ (i : ℕ) by omega, show (i : ℕ) ≤ 1 by omega]

/-- The moving patch is injective at each parameter. -/
theorem IsExtremum.contractParam_injective (hε : ε = 1 ∨ ε = -1)
    {p : Canon.TopologicalSimplex a.len × unitInterval} {u u' : Fin 2 → ℝ}
    (hu : (u, p) ∈ contractDomain σ ε ρ) (hu' : (u', p) ∈ contractDomain σ ε ρ)
    (e : (contractPosition σ (u, p), contractTimes σ ρ (u, p)) =
      (contractPosition σ (u', p), contractTimes σ ρ (u', p))) : u = u' := by
  have hW := hσ.isPatchOf_discRegion hρ hε
  have e₁ : contractPosition σ (u, p) = contractPosition σ (u', p) := congrArg Prod.fst e
  rcases hσ.contractParam_cases hρ hu with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · rcases hσ.contractParam_cases hρ hu' with ⟨-, hc'⟩ | ⟨hr', -⟩
    · funext j
      have := congrFun e₁ ⟨j, by omega⟩
      rw [hc j, hc' j] at this
      exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hr)) this
    · exact absurd hr' hr
  · rcases hσ.contractParam_cases hρ hu' with ⟨hr', -⟩ | ⟨-, hc'⟩
    · exact absurd hr hr'
    · have e' := (hc.symm.trans (e : _)).trans hc'
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
      have hm := hσ.scaledPoint_mem hρ hu
      have hm' := hσ.scaledPoint_mem hρ hu'
      simp only [scaledPoint, hr, one_smul] at hm hm'
      exact (Prod.ext_iff.1 (hW.injOn hm hm' (Prod.ext
        (Prod.ext (moveCoords_injective _ _ e₁) e₂) rfl))).1

/-- The derivatives of the moving patch in the plane are injective. -/
theorem IsExtremum.injective_fibreDeriv_contractParam (hε : ε = 1 ∨ ε = -1)
    {u : Fin 2 → ℝ} {p : Canon.TopologicalSimplex a.len × unitInterval}
    (hq : (u, p) ∈ contractDomain σ ε ρ) :
    Injective (fibreDeriv (fun q ↦ (contractPosition σ q, contractTimes σ ρ q)) (u, p)) := by
  have hW := hσ.isPatchOf_discRegion hρ hε
  have hsm := hσ.isSmoothAlongFibres_contractParam hρ
  have hD := hσ.isOpen_contractDomain hρ
  have hd := hsm.hasFDerivAt (q := (u, p)) hq
  have hU : {x : Fin 2 → ℝ | (x, p) ∈ contractDomain σ ε ρ} ∈ 𝓝 u :=
    (hD.preimage (Continuous.prodMk_left p)).mem_nhds hq
  set L := fibreDeriv (fun q ↦ (contractPosition σ q, contractTimes σ ρ q)) (u, p)
  rcases eq_or_ne (shrinkRate p.2) 1 with hr | hr
  · have hm := hσ.scaledPoint_mem hρ hq
    simp only [scaledPoint, hr, one_smul] at hm
    let M : (Fin (coordBound σ) → ℝ) × (Fin 2 → ℝ) →L[ℝ]
        (Fin (coordBound σ + 2) → ℝ) × (Fin 2 → ℝ) :=
      (moveCoords (coordBound σ) (firstHalf p.2)).prodMap (ContinuousLinearMap.id ℝ _)
    have h₂ := M.hasFDerivAt.comp u (hW.smooth.hasFDerivAt (q := (u, p.1)) hm)
    have he : L = M.comp (fibreDeriv (coordParam σ) (u, p.1)) := by
      refine hd.unique (h₂.congr_of_eventuallyEq (eventuallyEq_of_mem hU fun x hx ↦ ?_))
      obtain ⟨hr', -⟩ | ⟨-, hc⟩ := hσ.contractParam_cases hρ hx
      · exact absurd hr hr'
      · exact hc
    rw [he]
    have hM : Injective M := Injective.prodMap (moveCoords_injective _ _) injective_id
    exact hM.comp (hW.injective_fibreDeriv _ hm)
  · let ℓ : (Fin (coordBound σ + 2) → ℝ) × (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
      (1 - shrinkRate p.2)⁻¹ • (ContinuousLinearMap.pi fun i : Fin 2 ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (coordBound σ + 2) ↦ ℝ)
          ⟨i, by omega⟩).comp (ContinuousLinearMap.fst ℝ _ _))
    have he : ℓ.comp L = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      refine (ℓ.hasFDerivAt.comp u hd).unique ((hasFDerivAt_id u).congr_of_eventuallyEq
        (eventuallyEq_of_mem hU fun x hx ↦ ?_))
      obtain ⟨-, hc⟩ | ⟨hr', -⟩ := hσ.contractParam_cases hρ hx
      · funext i
        show (1 - shrinkRate p.2)⁻¹ * contractPosition σ (x, p) ⟨i, _⟩ = x i
        rw [hc i, inv_mul_cancel_left₀ (sub_ne_zero.2 (Ne.symm hr))]
      · exact absurd hr' hr
    intro v v' e
    simpa [← ContinuousLinearMap.comp_apply, he] using congrArg ℓ e

/-- Off the centre the height moves with the plane. -/
theorem IsExtremum.exists_fibreDeriv_contractHeight_ne_zero {u : Fin 2 → ℝ}
    {p : Canon.TopologicalSimplex a.len × unitInterval} (hu : u ≠ 0) :
    ∃ v, fibreDeriv (contractHeight σ ρ) (u, p) v ≠ 0 := by
  have hZ := AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous
  have hne : fibreDeriv (contractHeight σ ρ) (u, p) ≠ 0 := fun e ↦ by
    have h₁ := extremum_lt_at (ε := ε) hZ
      (fun q v hv ↦ AllowsMargin.contractHeight_definite hσ hρ ρ.continuous q hv) e
      (Ne.symm hu)
    have h₂ := AllowsMargin.contractHeight_pos hσ hρ ρ.continuous (q := (u, p)) hu
    rw [(AllowsMargin.contractHeight_zero hσ hρ ρ.continuous p).1, mul_zero] at h₁
    exact lt_asymm h₁ h₂
  by_contra h
  push Not at h
  exact hne (ContinuousLinearMap.ext h)

/-- A point whose time is in a squeezed interval of the second direction is off the centre. -/
theorem IsExtremum.ne_zero_of_contractTimes_mem {u : Fin 2 → ℝ}
    {p : Canon.TopologicalSimplex a.len × unitInterval} {j : Fin (k 1 + 1)}
    (hj : contractTimes σ ρ (u, p) 1 ∈
      Icc ((hσ.contractGrid hρ).lo 1 j p) ((hσ.contractGrid hρ).hi 1 j p)) : u ≠ 0 := fun e ↦ by
  rw [(hσ.contractGrid_one hρ j p).1, (hσ.contractGrid_one hρ j p).2] at hj
  subst e
  change (centre σ p.1).2 1 + contractHeight σ ρ (0, p) ∈ _ at hj
  rw [(AllowsMargin.contractHeight_zero hσ hρ ρ.continuous p).1, add_zero] at hj
  have hδ := pow_pos (hρ p.1).1 3
  refine hσ.isBetween_centreTime 1 p.1 j ⟨?_, ?_⟩
  · show (σ.family.intervals 1).lo j p.1 ≤ (centre σ p.1).2 1
    nlinarith [hj.1]
  · show (centre σ p.1).2 1 ≤ (σ.family.intervals 1).hi j p.1
    nlinarith [hj.2]

/-- Off the centre the moving patch submerses onto the second time. -/
theorem IsExtremum.exists_deriv_contractPatches (β : Fin m) {i : Fin 1} {u : Fin 2 → ℝ}
    {p : Canon.TopologicalSimplex a.len × unitInterval} (hq : (u, p) ∈ contractDomain σ ε ρ)
    (hu : u ≠ 0) (z : ℝ) :
    ∃ x, ((contractPatches σ ε ρ β).deriv i (u, p) x).2 1 = z := by
  have hZ := AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous
  obtain ⟨v, hv⟩ := hσ.exists_fibreDeriv_contractHeight_ne_zero hρ (p := p) hu
  have hd₁ : ∀ x, ((contractPatches σ ε ρ β).deriv i (u, p) x).2 1 =
      fibreDeriv (contractHeight σ ρ) (u, p) x := fun x ↦ by
    have h₁ := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ (Fin (coordBound σ + 2) → ℝ) (Fin 2 → ℝ))).hasFDerivAt.comp u
        ((hσ.isSmoothAlongFibres_contractParam hρ).hasFDerivAt (q := (u, p)) hq)
    have h₂ : HasFDerivAt (fun x ↦ (centre σ p.1).2 1 + contractHeight σ ρ (x, p))
        (fibreDeriv (contractHeight σ ρ) (u, p)) u :=
      (hZ.hasFDerivAt (q := (u, p)) trivial).const_add _
    exact DFunLike.congr_fun (h₁.unique h₂) x
  exact ⟨(z / fibreDeriv (contractHeight σ ρ) (u, p) v) • v,
    by rw [hd₁, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

/-- On the sublevel sets of the height the coordinates used by the moving patch are continuous. -/
theorem IsExtremum.continuousOn_coordParam_scaledPoint :
    ContinuousOn (fun q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        coordParam σ (scaledPoint q))
      {q | ε * contractHeight σ ρ q ≤ heightBound σ ε ρ q.2.1} :=
  hσ.isSmoothAlongFibres_coordPoint.continuousOn.comp (Continuous.continuousOn (by fun_prop))
    fun _ hq ↦ (AllowsMargin.mem_disc_of_contractHeight_le hσ hρ ρ.continuous hq).2.1

/-- So are the times of the moving patch. -/
theorem IsExtremum.continuousOn_contractTimes :
    ContinuousOn (fun q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval) ↦
        (contractTimes σ ρ q, q.2))
      {q | ε * contractHeight σ ρ q ≤ heightBound σ ε ρ q.2.1} := by
  have hZ := AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous
  refine (continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).prodMk continuousOn_snd
  · simp only [contractTimes, Matrix.cons_val_zero]
    exact (continuous_apply 0).comp_continuousOn (hσ.continuousOn_coordParam_scaledPoint hρ).snd
  · simp only [contractTimes, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((((continuous_apply 1).comp hσ.continuous_centre.snd).comp
      continuous_snd.fst).add (continuousOn_univ.1 hZ.continuousOn)).continuousOn

/-- **The moving patch is placed.** -/
theorem IsExtremum.isPlaced_contractPatches (hε : ε = 1 ∨ ε = -1) (β : Fin m) :
    (contractPatches σ ε ρ β).IsPlaced (hσ.contractGrid hρ) := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  have hZ := AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous
  have hW := hσ.isPatchOf_discRegion hρ hε
  have hsm := hσ.isSmoothAlongFibres_contractParam hρ
  have hD : IsOpen (contractDomain σ ε ρ) := hσ.isOpen_contractDomain hρ
  have htime : ∀ q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval),
      contractTimes σ ρ q 0 = (coordPoint σ (scaledPoint q)).2 0 := fun q ↦ rfl
  have hnn : ∀ q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval),
      0 ≤ ε * contractHeight σ ρ q := fun q ↦ by
    rcases eq_or_ne q.1 0 with h | h
    · rw [show q = (0, q.2) from Prod.ext h rfl,
        (AllowsMargin.contractHeight_zero hσ hρ ρ.continuous q.2).1, mul_zero]
    · exact (AllowsMargin.contractHeight_pos hσ hρ ρ.continuous h).le
  have hmem : ∀ q, q ∈ contractDomain σ ε ρ →
      (coordPoint σ (scaledPoint q), q.2.1) ∈ σ.family.total := fun q hq ↦
    (hσ.coordPoint_spec (hσ.discDomain_spec hρ ρ.continuous (hσ.scaledPoint_mem hρ hq)).2.1).1
  have hspan : ∀ q, q ∈ contractDomain σ ε ρ ↔ contractTimes σ ρ q 1 ∈
      Ioo ((hσ.contractGrid hρ).lo 1 0 q.2) ((hσ.contractGrid hρ).hi 1 (Fin.last _) q.2) :=
    fun q ↦ by
    rw [(hσ.contractGrid_one hρ 0 q.2).1, (hσ.contractGrid_one hρ (Fin.last _) q.2).2]
    exact (height_lt_iff hε rfl (pow_pos (hρ q.2.1).1 3) (hσ.centreTime_mem 1 q.2.1)
      (hnn q)).symm
  have hC0 := AllowsMargin.isCompact_contractHeight_le hσ hρ ρ.continuous
  have hC0P := hσ.continuousOn_coordParam_scaledPoint hρ
  refine
    { isOpen := fun _ ↦ hD
      smooth := fun _ ↦ hsm
      continuousOn_frame := fun _ ↦ hW.continuousOn_frame.comp
        (Continuous.continuousOn (by fun_prop)) fun q hq ↦ hσ.scaledPoint_mem hρ hq
      inj := fun {p i i' u u'} hu hu' e ↦ ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
      injective_deriv := fun {i q} hq ↦ ?_
      frame_indep := fun {i q} hq ↦ ?_
      mem_span := fun {i q} hq ↦ Fin.forall_fin_two.2 ⟨?_, (hspan q).1 hq⟩
      proper := fun i K hK hKD ↦ ?_
      bounded := fun i ↦ ?_
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · exact hσ.contractParam_injective hρ hε hu hu' e
  · exact hσ.injective_fibreDeriv_contractParam hρ hε hq
  · have hm := hσ.scaledPoint_mem hρ hq
    refine LinearIndependent.of_comp ((inclLinear 2 (coordBound σ)).comp
      (fibreDeriv (coordParam σ) (scaledPoint q))).toLinearMap ?_
    convert ((σ.str : TangentField labelType σ.family.total).isAdmissible
      ⟨_, (hW.mem_inter hm).2⟩).1 using 1
    exact funext fun j ↦ hW.fibreDeriv_frame hm j
  · rw [(hσ.contractGrid_zero hρ 0 q.2).1, (hσ.contractGrid_zero hρ (Fin.last _) q.2).2]
    exact σ.family.isBordismFamily_total.mem_box _ (hmem q hq) 0
  · have htc := hσ.continuousOn_contractTimes hρ
    refine hC0.of_isClosed_subset ?_ fun q hq ↦ (show ε * _ < _ from hq.1).le
    convert htc.preimage_isClosed_of_isClosed hC0.isClosed hK.isClosed using 1
    ext q
    exact ⟨fun hq ↦ ⟨(show ε * _ < _ from hq.1).le, hq.2⟩,
      fun hq ↦ ⟨(hspan q).2 (hKD _ hq.2 1), hq.2⟩⟩
  · refine ((hC0.image_of_continuousOn ?_).isBounded).subset
      (image_mono fun q hq ↦ (show ε * _ < _ from hq).le)
    refine (((shrinkRate.continuous.comp continuous_snd.snd).continuousOn).smul ?_).add
      (Continuous.continuousOn (by fun_prop))
    exact (((continuous_const.sub (continuous_subtype_val.comp
      (firstHalf.continuous.comp continuous_snd.snd))).continuousOn).smul
        ((Patches.padCoords _ _).continuous.comp_continuousOn hC0P.fst)).add
      (((continuous_subtype_val.comp (firstHalf.continuous.comp continuous_snd.snd))
        ).continuousOn.smul ((ContinuousLinearMap.pi _).continuous.comp_continuousOn hC0P.fst))
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exfalso
      rw [(hσ.contractGrid_zero hρ j q.2).1, (hσ.contractGrid_zero hρ j q.2).2] at hj
      exact hσ.firstTime_notMem (hmem q hq) j hj
    · obtain ⟨u, p⟩ := q
      obtain ⟨v, hv⟩ := hσ.exists_deriv_contractPatches hρ β hq
        (hσ.ne_zero_of_contractTimes_mem hρ hj) (w 1)
      refine ⟨v, fun r' hr' ↦ ?_⟩
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      exact hv

/-- The label of the moving patch is continuous. -/
theorem IsExtremum.continuousOn_contractTag (hε : ε = 1 ∨ ε = -1) (i : Fin 1) :
    ContinuousOn (contractTag σ i) (contractDomain σ ε ρ) :=
  ((hσ.isPatchOf_discRegion hρ hε).continuousOn_coordinateTag 0).comp
    (Continuous.continuousOn (by fun_prop)) fun _ hq ↦ hσ.scaledPoint_mem hρ hq

end CobordismLow.Sites
