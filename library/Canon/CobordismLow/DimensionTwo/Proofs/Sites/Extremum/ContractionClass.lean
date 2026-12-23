import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.CentreData

/-!
# The families contracting a squeezed extremum

The moving patch over a simplex and the interval gives, along any simplex of parameters, a family
with an extremum form, the same slot and class of labels.  At the start it is the squeezed family;
at the end it is the quadratic model of the second derivative at the centres, with zero tilt.

## Main definitions

* `CobordismLow.Sites.IsExtremumAt.contractModel`: the model at the end.
* `CobordismLow.Sites.IsExtremumAt.contracted`: the families of the moving patch.

## Main results

* `CobordismLow.Sites.IsExtremumAt.isExtremumAt_contracted`: their class.
* `contracted_zero`, `contracted_one`, `contracted_comp`: their ends and naturality.
* `IsExtremumAt.contracted_map`, `sameAt_contractModel`: those of a face are those of the simplex.
-/

open CategoryTheory Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (zoom)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value fieldBord)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {ε : ℝ} {C : Set (ℝ × ℝ)} {β : Fin m}
  {θ : ∀ i, Fin (k i + 1) →o Fin 2}

/-- The times of the centre are in the squeezed intervals as in those of the family. -/
theorem IsExtremumAt.contractGrid_slot (h : IsExtremumAt ε C β θ σ)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    (p : Canon.TopologicalSimplex a.len × unitInterval) (r : Fin 2) (j : Fin (k r + 1)) :
    (θ r j = 0 → (h.isExtremum.contractGrid hρ).hi r j p < (centre σ p.1).2 r) ∧
      (θ r j = 1 → (centre σ p.1).2 r < (h.isExtremum.contractGrid hρ).lo r j p) := by
  have hb : IsBetween (σ.family.intervals r) ((centre σ p.1).2 r) p.1 :=
    h.isExtremum.isBetween_centreTime r p.1
  rw [← h.slot_eq p.1 r]
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [hb.slot_eq_zero_iff] at e
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · rwa [(h.isExtremum.contractGrid_zero hρ j p).2]
    · rw [(h.isExtremum.contractGrid_one hρ j p).2]
      linarith [mul_neg_of_pos_of_neg (pow_pos (hρ p.1).1 3) (sub_neg.2 e)]
  · rw [slot_eq_one_iff] at e
    rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · rwa [(h.isExtremum.contractGrid_zero hρ j p).1]
    · rw [(h.isExtremum.contractGrid_one hρ j p).1]
      linarith [mul_pos (pow_pos (hρ p.1).1 3) (sub_pos.2 e)]

/-- The second derivative at the centre moves continuously. -/
theorem IsExtremum.continuous_centreForm (hσ : IsExtremum σ ε) : Continuous (centreForm σ) := by
  have hf := hσ.isCriticalFamily_timeAt
  have hc : Continuous fun s ↦ fibreDeriv (fibreDeriv (timeAt σ)) ((0 : Fin 2 → ℝ), s) :=
    ((hf.smooth.fibreDeriv hf.isOpen).fibreDeriv hf.isOpen).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) hf.zero_mem
  exact hc.const_smul (2⁻¹ : ℝ)

/-- The frame and the label at the centre move continuously. -/
theorem IsExtremum.continuous_centreValue (hσ : IsExtremum σ ε) : Continuous (centreValue σ) := by
  have hc : Continuous fun s ↦ value σ ⟨(centre σ s, s), (hσ.isCentre_centre s).1⟩ :=
    (σ.str : TangentField labelType σ.family.total).continuous_value.comp
      ((hσ.continuous_centre.prodMk continuous_id).subtype_mk _)
  exact hc.congr fun s ↦ (centreValue_eq σ (hσ.isCentre_centre s).1).symm

/-- A point of the moving patch, without the number of coordinates used. -/
theorem IsExtremum.point_contractPatches (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    {q : (Fin 2 → ℝ) × (Canon.TopologicalSimplex a.len × unitInterval)}
    (hq : q ∈ contractDomain σ ε ρ) (i : Fin 1) :
    (contractPatches σ ε ρ β).point i q =
      shrinkRate q.2.2 • ((fun j ↦
          (1 - (firstHalf q.2.2 : ℝ)) * (coordPoint σ (scaledPoint q)).1 j +
          (firstHalf q.2.2 : ℝ) * if 2 ≤ j then (coordPoint σ (scaledPoint q)).1 (j - 2) else 0,
            contractTimes σ ρ q) : Ambient 2) +
        (1 - shrinkRate q.2.2) • inclLinear 2 2 (q.1, contractTimes σ ρ q) := by
  have hmem := (hσ.coordPoint_spec
    (hσ.discDomain_spec hρ ρ.continuous (hσ.scaledPoint_mem hρ hq)).2.1).1
  rw [← inclLinear_moveCoords (N := coordBound σ) _ (fun j hj ↦ apply_eq_zero_of_le σ hmem hj),
    ← Patches.inclLinear_padCoords (Nat.le_add_left 2 (coordBound σ)) q.1, ← map_smul, ← map_smul,
    ← map_add]
  refine congrArg (inclLinear 2 (coordBound σ + 2)) (Prod.ext rfl ?_)
  simp [sub_smul]

/-- At the centre the scaled point is the centre. -/
theorem scaledPoint_centre (p : Canon.TopologicalSimplex a.len × unitInterval) :
    scaledPoint ((0 : Fin 2 → ℝ), p) = (0, p.1) :=
  Prod.ext (smul_zero _) rfl

/-- The times of the moving patch at the centre are those of the centre. -/
theorem IsExtremum.contractTimes_centre (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    (p : Canon.TopologicalSimplex a.len × unitInterval) :
    contractTimes σ ρ ((0 : Fin 2 → ℝ), p) = (centre σ p.1).2 := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show (coordPoint σ (scaledPoint (0, p))).2 0 = _
    rw [scaledPoint_centre, hσ.coordPoint_zero]
  · show (centre σ p.1).2 1 + contractHeight σ ρ (0, p) = _
    rw [(AllowsMargin.contractHeight_zero hσ hρ ρ.continuous p).1, add_zero]

/-- The centre is in the moving patch. -/
theorem IsExtremum.mem_contractDomain_centre (hσ : IsExtremum σ ε) (hε : ε = 1 ∨ ε = -1)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    (p : Canon.TopologicalSimplex a.len × unitInterval) :
    ((0 : Fin 2 → ℝ), p) ∈ contractDomain σ ε ρ := by
  show ε * contractHeight σ ρ (0, p) < heightBound σ ε ρ p.1
  rw [(AllowsMargin.contractHeight_zero hσ hρ ρ.continuous p).1, mul_zero]
  exact mul_pos (pow_pos (hρ _).1 3) (hσ.outerWidth_pos hε _)

/-- The last time of the moving patch over a simplex of parameters is smooth along fibres. -/
theorem IsExtremum.isSmoothAlongFibres_contractTime (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval)) :
    IsSmoothAlongFibres (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦
      contractTimes σ ρ (q.1, g q.2) 1) univ := by
  have hZ : IsSmoothAlongFibres
      (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦ contractHeight σ ρ (q.1, g q.2))
      univ :=
    ((AllowsMargin.isSmoothAlongFibres_contractHeight hσ hρ ρ.continuous).pullback
      g.continuous).mono fun _ _ ↦ trivial
  exact IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × ℝ ↦ z.1 + z.2)
    (contDiff_fst.add contDiff_snd)
    ((IsSmoothAlongFibres.of_contDiff_param (g := fun z : (Fin 2 → ℝ) × ℝ ↦ z.2) contDiff_snd
      (((continuous_apply 1).comp hσ.continuous_centre.snd).comp g.continuous.fst) univ).prodMk
      hZ) isOpen_univ

/-- Its second derivative is that of the height. -/
theorem fibreDeriv_fibreDeriv_contractTime {ρ : C(Canon.TopologicalSimplex a.len, ℝ)}
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval))
    (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len) :
    fibreDeriv (fibreDeriv fun q ↦ contractTimes σ ρ (q.1, g q.2) 1) q =
      fibreDeriv (fibreDeriv (contractHeight σ ρ)) (q.1, g q.2) := by
  show fderiv ℝ (fderiv ℝ fun w ↦
    (centre σ (g q.2).1).2 1 + contractHeight σ ρ (w, g q.2)) q.1 = _
  rw [show (fderiv ℝ fun w ↦ (centre σ (g q.2).1).2 1 + contractHeight σ ρ (w, g q.2)) =
    fderiv ℝ fun w ↦ contractHeight σ ρ (w, g q.2) from funext fun _ ↦ fderiv_const_add _]
  rfl

/-- It is critical at the centre, with the second derivative of the time of the family. -/
theorem IsExtremum.fibreDeriv_contractTime_centre (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval))
    (s : Canon.TopologicalSimplex b.len) :
    fibreDeriv (fun q ↦ contractTimes σ ρ (q.1, g q.2) 1) (0, s) = 0 ∧
      fibreDeriv (fibreDeriv fun q ↦ contractTimes σ ρ (q.1, g q.2) 1) (0, s) =
        fibreDeriv (fibreDeriv (timeAt σ)) (0, (g s).1) := by
  refine ⟨?_, ?_⟩
  · show fderiv ℝ (fun w ↦ (centre σ (g s).1).2 1 + contractHeight σ ρ (w, g s)) 0 = 0
    rw [fderiv_const_add]
    exact (AllowsMargin.contractHeight_zero hσ hρ ρ.continuous (g s)).2
  · obtain ⟨hsm, -, hz⟩ := AllowsMargin.heightAt_facts hσ hρ ρ.continuous
    refine (fibreDeriv_fibreDeriv_contractTime g (0, s)).trans ?_
    show fibreDeriv (fibreDeriv (zoom (heightAt σ ρ))) (0, (g s).1, shrinkRate (g s).2) = _
    rw [DimensionTwo.fibreDeriv_fibreDeriv_zoom_origin hsm (hz _).2]
    exact (hσ.isCriticalFamily_timeAt.scaleExtension_zero hρ _).2.2

/-- At the start the scaled point is the point. -/
theorem scaledPoint_start (u : Fin 2 → ℝ) (s : Canon.TopologicalSimplex a.len) :
    scaledPoint (u, (s, (0 : unitInterval))) = (u, s) :=
  Prod.ext (by simp [shrinkRate_ends.1]) rfl

/-- A disc point is in the moving patch at the start. -/
theorem IsExtremum.mem_contractDomain_start (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    {u : Fin 2 → ℝ} {s : Canon.TopologicalSimplex a.len} (hu : (u, s) ∈ discDomain σ ε ρ) :
    (u, (s, (0 : unitInterval))) ∈ contractDomain σ ε ρ := by
  obtain ⟨hsm, -, h0⟩ := AllowsMargin.heightAt_facts hσ hρ ρ.continuous
  have e := DimensionTwo.sq_mul_zoom hsm (h0 s).2 u 1
  rw [(h0 s).1, one_pow, one_mul, one_smul, sub_zero] at e
  show ε * zoom (heightAt σ ρ) (u, s, shrinkRate 0) < _
  rw [shrinkRate_ends.1, e]
  exact hu

/-- At the start the moving patch is the coordinates of the disc. -/
theorem IsExtremum.point_contractPatches_start (hσ : IsExtremum σ ε)
    {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
    {u : Fin 2 → ℝ} {s : Canon.TopologicalSimplex a.len}
    (hu : (u, (s, (0 : unitInterval))) ∈ contractDomain σ ε ρ) :
    (u, s) ∈ discDomain σ ε ρ ∧
      ∀ i, (contractPatches σ ε ρ β).point i (u, (s, 0)) = coordPoint σ (u, s) := by
  have hm := hσ.scaledPoint_mem hρ hu
  rw [scaledPoint_start] at hm
  refine ⟨hm, fun i ↦ ?_⟩
  have hmem := (hσ.coordPoint_spec (hσ.discDomain_spec hρ ρ.continuous hm).2.1).1
  rcases hσ.contractParam_cases hρ hu with ⟨hr, -⟩ | ⟨-, e⟩
  · exact absurd shrinkRate_ends.1 hr
  show inclLinear 2 (coordBound σ + 2) ((contractPatches σ ε ρ β).param i (u, (s, 0))) = _
  rw [show (contractPatches σ ε ρ β).param i (u, (s, 0)) = _ from e]
  show inclLinear 2 (coordBound σ + 2) (moveCoords (coordBound σ) (firstHalf 0 : ℝ)
    (projLinear 2 (coordBound σ) (coordPoint σ (u, s))).1, _) = _
  rw [shrinkRate_ends.2.2.1,
    inclLinear_moveCoords 0 (fun j hj ↦ apply_eq_zero_of_le σ hmem hj)]
  exact Prod.ext (funext fun j ↦ by simp) rfl

namespace IsExtremumAt

variable {ρ : C(Canon.TopologicalSimplex a.len, ℝ)} (h : IsExtremumAt ε C β θ σ)
  (hε : ε = 1 ∨ ε = -1) (hθ : ∀ i, θ i 0 = 0 ∧ θ i (Fin.last _) = 1)
  (hρ : ∀ s, AllowsMargin σ ε s (ρ s))

/-- The quadratic model of the second derivative at the centres in the squeezed intervals. -/
def contractModel : QuadraticData (Canon.TopologicalSimplex a.len) k where
  grid := (h.isExtremum.contractGrid hρ).comap
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))
  centre := ⟨fun s ↦ (centre σ s).2, h.isExtremum.continuous_centre.snd⟩
  form := ⟨centreForm σ, h.isExtremum.continuous_centreForm⟩
  tilt := ContinuousMap.const _ 0
  label := ⟨fun s ↦ (centreValue σ s).2, h.isExtremum.continuous_centreValue.snd⟩

/-- The model has no tilt. -/
theorem contractModel_tilt (s : Canon.TopologicalSimplex a.len) :
    (h.contractModel hρ).tilt s = 0 :=
  rfl

include hε hθ in
/-- The model is admissible in the class of the family. -/
theorem isAdmissible_contractModel : (h.contractModel hρ).IsAdmissible ε C θ := by
  refine QuadraticData.IsAdmissible.of_tilt_eq_zero (fun _ ↦ rfl) (fun s w hw ↦ ?_) hθ
    (fun s r j ↦ (h.contractGrid_slot hρ (s, 0) r j).1)
    (fun s r j ↦ (h.contractGrid_slot hρ (s, 0) r j).2) fun s ↦ h.normalValues_mem hε hρ s
  show 0 < ε * (centreForm σ s w w)
  have := h.isExtremum.isCriticalFamily_timeAt.definite s w hw
  simp only [centreForm, smul_apply, smul_eq_mul]
  linarith

/-- The families of the moving patch. -/
def contracted (g : C(Canon.TopologicalSimplex b.len,
    Canon.TopologicalSimplex a.len × unitInterval)) :
    StructuredFamily (fieldStructure labelType) m k b :=
  (h.isExtremum.isPlaced_contractPatches hρ hε β).labelled (tag := contractTag σ)
    (h.isExtremum.continuousOn_contractTag hρ hε) g

/-- They are natural in the simplex of parameters. -/
theorem contracted_comp {e : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len × unitInterval))
    (f : e ⟶ b) : h.contracted hε hρ (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.contracted hε hρ g).reindex some (fun _ ↦ OrderHom.id) f :=
  (h.isExtremum.isPlaced_contractPatches hρ hε β).labelled_comp_map
    (h.isExtremum.continuousOn_contractTag hρ hε) g f

/-- The frame and the label of the moving patch at the centre. -/
theorem value_contracted_centre (g : C(Canon.TopologicalSimplex b.len,
    Canon.TopologicalSimplex a.len × unitInterval)) (p : (h.contracted hε hρ g).family.total)
    (he : p.1.1 = inclLinear 2 (contractPatches σ ε ρ β).coords
      ((contractPatches σ ε ρ β).param (0 : Fin 1) (0, g p.1.2))) :
    (∀ j, inclLinear 2 (contractPatches σ ε ρ β).coords (fibreDeriv
        (fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len ↦
          (contractPatches σ ε ρ β).param (0 : Fin 1) (q.1, g q.2))
        (0, p.1.2) (Pi.single j 1)) = (value (h.contracted hε hρ g) p).1 j) ∧
      (value (h.contracted hε hρ g) p).2 = (centreValue σ (g p.1.2).1).2 := by
  have hσ := h.isExtremum
  rw [show value (h.contracted hε hρ g) p = _ from
    (hσ.isPlaced_contractPatches hρ hε β).value_labelled (hσ.continuousOn_contractTag hρ hε) g p
      (i := (0 : Fin 1)) (hσ.mem_contractDomain_centre hε hρ (g p.1.2)) he.symm]
  refine ⟨fun j ↦ ?_, ?_⟩
  · show _ = inclLinear 2 _ ((contractPatches σ ε ρ β).deriv (0 : Fin 1) (0, g p.1.2)
      (coordinateFrame σ (coordParam σ) (scaledPoint (0, g p.1.2)) j))
    rw [scaledPoint_centre, (hσ.frame_zero hε hρ _ j).2]
    rfl
  · show (coordinateValue σ (coordParam σ) (scaledPoint (0, g p.1.2))).2 = _
    rw [scaledPoint_centre, hσ.coordinateValue_zero hε hρ]

/-- **The class of the families of the moving patch.** -/
theorem isExtremumAt_contracted (g : C(Canon.TopologicalSimplex b.len,
    Canon.TopologicalSimplex a.len × unitInterval)) :
    IsExtremumAt ε C β θ (h.contracted hε hρ g) := by
  have hσ := h.isExtremum
  set A := contractPatches σ ε ρ β
  set φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len →
    (Fin A.coords → ℝ) × (Fin 2 → ℝ) := fun q ↦ A.param 0 (q.1, g q.2)
  set F : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len → ℝ :=
    fun q ↦ contractTimes σ ρ (q.1, g q.2) 1
  set dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex b.len) := {q | (q.1, g q.2) ∈ A.dom 0}
  have hφ : IsPatchOf (h.contracted hε hρ g).family.total univ dom φ :=
    (hσ.isPlaced_contractPatches hρ hε β).isPatchOf_labelled (tag := contractTag σ)
      (hσ.continuousOn_contractTag hρ hε) g (0 : Fin 1)
      fun j ↦ Subsingleton.elim (α := Fin 1) _ _
  have hF : IsSmoothAlongFibres F univ := hσ.isSmoothAlongFibres_contractTime hρ g
  have hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v := fun q v hv ↦ by
    rw [fibreDeriv_fibreDeriv_contractTime g q]
    exact AllowsMargin.contractHeight_definite hσ hρ ρ.continuous _ hv
  have ht : ∀ q ∈ dom, (φ q).2 1 = F q := fun _ _ ↦ rfl
  have h0 : ∀ s, ((0 : Fin 2 → ℝ), s) ∈ dom := fun s ↦ hσ.mem_contractDomain_centre hε hρ (g s)
  have hF0 := fun s ↦ hσ.fibreDeriv_contractTime_centre hρ g s
  have hce : ∀ s, IsCentre (h.contracted hε hρ g) (inclLinear 2 A.coords (φ (0, s))) s :=
    fun s ↦ (isCentre_iff hφ hF ht (h0 s)).2 (hF0 s).1
  have hform : IsExtremum (h.contracted hε hρ g) ε :=
    ⟨⟨_, dom, φ, F, hφ, hF, hsign, ht⟩, fun s ↦ ⟨_, hce s⟩⟩
  refine ⟨hform, fun p c hc hcrit ↦ ?_, fun s ↦ ?_, fun s r ↦ ?_⟩
  · have he : p.1.1 = inclLinear 2 A.coords (φ (0, p.1.2)) :=
      (hform.eq_centre ⟨p.2, fun hs ↦
        (Slices.forall_frameChart_iff_surjects (h.contracted hε hρ g) p).2 hs c hc hcrit⟩).trans
        (hform.eq_centre (hce p.1.2)).symm
    have hpe : inclPoint A.coords (φ (0, p.1.2), p.1.2) = p.1 := by
      rw [inclPoint_eq]
      exact Prod.ext he.symm rfl
    obtain ⟨hframe, hlab⟩ := h.value_contracted_centre hε hρ g p he
    have hv := hφ.normalValues_criticalData (q := ((0 : Fin 2 → ℝ), p.1.2)) (h0 _)
      (G := fun w ↦ F (w, p.1.2)) (Eventually.of_forall fun _ ↦ rfl)
      ((hF.1 ((0 : Fin 2 → ℝ), p.1.2) trivial).of_le (WithTop.coe_le_coe.2 le_top))
      (hF0 _).1 (p := p) hpe hframe hc hcrit
    show ((criticalData c _).normalLabel, (criticalData c _).label.2) ∈ C
    rw [hv, hlab, show fderiv ℝ (fderiv ℝ fun w ↦ F (w, p.1.2)) 0 =
      fibreDeriv (fibreDeriv (timeAt σ)) (0, (g p.1.2).1) from (hF0 _).2]
    exact h.normalValues_mem hε hρ (g p.1.2).1
  · rw [← hform.eq_centre (hce s)]
    exact (A.mem_piece_iff g (fun i ↦ A.label i = β) _).2 ⟨0, 0, rfl, h0 s, rfl⟩
  · rw [← hform.eq_centre (hce s)]
    show slot ((hσ.contractGrid hρ).grid g r) (contractTimes σ ρ (0, g s) r) s = θ r
    rw [hσ.contractTimes_centre hρ]
    refine OrderHom.ext _ _ (funext fun j ↦ ?_)
    rcases Fin.exists_fin_two.1 ⟨θ r j, rfl⟩ with e | e <;> rw [e]
    · rw [slot_eq_zero_iff]
      exact (((hσ.contractGrid hρ).lo_lt_hi r j _).trans
        ((h.contractGrid_slot hρ (g s) r j).1 e)).le
    · rw [slot_eq_one_iff]
      exact (h.contractGrid_slot hρ (g s) r j).2 e

/-- **At the start the family of the moving patch is the squeezed family.** -/
theorem contracted_zero :
    h.contracted hε hρ ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      regrid (h.isRegridding_squeeze (cubeRate ρ) (cubeRate_mem hρ) (b := a)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))) := by
  have hσ := h.isExtremum
  set g₀ : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex a.len × unitInterval) :=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)
  have hp := hσ.isPlaced_contractPatches hρ hε β
  have hreg := h.isRegridding_squeeze (cubeRate ρ) (cubeRate_mem hρ) (b := a)
    ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))
  set A := contractPatches σ ε ρ β
  have hW := hσ.isPatchOf_discRegion hρ hε
  symm
  refine hp.eq_labelled (hσ.continuousOn_contractTag hρ hε) g₀ rfl
    (fun γ ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_
  · obtain ⟨e, s⟩ := p
    refine Iff.trans ?_ (A.mem_piece_iff g₀ _ _).symm
    constructor
    · rintro ⟨hbox, hp'⟩
      have htot : (e, s) ∈ σ.family.total := σ.family.mem_total_of_mem_part hp'
      have hb := hbox 1
      obtain rfl : γ = β := ((hσ.mem_part_iff (h.mem_part s) γ e).1 hp').2
      have hb' : e.2 1 ∈ Ioo ((hσ.contractGrid hρ).lo 1 0 (g₀ s))
          ((hσ.contractGrid hρ).hi 1 (Fin.last _) (g₀ s)) := hb
      rw [(hσ.contractGrid_one hρ 0 (g₀ s)).1,
        (hσ.contractGrid_one hρ (Fin.last _) (g₀ s)).2] at hb'
      have hz := (height_lt_iff hε rfl (pow_pos (hρ s).1 3) (hσ.centreTime_mem 1 s)
        (hσ.height_nonneg htot)).1 (by rw [add_sub_cancel]; exact hb')
      obtain ⟨y, hy, rfl⟩ := hσ.exists_coords_of_height hρ ρ.continuous hε htot hz
      have hyd : (y, g₀ s) ∈ A.dom 0 := hσ.mem_contractDomain_start hρ hy
      exact ⟨0, y, rfl, hyd, (hσ.point_contractPatches_start hρ hyd).2 0⟩
    · rintro ⟨i, u, hi, hu, he⟩
      obtain rfl : β = γ := hi
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain ⟨hm, he'⟩ := hσ.point_contractPatches_start (β := β) hρ hu
      obtain ⟨-, hc, -⟩ := hσ.discDomain_spec hρ ρ.continuous hm
      have heq : e = coordPoint σ (u, s) := he.symm.trans (he' 0)
      refine ⟨?_, ?_⟩
      · have hbox : A.time 0 (u, g₀ s) ∈ (hσ.contractGrid hρ).span (g₀ s) :=
          hp.mem_span (i := 0) (q := (u, g₀ s)) hu
        rw [show A.time 0 (u, g₀ s) = e.2 from congrArg Prod.snd he] at hbox
        exact hbox
      · rw [heq]
        exact (hσ.mem_part_iff (h.mem_part s) β _).2 ⟨(hσ.coordPoint_spec hc).1, rfl⟩
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨hm, hall⟩ := hσ.point_contractPatches_start (β := β) (u := u) (s := p.1.2) hρ hu
    have he' : A.point (0 : Fin 1) (u, g₀ p.1.2) = coordPoint σ (u, p.1.2) := hall 0
    have hval : value (regrid hreg) p = value σ ⟨_, (hW.mem_inter hm).2⟩ := by
      show value σ ⟨(p.1.1, p.1.2), _⟩ = _
      refine congrArg (value σ) (Subtype.ext ?_)
      show ((p.1.1, p.1.2) : Point 2 a.len) =
        inclPoint (coordBound σ) (coordParam σ (u, p.1.2), p.1.2)
      rw [inclPoint_eq, inclLinear_projLinear_coordBound
        (hσ.coordPoint_spec (hσ.discDomain_spec hρ ρ.continuous hm).2.1).1, ← he', he]
    rw [hval]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · rw [← hW.fibreDeriv_frame hm j]
      show _ = inclLinear 2 A.coords
        (A.deriv 0 (u, g₀ p.1.2) (coordinateFrame σ (coordParam σ) (scaledPoint (u, g₀ p.1.2)) j))
      rw [show scaledPoint (u, g₀ p.1.2) = (u, p.1.2) from scaledPoint_start u _]
      refine (Patches.deriv_congr (B := A) (j := (0 : Fin 1))
        (A := coordinatePatches σ β (discDomain σ ε ρ) (coordParam σ)) (i := (0 : Fin 1))
        (p := p.1.2) hm hW.isOpen hW.smooth (hp.smooth 0) hu (fun x hx ↦ ?_) _).symm
      have hxd : (x, g₀ p.1.2) ∈ A.dom 0 := hσ.mem_contractDomain_start hρ hx
      rw [show A.point 0 (x, g₀ p.1.2) = _ from
        (hσ.point_contractPatches_start hρ hxd).2 0]
      exact (inclLinear_projLinear_coordBound
        (hσ.coordPoint_spec (hσ.discDomain_spec hρ ρ.continuous hx).2.1).1).symm
    · show _ = (coordinateValue σ (coordParam σ) (scaledPoint (u, g₀ p.1.2))).2
      rw [show scaledPoint (u, g₀ p.1.2) = (u, p.1.2) from scaledPoint_start u _,
        hW.coordinateValue_eq hm]

include hθ in
/-- **At the end it is the model.** -/
theorem contracted_one :
    h.contracted hε hρ ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (h.isAdmissible_contractModel hε hθ hρ).labelled β (ContinuousMap.id _) := by
  have hσ := h.isExtremum
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  set g₁ : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex a.len × unitInterval) :=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)
  have hp := hσ.isPlaced_contractPatches hρ hε β
  have hM := (h.isAdmissible_contractModel hε hθ hρ).isPlaced β
  set X := h.contractModel hρ
  obtain ⟨hsm, -, h0⟩ := AllowsMargin.heightAt_facts hσ hρ ρ.continuous
  have hsc : ∀ u s, scaledPoint (u, g₁ s) = (0, s) := fun u s ↦
    Prod.ext (by simp [g₁, shrinkRate_ends.2.1]) rfl
  have htimes : ∀ u s, contractTimes σ ρ (u, g₁ s) = X.times (u, s) := fun u s ↦ by
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show (coordPoint σ (scaledPoint (u, g₁ s))).2 0 = (centre σ s).2 0 + 0 * u 0
      rw [hsc, hσ.coordPoint_zero, zero_mul, add_zero]
    · show (centre σ s).2 1 + zoom (heightAt σ ρ) (u, s, shrinkRate 1) =
        (centre σ s).2 1 + centreForm σ s u u
      rw [shrinkRate_ends.2.1, DimensionTwo.zoom_zero, centreForm,
        show fibreDeriv (fibreDeriv (heightAt σ ρ)) (0, s) = _ from
          (hσ.isCriticalFamily_timeAt.scaleExtension_zero hρ s).2.2]
      rfl
  have hpoint : ∀ u s, (X.patches β).point 0 (u, s) =
      (contractPatches σ ε ρ β).point 0 (u, g₁ s) := fun u s ↦ by
    show inclLinear 2 2 (u, X.times (u, s)) =
      inclLinear 2 (coordBound σ + 2) (contractPosition σ (u, g₁ s), _)
    rw [show contractPosition σ (u, g₁ s) = Patches.padCoords 2 (coordBound σ + 2) u by
      simp [contractPosition, g₁, shrinkRate_ends.2.1], htimes]
    exact (Patches.inclLinear_padCoords (Nat.le_add_left _ _) _ _).symm
  refine hp.labelled_congr_point (hσ.continuousOn_contractTag hρ hε) g₁ hM (X.continuousOn_tag β)
    _ (Equiv.refl _) (fun _ ↦ rfl) (fun i u s ↦ ?_) rfl (fun i u s _ ↦ ?_) (fun i u s _ ↦ ?_)
    fun i u s _ ↦ ?_
  · have hbox : (u, g₁ s) ∈ contractDomain σ ε ρ ↔
        contractTimes σ ρ (u, g₁ s) ∈ (hσ.contractGrid hρ).span (g₁ s) := by
      refine ⟨fun hq ↦ hp.mem_span (i := 0) (q := (u, g₁ s)) hq, fun hq ↦ ?_⟩
      have h1 := hq 1
      rw [(hσ.contractGrid_one hρ 0 (g₁ s)).1,
        (hσ.contractGrid_one hρ (Fin.last _) (g₁ s)).2] at h1
      refine (height_lt_iff hε rfl (pow_pos (hρ s).1 3) (hσ.centreTime_mem 1 s) ?_).1 h1
      rcases eq_or_ne u 0 with rfl | hne
      · show 0 ≤ ε * contractHeight σ ρ (0, g₁ s)
        rw [(AllowsMargin.contractHeight_zero hσ hρ ρ.continuous _).1, mul_zero]
      · exact (AllowsMargin.contractHeight_pos hσ hρ ρ.continuous (q := (u, g₁ s)) hne).le
    show X.times (u, s) ∈ (hσ.contractGrid hρ).span (s, 0) ↔ (u, g₁ s) ∈ contractDomain σ ε ρ
    rw [hbox, htimes]
    exact Iff.rfl
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hpoint u s
  · funext j
    show Pi.single j 1 = coordinateFrame σ (coordParam σ) (scaledPoint (u, g₁ s)) j
    rw [hsc, (hσ.frame_zero hε hρ s j).2]
  · show (centreValue σ s).2 = (coordinateValue σ (coordParam σ) (scaledPoint (u, g₁ s))).2
    rw [hsc, hσ.coordinateValue_zero hε hρ]

end IsExtremumAt

section Face

variable {d : Local.Index 2} {ε : ℝ} {C : Set (ℝ × ℝ)}
  {β : Fin (Bridge.toCanonGamma.obj d.1).card} {θ : ∀ i, Fin ((d.2.unop i).len + 1) →o Fin 2}
  {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (x : (extremumPart ε C d β θ : SSet.{0}).obj L)
  {ρ : C(Canon.TopologicalSimplex L.unop.len, ℝ)}

/-- The values of a face are those of the simplex. -/
theorem value_memberOf_map {p : Point 2 L'.unop.len}
    (hp : p ∈ (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)).family.total)
    {q : Point 2 L.unop.len} (hq : q ∈ (memberOf x).family.total)
    (he : (p.1, Canon.TopologicalSimplex.map f.unop p.2) = q) :
    value (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ⟨p, hp⟩ =
      value (memberOf x) ⟨q, hq⟩ := by
  refine Eq.trans ?_ (congrArg (value (memberOf x)) (Subtype.ext (a1 := ⟨_, he ▸ hq⟩) he))
  rfl

/-- The frames and labels at the centres of a face are those of the simplex. -/
theorem centreValue_memberOf_map (s : Canon.TopologicalSimplex L'.unop.len) :
    centreValue (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) s =
      centreValue (memberOf x) (Canon.TopologicalSimplex.map f.unop s) := by
  have h' := (((extremumPart ε C d β θ : SSet.{0}).map f x).2.isExtremum.isCentre_centre s).1
  have h := (x.2.isExtremum.isCentre_centre (Canon.TopologicalSimplex.map f.unop s)).1
  rw [centreValue_eq _ h', centreValue_eq _ h]
  exact value_memberOf_map f x h' h (Prod.ext (memberOf_map f x s).1 rfl)

/-- The model of a face is that of the simplex. -/
theorem IsExtremumAt.sameAt_contractModel (hρ : ∀ s, AllowsMargin (memberOf x) ε s (ρ s))
    (hρ' : ∀ s, AllowsMargin (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε s
      ((ρ.comp (Canon.TopologicalSimplex.map f.unop)) s))
    (s : Canon.TopologicalSimplex L'.unop.len) :
    ((((extremumPart ε C d β θ : SSet.{0}).map f x).2).contractModel hρ').SameAt s
      (x.2.contractModel hρ) (Canon.TopologicalSimplex.map f.unop s) := by
  set x' := (extremumPart ε C d β θ : SSet.{0}).map f x
  obtain ⟨hc, -⟩ := memberOf_map f x s
  refine ⟨fun r j ↦ ?_, fun r j ↦ ?_, congrArg Prod.snd hc, ?_, rfl,
    congrArg Prod.snd (centreValue_memberOf_map f x s)⟩
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exact (x'.2.isExtremum.contractGrid_zero hρ' j (s, 0)).1.trans
        (x.2.isExtremum.contractGrid_zero hρ j (Canon.TopologicalSimplex.map f.unop s, 0)).1.symm
    · refine (x'.2.isExtremum.contractGrid_one hρ' j (s, 0)).1.trans (Eq.trans ?_
        (x.2.isExtremum.contractGrid_one hρ j (Canon.TopologicalSimplex.map f.unop s, 0)).1.symm)
      rw [hc]
      rfl
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exact (x'.2.isExtremum.contractGrid_zero hρ' j (s, 0)).2.trans
        (x.2.isExtremum.contractGrid_zero hρ j (Canon.TopologicalSimplex.map f.unop s, 0)).2.symm
    · refine (x'.2.isExtremum.contractGrid_one hρ' j (s, 0)).2.trans (Eq.trans ?_
        (x.2.isExtremum.contractGrid_one hρ j (Canon.TopologicalSimplex.map f.unop s, 0)).2.symm)
      rw [hc]
      rfl
  · show centreForm _ s = centreForm _ _
    exact congrArg (fun φ ↦ (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ φ) (0 : Fin 2 → ℝ))
      (funext fun y ↦ timeAt_memberOf_map f x s y)

/-- The height of a face is that of the simplex. -/
theorem heightAt_map (y : Fin 2 → ℝ) (s : Canon.TopologicalSimplex L'.unop.len) :
    heightAt (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x))
      (ρ.comp (Canon.TopologicalSimplex.map f.unop)) (y, s) =
      heightAt (memberOf x) ρ (y, Canon.TopologicalSimplex.map f.unop s) :=
  scaleExtension_congr (ρ := ρ) (ρ' := ρ.comp (Canon.TopologicalSimplex.map f.unop))
    (timeAt_memberOf_map f x s) rfl y

/-- The moving height of a face is that of the simplex. -/
theorem contractHeight_map (y : Fin 2 → ℝ) (s : Canon.TopologicalSimplex L'.unop.len)
    (t : unitInterval) :
    contractHeight (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x))
      (ρ.comp (Canon.TopologicalSimplex.map f.unop)) (y, s, t) =
      contractHeight (memberOf x) ρ (y, Canon.TopologicalSimplex.map f.unop s, t) := by
  have hH : ∀ z, fibreDeriv (fibreDeriv (heightAt
      (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x))
      (ρ.comp (Canon.TopologicalSimplex.map f.unop)))) (z, s) = fibreDeriv (fibreDeriv
        (heightAt (memberOf x) ρ)) (z, Canon.TopologicalSimplex.map f.unop s) := fun z ↦
    congrArg (fun φ ↦ fderiv ℝ (fderiv ℝ φ) z) (funext fun w ↦ heightAt_map f x w s)
  simp only [contractHeight, zoom, hH]

/-- The moving times of a face are those of the simplex. -/
theorem contractTimes_map (y : Fin 2 → ℝ)
    (p : Canon.TopologicalSimplex L'.unop.len × unitInterval) :
    contractTimes (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x))
      (ρ.comp (Canon.TopologicalSimplex.map f.unop)) (y, p) =
      contractTimes (memberOf x) ρ (y, Canon.TopologicalSimplex.map f.unop p.1, p.2) := by
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · show (coordPoint _ (shrinkRate p.2 • y, p.1)).2 0 = _
    rw [(memberOf_map f x p.1).2.1]
    rfl
  · show (centre _ p.1).2 1 + contractHeight _ _ (y, p.1, p.2) = _
    rw [(memberOf_map f x p.1).1, contractHeight_map]
    rfl

/-- The disc of a face is that of the simplex. -/
theorem mem_discDomain_map (y : Fin 2 → ℝ) (s : Canon.TopologicalSimplex L'.unop.len) :
    (y, s) ∈ discDomain (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε
        (ρ.comp (Canon.TopologicalSimplex.map f.unop)) ↔
      (y, Canon.TopologicalSimplex.map f.unop s) ∈ discDomain (memberOf x) ε ρ := by
  show ε * heightAt _ _ (y, s) < ρ (Canon.TopologicalSimplex.map f.unop s) ^ 3 * outerWidth _ ε s
    ↔ _
  rw [heightAt_map, (memberOf_map f x s).2.2.2]
  exact Iff.rfl

/-- The frames and labels in the coordinates of a face are those of the simplex. -/
theorem coordinateFrame_map (hε : ε = 1 ∨ ε = -1)
    (hρ : ∀ s, AllowsMargin (memberOf x) ε s (ρ s))
    (hρ' : ∀ s, AllowsMargin (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε s
      ((ρ.comp (Canon.TopologicalSimplex.map f.unop)) s))
    {y : Fin 2 → ℝ} {s : Canon.TopologicalSimplex L'.unop.len}
    (hy : (y, s) ∈ discDomain (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε
      (ρ.comp (Canon.TopologicalSimplex.map f.unop))) (j : Fin 2) :
    let σ' := memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)
    let σ := memberOf x
    let u := Canon.TopologicalSimplex.map f.unop
    coordinateFrame σ' (coordParam σ') (y, s) j = coordinateFrame σ (coordParam σ) (y, u s) j ∧
      coordinateTag σ' (coordParam σ') 0 (y, s) = coordinateTag σ (coordParam σ) 0 (y, u s) := by
  intro σ' σ u
  set ρ' := ρ.comp u
  have hσ := x.2.isExtremum
  have hσ' := ((extremumPart ε C d β θ : SSet.{0}).map f x).2.isExtremum
  have hW := hσ.isPatchOf_discRegion hρ hε
  have hW' := hσ'.isPatchOf_discRegion hρ' hε
  have hy' := (mem_discDomain_map f x y s).1 hy
  have hpt : ∀ w, (w, s) ∈ discDomain σ' ε ρ' →
      inclLinear 2 _ (coordParam σ' (w, s)) = inclLinear 2 _ (coordParam σ (w, u s)) :=
    fun w hw ↦ by
      rw [inclLinear_projLinear_coordBound (hσ'.coordPoint_spec
          (hσ'.discDomain_spec hρ' ρ'.continuous hw).2.1).1,
        inclLinear_projLinear_coordBound (hσ.coordPoint_spec
          (hσ.discDomain_spec hρ ρ.continuous ((mem_discDomain_map f x w s).1 hw)).2.1).1]
      exact (memberOf_map f _ s).2.1 w
  have hv : value σ' ⟨_, (hW'.mem_inter hy).2⟩ = value σ ⟨_, (hW.mem_inter hy').2⟩ :=
    value_memberOf_map f x _ _ (by simp only [inclPoint_eq]; exact Prod.ext (hpt y hy) rfl)
  refine ⟨?_, ?_⟩
  · have hd := Patches.deriv_congr
      (A := coordinatePatches σ' β (discDomain σ' ε ρ') (coordParam σ')) (i := (0 : Fin 1))
      (B := coordinatePatches σ β (discDomain σ ε ρ) (coordParam σ)) (j := (0 : Fin 1))
      (p := s) (q := u s) hy hW'.isOpen hW'.smooth hW.smooth hy'
      (fun w hw ↦ (hpt w hw).symm) (coordinateFrame σ (coordParam σ) (y, u s) j)
    refine hW'.injective_fibreDeriv _ hy
      (LeftInverse.injective (projLinear_inclLinear (n := 2) (N := coordBound σ')) ?_)
    rw [hW'.fibreDeriv_frame hy j, hv, ← hW.fibreDeriv_frame hy' j]
    exact hd
  · show (coordinateValue σ' (coordParam σ') (y, s)).2 =
      (coordinateValue σ (coordParam σ) (y, u s)).2
    rw [hW'.coordinateValue_eq hy, hW.coordinateValue_eq hy', hv]

/-- **The families of a face are those of the simplex.** -/
theorem IsExtremumAt.contracted_map {hε : ε = 1 ∨ ε = -1}
    (hρ : ∀ s, AllowsMargin (memberOf x) ε s (ρ s))
    (hρ' : ∀ s, AllowsMargin (memberOf ((extremumPart ε C d β θ : SSet.{0}).map f x)) ε s
      ((ρ.comp (Canon.TopologicalSimplex.map f.unop)) s)) {b : SimplexCategory}
    (g : C(Canon.TopologicalSimplex b.len,
      Canon.TopologicalSimplex L'.unop.len × unitInterval)) :
    (((extremumPart ε C d β θ : SSet.{0}).map f x).2).contracted hε hρ' g =
      x.2.contracted hε hρ (((Canon.TopologicalSimplex.map f.unop).prodMap
        (ContinuousMap.id _)).comp g) := by
  set x' := (extremumPart ε C d β θ : SSet.{0}).map f x
  set σ := memberOf x
  set σ' := memberOf x'
  set u := Canon.TopologicalSimplex.map f.unop
  have hσ := x.2.isExtremum
  have hσ' := x'.2.isExtremum
  set ρ' := ρ.comp u
  have hp := hσ.isPlaced_contractPatches hρ hε β
  have hp' := hσ'.isPlaced_contractPatches hρ' hε β
  set g' := (u.prodMap (ContinuousMap.id unitInterval)).comp g
  have hpoint : ∀ (i : Fin 1) y s, (y, g s) ∈ contractDomain σ' ε ρ' →
      (y, g' s) ∈ contractDomain σ ε ρ →
      (contractPatches σ ε ρ β).point i (y, g' s) =
        (contractPatches σ' ε ρ' β).point i (y, g s) := fun i y s hy hy' ↦ by
    rw [hσ.point_contractPatches hρ hy', hσ'.point_contractPatches hρ' hy,
      contractTimes_map f x]
    show _ = shrinkRate (g s).2 •
      ((fun j ↦
        _ * (coordPoint σ' (shrinkRate (g s).2 • y, (g s).1)).1 j + _ * _, _) : Ambient 2) + _
    rw [(memberOf_map f x (g s).1).2.1]
    rfl
  have hdom : ∀ y p, (y, u p.1, p.2) ∈ contractDomain σ ε ρ ↔
      (y, p) ∈ contractDomain σ' ε ρ' := fun y p ↦ by
    show ε * contractHeight σ ρ (y, u p.1, p.2) < ρ (u p.1) ^ 3 * outerWidth σ ε (u p.1) ↔
      ε * contractHeight σ' ρ' (y, p.1, p.2) < ρ (u p.1) ^ 3 * outerWidth σ' ε p.1
    rw [contractHeight_map f x, (memberOf_map f x p.1).2.2.2]
  refine hp'.labelled_congr_point (hσ'.continuousOn_contractTag hρ' hε) g hp
    (hσ.continuousOn_contractTag hρ hε) g' (Equiv.refl _) (fun _ ↦ rfl)
    (fun i y s ↦ hdom y (g s)) (funext fun r ↦ ?_)
    (fun i y s hy ↦ hpoint i y s hy ((hdom y (g s)).2 hy)) (fun i y s hy ↦ ?_)
    fun i y s hy ↦ ?_
  · refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_) <;>
      rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · exact (hσ'.contractGrid_zero hρ' j (g s)).1.trans (hσ.contractGrid_zero hρ j (g' s)).1.symm
    · refine (hσ'.contractGrid_one hρ' j (g s)).1.trans
        (Eq.trans ?_ (hσ.contractGrid_one hρ j (g' s)).1.symm)
      rw [(memberOf_map f x (g s).1).1]
      rfl
    · exact (hσ'.contractGrid_zero hρ' j (g s)).2.trans (hσ.contractGrid_zero hρ j (g' s)).2.symm
    · refine (hσ'.contractGrid_one hρ' j (g s)).2.trans
        (Eq.trans ?_ (hσ.contractGrid_one hρ j (g' s)).2.symm)
      rw [(memberOf_map f x (g s).1).1]
      rfl
  · funext j
    show coordinateFrame σ (coordParam σ) (shrinkRate (g s).2 • y, u (g s).1) j = _
    exact (coordinateFrame_map f x hε hρ hρ' (hσ'.scaledPoint_mem hρ' hy) j).1.symm
  · exact (coordinateFrame_map f x hε hρ hρ' (hσ'.scaledPoint_mem hρ' hy) 0).2.symm

end Face

end CobordismLow.Sites
