/-
Sections glued from finitely many strips by cut-off transfers.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.Transfer
import Canon.Lemmas.FloerAnalysis.CR.FredholmCompression
import Canon.Lemmas.FloerAnalysis.GLUB.OrbitChart
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay

/-!
# Systems of transfers

A covered surface with cut-off functions `ψ` summing to one and plateaus `χ` gives, for every two
charts `k`, `i`, a transfer with the field `ψ k · χ i` times the change of frame.  The matrix of
these transfers is an idempotent on the families of sections of the strip, one for each chart, and
its range is the space of sections of the surface; the same holds in `L^p`.  All that the linear
theory uses of the surface is the identity of the fields behind the idempotency.

## Main definitions

* `BorderedFloer.Strips.Linear.combine`, `BorderedFloer.Strips.Linear.combineValue`: a matrix of
  transfers, on sections and on `L^p`.
* `BorderedFloer.Strips.Linear.GluingSystem`: a matrix whose fields satisfy the identity.
* `BorderedFloer.Strips.Linear.GluingSystem.sections`,
  `BorderedFloer.Strips.Linear.GluingSystem.values`: the
  two spaces.

## Main results

* `BorderedFloer.Strips.Linear.combine_comp_combine`,
  `BorderedFloer.Strips.Linear.combineValue_comp_combineValue`: products of matrices.
* `BorderedFloer.Strips.Linear.GluingSystem.completeSpace_sections`: completeness.
* `BorderedFloer.Strips.Linear.GluingSystem.exists_section_of_decay`: decaying
  families of class `C¹` are sections.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Linear

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Functions equal almost everywhere on the strip are so after the change of coordinates, on
the region. -/
theorem Transfer.ae_comp_of_mem_region (τ : Transfer d) {E : Type*} {f g : ℝ × ℝ → E}
    (h : f =ᵐ[volume.restrict strip] g) :
    ∀ᵐ x ∂volume.restrict strip, x ∈ τ.region → f (holoMap τ.map x) = g (holoMap τ.map x) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hcomp := ae_eq_comp_of_det_ne_zero (μ := volume)
    (τ' := fun x => planeMul (deriv τ.map (Complex.equivRealProdCLM.symm x)))
    τ.isOpen_region.measurableSet
    (fun x hx => (τ.hasFDerivAt_map hx).hasFDerivWithinAt) τ.injOn_region
    (fun x hx => interior_subset (τ.mapsTo_region hx))
    (fun x hx h0 => by have := τ.one_le_det hx; rw [h0] at this; norm_num at this) h
  rw [← Measure.restrict_restrict_of_subset τ.region_subset] at hcomp
  exact (ae_restrict_iff' τ.isOpen_region.measurableSet).1 hcomp

/-- Functions equal almost everywhere on the strip are so after a transfer. -/
theorem Transfer.ae_mult_comp (τ : Transfer d) {f g : ℝ × ℝ → Fin d → ℂ}
    (h : f =ᵐ[volume.restrict strip] g) :
    (fun x => τ.mult x (f (holoMap τ.map x))) =ᵐ[volume.restrict strip]
      fun x => τ.mult x (g (holoMap τ.map x)) := by
  filter_upwards [τ.ae_comp_of_mem_region h, ae_restrict_mem_interior] with x hx hxi
  by_cases hg : x ∈ tsupport τ.mult
  · exact congrArg (τ.mult x) (hx (τ.mem_region hxi hg))
  · simp [image_eq_zero_of_notMem_tsupport hg]

/-- A change of coordinates carries points of the strip under the support to points of the
strip. -/
theorem Transfer.holoMap_mem_strip (τ : Transfer d) {x : ℝ × ℝ} (hx : x ∈ strip)
    (hg : x ∈ tsupport τ.mult) : holoMap τ.map x ∈ strip := by
  refine ⟨?_, trivial⟩
  simpa [holoMap] using (τ.mem_closed_iff _ (τ.support_subset x ⟨hg, hx⟩)).2
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1)

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ]

/-- The operator of a matrix of transfers on families of sections. -/
def combine (r : κ → ι → Transfer d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ι → TR.StripSections d p) →L[ℝ] (κ → TR.StripSections d p) :=
  ContinuousLinearMap.pi fun k => ∑ i, (r k i).pullSection p ∘L ContinuousLinearMap.proj i

/-- The operator of a matrix of transfers on families of classes in `L^p`. -/
def combineValue (r : κ → ι → Transfer d) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) →L[ℝ]
      (κ → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
  ContinuousLinearMap.pi fun k => ∑ i, (r k i).pullValue p ∘L ContinuousLinearMap.proj i

omit [Fintype κ] in
/-- The values of the matrix on sections. -/
@[simp]
theorem combine_apply (r : κ → ι → Transfer d) (η : ι → TR.StripSections d p) (k : κ) :
    combine r p η k = ∑ i, (r k i).pullSection p (η i) := by
  simp [combine, sum_apply]

omit [Fintype κ] in
/-- The values of the matrix on classes. -/
@[simp]
theorem combineValue_apply (r : κ → ι → Transfer d)
    (η : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) (k : κ) :
    combineValue r p η k = ∑ i, (r k i).pullValue p (η i) := by
  simp [combineValue, sum_apply]

omit [Fintype κ] in
/-- The representatives of a combined family. -/
theorem rep_combine (hp : p ≠ ⊤) (r : κ → ι → Transfer d) (η : ι → TR.StripSections d p) (k : κ)
    {x : ℝ × ℝ} (hx : x ∈ strip) :
    CR.rep (combine r p η k) x =
      ∑ i, (r k i).mult x (CR.rep (η i) (holoMap (r k i).map x)) := by
  rw [combine_apply, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (r k i).rep_pullSection hp (η i) hx

omit [Fintype κ] in
/-- The values of a combined family of classes. -/
theorem coeFn_combineValue (hp : p ≠ ⊤) (r : κ → ι → Transfer d)
    (η : ι → Lp (Fin d → ℂ) p (volume.restrict strip)) (k : κ) :
    combineValue r p η k =ᵐ[volume.restrict strip]
      fun x => ∑ i, (r k i).mult x (η i (holoMap (r k i).map x)) := by
  rw [combineValue_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i => (r k i).pullValue p (η i),
    ae_all_iff.2 fun i => (r k i).coeFn_pullValue hp (η i)] with x hx hx'
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx' i

/-- The identity of fields behind the product `a · b = c` of matrices of transfers. -/
def IsProduct (a : μ → κ → Transfer d) (b : κ → ι → Transfer d) (c : μ → ι → Transfer d) : Prop :=
  ∀ m i, ∀ x ∈ strip, ∀ η : ℝ × ℝ → Fin d → ℂ,
    ∑ k, (a m k).mult x ((b k i).mult (holoMap (a m k).map x)
      (η (holoMap (b k i).map (holoMap (a m k).map x)))) =
      (c m i).mult x (η (holoMap (c m i).map x))

/-- **Products of matrices of transfers, on sections.** -/
theorem combine_comp_combine (hp2 : 2 < p) (hp : p ≠ ⊤) [Fintype μ] {a : μ → κ → Transfer d}
    {b : κ → ι → Transfer d} {c : μ → ι → Transfer d} (h : IsProduct a b c) :
    combine a p ∘L combine b p = combine c p := by
  refine ContinuousLinearMap.ext fun η => funext fun m => GLUB.eq_of_rep_eqOn hp2 hp fun x hx => ?_
  rw [ContinuousLinearMap.comp_apply, rep_combine hp _ _ _ hx, rep_combine hp _ _ _ hx]
  calc ∑ k, (a m k).mult x (CR.rep (combine b p η k) (holoMap (a m k).map x))
      = ∑ k, (a m k).mult x (∑ i, (b k i).mult (holoMap (a m k).map x)
          (CR.rep (η i) (holoMap (b k i).map (holoMap (a m k).map x)))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hg : x ∈ tsupport (a m k).mult
        · rw [rep_combine hp _ _ _ ((a m k).holoMap_mem_strip hx hg)]
        · simp [image_eq_zero_of_notMem_tsupport hg]
    _ = ∑ i, ∑ k, (a m k).mult x ((b k i).mult (holoMap (a m k).map x)
          (CR.rep (η i) (holoMap (b k i).map (holoMap (a m k).map x)))) := by
        simp only [map_sum]
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => h m i x hx (CR.rep (η i))

/-- **Products of matrices of transfers, on `L^p`.** -/
theorem combineValue_comp_combineValue (hp : p ≠ ⊤) [Fintype μ] {a : μ → κ → Transfer d}
    {b : κ → ι → Transfer d} {c : μ → ι → Transfer d} (h : IsProduct a b c) :
    combineValue a p ∘L combineValue b p = combineValue c p := by
  refine ContinuousLinearMap.ext fun η => funext fun m => Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply]
  filter_upwards [coeFn_combineValue hp a (combineValue b p η) m,
    ae_all_iff.2 fun k => (a m k).ae_mult_comp (coeFn_combineValue hp b η k),
    coeFn_combineValue hp c η m, ae_restrict_mem CR.measurableSet_strip] with x h₁ h₂ h₃ hx
  rw [h₁, h₃, Finset.sum_congr rfl fun k _ => h₂ k]
  simp only [map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => h m i x hx (η i)

/-- A matrix of transfers between finitely many strips whose square is itself. -/
structure GluingSystem (ι : Type*) [Fintype ι] (d : ℕ) where
  /-- The transfer from the strip `i` to the strip `k`. -/
  glue : ι → ι → Transfer d
  /-- The identity behind idempotency. -/
  idem : IsProduct glue glue glue

namespace GluingSystem

variable (S : GluingSystem ι d)

/-- The matrix on sections is idempotent. -/
theorem isIdempotentElem_combine (hp2 : 2 < p) (hp : p ≠ ⊤) :
    IsIdempotentElem (combine S.glue p) :=
  combine_comp_combine hp2 hp S.idem

/-- The matrix on classes is idempotent. -/
theorem isIdempotentElem_combineValue (hp : p ≠ ⊤) :
    IsIdempotentElem (combineValue S.glue p) :=
  combineValue_comp_combineValue hp S.idem

/-- The sections glued by the system. -/
abbrev sections (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (ι → TR.StripSections d p) :=
  (combine S.glue p).range

/-- The classes in `L^p` glued by the system. -/
abbrev values (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (ι → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
  (combineValue S.glue p).range

/-- A family is a section of the system exactly when the matrix fixes it. -/
theorem mem_sections_iff (hp2 : 2 < p) (hp : p ≠ ⊤) {η : ι → TR.StripSections d p} :
    η ∈ S.sections p ↔ combine S.glue p η = η :=
  ⟨fun h => by
    obtain ⟨ξ, rfl⟩ := h
    exact congrArg (fun f : (ι → TR.StripSections d p) →L[ℝ] (ι → TR.StripSections d p) => f ξ)
      (combine_comp_combine hp2 hp S.idem), fun h => ⟨η, h⟩⟩

/-- A family is a class of the system exactly when the matrix fixes it. -/
theorem mem_values_iff (hp : p ≠ ⊤) {η : ι → Lp (Fin d → ℂ) p (volume.restrict strip)} :
    η ∈ S.values p ↔ combineValue S.glue p η = η :=
  ⟨fun h => apply_eq_of_mem_range (S.isIdempotentElem_combineValue hp) ⟨η, h⟩, fun h => ⟨η, h⟩⟩

/-- The sections form a complete space. -/
theorem completeSpace_sections (hp2 : 2 < p) (hp : p ≠ ⊤) : CompleteSpace (S.sections p) := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp2 hp (fun _ => CR.realSubspace d)
    fun _ => CR.realSubspace d
  exact completeSpace_range (𝕜 := ℝ) (X := ι → TR.StripSections d p) (P := combine S.glue p)
    (S.isIdempotentElem_combine hp2 hp)

/-- The classes form a complete space. -/
theorem completeSpace_values (hp : p ≠ ⊤) : CompleteSpace (S.values p) :=
  completeSpace_range (𝕜 := ℝ) (X := ι → Lp (Fin d → ℂ) p (volume.restrict strip))
    (P := combineValue S.glue p) (S.isIdempotentElem_combineValue hp)

/-- **Decaying families of class `C¹` are sections**: if they are real on the edges, decay
exponentially with their differentials and are fixed by the fields of the system. -/
theorem exists_section_of_decay (hp2 : 2 < p) (hp : p ≠ ⊤) {f : ι → ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) strip)
    (hb : ∀ i t, f i (0, t) ∈ CR.realSubspace d ∧ f i (1, t) ∈ CR.realSubspace d) {K k : ℝ}
    (hk : 0 < k) (hbd : ∀ i, ∀ x ∈ strip, ‖f i x‖ ≤ K * Real.exp (-k * |x.2|) ∧
      ‖fderivWithin ℝ (f i) strip x‖ ≤ K * Real.exp (-k * |x.2|))
    (hfix : ∀ j, ∀ x ∈ strip,
      ∑ i, (S.glue j i).mult x (f i (holoMap (S.glue j i).map x)) = f j x) :
    ∃ η : S.sections p, ∀ i, EqOn (CR.rep (η.1 i)) (f i) strip := by
  choose ξ hξ using fun i => TR.exists_section_of_decay (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp (hf i) (hb i) hk
    (hbd i)
  have hrep : ∀ i, EqOn (CR.rep (ξ i)) (f i) strip := fun i =>
    CR.rep_eqOn _ (hf i).continuousOn ((hξ i).mono fun x hx => congrArg Prod.fst hx)
  refine ⟨⟨ξ, (S.mem_sections_iff hp2 hp).2 (funext fun j =>
    GLUB.eq_of_rep_eqOn hp2 hp fun x hx => ?_)⟩, hrep⟩
  rw [rep_combine hp _ _ _ hx, hrep j hx, ← hfix j x hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hg : x ∈ tsupport (S.glue j i).mult
  · rw [hrep i ((S.glue j i).holoMap_mem_strip hx hg)]
  · simp [image_eq_zero_of_notMem_tsupport hg]

end GluingSystem

end BorderedFloer.Strips.Linear
