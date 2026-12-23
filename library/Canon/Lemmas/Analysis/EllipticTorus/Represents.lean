/-
Operators on coefficient families that act as given operators on functions supported in a set.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Freeze
import Canon.Lemmas.Analysis.EllipticTorus.PseudoLocal
import Canon.Lemmas.Analysis.EllipticTorus.SymbolCalculus

/-!
# Representing operators on coefficient families

An operator `F` on coefficient families represents an operator `A` on maps over an open subset
`O` of the cube when it sends the coefficients of a smooth map supported in `O` to those of its
image.  Two representatives of one operator agree exactly after a cut-off supported in `O` and, when
they are pseudo-local inside the cube, up to smoothing operators before one.

## Main definitions

* `EllipticTorus.Represents`: representatives.

## Main results

* `EllipticTorus.Represents.comp`: composites represent composites.
* `EllipticTorus.Represents.cutMul_right_eq`: agreement on families cut off inside the set.
* `EllipticTorus.Represents.isSmoothing_cutMul_sub`: agreement before a cut-off.
* `EllipticTorus.HasSymbol.exists_represents`: representatives exist.
-/

open MeasureTheory Set Filter DifferentialOperator
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {O : Set (ι → ℝ)}
variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- `F` acts on the coefficients of smooth maps supported in `O` as `A` on the maps. -/
def Represents (O : Set (ι → ℝ)) (A : ((ι → ℝ) → V) → (ι → ℝ) → W)
    (F : ((ι → ℤ) → V) → (ι → ℤ) → W) : Prop :=
  ∀ f : (ι → ℝ) → V, ContDiff ℝ ∞ f → tsupport f ⊆ O → F (coeff f) = coeff (O.indicator (A f))

/-- The image on `O` of a smooth map supported there, extended by zero. -/
theorem HasSymbol.contDiff_indicator {X : Set (ι → ℝ)} {m : ℕ}
    {σ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W} {A : ((ι → ℝ) → V) → (ι → ℝ) → W}
    (h : HasSymbol X m σ A) (hX : IsOpen X) (hO : IsOpen O) (hOX : O ⊆ X)
    {f : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ O) :
    ContDiff ℝ ∞ (O.indicator (A f)) ∧ tsupport (O.indicator (A f)) ⊆ tsupport f := by
  have hzero : ∀ x ∉ tsupport f, O.indicator (A f) x = 0 := fun x hx => by
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO, h.apply_congr hf.contDiffOn contDiffOn_const (g := 0) (hOX hxO)
        (notMem_tsupport_iff_eventuallyEq.1 hx), h.map_zero hX (hOX hxO)]
      rfl
    · rw [indicator_of_notMem hxO]
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_,
    closure_minimal (fun x hx => by_contra fun hc => hx (hzero x hc)) (isClosed_tsupport f)⟩
  by_cases hx : x ∈ O
  · exact (((h.contDiffOn hX hf.contDiffOn).mono hOX).contDiffAt
      (hO.mem_nhds hx)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => indicator_of_mem hy _)
  · exact (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq (eventuallyEq_of_mem
      ((isClosed_tsupport f).isOpen_compl.mem_nhds fun hxs => hx (hs hxs)) fun y hy => hzero y hy)

namespace Represents

variable {A A' : ((ι → ℝ) → V) → (ι → ℝ) → W} {F F' : ((ι → ℤ) → V) → (ι → ℤ) → W}

omit [DecidableEq ι] in
/-- A representative of an operator with the same values on the set. -/
theorem congr (h : Represents O A F)
    (he : ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ O → EqOn (A' f) (A f) O) : Represents O A' F :=
  fun f hf hs => by
    rw [h f hf hs]
    exact congrArg EllipticTorus.coeff (indicator_congr fun x hx => (he f hf hs hx).symm)

/-- A sum of representatives represents the sum. -/
theorem add {X : Set (ι → ℝ)} {m m' : ℕ} {σ σ' : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W}
    (h : Represents O A F) (hA : HasSymbol X m σ A) (h' : Represents O A' F')
    (hA' : HasSymbol X m' σ' A') (hX : IsOpen X) (hO : IsOpen O) (hOX : O ⊆ X) :
    Represents O (fun f x => A f x + A' f x) fun c => F c + F' c := fun f hf hs => by
  dsimp only
  rw [h f hf hs, h' f hf hs,
    ← coeff_add (integrableOn_unitCube (hA.contDiff_indicator hX hO hOX hf hs).1.continuous)
      (integrableOn_unitCube (hA'.contDiff_indicator hX hO hOX hf hs).1.continuous), ← indicator_add']
  rfl

omit [DecidableEq ι] in
/-- The identity represents the identity. -/
theorem id : Represents O (fun f : (ι → ℝ) → V => f) fun c => c := fun f _ hs =>
  congrArg EllipticTorus.coeff (indicator_eq_self.2 ((subset_tsupport f).trans hs)).symm

omit [DecidableEq ι] in
/-- A constant linear map represents itself. -/
theorem clm [CompleteSpace V] [CompleteSpace W] (T : V →L[ℂ] W) :
    Represents O (fun f x => T (f x)) fun c n => T (c n) := fun f hf hs => by
  funext n
  rw [indicator_eq_self.2 fun x hx => hs (subset_closure fun h0 => hx (by simp [h0]))]
  exact (coeff_clm_comp T (integrableOn_unitCube hf.continuous) n).symm

/-- A composite of representatives represents the composite. -/
theorem comp {X : Set (ι → ℝ)} {m m' : ℕ} {σ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W}
    {τ : (ι → ℝ) → (ι → ℝ) → U →L[ℂ] V} {B : ((ι → ℝ) → U) → (ι → ℝ) → V}
    {G : ((ι → ℤ) → U) → (ι → ℤ) → V} (h : Represents O A F) (hA : HasSymbol X m σ A)
    (h' : Represents O B G) (hB : HasSymbol X m' τ B) (hX : IsOpen X) (hO : IsOpen O)
    (hOX : O ⊆ X) :
    Represents O (fun f => A (B f)) fun c => F (G c) := fun f hf hs => by
  obtain ⟨hg, hgs⟩ := hB.contDiff_indicator hX hO hOX hf hs
  dsimp only
  rw [h' f hf hs, h _ hg (hgs.trans hs)]
  exact congrArg EllipticTorus.coeff (indicator_congr fun x hx => hA.apply_congr hg.contDiffOn
    (hB.contDiffOn hX hf.contDiffOn) (hOX hx)
    (eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => indicator_of_mem hy _))

variable [CompleteSpace V] [CompleteSpace W] {d d' : ℤ}

omit [CompleteSpace W] in
/-- Two representatives agree on families cut off inside the set. -/
theorem cutMul_right_eq (h : Represents O A F) (h' : Represents O A F') (hF : IsOfOrder d F)
    (hF' : IsOfOrder d' F') {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ) (hs : tsupport θ ⊆ O)
    {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) : F (cutMul θ c) = F' (cutMul θ c) :=
  hθ.comp_cutMul_eq_of_eq_on_test hF hF'
    (fun f hf hfs => (h f hf (hfs.trans hs)).trans (h' f hf (hfs.trans hs)).symm) hc

omit [CompleteSpace W] in
/-- Two representatives that are pseudo-local inside the cube agree before a cut-off inside the set
up to a smoothing operator. -/
theorem isSmoothing_cutMul_sub (h : Represents O A F) (h' : Represents O A F')
    (hF : IsOfOrder d F) (hF' : IsOfOrder d' F') (hFl : IsPseudoLocalInCube F)
    (hF'l : IsPseudoLocalInCube F') (hO : IsOpen O) (hcube : O ⊆ openCube ι)
    {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ) (hs : tsupport θ ⊆ O) :
    IsSmoothing fun c => cutMul θ (F c) - cutMul θ (F' c) := by
  obtain ⟨ρ, hρ, hρO, hρθ⟩ := exists_isTest_between (isClosed_tsupport θ) hO hs hcube
  refine ((hFl θ ρ hθ hρ hρθ).1.sub (hF'l θ ρ hθ hρ hρθ).1).congr fun c hc => ?_
  rw [h.cutMul_right_eq h' hF hF' hρ hρO hc]
  abel

end Represents

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [CompleteSpace V] [CompleteSpace W]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
/-- An operator with smooth coefficients has a representative where a test function supported in
its domain is one. -/
theorem HasSymbol.exists_represents {X : Set (ι → ℝ)} {m : ℕ}
    {σ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] W} {A : ((ι → ℝ) → V) → (ι → ℝ) → W}
    (h : HasSymbol X m σ A) (hX : IsOpen X) {χ : (ι → ℝ) → ℝ} (hχ : IsTest χ)
    (hχX : tsupport χ ⊆ X) (hone : ∀ x ∈ O, χ x = 1) :
    ∃ F, IsOfOrder (m : ℤ) F ∧ IsPseudoLocalInCube F ∧ Represents O A F := by
  obtain ⟨a, ha, hform, -⟩ := h
  have hsub : O ⊆ X := fun x hx => hχX (subset_closure (by simp [hone x hx]))
  set g : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] W := fun α y => χ y • a α y
  have hg : ∀ α, ContDiff ℝ ∞ (g α) ∧ tsupport (g α) ⊆ openCube ι := fun α =>
    ⟨contDiff_smul_cutoff hX hχ.1 hχX (ha α), (tsupport_smul_subset_left χ (a α)).trans hχ.2⟩
  have hk : ∀ α, ∀ r, kerNorm r (EllipticTorus.coeff (periodize (g α))) ≠ ⊤ := fun α r =>
    kerNorm_coeff_ne_top r (isPeriodic_periodize _) (contDiff_periodize (hg α).2 (hg α).1)
  have hS : ∀ α ∈ multiIndices ι m, EllipticTorus.degree α ≤ m := fun α hα => mem_multiIndices.1 hα
  refine ⟨op (multiIndices ι m) fun α => EllipticTorus.coeff (periodize (g α)),
    isOfOrder_op hS fun α _ => hk α, isPseudoLocalInCube_op hS fun α _ => hk α, fun f hf hfs => ?_⟩
  have hcube : tsupport f ⊆ openCube ι := fun x hx => hχ.2 (subset_closure (by
    simp [hone x (hfs hx)]))
  have hu : ∀ α, Continuous (multiPartial α f) := fun α => (contDiff_multiPartial α hf).continuous
  have hterm : ∀ α, conv (EllipticTorus.coeff (periodize (g α)))
      (deriv α (EllipticTorus.coeff f)) =
        EllipticTorus.coeff fun x => g α x (multiPartial α f x) := fun α => by
    rw [← coeff_multiPartial_of_tsupport α hcube hf,
      ← coeff_clm_apply (isPeriodic_periodize (g α)) (contDiff_periodize (hg α).2 (hg α).1)
        (integrableOn_unitCube (hu α))]
    exact coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun x hx => by
      simp only [periodize_of_mem_Icc (hg α).2 (unitCube_subset_Icc hx)])
  simp only [op, hterm]
  rw [← coeff_sum _ fun α _ => integrableOn_unitCube ((hg α).1.continuous.clm_apply (hu α))]
  refine congrArg EllipticTorus.coeff (funext fun x => ?_)
  rw [Finset.sum_apply]
  by_cases hx : x ∈ O
  · rw [indicator_of_mem hx, hform f hf.contDiffOn (hsub hx)]
    simp [g, hone x hx]
  · rw [indicator_of_notMem hx]
    refine Finset.sum_eq_zero fun α _ => ?_
    rw [show multiPartial α f x = 0 from
      partialList_eq_zero_of_notMem_tsupport (fun hxs => hx (hfs hxs)) _]
    exact (g α x).map_zero

omit [DecidableEq ι] [FiniteDimensional ℂ V] in
/-- Multiplication by a test function represents it. -/
theorem IsTest.represents_cutMul {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ) :
    Represents O (fun f x => (θ x : ℂ) • f x) (cutMul (V := V) θ) := fun f hf hs => by
  rw [cutMul, ← coeff_cut_smul hθ.2 hθ.1 (integrableOn_unitCube hf.continuous),
    indicator_eq_self.2 fun x hx => hs (subset_closure fun h0 => hx (by simp [h0]))]

end EllipticTorus
