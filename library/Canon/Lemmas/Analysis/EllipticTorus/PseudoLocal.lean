/-
Operators on Fourier coefficient families that are pseudo-local inside the cube.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Analysis.EllipticTorus.SmallPerturbation
import Canon.Lemmas.Analysis.EllipticTorus.RealCutoff

/-!
# Operators that are pseudo-local inside the cube

`cutMul θ` multiplies a coefficient family by a real test function of the open cube.  An operator
is pseudo-local inside the cube when, for test functions with `ρ = 1` near the support of `θ`, the
part that leaves from outside `ρ` into `θ`, and that from `θ` to outside `ρ`, are smoothing.  Test
functions vanish near the faces of the cube, so this says nothing of how an operator relates two
points of the torus that lie on faces.  Systems are local, and operators of some order that are
pseudo-local inside the cube compose.

## Main definitions

* `EllipticTorus.IsTest`: smooth real functions supported in the open cube.
* `EllipticTorus.IsOneNear`: one near the support of another function.
* `EllipticTorus.cutMul`: multiplication by a test function.
* `EllipticTorus.IsPseudoLocalInCube`: operators that are pseudo-local inside the cube.

## Main results

* `EllipticTorus.exists_isTest_between`: test functions between a closed and an open set.
* `EllipticTorus.IsPseudoLocalInCube.comp`: composition.
* `EllipticTorus.isPseudoLocalInCube_op`: systems have the property.
* `EllipticTorus.IsPseudoLocalInCube.of_inverse`: inverses.
-/

open Set Filter
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

/-- A test function of the open cube. -/
def IsTest (θ : (ι → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ θ ∧ tsupport θ ⊆ openCube ι

/-- The function `ρ` is one near the support of `θ`. -/
def IsOneNear (ρ θ : (ι → ℝ) → ℝ) : Prop := ∀ x ∈ tsupport θ, ρ =ᶠ[𝓝 x] fun _ => 1

omit [Fintype ι] in
/-- The support of `θ` lies in that of a function that is one near it. -/
theorem IsOneNear.tsupport_subset {ρ θ : (ι → ℝ) → ℝ} (h : IsOneNear ρ θ) :
    tsupport θ ⊆ tsupport ρ := fun x hx =>
  subset_closure (by simp [(h x hx).eq_of_nhds])

omit [Fintype ι] in
/-- The product with a function that is one near the support is the function. -/
theorem IsOneNear.mul_eq {ρ θ : (ι → ℝ) → ℝ} (h : IsOneNear ρ θ) (x : ι → ℝ) :
    ρ x * θ x = θ x := by
  by_cases hx : x ∈ tsupport θ
  · rw [(h x hx).eq_of_nhds, one_mul]
  · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Between a closed set and an open set of the cube around it there is a test function. -/
theorem exists_isTest_between {K O : Set (ι → ℝ)} (hK : IsClosed K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hcube : O ⊆ openCube ι) :
    ∃ σ : (ι → ℝ) → ℝ, IsTest σ ∧ tsupport σ ⊆ O ∧ ∀ x ∈ K, σ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨U, hU, hKU, hUO⟩ := normal_exists_closure_subset hK hO hKO
  obtain ⟨U', hU', hKU', hU'U⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ι → ℝ) (n := ⊤)
    hU.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.2 hU'U)
  have hsupp : tsupport g ⊆ O := (closure_mono fun x hx => by
    by_contra hxU
    exact hx (hg0 hxU)).trans hUO
  exact ⟨g, ⟨g.contMDiff.contDiff, hsupp.trans hcube⟩, hsupp, fun x hx =>
    eventually_of_mem (hU'.mem_nhds (hKU' hx)) fun y hy => hg1 (subset_closure hy)⟩

/-- A test function that is one near the support of `θ`, below one that is. -/
theorem IsOneNear.exists_between {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (h : IsOneNear ρ θ) :
    ∃ σ, IsTest σ ∧ IsOneNear σ θ ∧ IsOneNear ρ σ := by
  have hint : tsupport θ ⊆ interior {x | ρ x = 1} := fun x hx => mem_interior_iff_mem_nhds.2 (h x hx)
  have hcube : interior {x | ρ x = 1} ⊆ openCube ι := fun x hx => hρ.2 (subset_closure (by
    simp [show ρ x = 1 from interior_subset (s := {x | ρ x = 1}) hx]))
  obtain ⟨σ, hσ, hσO, hσ1⟩ :=
    exists_isTest_between (isClosed_tsupport θ) isOpen_interior hint hcube
  exact ⟨σ, hσ, hσ1, fun x hx => eventually_of_mem (isOpen_interior.mem_nhds (hσO hx))
    fun y hy => interior_subset (s := {x | ρ x = 1}) hy⟩

variable [DecidableEq ι] {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- Multiplication of a coefficient family by a real function of the cube. -/
def cutMul (θ : (ι → ℝ) → ℝ) (c : (ι → ℤ) → V) : (ι → ℤ) → V :=
  conv (scalarKer V (cutKer θ)) c

omit [CompleteSpace V] in
/-- The kernel of a test function has finite weighted sums. -/
theorem IsTest.kerNorm_scalarKer {θ : (ι → ℝ) → ℝ} (h : IsTest θ) (r : ℕ) :
    kerNorm r (scalarKer V (cutKer θ)) ≠ ⊤ :=
  kerNorm_scalarKer_ne_top (kerNorm_cutKer_ne_top h.2 h.1 r)

/-- Multiplication by a test function has order zero. -/
theorem IsTest.isOfOrder_cutMul {θ : (ι → ℝ) → ℝ} (h : IsTest θ) :
    IsOfOrder 0 (cutMul (V := V) θ) :=
  isOfOrder_conv h.kerNorm_scalarKer

/-- The product of a cut-off with a family of finite order has finite order. -/
theorem IsTest.hasFiniteOrder_cutMul {θ : (ι → ℝ) → ℝ} (h : IsTest θ) {c : (ι → ℤ) → V}
    (hc : HasFiniteOrder c) : HasFiniteOrder (cutMul θ c) :=
  h.isOfOrder_cutMul.hasFiniteOrder hc

omit [DecidableEq ι] in
/-- A single mode is the family of the coefficients of a character. -/
theorem single_eq_coeff (p : ι → ℤ) (v : V) :
    (Pi.single p v : (ι → ℤ) → V) = coeff fun x => character p x • v :=
  funext fun n => by rw [coeff_character, Pi.single_apply]

omit [DecidableEq ι] in
/-- The product with a test function of a single mode. -/
theorem IsTest.cutMul_single {θ : (ι → ℝ) → ℝ} (h : IsTest θ) (p : ι → ℤ) (v : V) :
    cutMul θ (Pi.single p v : (ι → ℤ) → V) = coeff fun x => (θ x : ℂ) • (character p x • v) := by
  have hint : MeasureTheory.IntegrableOn (fun x => character p x • v) (unitCube ι) :=
    integrableOn_unitCube ((contDiff_character p (k := ∞)).continuous.smul continuous_const)
  rw [single_eq_coeff, cutMul, ← coeff_cut_smul h.2 h.1 hint]

omit [DecidableEq ι] [CompleteSpace V] in
/-- The product of a test function and a smooth function is a smooth function supported in the
support of the test function. -/
theorem IsTest.contDiff_smul {θ : (ι → ℝ) → ℝ} (h : IsTest θ) {f : (ι → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => (θ x : ℂ) • f x) ∧
      tsupport (fun x => (θ x : ℂ) • f x) ⊆ tsupport θ :=
  ⟨(Complex.ofRealCLM.contDiff.comp h.1).smul hf,
    (tsupport_smul_subset_left _ _).trans (tsupport_comp_subset Complex.ofReal_zero θ)⟩

omit [CompleteSpace W] in
/-- Identities between operators are decided on test functions supported in a set. -/
theorem IsTest.comp_cutMul_eq_of_eq_on_test {θ : (ι → ℝ) → ℝ} (h : IsTest θ) {d e : ℤ}
    {F G : ((ι → ℤ) → V) → (ι → ℤ) → W} (hF : IsOfOrder d F) (hG : IsOfOrder e G)
    (hFG : ∀ f : (ι → ℝ) → V, ContDiff ℝ ∞ f → tsupport f ⊆ tsupport θ →
      F (coeff f) = G (coeff f))
    {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) : F (cutMul θ c) = G (cutMul θ c) :=
  (hF.comp h.isOfOrder_cutMul).eq_of_single (hG.comp h.isOfOrder_cutMul) (fun p v => by
    rw [h.cutMul_single]
    exact hFG _ (h.contDiff_smul ((contDiff_character p).smul contDiff_const)).1
      (h.contDiff_smul ((contDiff_character p).smul contDiff_const)).2) hc

/-- A cut-off that is one near the support does nothing to a product with a test function. -/
theorem IsOneNear.cutMul_cutMul {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (hθ : IsTest θ)
    (h : IsOneNear ρ θ) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    cutMul ρ (cutMul θ c) = cutMul θ c := by
  refine hθ.comp_cutMul_eq_of_eq_on_test hρ.isOfOrder_cutMul IsOfOrder.id (fun f hf hs => ?_) hc
  rw [cutMul, ← coeff_cut_smul hρ.2 hρ.1 (integrableOn_unitCube hf.continuous)]
  refine congrArg coeff (funext fun x => ?_)
  by_cases hx : x ∈ tsupport θ
  · rw [(h x hx).eq_of_nhds, Complex.ofReal_one, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs hx')), smul_zero]

/-- A cut-off that is one near the support does nothing before a product with a test function. -/
theorem IsOneNear.cutMul_cutMul' {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (hθ : IsTest θ)
    (h : IsOneNear ρ θ) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    cutMul θ (cutMul ρ c) = cutMul θ c := by
  obtain ⟨s, hs⟩ := hc
  have := (localises_cutKer (V := V) hθ.2 hθ.1 hρ.2 hρ.1 h).conv_deriv
    (kerNorm_cutKer_ne_top hθ.2 hθ.1) (kerNorm_cutKer_ne_top hρ.2 hρ.1) 0 hs
  have h0 : ∀ x : (ι → ℤ) → V, deriv 0 x = x := fun x =>
    funext fun n => by simp [deriv, monomial]
  simp only [h0] at this
  exact this

/-- An operator is pseudo-local inside the cube when its parts between separated cut-offs of the
open cube are smoothing. Nothing is asked between two points of the torus on faces of the cube, see
`EllipticTorus.isPseudoLocalInCube_faceOp`. -/
def IsPseudoLocalInCube (G : ((ι → ℤ) → V) → (ι → ℤ) → W) : Prop :=
  ∀ θ ρ : (ι → ℝ) → ℝ, IsTest θ → IsTest ρ → IsOneNear ρ θ →
    IsSmoothing (fun c => cutMul θ (G c) - cutMul θ (G (cutMul ρ c))) ∧
      IsSmoothing (fun c => G (cutMul θ c) - cutMul ρ (G (cutMul θ c)))

/-- A smoothing operator is pseudo-local inside the cube. -/
theorem IsSmoothing.isPseudoLocalInCube {G : ((ι → ℤ) → V) → (ι → ℤ) → W} (hG : IsSmoothing G) :
    IsPseudoLocalInCube G := fun _ _ hθ hρ _ =>
  ⟨(IsSmoothing.of_comp_left hθ.isOfOrder_cutMul hG).sub
      (IsSmoothing.of_comp_left hθ.isOfOrder_cutMul (hG.of_comp_right hρ.isOfOrder_cutMul)),
    (hG.of_comp_right hθ.isOfOrder_cutMul).sub
      (IsSmoothing.of_comp_left hρ.isOfOrder_cutMul (hG.of_comp_right hθ.isOfOrder_cutMul))⟩

namespace IsPseudoLocalInCube

variable {d e : ℤ} {G G' : ((ι → ℤ) → V) → (ι → ℤ) → W}

omit [CompleteSpace U] [CompleteSpace W] in
/-- Pseudo-locality inside the cube only depends on the values on families of finite order. -/
theorem congr (hG : IsPseudoLocalInCube G) (h : ∀ c, HasFiniteOrder c → G' c = G c) :
    IsPseudoLocalInCube G' := fun θ ρ hθ hρ h' =>
  ⟨(hG θ ρ hθ hρ h').1.congr fun c hc => by rw [h _ hc, h _ (hρ.hasFiniteOrder_cutMul hc)],
    (hG θ ρ hθ hρ h').2.congr fun c hc => by rw [h _ (hθ.hasFiniteOrder_cutMul hc)]⟩

omit [CompleteSpace U] in
/-- A sum of operators that are pseudo-local inside the cube is so. -/
theorem add (hG : IsPseudoLocalInCube G) (hGo : IsOfOrder d G) (hG' : IsPseudoLocalInCube G')
    (hG'o : IsOfOrder e G') : IsPseudoLocalInCube fun c => G c + G' c := fun θ ρ hθ hρ h =>
  ⟨((hG θ ρ hθ hρ h).1.add (hG' θ ρ hθ hρ h).1).congr fun c hc => by
      rw [hθ.isOfOrder_cutMul.map_add _ _ (hGo.hasFiniteOrder hc) (hG'o.hasFiniteOrder hc),
        hθ.isOfOrder_cutMul.map_add _ _ (hGo.hasFiniteOrder (hρ.hasFiniteOrder_cutMul hc))
          (hG'o.hasFiniteOrder (hρ.hasFiniteOrder_cutMul hc))]
      exact add_sub_add_comm _ _ _ _,
    ((hG θ ρ hθ hρ h).2.add (hG' θ ρ hθ hρ h).2).congr fun c hc => by
      rw [hρ.isOfOrder_cutMul.map_add _ _ (hGo.hasFiniteOrder (hθ.hasFiniteOrder_cutMul hc))
          (hG'o.hasFiniteOrder (hθ.hasFiniteOrder_cutMul hc))]
      exact add_sub_add_comm _ _ _ _⟩

omit [CompleteSpace U] in
/-- The negative of an operator that is pseudo-local inside the cube is so. -/
theorem neg (hG : IsPseudoLocalInCube G) (hGo : IsOfOrder d G) :
    IsPseudoLocalInCube fun c => -G c :=
  fun θ ρ hθ hρ h =>
    ⟨(hG θ ρ hθ hρ h).1.neg.congr fun c hc => by
        rw [hθ.isOfOrder_cutMul.map_neg (hGo.hasFiniteOrder hc),
          hθ.isOfOrder_cutMul.map_neg (hGo.hasFiniteOrder (hρ.hasFiniteOrder_cutMul hc))]
        exact (neg_sub' _ _).symm,
      (hG θ ρ hθ hρ h).2.neg.congr fun c hc => by
        rw [hρ.isOfOrder_cutMul.map_neg (hGo.hasFiniteOrder (hθ.hasFiniteOrder_cutMul hc))]
        exact (neg_sub' _ _).symm⟩

/-- The composite of operators of some orders that are pseudo-local inside the cube is so. -/
theorem comp {F : ((ι → ℤ) → W) → (ι → ℤ) → U} (hF : IsPseudoLocalInCube F) (hFo : IsOfOrder e F)
    (hG : IsPseudoLocalInCube G) (hGo : IsOfOrder d G) : IsPseudoLocalInCube fun c => F (G c) := by
  intro θ ρ hθ hρ h
  obtain ⟨σ, hσ, hσθ, hρσ⟩ := h.exists_between hρ
  have hθF := hθ.isOfOrder_cutMul.comp hFo
  have hσG := hσ.isOfOrder_cutMul.comp hGo
  refine ⟨?_, ?_⟩
  · refine ((((hF θ σ hθ hσ hσθ).1.of_comp_right hGo).sub
      (((hF θ σ hθ hσ hσθ).1.of_comp_right hGo).of_comp_right hρ.isOfOrder_cutMul)).add
      (IsSmoothing.of_comp_left hθF (hG σ ρ hσ hρ hρσ).1)).congr fun c hc => ?_
    have hcρ := hρ.hasFiniteOrder_cutMul hc
    rw [hFo.map_sub (hσG.hasFiniteOrder hc) (hσG.hasFiniteOrder hcρ),
      hθ.isOfOrder_cutMul.map_sub (hFo.hasFiniteOrder (hσG.hasFiniteOrder hc))
        (hFo.hasFiniteOrder (hσG.hasFiniteOrder hcρ))]
    abel
  · have hρF := hρ.isOfOrder_cutMul.comp hFo
    refine ((IsSmoothing.of_comp_left hFo (hG θ σ hθ hσ hσθ).2).add
      (((hF σ ρ hσ hρ hρσ).2.of_comp_right hGo).of_comp_right hθ.isOfOrder_cutMul)).sub
        (IsSmoothing.of_comp_left hρF (hG θ σ hθ hσ hσθ).2) |>.congr fun c hc => ?_
    have hcθ := hθ.hasFiniteOrder_cutMul hc
    rw [hFo.map_sub (hGo.hasFiniteOrder hcθ) (hσG.hasFiniteOrder hcθ),
      hρ.isOfOrder_cutMul.map_sub (hFo.hasFiniteOrder (hGo.hasFiniteOrder hcθ))
        (hFo.hasFiniteOrder (hσG.hasFiniteOrder hcθ))]
    abel

end IsPseudoLocalInCube

variable {m : ℕ} {S : Finset (ι → ℕ)} {b : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W}

/-- A system does not see what a cut-off removes away from the support. -/
theorem IsOneNear.cutMul_op {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (hθ : IsTest θ)
    (h : IsOneNear ρ θ) (hS : ∀ α ∈ S, degree α ≤ m) (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    cutMul θ (op S b (cutMul ρ c)) = cutMul θ (op S b c) := by
  obtain ⟨s, hs⟩ := hc
  exact (localises_cutKer (V := V) hθ.2 hθ.1 hρ.2 hρ.1 h).conv_op
    (kerNorm_cutKer_ne_top hθ.2 hθ.1) (kerNorm_cutKer_ne_top hρ.2 hρ.1) (s := s - m) hS hb
    (by rwa [sub_add_cancel])

/-- A derivative does not enlarge supports. -/
theorem IsOneNear.cutMul_deriv {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (hθ : IsTest θ)
    (h : IsOneNear ρ θ) (α : ι → ℕ) {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    cutMul ρ (deriv α (cutMul θ c)) = deriv α (cutMul θ c) := by
  refine hθ.comp_cutMul_eq_of_eq_on_test (F := fun x => cutMul ρ (deriv α x))
    (hρ.isOfOrder_cutMul.comp (isOfOrder_deriv le_rfl)) (isOfOrder_deriv le_rfl)
    (fun f hf hs => ?_) hc
  have hcube : tsupport f ⊆ openCube ι := hs.trans hθ.2
  have hcont : Continuous (multiPartial α f) := continuousOn_univ.1
    (contDiffOn_multiPartial isOpen_univ hf.contDiffOn α).continuousOn
  rw [← coeff_multiPartial_of_tsupport α hcube hf, cutMul,
    ← coeff_cut_smul hρ.2 hρ.1 (integrableOn_unitCube hcont)]
  refine congrArg coeff (funext fun x => ?_)
  by_cases hx : x ∈ tsupport θ
  · rw [(h x hx).eq_of_nhds, Complex.ofReal_one, one_smul]
  · have hz : multiPartial α f x = 0 := by
      have h0 : ∀ l : List ι, partialList l (0 : (ι → ℝ) → V) = 0 := by
        intro l
        induction l with
        | nil => rfl
        | cons i l ih => funext y; simp [partialList, partialAlong, ih]
      exact (partialList_congr (isClosed_tsupport f).isOpen_compl (g := (0 : (ι → ℝ) → V))
        (fun y hy => image_eq_zero_of_notMem_tsupport (f := f) hy) _
        fun hx' => hx (hs hx')).trans (congrFun (h0 _) x)
    rw [hz, smul_zero]

/-- A system does not enlarge supports. -/
theorem IsOneNear.op_cutMul {ρ θ : (ι → ℝ) → ℝ} (hρ : IsTest ρ) (hθ : IsTest θ)
    (h : IsOneNear ρ θ) (hS : ∀ α ∈ S, degree α ≤ m) (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤)
    {c : (ι → ℤ) → V} (hc : HasFiniteOrder c) :
    cutMul ρ (op S b (cutMul θ c)) = op S b (cutMul θ c) := by
  have hθc := hθ.hasFiniteOrder_cutMul hc
  have hd : ∀ α ∈ S, HasFiniteOrder (deriv α (cutMul θ c)) := fun α hα =>
    (isOfOrder_deriv (hS α hα)).hasFiniteOrder hθc
  rw [op, hρ.isOfOrder_cutMul.map_sum fun α hα => (isOfOrder_conv (hb α hα)).hasFiniteOrder (hd α hα)]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨s, hs⟩ := hd α hα
  rw [cutMul, ← conv_scalarKer_comm (kerNorm_cutKer_ne_top hρ.2 hρ.1 _) (hb α hα _) hs]
  exact congrArg (conv (b α)) (h.cutMul_deriv hρ hθ α hc)

/-- Systems are pseudo-local inside the cube. -/
theorem isPseudoLocalInCube_op (hS : ∀ α ∈ S, degree α ≤ m)
    (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤) : IsPseudoLocalInCube (op S b) := fun θ ρ hθ hρ h =>
  ⟨IsSmoothing.zero.congr fun c hc => by rw [h.cutMul_op hρ hθ hS hb hc, sub_self],
    IsSmoothing.zero.congr fun c hc => by rw [h.op_cutMul hρ hθ hS hb hc, sub_self]⟩

/-- Multiplication by a test function is pseudo-local inside the cube. -/
theorem IsTest.isPseudoLocalInCube_cutMul {τ : (ι → ℝ) → ℝ} (hτ : IsTest τ) :
    IsPseudoLocalInCube (cutMul (V := V) τ) := by
  refine (isPseudoLocalInCube_op (S := {0}) (m := 0) (b := fun _ => scalarKer V (cutKer τ))
    (fun α hα => by simp [Finset.mem_singleton.1 hα, degree])
    fun _ _ r => hτ.kerNorm_scalarKer r).congr fun c _ => ?_
  have h0 : deriv (0 : ι → ℕ) c = c := funext fun n => by simp [deriv, monomial]
  simp [op, cutMul, h0]

/-- The commutator of a system with a test function loses one order. -/
theorem IsTest.isOfOrder_commutator {θ : (ι → ℝ) → ℝ} (hθ : IsTest θ)
    (hS : ∀ α ∈ S, degree α ≤ m) (hb : ∀ α ∈ S, ∀ r, kerNorm r (b α) ≠ ⊤) :
    IsOfOrder ((m : ℤ) - 1) fun c => op S b (cutMul θ c) - cutMul θ (op S b c) where
  map_add := ((((isOfOrder_op hS hb).comp hθ.isOfOrder_cutMul).mono (by simp)).sub
    ((hθ.isOfOrder_cutMul.comp (isOfOrder_op hS hb)).mono (by simp)) :
      IsOfOrder (m : ℤ) _).map_add
  map_smul := ((((isOfOrder_op hS hb).comp hθ.isOfOrder_cutMul).mono (by simp)).sub
    ((hθ.isOfOrder_cutMul.comp (isOfOrder_op hS hb)).mono (by simp)) :
      IsOfOrder (m : ℤ) _).map_smul
  exists_bound s := by
    refine ⟨(∑ α ∈ S, kerNorm s.natAbs (b α)) *
      (ENNReal.ofReal (m * (2 * Real.pi) ^ m) * kerNorm (s.natAbs + m) (cutKer θ)),
      ENNReal.mul_ne_top (ENNReal.sum_ne_top.2 fun α hα => hb α hα _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (kerNorm_cutKer_ne_top hθ.2 hθ.1 _)),
      fun c hc => ?_⟩
    rw [show s + ((m : ℤ) - 1) = s + m - 1 by ring] at hc ⊢
    exact sobNorm_op_cutoff_le s (kerNorm_cutKer_ne_top hθ.2 hθ.1) hS hb hc

/-- An inverse of an operator of order `m` that is pseudo-local inside the cube and whose commutators
with test functions lose one order is pseudo-local inside the cube: each commutator gains one
order. -/
theorem IsPseudoLocalInCube.of_inverse {m : ℤ} {D G : ((ι → ℤ) → V) → (ι → ℤ) → V}
    (hD : IsPseudoLocalInCube D) (hDo : IsOfOrder m D)
    (hcomm : ∀ θ, IsTest θ → IsOfOrder (m - 1) fun c => D (cutMul θ c) - cutMul θ (D c))
    (hG : IsOfOrder (-m) G) (hGD : ∀ c, HasFiniteOrder c → G (D c) = c)
    (hDG : ∀ c, HasFiniteOrder c → D (G c) = c) : IsPseudoLocalInCube G := by
  have key : ∀ k : ℕ, ∀ θ ρ : (ι → ℝ) → ℝ, IsTest θ → IsTest ρ → IsOneNear ρ θ →
      IsOfOrder (-m - k) (fun c => cutMul θ (G c) - cutMul θ (G (cutMul ρ c))) ∧
        IsOfOrder (-m - k) (fun c => G (cutMul θ c) - cutMul ρ (G (cutMul θ c))) := by
    intro k
    induction k with
    | zero =>
      intro θ ρ hθ hρ _
      have h1 := hθ.isOfOrder_cutMul.comp hG
      have h2 := hG.comp hθ.isOfOrder_cutMul
      exact ⟨(h1.mono (by simp)).sub ((h1.comp hρ.isOfOrder_cutMul).mono (by simp)),
        (h2.mono (by simp)).sub ((hρ.isOfOrder_cutMul.comp h2).mono (by simp))⟩
    | succ k ih =>
      intro θ ρ hθ hρ h
      obtain ⟨σ, hσ, hσθ, hρσ⟩ := h.exists_between hρ
      have h1 := hσ.isOfOrder_cutMul (V := V)
      refine ⟨?_, ?_⟩
      · -- `θ u` for `u = G (c - ρ c)` is the image under `G` of a commutator
        have hu := hG.comp (IsOfOrder.id.sub hρ.isOfOrder_cutMul)
        have hA : IsOfOrder (-m - ((k + 1 : ℕ) : ℤ)) fun c =>
            G (D (cutMul θ (cutMul σ (G (c - cutMul ρ c)))) -
              cutMul θ (D (cutMul σ (G (c - cutMul ρ c))))) := by
          have hσu : IsOfOrder (-m - (k : ℤ)) fun c => cutMul σ (G (c - cutMul ρ c)) :=
            (ih σ ρ hσ hρ hρσ).1.congr fun c hc => by
              rw [hG.map_sub hc (hρ.hasFiniteOrder_cutMul hc),
                h1.map_sub (hG.hasFiniteOrder hc)
                  (hG.hasFiniteOrder (hρ.hasFiniteOrder_cutMul hc))]
          exact (hG.comp ((hcomm θ hθ).comp hσu)).mono (by push_cast; omega)
        have hB : IsSmoothing fun c => G (cutMul θ (D (cutMul σ (G (c - cutMul ρ c)))) -
            cutMul θ (D (G (c - cutMul ρ c)))) :=
          IsSmoothing.of_comp_left hG ((hD θ σ hθ hσ hσθ).1.of_comp_right hu).neg |>.congr
            fun c _ => by rw [neg_sub]
        refine (hA.add (hB _)).congr fun c hc => ?_
        have hρc := hρ.hasFiniteOrder_cutMul hc
        have huc := hu.hasFiniteOrder hc
        have hσu := hσ.hasFiniteOrder_cutMul huc
        have hz : cutMul θ (D (G (c - cutMul ρ c))) = 0 := by
          rw [hDG _ (hc.sub hρc), hθ.isOfOrder_cutMul.map_sub hc hρc,
            h.cutMul_cutMul' hρ hθ hc, sub_self]
        rw [hz, sub_zero,
          hG.map_sub (hDo.hasFiniteOrder (hθ.hasFiniteOrder_cutMul hσu))
            (hθ.hasFiniteOrder_cutMul (hDo.hasFiniteOrder hσu)),
          sub_add_cancel, hGD _ (hθ.hasFiniteOrder_cutMul hσu), hσθ.cutMul_cutMul' hσ hθ huc,
          hG.map_sub hc hρc,
          hθ.isOfOrder_cutMul.map_sub (hG.hasFiniteOrder hc) (hG.hasFiniteOrder hρc)]
      · -- `u - ρ u` for `u = G (θ c)` is the image under `G` of a commutator
        have hu := hG.comp hθ.isOfOrder_cutMul
        have hw : IsOfOrder (-m - (k : ℤ)) fun c => G (cutMul θ c) - cutMul σ (G (cutMul θ c)) :=
          (ih θ σ hθ hσ hσθ).2
        have hA : IsOfOrder (-m - ((k + 1 : ℕ) : ℤ)) fun c =>
            -G (D (cutMul ρ (G (cutMul θ c) - cutMul σ (G (cutMul θ c)))) -
              cutMul ρ (D (G (cutMul θ c) - cutMul σ (G (cutMul θ c))))) :=
          (hG.comp ((hcomm ρ hρ).comp hw)).neg.mono (by push_cast; omega)
        have hB : IsSmoothing fun c =>
            -G (D (cutMul σ (G (cutMul θ c))) - cutMul ρ (D (cutMul σ (G (cutMul θ c))))) :=
          (IsSmoothing.of_comp_left hG ((hD σ ρ hσ hρ hρσ).2.of_comp_right hu)).neg
        refine (hA.add (hB _)).congr fun c hc => ?_
        have hθc := hθ.hasFiniteOrder_cutMul hc
        have huc := hu.hasFiniteOrder hc
        set u := G (cutMul θ c) with hu'
        have hσu := hσ.hasFiniteOrder_cutMul huc
        have hρu := hρ.hasFiniteOrder_cutMul huc
        have e1 : D (cutMul ρ (u - cutMul σ u)) = D (cutMul ρ u) - D (cutMul σ u) := by
          rw [hρ.isOfOrder_cutMul.map_sub huc hσu, hρσ.cutMul_cutMul hρ hσ huc,
            hDo.map_sub hρu hσu]
        have e2 : cutMul ρ (D (u - cutMul σ u)) = cutMul θ c - cutMul ρ (D (cutMul σ u)) := by
          rw [hDo.map_sub huc hσu, hρ.isOfOrder_cutMul.map_sub (hDo.hasFiniteOrder huc)
            (hDo.hasFiniteOrder hσu), hu', hDG _ hθc, h.cutMul_cutMul hρ hθ hc]
        rw [e1, e2, ← neg_add, ← hG.map_add _ _
          (((hDo.hasFiniteOrder hρu).sub (hDo.hasFiniteOrder hσu)).sub
            (hθc.sub (hρ.hasFiniteOrder_cutMul (hDo.hasFiniteOrder hσu))))
          ((hDo.hasFiniteOrder hσu).sub (hρ.hasFiniteOrder_cutMul (hDo.hasFiniteOrder hσu))),
          show D (cutMul ρ u) - D (cutMul σ u) - (cutMul θ c - cutMul ρ (D (cutMul σ u))) +
            (D (cutMul σ u) - cutMul ρ (D (cutMul σ u))) = D (cutMul ρ u) - cutMul θ c by abel,
          hG.map_sub (hDo.hasFiniteOrder hρu) hθc, hGD _ hρu, neg_sub]
  exact fun θ ρ hθ hρ h =>
    ⟨fun d => (key (-m - d).toNat θ ρ hθ hρ h).1.mono (by omega),
      fun d => (key (-m - d).toNat θ ρ hθ hρ h).2.mono (by omega)⟩

/-- The inverse of a nearly elliptic square system corrected by a smoothing operator is pseudo-local
inside the cube. -/
theorem NearlyElliptic.isPseudoLocalInCube_inverse [FiniteDimensional ℂ V]
    (P : NearlyElliptic ι V V) {S G : ((ι → ℤ) → V) → (ι → ℤ) → V} (hS : IsSmoothing S)
    (hG : IsOfOrder (-(P.order : ℤ)) G)
    (hDG : ∀ f, HasFiniteOrder f → P.apply (G f) + S (G f) = f)
    (hGD : ∀ c, HasFiniteOrder c → G (P.apply c + S c) = c) : IsPseudoLocalInCube G := by
  have htop : ∀ α ∈ P.top, degree α ≤ P.order := fun α hα => (P.degree_top α hα).le
  have hlow : ∀ α ∈ P.low, degree α ≤ P.order := fun α hα => (P.degree_low α hα).le
  have hA : ∀ α ∈ P.top, ∀ r,
      kerNorm r (Pi.single 0 (P.A α) : (ι → ℤ) → V →L[ℂ] V) ≠ ⊤ :=
    fun α _ r => kerNorm_single_zero_ne_top r _
  have hl : IsPseudoLocalInCube fun c => op P.top (fun α => Pi.single 0 (P.A α)) c +
      op P.top P.e c + op P.low P.b c :=
    ((isPseudoLocalInCube_op htop hA).add (isOfOrder_op htop hA)
      (isPseudoLocalInCube_op htop P.rapid_e) (isOfOrder_op htop P.rapid_e)).add
      ((isOfOrder_op htop hA).add (isOfOrder_op htop P.rapid_e))
      (isPseudoLocalInCube_op hlow P.rapid_b) (isOfOrder_op hlow P.rapid_b)
  have hD : IsPseudoLocalInCube fun c => P.apply c + S c :=
    (hl.congr fun c _ => P.apply_eq c).add P.isOfOrder_apply hS.isPseudoLocalInCube
      (hS (P.order : ℤ))
  refine hD.of_inverse (P.isOfOrder_apply.add (hS _)) (fun θ hθ => ?_) hG hGD hDG
  refine ((((hθ.isOfOrder_commutator htop hA).add (hθ.isOfOrder_commutator htop P.rapid_e)).add
    (hθ.isOfOrder_commutator hlow P.rapid_b)).add
      ((((hS.of_comp_right hθ.isOfOrder_cutMul).sub
        (IsSmoothing.of_comp_left hθ.isOfOrder_cutMul hS)) ((P.order : ℤ) - 1)))).congr
      fun c hc => ?_
  have hc' := hθ.hasFiniteOrder_cutMul hc
  rw [P.apply_eq, P.apply_eq, hθ.isOfOrder_cutMul.map_add _ _ (((isOfOrder_op htop hA).add
      (isOfOrder_op htop P.rapid_e)).add (isOfOrder_op hlow P.rapid_b) |>.hasFiniteOrder hc)
      ((hS 0).hasFiniteOrder hc),
    hθ.isOfOrder_cutMul.map_add _ _ (((isOfOrder_op htop hA).add
      (isOfOrder_op htop P.rapid_e)).hasFiniteOrder hc)
      ((isOfOrder_op hlow P.rapid_b).hasFiniteOrder hc),
    hθ.isOfOrder_cutMul.map_add _ _ ((isOfOrder_op htop hA).hasFiniteOrder hc)
      ((isOfOrder_op htop P.rapid_e).hasFiniteOrder hc)]
  abel

end EllipticTorus
