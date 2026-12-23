/-
Terms of the Gaussian integral over fields on a seam, as functions of the dependences.
-/
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Unique
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.Linear

/-!
# Terms of the integral along a seam

A term of the Gaussian integral over the fields on a seam pairs a function of `k` fields `𝔹` with
one of `k` fields `𝔸`, both given by kernels.  It does not depend on the kernels and is linear in
both functions.

## Main definitions

* `BVBFV.IsFieldKernel`: a kernel of a function of fields on the seam.
* `BVBFV.IsSeamTerm`: the value of the term.

## Main results

* `BVBFV.IsSeamTerm.eq`: the term is unique.
* `BVBFV.IsSeamTerm.sum_left`, `BVBFV.IsSeamTerm.sum_right`: it is linear.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k : ℕ}

/-- The complex form with the real and the imaginary part of a kernel. -/
def SeamForm.ofParts (κ : SeamKernel G k) : SeamForm G k :=
  ⟨κ.1, fun y => Complex.ofRealCLM.compContinuousAlternatingMap (κ.2.1 y) +
    Complex.I • Complex.ofRealCLM.compContinuousAlternatingMap (κ.2.2 y)⟩

theorem SeamForm.parts_ofParts (κ : SeamKernel G k) : (SeamForm.ofParts κ).parts = κ := by
  refine congrArg (Sigma.mk κ.1) (Prod.ext (funext fun y => ?_) (funext fun y => ?_)) <;>
    refine ContinuousAlternatingMap.ext fun w => ?_
  · show ((κ.2.1 y w : ℂ) + Complex.I • (κ.2.2 y w : ℂ)).re = _
    simp
    rfl
  · show ((κ.2.1 y w : ℂ) + Complex.I • (κ.2.2 y w : ℂ)).im = _
    simp
    rfl

/-- The functions of `k` fields of the degrees `p` on one side of the boundary of `P`. -/
abbrev FieldFunction (P : PolarisedManifold n) (inA : Bool) (p : Fin k → Fin (n + 1)) : Type :=
  (∀ r, sideForms n P.N (bif inA then P.aPart else P.aPartᶜ) (p r)) → ℂ

variable (G) in
/-- The form `κ` is a **kernel** of the function `v` of fields on the seam. -/
def IsFieldKernel {P : PolarisedManifold n} (j : G.S → P.N) (inA : Bool)
    {p : Fin k → Fin (n + 1)} (v : FieldFunction P inA p) (κ : SeamForm G k) : Prop :=
  IsBlockHomogeneous G κ.parts (fun r => n - (p r : ℕ)) ∧
    ∀ β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) →
      let F := kernelIntegrand G (fun y => List.ofFn fun r =>
        seamFactor G (Manifold.pullback (𝓡 n) (𝓡 n) j (β r).1) r y) κ.parts
      IsConfigurationIntegrable M.orientation (-G.seamOrientation) F ∧
        v β = configurationIntegral M.orientation (-G.seamOrientation) F

/-- Two functions of fields agree on fields on the seam. -/
def AgreeOnSeam {S : Type*} {P : PolarisedManifold n} (j : S → P.N) {inA : Bool}
    {p : Fin k → Fin (n + 1)} (v v' : FieldFunction P inA p) : Prop :=
  ∀ β, (∀ r, ∀ z ∉ range j, (β r).1 z = 0) → v β = v' β

variable (G) in
/-- The map `j` embeds the seam into the part of the boundary of `P` with the given fields, and
every form on the seam extends to it. -/
def IsSeamSide {P : PolarisedManifold n} (j : G.S → P.N) (inA : Bool) : Prop :=
  (∀ {q : ℕ} {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ},
    Manifold.IsSmoothForm (𝓡 n) θ →
      ∃ β : formsOn P (range j) q, Manifold.pullback (𝓡 n) (𝓡 n) j β.1 = θ) ∧
  range j ⊆ bif inA then P.aPart else P.aPartᶜ

variable (G) in
theorem isSeamSide_seam₁ : IsSeamSide G G.seam₁ false :=
  ⟨G.exists_formsOn_seam₁, G.seam₁_spec.2.2.2.2⟩

variable (G) in
theorem isSeamSide_seam₂ : IsSeamSide G G.seam₂ true :=
  ⟨G.exists_formsOn_seam₂, G.seam₂_spec.2.2.2.2⟩

/-- **Two kernels of functions that agree on the seam agree almost everywhere** in products with
other forms. -/
theorem IsFieldKernel.ae_eq {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    (hj : IsSeamSide G j inA) {p : Fin k → Fin (n + 1)} {v v' : FieldFunction P inA p}
    (hv : AgreeOnSeam j v v') {κ κ' : SeamForm G k} (hκ : IsFieldKernel G j inA v κ)
    (hκ' : IsFieldKernel G j inA v' κ') (c : Fin 0 → M.M) (e : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)),
      ∀ (pre post : List (HomForm (PowerVector n k))) (N : ℕ) (w : Fin N → PowerVector n k),
        wedgeValue (pre ++ ⟨κ.1, κ.parts.2.1 (configurationBoundaryPoint e u)⟩ :: post) w =
          wedgeValue (pre ++ ⟨κ'.1, κ'.parts.2.1 (configurationBoundaryPoint e u)⟩ :: post) w ∧
        wedgeValue (pre ++ ⟨κ.1, κ.parts.2.2 (configurationBoundaryPoint e u)⟩ :: post) w =
          wedgeValue (pre ++ ⟨κ'.1, κ'.parts.2.2 (configurationBoundaryPoint e u)⟩ :: post) w := by
  refine ae_wedgeValue_eq_of_integral_eq (q := fun r => (p r : ℕ))
    (fun r => Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (p r).isLt)) hκ.1 hκ'.1 (fun θ hθ => ?_) c e
  choose β hβ using fun r => hj.1 (hθ r)
  have hβ' : ∀ r, ∀ z ∉ range j, (β r).1 z = 0 := fun r z hz => (β r).2.2 z hz
  have h1 := hκ.2 (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y
    fun h => hy (hj.2 h)⟩) hβ'
  have h2 := hκ'.2 (fun r => ⟨(β r).1, (β r).2.1, fun y hy => (β r).2.2 y
    fun h => hy (hj.2 h)⟩) hβ'
  simp only [hβ, isConfigurationIntegrable_neg, configurationIntegral_neg] at h1 h2
  exact ⟨h1.1, h2.1, mul_left_cancel₀ (pow_ne_zero k (by norm_num))
    (h1.2.symm.trans ((hv _ hβ').trans h2.2))⟩

/-- The sign of Wick's rule only depends on the parity of the total degree of the variables. -/
theorem wickSign_congr (q : Fin k → Fin (n + 1)) {d d' : ℤ} (h : Even (d - d')) :
    wickSign n q d = wickSign n q d' := by
  refine Int.negOnePow_eq_iff _ _ |>.2 ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.even_sum _ fun r _ => ?_
  obtain ⟨m, hm⟩ := h
  exact ⟨(1 + n + (q r : ℕ) : ℤ) * m, by linear_combination (1 + n + (q r : ℕ) : ℤ) * hm⟩

/-- The sum of products of kernels in Wick's rule, by their parts. -/
theorem contractionIntegrand_eq (κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k) (d : ℤ) :
    contractionIntegrand G κ₂ κ₁ d = fun x y w => ∑ q, ((wickSign n q d : ℤ) : ℂ) *
      kernelProduct G (κ₂ q).parts (κ₁ fun r => (q r).rev).parts x y w := by
  funext x y w
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

/-- It is a form of top degree. -/
theorem isTopForm_contraction (κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k) (d : ℤ) :
    IsTopForm (n := n) (contractionIntegrand G κ₂ κ₁ d) := by
  rw [contractionIntegrand_eq]
  exact Supplements.isTopForm_sum _ fun q _ =>
    Supplements.isTopForm_mul (fun _ _ => _) (isTopForm_kernelProduct _ _)

/-- **The sum of products only depends on the functions on the seam**, up to null sets. -/
theorem contraction_congr {v₂ v₂' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q}
    {v₁ v₁' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q}
    {κ₂ κ₂' κ₁ κ₁' : (Fin k → Fin (n + 1)) → SeamForm G k} {d d' : ℤ}
    (h₂ : ∀ q, IsFieldKernel G G.seam₁ false (v₂ q) (κ₂ q))
    (h₂' : ∀ q, IsFieldKernel G G.seam₁ false (v₂' q) (κ₂' q))
    (h₁ : ∀ q, IsFieldKernel G G.seam₂ true (v₁ q) (κ₁ q))
    (h₁' : ∀ q, IsFieldKernel G G.seam₂ true (v₁' q) (κ₁' q))
    (hv₂ : ∀ q, AgreeOnSeam G.seam₁ (v₂ q) (v₂' q))
    (hv₁ : ∀ q, AgreeOnSeam G.seam₂ (v₁ q) (v₁' q)) (hd : Even (d - d')) :
    (IsConfigurationIntegrable M.orientation (-G.seamOrientation)
        (contractionIntegrand G κ₂ κ₁ d) ↔
      IsConfigurationIntegrable M.orientation (-G.seamOrientation)
        (contractionIntegrand G κ₂' κ₁' d')) ∧
      configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G κ₂ κ₁ d) =
        configurationIntegral M.orientation (-G.seamOrientation)
          (contractionIntegrand G κ₂' κ₁' d') := by
  refine Supplements.configurationIntegral_congr_integrand
    (iff_of_true (isTopForm_contraction _ _ _).isConfigurationForm
      (isTopForm_contraction _ _ _).isConfigurationForm) fun x y => ?_
  filter_upwards [eventually_all.2 fun q : Fin k → Fin (n + 1) =>
      (h₂ q).ae_eq (isSeamSide_seam₁ G) (hv₂ q) (h₂' q) x y,
    eventually_all.2 fun q : Fin k → Fin (n + 1) =>
      (h₁ q).ae_eq (isSeamSide_seam₂ G) (hv₁ q) (h₁' q) x y] with u hu hu'
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun q _ => ?_)
  rw [wickSign_congr q hd]
  refine congrArg (_ • ·) ?_
  have h1 := fun post N w => hu q [] post N w
  have h2 := fun pre N w => hu' (fun r => (q r).rev) pre [] N w
  simp only [List.nil_append] at h1
  show (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ) =
    (_ + Complex.I * _ : ℂ) + Complex.I * (_ + Complex.I * _ : ℂ)
  refine congrArg₂ (fun x y : ℂ => x + Complex.I * y)
    (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ)) ?_ ?_)
    (congrArg₂ (fun x y : ℝ => (x + Complex.I * y : ℂ)) ?_ ?_)
  · exact ((h1 _ _ _).1).trans (h2 [_] _ _).1
  · exact ((h1 _ _ _).1).trans (h2 [_] _ _).2
  · exact ((h1 _ _ _).2).trans (h2 [_] _ _).1
  · exact ((h1 _ _ _).2).trans (h2 [_] _ _).2

variable (G) in
/-- The number `t` is the **term** of the integral along the seam for functions `v₂` of `k` fields
`𝔹` and `v₁` of `k` fields `𝔸`, with variables of total degree `d` between them. -/
def IsSeamTerm (v₂ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q)
    (v₁ : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q) (d : ℤ) (t : ℂ) : Prop :=
  ∃ κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k,
    (∀ q, IsFieldKernel G G.seam₁ false (v₂ q) (κ₂ q)) ∧
    (∀ q, IsFieldKernel G G.seam₂ true (v₁ q) (κ₁ q)) ∧
    IsConfigurationIntegrable M.orientation (-G.seamOrientation) (contractionIntegrand G κ₂ κ₁ d) ∧
    t = configurationIntegral M.orientation (-G.seamOrientation) (contractionIntegrand G κ₂ κ₁ d)

variable {v₂ v₂' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q}
  {v₁ v₁' : ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q} {d d' : ℤ} {t t' : ℂ}

/-- Any kernels compute the term. -/
theorem IsSeamTerm.eq_integral (h : IsSeamTerm G v₂ v₁ d t)
    {κ₂ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k}
    (h₂ : ∀ q, IsFieldKernel G G.seam₁ false (v₂' q) (κ₂ q))
    (h₁ : ∀ q, IsFieldKernel G G.seam₂ true (v₁' q) (κ₁ q))
    (hv₂ : ∀ q, AgreeOnSeam G.seam₁ (v₂ q) (v₂' q))
    (hv₁ : ∀ q, AgreeOnSeam G.seam₂ (v₁ q) (v₁' q)) (hd : Even (d - d')) :
    IsConfigurationIntegrable M.orientation (-G.seamOrientation)
        (contractionIntegrand G κ₂ κ₁ d') ∧
      t = configurationIntegral M.orientation (-G.seamOrientation)
        (contractionIntegrand G κ₂ κ₁ d') := by
  obtain ⟨μ₂, μ₁, hμ₂, hμ₁, hi, rfl⟩ := h
  have h := contraction_congr hμ₂ h₂ hμ₁ h₁ hv₂ hv₁ hd
  exact ⟨h.1.1 hi, h.2⟩

/-- **The term is unique** and only depends on the functions on the seam. -/
theorem IsSeamTerm.eq (h : IsSeamTerm G v₂ v₁ d t) (h' : IsSeamTerm G v₂' v₁' d' t')
    (hv₂ : ∀ q, AgreeOnSeam G.seam₁ (v₂ q) (v₂' q))
    (hv₁ : ∀ q, AgreeOnSeam G.seam₂ (v₁ q) (v₁' q)) (hd : Even (d - d')) : t = t' := by
  obtain ⟨μ₂, μ₁, hμ₂, hμ₁, -, rfl⟩ := h'
  exact (h.eq_integral hμ₂ hμ₁ hv₂ hv₁ hd).2

/-- Combinations of kernels. -/
theorem exists_isFieldKernel_sum {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin k → Fin (n + 1)} {J : Type*} (S : Finset J) (z : J → ℂ)
    (v : J → FieldFunction P inA p) (κ : J → SeamForm G k)
    (h : ∀ a ∈ S, IsFieldKernel G j inA (v a) (κ a)) :
    ∃ κs, IsFieldKernel G j inA (fun β => ∑ a ∈ S, z a * v a β) κs ∧ ∀ μ x y w,
      kernelProduct G κs.parts μ x y w = ∑ a ∈ S, z a * kernelProduct G (κ a).parts μ x y w ∧
        kernelProduct G μ κs.parts x y w = ∑ a ∈ S, z a * kernelProduct G μ (κ a).parts x y w := by
  obtain ⟨κs, hhom, hfs, hprod⟩ := QuantisationTheory.BVBFV.exists_kernel_sum S z
    (fun a => (κ a).parts) fun a ha => (h a ha).1
  refine ⟨.ofParts κs, ⟨?_, fun β hβ => ?_⟩, ?_⟩
  · rwa [SeamForm.parts_ofParts]
  · obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := M.orientation)
      (oN := -G.seamOrientation) S _ fun a ha => ((h a ha).2 β hβ).1.mul_left (z a)
    rw [SeamForm.parts_ofParts]
    refine ⟨(hfs _).symm ▸ h1, ?_⟩
    rw [hfs]
    refine Eq.trans ?_ h2.symm
    exact Finset.sum_congr rfl fun a ha => by
      rw [((h a ha).2 β hβ).2]
      exact (configurationIntegral_mul_left ..).symm
  · rwa [SeamForm.parts_ofParts]

/-- **The term is linear in the function of the fields `𝔹`.** -/
theorem IsSeamTerm.sum_left {J : Type*} (S : Finset J) (z : J → ℂ)
    {v : J → ∀ q : Fin k → Fin (n + 1), FieldFunction M₂ false q} {t : J → ℂ} {e : J → ℤ}
    (h : ∀ a ∈ S, IsSeamTerm G (v a) v₁ (e a) (t a)) (he : ∀ a ∈ S, Even (e a - d))
    (h₁ : ∃ κ₁ : (Fin k → Fin (n + 1)) → SeamForm G k,
      ∀ q, IsFieldKernel G G.seam₂ true (v₁ q) (κ₁ q)) :
    IsSeamTerm G (fun q β => ∑ a ∈ S, z a * v a q β) v₁ d (∑ a ∈ S, z a * t a) := by
  obtain ⟨κ₁, h₁⟩ := h₁
  choose! κ μ hκ hμ hi ht using h
  choose κs hs hprod using fun q => exists_isFieldKernel_sum S z (fun a => v a q)
    (fun a => κ a q) fun a ha => hκ a ha q
  have hF : contractionIntegrand G κs κ₁ d = fun x y w =>
      ∑ a ∈ S, z a * contractionIntegrand G (κ a) κ₁ d x y w := by
    funext x y w
    simp only [contractionIntegrand_eq, (hprod _ _ _ _ _).1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
  have hint := fun a (ha : a ∈ S) => contraction_congr (hκ a ha) (hκ a ha) (hμ a ha) h₁
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (he a ha)
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := M.orientation)
    (oN := -G.seamOrientation) S _ fun a ha => ((hint a ha).1.1 (hi a ha)).mul_left (z a)
  refine ⟨κs, κ₁, hs, h₁, hF ▸ h1, ?_⟩
  rw [hF]
  refine Eq.trans ?_ h2.symm
  exact Finset.sum_congr rfl fun a ha => by
    rw [ht a ha, (hint a ha).2]
    exact (configurationIntegral_mul_left ..).symm

/-- **The term is linear in the function of the fields `𝔸`.** -/
theorem IsSeamTerm.sum_right {J : Type*} (S : Finset J) (z : J → ℂ)
    {v : J → ∀ q : Fin k → Fin (n + 1), FieldFunction M₁ true q} {t : J → ℂ} {e : J → ℤ}
    (h : ∀ a ∈ S, IsSeamTerm G v₂ (v a) (e a) (t a)) (he : ∀ a ∈ S, Even (e a - d))
    (h₂ : ∃ κ₂ : (Fin k → Fin (n + 1)) → SeamForm G k,
      ∀ q, IsFieldKernel G G.seam₁ false (v₂ q) (κ₂ q)) :
    IsSeamTerm G v₂ (fun q β => ∑ a ∈ S, z a * v a q β) d (∑ a ∈ S, z a * t a) := by
  obtain ⟨κ₂, h₂⟩ := h₂
  choose! μ κ hμ hκ hi ht using h
  choose κs hs hprod using fun q => exists_isFieldKernel_sum S z (fun a => v a q)
    (fun a => κ a q) fun a ha => hκ a ha q
  have hF : contractionIntegrand G κ₂ κs d = fun x y w =>
      ∑ a ∈ S, z a * contractionIntegrand G κ₂ (κ a) d x y w := by
    funext x y w
    simp only [contractionIntegrand_eq, (hprod _ _ _ _ _).2, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => mul_left_comm _ _ _
  have hint := fun a (ha : a ∈ S) => contraction_congr (hμ a ha) h₂ (hκ a ha) (hκ a ha)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (he a ha)
  obtain ⟨h1, h2⟩ := configurationIntegral_finsetSum (oM := M.orientation)
    (oN := -G.seamOrientation) S _ fun a ha => ((hint a ha).1.1 (hi a ha)).mul_left (z a)
  refine ⟨κ₂, κs, h₂, hs, hF ▸ h1, ?_⟩
  rw [hF]
  refine Eq.trans ?_ h2.symm
  exact Finset.sum_congr rfl fun a ha => by
    rw [ht a ha, (hint a ha).2]
    exact (configurationIntegral_mul_left ..).symm

end BVBFV
