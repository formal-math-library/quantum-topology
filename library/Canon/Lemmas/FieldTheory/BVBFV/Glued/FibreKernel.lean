/-
The boundary terms of the exponent of the fibre integral of a glued state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelTerm
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.FieldTheory.BVBFV.SeamReversal

/-!
# The kernel of a fibre exponent

Let `S` be a quadratic functional whose derivative along a vector of either of two kinds is a
linear functional of the `𝔹`-fields, resp. of the `𝔸`-fields, and whose boundary part is that of
a kernel.  The fibre exponent has the same derivatives along the image of the source as `S`, and
the average of the exponents for a frame and for its reversal has as boundary part that of an
explicit kernel: the products of two functionals of one kind cancel, the mixed ones are external
products of forms.  For the glued exponent the two hypotheses on residual fields hold: the image
of a compatible identification is in the radical of the form of the seam, and the reversal changes
its sign.

## Main results

* `BVBFV.insertion_fibreExponent_eq_linearB`, `BVBFV.insertion_fibreExponent_eq_linearA`: the
  derivatives along the source.
* `BVBFV.fibreExponent_average_boundary`: the boundary part of the average.
* `BVBFV.pairIntegral_fibreKernel`: the periods of its kernel.
* `BVBFV.BoundaryGluing.gluedExponent_identification`,
  `BVBFV.BoundaryGluing.gluedExponent_pairReversal`: the glued exponent on residual fields.
-/

open scoped Manifold ContDiff
open Module Matrix Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]

section insertion

variable {B : GradedSpace.{0}} {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {m : ℕ} {e : Fin m → Σ g, V g} {q : Matrix (Fin m) (Fin m) ℝ}
  {ħ : ℝ} (hS : S ∈ formalFunctionals _ ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
  (hdeg : HasDegree 0 S) (hħ : ħ ≠ 0) (hdet : q.det ≠ 0)
  (hqS : ∀ r s, S [leftPoint B (e r).2, leftPoint B (e s).2] = Complex.I / ħ * (q r s : ℂ))

include hS h2 hdeg hħ hdet hqS in
/-- Along a vector of the source paired to zero with the frame, the derivative of the exponent is
that of `S`. -/
theorem insertion_fibreExponent {g : ℤ} (x : V₀ g)
    (hx : ∀ r, S [leftPoint B (e r).2, leftPoint B (Φ g x)] = 0) :
    insertion (leftPoint B x) (fibreExponent S Φ e q ħ) = sourceFunctional S Φ (Φ g x) := by
  funext l
  by_cases hl : l.length = 1
  swap
  · rw [sourceFunctional_of_length h2 _ l hl]
    exact fibreExponent_of_length h2 _ (by simpa using hl)
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl
  have hlift : ∀ r, liftCoeff S Φ e q ħ (leftPoint B x) r = 0 := fun r =>
    mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (hx s))
  show fibreExponent S Φ e q ħ [leftPoint B x, y] = _
  rw [fibreExponent_pair hS h2 hdeg hħ hdet hqS]
  simp only [hlift, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

include hS in
/-- A value on a sum of residual vectors. -/
theorem pair_leftPoint_add {g : ℤ} (v w : V g) (y : ((GradedSpace.ofDegrees V).prod B).Point) :
    S [leftPoint B (v + w), y] = S [leftPoint B v, y] + S [leftPoint B w, y] :=
  hS.1 [] [y] (Sum.inl ⟨g⟩) v w

include hS in
/-- A value on a difference of residual vectors. -/
theorem pair_leftPoint_sub {g : ℤ} (v w : V g) (y : ((GradedSpace.ofDegrees V).prod B).Point) :
    S [leftPoint B (v - w), y] = S [leftPoint B v, y] - S [leftPoint B w, y] := by
  have h := pair_leftPoint_add hS (v - w) w y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

end insertion

/-- A product of two functionals supported on single entries, on two entries. -/
theorem mul_pair_of_linear {W : GradedSpace.{0}} {f h : List W.Point → ℂ}
    (hf : ∀ l, l.length ≠ 1 → f l = 0) (hh : ∀ l, l.length ≠ 1 → h l = 0) (x y : W.Point) :
    mul f h [x, y] = f [x] * h [y] +
      koszulSign ℂ (W.degree x.1) (W.degree y.1) * (f [y] * h [x]) := by
  simp only [mul_cons, mul_nil, insertion, twist, GradedSpace.listDegree, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, hf [] (by simp),
    hf [x, y] (by simp), hh [] (by simp), hh [x, y] (by simp), mul_zero]
  simp [mul_assoc]

variable {n : ℕ} {P : PolarisedManifold n}

section source

variable {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {e : ℕ}
  {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin e]→L[ℝ] ℝ} {c : ℂ}
  (h2 : ∀ l, l.length ≠ 2 → S l = 0) {g : ℤ} {v : V g}
  (hres : ∀ h (w : V₀ h), S [leftPoint _ v, leftPoint _ (Φ h w)] = 0)

include h2 hres in
/-- A derivative given on boundary fields by a form is the functional of the `𝔹`-fields. -/
theorem sourceFunctional_eq_linearB
    (hγ : ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ v, ⟨Sum.inr j, w⟩] = c * linearB V γ [⟨Sum.inr j, w⟩]) :
    sourceFunctional S Φ v = c • linearB V₀ γ := by
  funext l
  by_cases hl : l.length = 1
  swap
  · rw [sourceFunctional_of_length h2 _ l hl, Pi.smul_apply, linearB_of_length l hl, smul_zero]
  obtain ⟨⟨i | j | j, w⟩, rfl⟩ := List.length_eq_one_iff.1 hl
  · exact (hres i.down w).trans (smul_zero c).symm
  · exact hγ (Sum.inl j) w
  · exact hγ (Sum.inr j) w

include h2 hres in
/-- A derivative given on boundary fields by a form is the functional of the `𝔸`-fields. -/
theorem sourceFunctional_eq_linearA
    (hγ : ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ v, ⟨Sum.inr j, w⟩] = c * linearA V γ [⟨Sum.inr j, w⟩]) :
    sourceFunctional S Φ v = c • linearA V₀ γ := by
  funext l
  by_cases hl : l.length = 1
  swap
  · rw [sourceFunctional_of_length h2 _ l hl, Pi.smul_apply, linearA_of_length l hl, smul_zero]
  obtain ⟨⟨i | j | j, w⟩, rfl⟩ := List.length_eq_one_iff.1 hl
  · exact (hres i.down w).trans (smul_zero c).symm
  · exact hγ (Sum.inl j) w
  · exact hγ (Sum.inr j) w

variable {m : ℕ} {f : Fin m → Σ g, V g} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ}
  (hS : S ∈ formalFunctionals _ ℂ) (hdeg : HasDegree 0 S) (hħ : ħ ≠ 0) (hdet : q.det ≠ 0)
  (hqS : ∀ r s, S [leftPoint _ (f r).2, leftPoint _ (f s).2] = Complex.I / ħ * (q r s : ℂ))
  (hker : ∀ g (w : V g) h (x : V₀ h), S [leftPoint _ w, leftPoint _ (Φ h x)] = 0)

include h2 hS hdeg hħ hdet hqS hker in
omit hres in
/-- **The derivative of the exponent along a vector of the first kind.** -/
theorem insertion_fibreExponent_eq_linearB {g : ℤ} (x : V₀ g)
    (hγ : ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ (Φ g x), ⟨Sum.inr j, w⟩] = c * linearB V γ [⟨Sum.inr j, w⟩]) :
    insertion (leftPoint (boundaryFields P) x) (fibreExponent S Φ f q ħ) = c • linearB V₀ γ :=
  (insertion_fibreExponent hS h2 hdeg hħ hdet hqS x fun _ => hker _ _ g x).trans
    (sourceFunctional_eq_linearB h2 (hker g _) hγ)

include h2 hS hdeg hħ hdet hqS hker in
omit hres in
/-- **The derivative of the exponent along a vector of the second kind.** -/
theorem insertion_fibreExponent_eq_linearA {g : ℤ} (x : V₀ g)
    (hγ : ∀ (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ (Φ g x), ⟨Sum.inr j, w⟩] = c * linearA V γ [⟨Sum.inr j, w⟩]) :
    insertion (leftPoint (boundaryFields P) x) (fibreExponent S Φ f q ħ) = c • linearA V₀ γ :=
  (insertion_fibreExponent hS h2 hdeg hħ hdet hqS x fun _ => hker _ _ g x).trans
    (sourceFunctional_eq_linearA h2 (hker g _) hγ)

end source

/-- The sign of `BVBFV.productSign` as a real number. -/
def wedgeSign (n a c : ℕ) : ℝ :=
  (-1) ^ (n + 1) * (-1) ^ (a * (1 + n + c) + (n + a + c) * (n + c))

/-- The real sign is that of an external product. -/
theorem ofReal_wedgeSign (n a c : ℕ) : (wedgeSign n a c : ℂ) = productSign n a c := by
  simp [wedgeSign, productSign]

/-- The sign squares to one. -/
theorem wedgeSign_mul_self (n a c : ℕ) : wedgeSign n a c * wedgeSign n a c = 1 := by
  simp only [wedgeSign, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- A finite sum of smooth kernels is smooth. -/
private theorem isSmoothForm_kernelSum {ι : Type*} (t : Finset ι) {e : ℕ}
    {K : ι → (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}
    (hK : ∀ i ∈ t, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (K i)) :
    Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (∑ i ∈ t, K i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    exact Manifold.isSmoothForm_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (hK i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hK j (Finset.mem_insert_of_mem hj))

section kernel

variable {m : ℕ} {p p' : Fin m → ℕ}

/-- The part of the kernel of a fibre exponent which comes from two members of the frame. -/
def fibreKernelTerm (q : Matrix (Fin m) (Fin m) ℝ)
    (α : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p r)]→L[ℝ] ℝ)
    (β : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p' r)]→L[ℝ] ℝ) (r s : Fin m) :
    (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ :=
  if h : p s + p' r = n then
    (-(q⁻¹ r s * wedgeSign n (p s) (p' r))) • castForm h (externalWedge (α s) (β r))
  else 0

/-- The kernel of the average of two reversed fibre exponents: `k₀` and the mixed external
products of the forms along the frame. -/
def fibreKernel (k₀ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ)
    (q : Matrix (Fin m) (Fin m) ℝ)
    (α : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p r)]→L[ℝ] ℝ)
    (β : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p' r)]→L[ℝ] ℝ) :
    (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ :=
  k₀ + ∑ rs : Fin m × Fin m, fibreKernelTerm q α β rs.1 rs.2

variable {q : Matrix (Fin m) (Fin m) ℝ}
  {α : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p r)]→L[ℝ] ℝ}
  {β : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p' r)]→L[ℝ] ℝ}
  {k₀ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
  (hα : ∀ r, Manifold.IsSmoothForm (𝓡 n) (α r)) (hβ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (β r))
  (hk₀ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k₀)

include hα hβ in
/-- A term of the kernel is smooth. -/
theorem isSmoothForm_fibreKernelTerm (r s : Fin m) :
    Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (fibreKernelTerm q α β r s) := by
  unfold fibreKernelTerm
  split_ifs with h
  · exact (isSmoothForm_castForm h (isSmoothForm_externalWedge (hα s) (hβ r))).const_smul _
  · exact Manifold.isSmoothForm_zero

include hα hβ hk₀ in
/-- **The kernel is smooth.** -/
theorem isSmoothForm_fibreKernel :
    Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (fibreKernel k₀ q α β) :=
  hk₀.add (isSmoothForm_kernelSum _ fun _ _ => isSmoothForm_fibreKernelTerm hα hβ _ _)

/-- **The kernel is supported where `k₀` and the forms are.** -/
theorem fibreKernel_eq_zero {z : P.N × P.N} (hz : z ∉ P.bPart ×ˢ P.aPart)
    (hk₀0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k₀ z = 0) (hα0 : ∀ r, ∀ x ∉ P.bPart, α r x = 0)
    (hβ0 : ∀ r, ∀ x ∉ P.aPart, β r x = 0) : fibreKernel k₀ q α β z = 0 := by
  rw [fibreKernel, Pi.add_apply, hk₀0 z hz, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun rs _ => ?_
  unfold fibreKernelTerm
  split_ifs with h
  swap
  · rfl
  have h0 : castForm h (externalWedge (α rs.2) (β rs.1)) z = 0 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [castForm_apply]
    by_cases h1 : z.1 ∈ P.bPart
    · rw [externalWedge_congr_right (φ' := (0 : ℝ) • β rs.1) (by
          show β rs.1 z.2 = (0 : ℝ) • β rs.1 z.2
          rw [hβ0 rs.1 z.2 fun h => hz ⟨h1, h⟩, smul_zero]), externalWedge_smul_right, zero_smul]
      rfl
    · rw [externalWedge_congr
        (θ' := (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p rs.2)]→L[ℝ] ℝ))
        (hα0 rs.2 z.1 h1), externalWedge_zero_left]
      rfl
  rw [Pi.smul_apply, h0, smul_zero]

/-- The integral against the zero kernel. -/
theorem pairIntegral_zero {e a b : ℕ} (θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ)
    (φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin b]→L[ℝ] ℝ) :
    pairIntegral (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ)
      θ φ = 0 := by
  rw [← zero_smul ℝ
    (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ),
    pairIntegral_smul, zero_mul]

/-- The integral against a sum of kernels. -/
theorem pairIntegral_sum {ι : Type*} (t : Finset ι) {e a b : ℕ}
    {K : ι → (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}
    (hK : ∀ i ∈ t, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (K i))
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    {φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin b]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) (hφ : Manifold.IsSmoothForm (𝓡 n) φ) :
    pairIntegral (∑ i ∈ t, K i) θ φ = ∑ i ∈ t, pairIntegral (K i) θ φ := by
  classical
  induction t using Finset.induction with
  | empty => simp [pairIntegral_zero]
  | insert i t hi ih =>
    have ht : ∀ j ∈ t, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (K j) :=
      fun j hj => hK j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, pairIntegral_add
      (hK i (Finset.mem_insert_self i t)) (isSmoothForm_kernelSum t ht) hθ hφ, ih ht]

include hα hβ hk₀ in
/-- **The periods of the kernel.** -/
theorem pairIntegral_fibreKernel {a b : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    {φ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin b]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) (hφ : Manifold.IsSmoothForm (𝓡 n) φ) :
    pairIntegral (fibreKernel k₀ q α β) θ φ = pairIntegral k₀ θ φ -
      ∑ r, ∑ s, if p s + p' r = n then q⁻¹ r s * wedgeSign n (p s) (p' r) *
        (boundaryWedgeIntegral θ (α s) * boundaryWedgeIntegral (β r) φ) else 0 := by
  have hterms := fun (rs : Fin m × Fin m) (_ : rs ∈ Finset.univ) =>
    isSmoothForm_fibreKernelTerm (q := q) hα hβ rs.1 rs.2
  rw [fibreKernel, pairIntegral_add hk₀ (isSmoothForm_kernelSum _ hterms) hθ hφ,
    pairIntegral_sum _ hterms hθ hφ, Fintype.sum_prod_type, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun r _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold fibreKernelTerm
  split_ifs with h
  · rw [pairIntegral_smul, pairIntegral_castForm,
      pairIntegral_externalWedge (hα s) (hβ r) hθ hφ]
    ring
  · rw [pairIntegral_zero, neg_zero]

end kernel

/-- The functional of a sum of kernels. -/
theorem kernelTermFunctional_sum {ι : Type*} (t : Finset ι) {e : ℕ}
    {K : ι → (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}
    (hK : ∀ i ∈ t, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (K i)) :
    kernelTermFunctional V (∑ i ∈ t, K i) = ∑ i ∈ t, kernelTermFunctional V (K i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, ← zero_smul ℝ
      (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ),
      kernelTermFunctional_smul, Complex.ofReal_zero, zero_smul]
  | insert i t hi ih =>
    have ht : ∀ j ∈ t, Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) (K j) :=
      fun j hj => hK j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, kernelTermFunctional_add
      (hK i (Finset.mem_insert_self i t)) (isSmoothForm_kernelSum t ht), ih ht]

/-- The functional of a kernel on boundary fields does not depend on the residual fields. -/
theorem kernelTermFunctional_boundary {e : ℕ}
    (k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ)
    (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
    (w : (boundaryFields P).space j') :
    kernelTermFunctional V₀ k [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
      kernelTermFunctional V k [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
  rcases j with i | i <;> rcases j' with i' | i' <;> rfl

section average

variable {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
  {Φ : ∀ g, V₀ g →ₗ[ℝ] V g} {m : ℕ} {f : Fin m → Σ g, V g}
  {eA eB : ∀ r, V (f r).1} {q : Matrix (Fin m) (Fin m) ℝ} {ħ : ℝ} {p p' : Fin m → ℕ}
  {α : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p r)]→L[ℝ] ℝ}
  {β : ∀ r, (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin (p' r)]→L[ℝ] ℝ}
  {k₀ : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}

/-- The product of the two linear functionals vanishes on fields of opposite degrees unless the
degrees of the forms add to `n`. -/
theorem linearB_mul_linearA_eq_zero {a c : ℕ} (h : a + c ≠ n)
    (A : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ)
    (C : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin c]→L[ℝ] ℝ)
    (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (hxy : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1 +
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1 = 0) :
    linearB V A [x] * linearA V C [y] = 0 := by
  by_cases hx : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1 = (a : ℤ) - 1
  · exact mul_eq_zero_of_right _ (hasDegree_linearA _ (by
      simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      omega))
  · exact mul_eq_zero_of_left (hasDegree_linearB _ (by
      simpa [GradedSpace.listDegree] using hx)) _

/-- The value of a term of the kernel on two fields of opposite degrees. -/
theorem kernelTermFunctional_fibreKernelTerm (hα : ∀ r, Manifold.IsSmoothForm (𝓡 n) (α r))
    (hβ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (β r)) (r s : Fin m)
    (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (hxy : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1 +
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1 = 0) :
    kernelTermFunctional V (fibreKernelTerm q α β r s) [x, y] =
      -((q⁻¹ r s : ℂ) * (linearB V (α s) [x] * linearA V (β r) [y] +
        koszulSign ℂ (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1)
          (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1) *
          (linearB V (α s) [y] * linearA V (β r) [x]))) := by
  unfold fibreKernelTerm
  split_ifs with h
  · have hw : productSign n (p s) (p' r) * productSign n (p s) (p' r) = 1 := by
      rw [← ofReal_wedgeSign, ← Complex.ofReal_mul, wedgeSign_mul_self, Complex.ofReal_one]
    rw [kernelTermFunctional_smul, kernelTermFunctional_externalWedge h (hα s) (hβ r),
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_pair_of_linear linearB_of_length linearA_of_length, Complex.ofReal_neg,
      Complex.ofReal_mul, ofReal_wedgeSign]
    linear_combination (-(q⁻¹ r s : ℂ) * (linearB V (α s) [x] * linearA V (β r) [y] +
      koszulSign ℂ (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1)
        (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1) *
        (linearB V (α s) [y] * linearA V (β r) [x]))) * hw
  · rw [linearB_mul_linearA_eq_zero h _ _ x y hxy,
      linearB_mul_linearA_eq_zero h _ _ y x ((add_comm _ _).trans hxy),
      ← zero_smul ℝ (0 : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ),
      kernelTermFunctional_smul]
    simp

/-- The average of two shifts through opposite matrices along sums and differences keeps the
mixed products only. -/
theorem average_shift (hħ : ħ ≠ 0) (Q : Fin m → Fin m → ℂ) (Bx Ax By Ay : Fin m → ℂ) (ε S₀ : ℂ)
    (hswap : ∀ r s, Q s r * (Ax r * By s) = Q r s * (ε * (By s * Ax r))) :
    (1 / 2 : ℂ) * (S₀ + ∑ r, (Complex.I * ħ * ∑ s, Q r s *
        (Complex.I / ħ * Bx s + Complex.I / ħ * Ax s)) *
          (Complex.I / ħ * By r + Complex.I / ħ * Ay r) +
      (S₀ + ∑ r, (Complex.I * ħ * ∑ s, -Q r s *
        (Complex.I / ħ * Bx s - Complex.I / ħ * Ax s)) *
          (Complex.I / ħ * By r - Complex.I / ħ * Ay r))) =
      S₀ + Complex.I / ħ * ∑ r, ∑ s, -(Q r s * (Bx s * Ay r + ε * (By s * Ax r))) := by
  have hħ' : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hc : Complex.I * ħ * (Complex.I / ħ) = -1 := by
    field_simp
    exact Complex.I_sq
  have hsum : ∑ r, ∑ s, Q r s * (ε * (By s * Ax r)) = ∑ r, ∑ s, Q r s * (Ax s * By r) := by
    rw [Finset.sum_comm (f := fun r s => Q r s * (Ax s * By r))]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => (hswap r s).symm
  have hR : ∑ r, ∑ s, -(Q r s * (Bx s * Ay r + ε * (By s * Ax r))) =
      ∑ r, ∑ s, -(Q r s * (Bx s * Ay r + Ax s * By r)) := by
    simp only [mul_add, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, hsum]
  rw [hR]
  refine (show _ = S₀ + (1 / 2 : ℂ) * ∑ r, ((Complex.I * ħ * ∑ s, Q r s *
      (Complex.I / ħ * Bx s + Complex.I / ħ * Ax s)) *
        (Complex.I / ħ * By r + Complex.I / ħ * Ay r) +
    (Complex.I * ħ * ∑ s, -Q r s * (Complex.I / ħ * Bx s - Complex.I / ħ * Ax s)) *
      (Complex.I / ħ * By r - Complex.I / ħ * Ay r)) from by
    rw [Finset.sum_add_distrib]; ring).trans ?_
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine congrArg (S₀ + ·) (Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_)
  linear_combination (Q r s * (Complex.I / ħ) * (Bx s * Ay r + Ax s * By r)) * hc

/-- **The boundary part of the average of the exponents of a frame and of its reversal** is that
of the kernel `fibreKernel`. -/
theorem fibreExponent_average_boundary (hS : S ∈ formalFunctionals _ ℂ)
    (h2 : ∀ l, l.length ≠ 2 → S l = 0) (hdeg : HasDegree 0 S) (hħ : ħ ≠ 0) (hdet : q.det ≠ 0)
    (hqS : ∀ r s, S [leftPoint _ (f r).2, leftPoint _ (f s).2] = Complex.I / ħ * (q r s : ℂ))
    (hqS' : ∀ r s, S [leftPoint _ (eA r - eB r), leftPoint _ (eA s - eB s)] =
      Complex.I / ħ * ((-q) r s : ℂ))
    (hsplit : ∀ r, (f r).2 = eA r + eB r)
    (hα : ∀ r, Manifold.IsSmoothForm (𝓡 n) (α r)) (hβ : ∀ r, Manifold.IsSmoothForm (𝓡 n) (β r))
    (hk₀ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k₀)
    (hA : ∀ r (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ (eA r), ⟨Sum.inr j, w⟩] =
        Complex.I / ħ * linearB V (α r) [⟨Sum.inr j, w⟩])
    (hB : ∀ r (j : (boundaryFields P).Index) (w : (boundaryFields P).space j),
      S [leftPoint _ (eB r), ⟨Sum.inr j, w⟩] =
        Complex.I / ħ * linearA V (β r) [⟨Sum.inr j, w⟩])
    (hk : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
    (w : (boundaryFields P).space j') :
    ((1 / 2 : ℂ) • (fibreExponent S Φ f q ħ +
        fibreExponent S Φ (fun r => ⟨(f r).1, eA r - eB r⟩) (-q) ħ))
      [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] = Complex.I / ħ *
        kernelTermFunctional V₀ (fibreKernel k₀ q α β) [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
  have hdet' : (-q).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hdet
  have hinv : (-q)⁻¹ = -q⁻¹ := Matrix.inv_eq_right_inv (by
    rw [neg_mul_neg, Matrix.mul_nonsing_inv q (Ne.isUnit hdet)])
  rw [kernelTermFunctional_boundary (V := V), Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases hd : (boundaryFields P).degree j + (boundaryFields P).degree j' = 0
  swap
  · have hne : ∀ k : ℤ, k = 0 →
        (boundaryFields P).degree j + ((boundaryFields P).degree j' + 0) ≠ k := fun k hk' => by
      rw [hk', add_zero]; exact hd
    rw [hasDegree_fibreExponent (Φ := Φ) hdeg hħ hdet hqS [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩]
        (hne 0 rfl),
      hasDegree_fibreExponent (Φ := Φ) (e := fun r => ⟨(f r).1, eA r - eB r⟩) hdeg hħ hdet' hqS'
        [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] (hne 0 rfl),
      hasDegree_kernelTermFunctional [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] (hne _ (sub_self _))]
    simp
  rw [fibreExponent_pair hS h2 hdeg hħ hdet hqS,
    fibreExponent_pair (e := fun r => ⟨(f r).1, eA r - eB r⟩) hS h2 hdeg hħ hdet' hqS']
  simp only [liftCoeff, hinv, Matrix.neg_apply, Complex.ofReal_neg, fibrePoint, hsplit,
    pair_leftPoint_add hS, pair_leftPoint_sub hS, hA, hB]
  have hħc : Complex.I / (ħ : ℂ) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 hħ)
  rw [average_shift hħ (fun r s => (q⁻¹ r s : ℂ))
    (fun s => linearB V (α s) [⟨Sum.inr j, v⟩]) (fun s => linearA V (β s) [⟨Sum.inr j, v⟩])
    (fun s => linearB V (α s) [⟨Sum.inr j', w⟩]) (fun s => linearA V (β s) [⟨Sum.inr j', w⟩])
    (koszulSign ℂ ((boundaryFields P).degree j) ((boundaryFields P).degree j'))]
  · have hterms := fun (rs : Fin m × Fin m) (_ : rs ∈ Finset.univ) =>
      isSmoothForm_fibreKernelTerm (q := q) hα hβ rs.1 rs.2
    rw [fibreKernel, kernelTermFunctional_add hk₀ (isSmoothForm_kernelSum _ hterms),
      kernelTermFunctional_sum _ hterms, Pi.add_apply, Finset.sum_apply, Fintype.sum_prod_type,
      hk j j' v w, mul_add]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => ?_))
    exact (kernelTermFunctional_fibreKernelTerm hα hβ r s ⟨Sum.inr j, v⟩ ⟨Sum.inr j', w⟩ hd).symm
  · intro r s
    by_cases hr : linearA V (β r) [⟨Sum.inr j, v⟩] = 0
    · simp [hr]
    by_cases hs : linearB V (α s) [⟨Sum.inr j', w⟩] = 0
    · simp [hs]
    have hx : (f r).1 + (boundaryFields P).degree j = 0 := by
      by_contra hne
      exact mul_ne_zero hħc hr ((hB r j v).symm.trans
        (hdeg [leftPoint _ (eB r), ⟨Sum.inr j, v⟩] fun h => hne (by
          change (f r).1 + ((boundaryFields P).degree j + 0) = 0 at h
          rwa [add_zero] at h)))
    have hy : (f s).1 + (boundaryFields P).degree j' = 0 := by
      by_contra hne
      exact mul_ne_zero hħc hs ((hA s j' w).symm.trans
        (hdeg [leftPoint _ (eA s), ⟨Sum.inr j', w⟩] fun h => hne (by
          change (f s).1 + ((boundaryFields P).degree j' + 0) = 0 at h
          rwa [add_zero] at h)))
    rw [inv_apply_symm (deg := fun t => (f t).1) hdet
      (fun a c => fibreMatrix_even hdeg hħ hqS a c)
      (fun a c => fibreMatrix_symm hS hħ hqS a c) r s, Complex.ofReal_mul,
      show (boundaryFields P).degree j = -(f r).1 by omega,
      show (boundaryFields P).degree j' = -(f s).1 by omega]
    simp only [koszulSign, neg_mul, mul_neg, neg_neg, Complex.ofReal_intCast]
    ring

end average

namespace BoundaryGluing

variable {P₁ P₂ : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) (G₁ : GaugeFixing P₁)
  (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)

/-- **The image of a compatible identification is in the radical of the glued exponent on
residual fields.** -/
theorem gluedExponent_identification
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂)
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (x : ResidualFields P h) :
    G.gluedExponent G₁ G₂ hħ [leftPoint _ v, leftPoint _ (Φ h x)] = 0 := by
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ G₁ G₂
  have hQ := G.differential_apply G₁ G₂ hD
  have h0 : G.seamBilin h g (Φ h x) v = 0 := by
    rw [← hQ, G.differential_identification hb₁ hb₂ hQ hΦ, map_zero, LinearMap.zero_apply]
  refine ((G.isQuadratic_gluedExponent G₁ G₂ hħ).1.2.2 [] [] (leftPoint _ v)
    (leftPoint _ (Φ h x))).trans (mul_eq_zero_of_right _ ?_)
  refine (G.gluedExponent_residual G₁ G₂ hħ (Φ h x) v).trans ?_
  rw [G.seamForm_eq, h0, Complex.ofReal_zero, mul_zero]

/-- **The reversal changes the sign of the glued exponent on residual fields.** -/
theorem gluedExponent_pairReversal {g h : ℤ} (v : PairResidual P₁ P₂ g)
    (w : PairResidual P₁ P₂ h) :
    G.gluedExponent G₁ G₂ hħ
        [leftPoint _ (pairReversal P₁ P₂ g v), leftPoint _ (pairReversal P₁ P₂ h w)] =
      -G.gluedExponent G₁ G₂ hħ [leftPoint _ v, leftPoint _ w] := by
  simp only [G.gluedExponent_residual G₁ G₂ hħ, G.seamForm_eq, G.seamBilin_classReversal,
    Complex.ofReal_neg, mul_neg]

/-- A field of the two pieces is a sum of one of each kind, and its reversal is their
difference. -/
theorem exists_kinds_pairReversal {g : ℤ} (v : PairResidual P₁ P₂ g) :
    ∃ a b : PairResidual P₁ P₂ g, (a.1.2 = 0 ∧ a.2.2 = 0) ∧ (b.1.1 = 0 ∧ b.2.1 = 0) ∧
      v = a + b ∧ pairReversal P₁ P₂ g v = a - b :=
  ⟨((v.1.1, 0), (v.2.1, 0)), ((0, v.1.2), (0, v.2.2)), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm)
      (Prod.ext (add_zero _).symm (zero_add _).symm),
    Prod.ext (Prod.ext (sub_zero _).symm (zero_sub _).symm)
      (Prod.ext (sub_zero _).symm (zero_sub _).symm)⟩

end BoundaryGluing

end BVBFV
