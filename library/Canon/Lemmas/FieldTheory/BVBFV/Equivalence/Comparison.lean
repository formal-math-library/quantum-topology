/-
The state of abelian BF theory is determined up to equivalence by periods.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.KernelNondegenerate
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.RepresentativeFamily

/-!
# Comparison of two solutions

Two solutions of the master equation, whose derivatives along dual isotropic bases `x`, `y` of
the residual fields are functionals of closed forms `α`, `β` and whose boundary part is the
functional of a kernel, give cohomologous states when the periods of `α` and `β` agree and the
periods of the kernels agree on the forms orthogonal to `α`, resp. `β`.

Route: primitives of the differences of `α`, resp. `β`, change the representatives along `y`, resp.
`x`.  What remains is a closed kernel with vanishing periods, an exact change.

## Main results

* `BVBFV.areCohomologous_exp_of_periods`: the comparison.
-/

open scoped Manifold ContDiff
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S₀ S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The real factor which turns a primitive into a change of representative of strength `i/ħ`. -/
theorem exists_real_scale (hħ : ħ ≠ 0) (d : ℤ) :
    ∃ r t : ℝ, boundaryCoeff n ħ * koszulSign ℂ 1 (-1 - d) * r = Complex.I / ħ ∧
      (ħ : ℂ) ^ 2 * koszulSign ℂ d d * r = t := by
  refine ⟨(-1) ^ (n + 1) * koszulSign ℝ 1 (-1 - d) / ħ ^ 2,
    ħ ^ 2 * koszulSign ℝ d d * ((-1) ^ (n + 1) * koszulSign ℝ 1 (-1 - d) / ħ ^ 2), ?_,
    by simp [koszulSign]⟩
  have hk := koszulSign_mul_self (R := ℂ) 1 (-1 - d)
  have hc : ((koszulSign ℝ 1 (-1 - d) : ℝ) : ℂ) = koszulSign ℂ 1 (-1 - d) := by simp [koszulSign]
  have hn : ((-1 : ℂ) ^ (n + 1)) * (-1) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have hh : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  push_cast [hc]
  rw [boundaryCoeff]
  field_simp
  linear_combination (koszulSign ℂ 1 (-1 - d) * koszulSign ℂ 1 (-1 - d)) * hn + hk

/-- A functional on pairs is fixed by its derivatives along residual vectors and its values on
pairs of boundary fields. -/
theorem eq_of_boundary_pairs
    {f g : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals _ ℂ) (hg : g ∈ formalFunctionals _ ℂ)
    (hlen : ∀ l, l.length ≠ 2 → f l = g l)
    (hins : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) f =
      insertion (leftPoint (boundaryFields P) v) g)
    (hbd : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'),
      f [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] = g [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩]) : f = g := by
  funext l
  rcases l with _ | ⟨⟨i, v⟩, _ | ⟨⟨j, w⟩, _ | ⟨u, l⟩⟩⟩
  · exact hlen _ (by simp)
  · exact hlen _ (by simp)
  · rcases i with ⟨⟨k⟩⟩ | i
    · exact congrFun (hins k v) [⟨j, w⟩]
    rcases j with ⟨⟨k⟩⟩ | j
    · rw [← List.nil_append (_ :: _ :: _), hf.2.2 [] [], hg.2.2 [] []]
      exact congrArg _ (congrFun (hins k w) [⟨Sum.inr i, v⟩])
    · exact hbd i j v w
  · exact hlen _ (by simp)

/-- Scaling keeps the vanishing of a derivative. -/
theorem insertion_smul_eq_zero
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    {x : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point}
    (h : insertion x f = 0) (r : ℂ) : insertion x (r • f) = 0 := funext fun l => by
  show r • f (x :: l) = 0
  rw [show f (x :: l) = 0 from congrFun h l, smul_zero]

/-- Subtraction in the first form of a period. -/
theorem boundaryWedgeIntegral_sub_left {e r : ℕ}
    {γ γ' : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ}
    {θ : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin r]→L[ℝ] ℝ}
    (hγ : Manifold.IsSmoothForm (𝓡 n) γ) (hγ' : Manifold.IsSmoothForm (𝓡 n) γ')
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) :
    boundaryWedgeIntegral (γ - γ') θ =
      boundaryWedgeIntegral γ θ - boundaryWedgeIntegral γ' θ := by
  have h := integral_wedgeForms_add_left P.boundaryOrientation (hγ.sub hγ') hγ' hθ
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- Two solutions which differ by boundary terms differ by closed ones. -/
theorem derivation_eq_zero_of_master (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    {W : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hm : W ∈ formalFunctionals _ ℂ) (hev : ∀ a, twist a W = W)
    (h0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) W = 0)
    (h2 : ∀ l, l.length ≠ 2 → W l = 0) (h : IsSolution b ħ S)
    (hW : quantumOperator b ħ (exp (S + W)) = 0) :
    derivation (boundaryDerivative P) W = 0 := by
  have hexp : ∀ a, twist a (exp W) = koszulSign ℂ a 0 • exp W := fun a => by
    rw [twist_exp hev, koszulSign_zero_right, one_smul]
  have hexp0 : ∀ (k : ℤ) (v : V k), insertion (leftPoint (boundaryFields P) v) (exp W) = 0 :=
    fun k v => funext fun l => by
      show exp W (_ :: l) = 0
      rw [exp_cons hev, h0, zero_mul']
      rfl
  rw [add_comm, exp_add hev h.twist_eq, quantumOperator_eq (mul_mem (exp_mem hm) (exp_mem h.mem)),
    laplacian_mul_of_insertion_eq_zero hb hexp hexp0, derivation_mul, hexp, derivation_exp _ hev,
    mul_assoc', ← exp_add hev h.twist_eq] at hW
  simp only [koszulSign_zero_right, one_smul] at hW
  have hQ : mul (exp W) ((ħ : ℂ) ^ 2 • laplacian b (exp S)) +
      mul (exp W) (boundaryCoeff n ħ • derivation (boundaryDerivative P) (exp S)) = 0 := by
    rw [← mul_add', ← quantumOperator_eq (exp_mem h.mem), h.master, mul_zero']
  rw [mul_smul', mul_smul'] at hQ
  rw [smul_add, add_left_comm, hQ, add_zero] at hW
  have hD := (smul_eq_zero.1 hW).resolve_left (boundaryCoeff_ne_zero hħ)
  have hlen := derivation_eq_zero_of_length (boundaryDerivative P) h2
  funext l
  rcases l with _ | ⟨u, _ | ⟨u', _ | ⟨u'', l⟩⟩⟩
  · exact hlen _ (by simp)
  · exact hlen _ (by simp)
  · have := congrFun hD [u, u']
    simpa [mul, splits, exp, pow, one, hlen [u] (by simp), hlen [u'] (by simp),
      hlen [] (by simp)] using this
  · exact hlen _ (by simp)

/-- **Two solutions with the same periods give cohomologous states.** -/
theorem areCohomologous_exp_of_periods (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T)
    (h₀ : IsSolution b ħ S₀) (h : IsSolution b ħ S)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {g : ι → ℤ} (x : ∀ i, V (g i))
    (y : ∀ i, V (-1 - g i))
    (hxx : ∀ i j, b (g i) (g j) (x i) (x j) = 0)
    (hyy : ∀ i j, b (-1 - g i) (-1 - g j) (y i) (y j) = 0)
    (hxy : ∀ i j, b (g i) (-1 - g j) (x i) (y j) = if i = j then 1 else 0)
    (hspan : ∀ d, Submodule.span ℝ
      ({v : V d | ∃ i, (⟨g i, x i⟩ : Σ e, V e) = ⟨d, v⟩} ∪
        {v : V d | ∃ i, (⟨-1 - g i, y i⟩ : Σ e, V e) = ⟨d, v⟩}) = ⊤)
    {p q : ι → ℕ} (hp : ∀ i, (p i : ℤ) = 1 - g i) (hq : ∀ i, (q i : ℤ) = (n : ℤ) + g i)
    {α₀ α : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (p i)]→L[ℝ] ℝ}
    {β₀ β : ∀ i, (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin (q i)]→L[ℝ] ℝ}
    (hα₀ : ∀ i, α₀ i ∈ supportedCocycles (a := n) P.bPart (p i))
    (hα : ∀ i, α i ∈ supportedCocycles (a := n) P.bPart (p i))
    (hβ₀ : ∀ i, β₀ i ∈ supportedCocycles (a := n) P.aPart (q i))
    (hβ : ∀ i, β i ∈ supportedCocycles (a := n) P.aPart (q i))
    (hS₀x : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S₀ =
      (Complex.I / ħ) • linearB V (α₀ i))
    (hSx : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S =
      (Complex.I / ħ) • linearB V (α i))
    (hS₀y : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S₀ =
      (Complex.I / ħ) • linearA V (β₀ i))
    (hSy : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S =
      (Complex.I / ħ) • linearA V (β i))
    (hαper : ∀ i, ∀ r, p i + r = n → ∀ θ ∈ supportedCocycles (a := n) P.bPart r,
      boundaryWedgeIntegral θ (α i) = boundaryWedgeIntegral θ (α₀ i))
    (hβper : ∀ i, ∀ r, q i + r = n → ∀ φ ∈ supportedCocycles (a := n) P.aPart r,
      boundaryWedgeIntegral (β i) φ = boundaryWedgeIntegral (β₀ i) φ)
    {k₀ k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin n]→L[ℝ] ℝ}
    (hk₀ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k₀)
    (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hk₀0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k₀ z = 0) (hk0 : ∀ z ∉ P.bPart ×ˢ P.aPart, k z = 0)
    (hS₀k : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    (hSk : ∀ (j j' : (boundaryFields P).Index) (v : (boundaryFields P).space j)
      (w : (boundaryFields P).space j'), S [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
        Complex.I / ħ * kernelTermFunctional V k [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩])
    (hkper : ∀ r r', r + r' = n →
      ∀ θ ∈ supportedCocycles (a := n) P.bPart r, (∀ i, boundaryWedgeIntegral θ (α₀ i) = 0) →
      ∀ φ ∈ supportedCocycles (a := n) P.aPart r', (∀ i, boundaryWedgeIntegral (β₀ i) φ = 0) →
        pairIntegral k θ φ = pairIntegral k₀ θ φ) :
    AreCohomologous b ħ (fun e => T e • exp S₀) (fun e => T e • exp S) := by
  classical
  set c : ℂ := Complex.I / ħ with hc
  have hc0 : c ≠ 0 := div_ne_zero Complex.I_ne_zero (by exact_mod_cast hħ)
  have hsub : ∀ {e : ℕ} {s : Set P.N}
      {θ θ' : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin e]→L[ℝ] ℝ},
      θ ∈ supportedCocycles (a := n) s e → θ' ∈ supportedCocycles (a := n) s e →
        θ - θ' ∈ supportedCocycles (a := n) s e := fun h h' => Submodule.sub_mem _ h h'
  have hδα : ∀ i r, p i + r = n → ∀ θ ∈ supportedCocycles (a := n) P.bPart r,
      boundaryWedgeIntegral (α i - α₀ i) θ = 0 := fun i r hr θ hθ => by
    have e := boundaryWedgeIntegral_sub_left (supportedCocycles_spec (hα i)).1
      (supportedCocycles_spec (hα₀ i)).1 (supportedCocycles_spec hθ).1
    rw [e, boundaryWedgeIntegral_comm (α i), boundaryWedgeIntegral_comm (α₀ i),
      hαper i r hr θ hθ, sub_self]
  have hδβ : ∀ i r, q i + r = n → ∀ φ ∈ supportedCocycles (a := n) P.aPart r,
      boundaryWedgeIntegral (β i - β₀ i) φ = 0 := fun i r hr φ hφ => by
    rw [boundaryWedgeIntegral_sub_left (supportedCocycles_spec (hβ i)).1
      (supportedCocycles_spec (hβ₀ i)).1 (supportedCocycles_spec hφ).1, hβper i r hr φ hφ,
      sub_self]
  -- the changes along `y`
  choose ry ty hry hty using fun i => exists_real_scale (n := n) hħ (-1 - g i)
  choose A hA hAker using fun i => exists_linearB_primitive (V := V) (m := -1 - g i)
    (by have := hp i; omega) (hsub (hα i) (hα₀ i)) (hδα i)
  choose k₁ hk₁ hk₁0 hk₁T hk₁P using fun i =>
    hAker i (hβ₀ i) (by have := hq i; omega) (ty i)
  obtain ⟨K₁, hK₁, hK₁0, hK₁T, hK₁P⟩ := exists_kernel_sum (V := V) Finset.univ hk₁ hk₁0
  set U₁ := fun i => representativeChange b ħ (y i) ((ry i : ℂ) • A i) S₀
  obtain ⟨hS₁, he₁, hins₁⟩ := h₀.add_sum_representativeChange (z := y)
    (a := fun i => (ry i : ℂ) • A i)
    (a' := fun i => (ry i : ℂ) • linearB V (α i - α₀ i)) hb hT hyy
    (fun i => (hA i).smul _)
    (fun i k v => insertion_smul_eq_zero (insertion_linearB k v) _)
    (fun i => (hasKernels_linearB (supportedCocycles_spec (hsub (hα i) (hα₀ i))).1).smul _)
    (fun i k v => by rw [hS₀y i]; exact insertion_smul_eq_zero (insertion_linearA k v) _)
    (fun i => by
      rw [hS₀y i, derivation_smul, derivation_linearA_of_closed (supportedCocycles_spec (hβ₀ i)).1
        (supportedCocycles_spec (hβ₀ i)).2, smul_zero]) Finset.univ
  set S₁ := S₀ + ∑ i, U₁ i
  have hyx : ∀ i j, b (-1 - g i) (g j) (y i) (x j) = if i = j then 1 else 0 := fun i j => by
    rw [hb.2.2.2.1, hxy j i]
    simp [eq_comm]
  have hS₁x : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S₁ = c • linearB V (α i) :=
    fun i => by
    rw [hins₁, hS₀x i, Finset.sum_eq_single i (fun j _ hj => by rw [hyx j i, if_neg hj]; simp)
      (fun hi => absurd (Finset.mem_univ i) hi), hyx i i, if_pos rfl, smul_smul,
      Complex.ofReal_one, mul_one, hry i, ← smul_add, ← linearB_add (supportedCocycles_spec
        (hα₀ i)).1 (supportedCocycles_spec (hsub (hα i) (hα₀ i))).1, add_sub_cancel]
  have hS₁y : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S₁ = c • linearA V (β₀ i) :=
    fun i => by
    rw [hins₁, hS₀y i, Finset.sum_eq_zero (fun j _ => by rw [hyy j i]; simp), add_zero]
  -- the changes along `x`
  choose rx tx hrx htx using fun i => exists_real_scale (n := n) hħ (g i)
  choose B hB hBker using fun i => exists_linearA_primitive (V := V) (m := g i) (hq i)
    (hsub (hβ i) (hβ₀ i)) (hδβ i)
  choose k₂ hk₂ hk₂0 hk₂T hk₂P using fun i =>
    hBker i (hα i) (by have := hp i; omega) (tx i)
  obtain ⟨K₂, hK₂, hK₂0, hK₂T, hK₂P⟩ := exists_kernel_sum (V := V) Finset.univ hk₂ hk₂0
  set U₂ := fun i => representativeChange b ħ (x i) ((rx i : ℂ) • B i) S₁
  obtain ⟨hS₂, he₂, hins₂⟩ := hS₁.add_sum_representativeChange (z := x)
    (a := fun i => (rx i : ℂ) • B i)
    (a' := fun i => (rx i : ℂ) • linearA V (β i - β₀ i)) hb hT hxx
    (fun i => (hB i).smul _)
    (fun i k v => insertion_smul_eq_zero (insertion_linearA k v) _)
    (fun i => (hasKernels_linearA (supportedCocycles_spec (hsub (hβ i) (hβ₀ i))).1).smul _)
    (fun i k v => by rw [hS₁x i]; exact insertion_smul_eq_zero (insertion_linearB k v) _)
    (fun i => by
      rw [hS₁x i, derivation_smul, derivation_linearB_of_closed (supportedCocycles_spec (hα i)).1
        (supportedCocycles_spec (hα i)).2, smul_zero]) Finset.univ
  set S₂ := S₁ + ∑ i, U₂ i
  have hS₂x : ∀ i, insertion (leftPoint (boundaryFields P) (x i)) S₂ = c • linearB V (α i) :=
    fun i => by
    rw [hins₂, hS₁x i, Finset.sum_eq_zero (fun j _ => by rw [hxx j i]; simp), add_zero]
  have hS₂y : ∀ i, insertion (leftPoint (boundaryFields P) (y i)) S₂ = c • linearA V (β i) :=
    fun i => by
    rw [hins₂, hS₁y i, Finset.sum_eq_single i (fun j _ hj => by rw [hxy j i, if_neg hj]; simp)
      (fun hi => absurd (Finset.mem_univ i) hi), hxy i i, if_pos rfl, smul_smul,
      Complex.ofReal_one, mul_one, hrx i, ← smul_add, ← linearA_add (supportedCocycles_spec
        (hβ₀ i)).1 (supportedCocycles_spec (hsub (hβ i) (hβ₀ i))).1, add_sub_cancel]
  have hsame : ∀ (d : ℤ) (v : V d), insertion (leftPoint (boundaryFields P) v) S₂ =
      insertion (leftPoint (boundaryFields P) v) S := fun d v => by
    have hle : ⊤ ≤ LinearMap.eqLocus (IsLinearMap.mk' _ (isLinearMap_insertion hS₂.mem d))
        (IsLinearMap.mk' _ (isLinearMap_insertion h.mem d)) := by
      rw [← hspan d]
      refine Submodule.span_le.2 fun w hw => ?_
      rcases hw with ⟨i, hi⟩ | ⟨i, hi⟩ <;> cases hi
      · exact (hS₂x i).trans (hSx i).symm
      · exact (hS₂y i).trans (hSy i).symm
    exact hle (Submodule.mem_top (x := v))
  -- the remaining kernel
  set K := k + (-1 : ℝ) • (k₀ + (K₁ + K₂)) with hKdef
  have hrest := hk₀.add (hK₁.add hK₂)
  have hK : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) K := hk.add (hrest.const_smul _)
  have hK0 : ∀ z ∉ P.bPart ×ˢ P.aPart, K z = 0 := fun z hz => by
    simp [K, hk0 z hz, hk₀0 z hz, hK₁0 z hz, hK₂0 z hz]
  have hKT : kernelTermFunctional V K = kernelTermFunctional V k - kernelTermFunctional V k₀ -
      ∑ i, kernelTermFunctional V (k₁ i) - ∑ i, kernelTermFunctional V (k₂ i) := by
    rw [hKdef, kernelTermFunctional_add hk (hrest.const_smul _), kernelTermFunctional_smul,
      kernelTermFunctional_add hk₀ (hK₁.add hK₂), kernelTermFunctional_add hK₁ hK₂, hK₁T, hK₂T,
      Complex.ofReal_neg, Complex.ofReal_one]
    module
  have hW : S - S₂ = c • kernelTermFunctional V K := by
    refine eq_of_boundary_pairs (Submodule.sub_mem _ h.mem hS₂.mem)
      (Submodule.smul_mem _ c (kernelTermFunctional_mem hK)) (fun l hl => ?_) (fun d v => ?_)
      (fun j j' v w => ?_)
    · rw [Pi.sub_apply, h.length l hl, hS₂.length l hl, Pi.smul_apply,
        kernelTermFunctional_of_length l hl, sub_self, smul_zero]
    · funext l
      show S _ - S₂ _ = c • _
      rw [show S₂ (leftPoint _ v :: l) = S (leftPoint _ v :: l) from congrFun (hsame d v) l,
        show kernelTermFunctional V K (leftPoint _ v :: l) = 0 from
          congrFun (insertion_kernelTermFunctional d v) l, sub_self, smul_zero]
    · have e₁ : ∀ i, (ħ : ℂ) ^ 2 * koszulSign ℂ (-1 - g i) (-1 - g i) *
          mul ((ry i : ℂ) • A i) (insertion (leftPoint (boundaryFields P) (y i)) S₀)
            [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
          c * kernelTermFunctional V (k₁ i) [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := fun i => by
        rw [hS₀y i, smul_mul', mul_smul', ← hk₁T i, ← hty i]
        simp only [Pi.smul_apply, smul_eq_mul, hc]
        ring
      have e₂ : ∀ i, (ħ : ℂ) ^ 2 * koszulSign ℂ (g i) (g i) *
          mul ((rx i : ℂ) • B i) (insertion (leftPoint (boundaryFields P) (x i)) S₁)
            [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] =
          c * kernelTermFunctional V (k₂ i) [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := fun i => by
        rw [hS₁x i, smul_mul', mul_smul', ← hk₂T i, ← htx i]
        simp only [Pi.smul_apply, smul_eq_mul, hc]
        ring
      have hS₁v : S₁ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] = S₀ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] +
          c * ∑ i, kernelTermFunctional V (k₁ i) [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
        simp only [S₁, U₁, Pi.add_apply, Finset.sum_apply, representativeChange_boundary, e₁,
          Finset.mul_sum]
      have hS₂v : S₂ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] = S₁ [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] +
          c * ∑ i, kernelTermFunctional V (k₂ i) [⟨Sum.inr j, v⟩, ⟨Sum.inr j', w⟩] := by
        simp only [S₂, U₂, Pi.add_apply, Finset.sum_apply, representativeChange_boundary, e₂,
          Finset.mul_sum]
      simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hS₂v, hS₁v, hKT,
        hSk, hS₀k, hc]
      ring
  have hev : ∀ a, twist a (S - S₂) = S - S₂ := fun a => funext fun l => by
    simpa [twist, mul_sub] using congrArg₂ (· - ·) (congrFun (h.twist_eq a) l)
      (congrFun (hS₂.twist_eq a) l)
  have hS₂W : S₂ + (S - S₂) = S := add_sub_cancel _ _
  have hKd : Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) K = 0 := by
    have hD : derivation (boundaryDerivative P) (S - S₂) = 0 := by
      refine derivation_eq_zero_of_master hb hħ (Submodule.sub_mem _ h.mem hS₂.mem) hev
        (fun k v => funext fun l => ?_) (fun l hl => ?_) hS₂ (hS₂W.symm ▸ h.master)
      · show S _ - S₂ _ = 0
        rw [show S₂ (leftPoint _ v :: l) = S (leftPoint _ v :: l) from congrFun (hsame k v) l,
          sub_self]
      · rw [Pi.sub_apply, h.length l hl, hS₂.length l hl, sub_self]
    rw [hW, derivation_smul, derivation_kernelTermFunctional hK, smul_smul] at hD
    exact eq_zero_of_kernelTermFunctional_eq_zero (V := V) hK.extDeriv
      (fun z hz => extDeriv_eq_zero_of_support hK0 hz)
      ((smul_eq_zero.1 hD).resolve_left (mul_ne_zero hc0 (pow_ne_zero _ (by norm_num))))
  have hzero : ∀ {a r : ℕ} (γ : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin a]→L[ℝ] ℝ)
      (θ : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin r]→L[ℝ] ℝ),
      boundaryWedgeIntegral γ θ = 0 → boundaryWedgeIntegral θ γ = 0 := fun γ θ h0 => by
    rw [boundaryWedgeIntegral_comm, h0, mul_zero]
  have hex : IsExactChange b ħ S₂ (c • kernelTermFunctional V K) := by
    refine isExactChange_of_periods hb hħ hS₂ rfl hα hβ
      (fun i => ⟨g i, x i, c, hc0, hS₂x i⟩) (fun i => ⟨-1 - g i, y i, c, hc0, hS₂y i⟩) hK hKd hK0
      (fun r r' hd θ hθ hθα φ hφ hφβ => ?_) c
    have hθs := (supportedCocycles_spec hθ).1
    have hφs := (supportedCocycles_spec hφ).1
    have hθ₀ : ∀ i, boundaryWedgeIntegral θ (α₀ i) = 0 := fun i => by
      by_cases hr : p i + r = n
      · rw [← hαper i r hr θ hθ]
        exact hzero _ _ (hθα i)
      · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ (by omega)
    have hφ₀ : ∀ i, boundaryWedgeIntegral (β₀ i) φ = 0 := fun i => by
      by_cases hr : q i + r' = n
      · rw [← hβper i r' hr φ hφ]
        exact hφβ i
      · exact boundaryWedgeIntegral_eq_zero_of_degree _ _ hr
    rw [hKdef, pairIntegral_add hk (hrest.const_smul _) hθs hφs, pairIntegral_smul,
      pairIntegral_add hk₀ (hK₁.add hK₂) hθs hφs, pairIntegral_add hK₁ hK₂ hθs hφs,
      hkper r r' (by omega) θ hθ hθ₀ φ hφ hφ₀,
      hK₁P r r' θ φ hθs hφs fun i _ => hk₁P i r r' θ φ hθs hφs (hφ₀ i),
      hK₂P r r' θ φ hθs hφs fun i _ => hk₂P i r r' θ φ hθs hφs (hzero _ _ (hθα i))]
    ring
  refine (he₁.trans hb he₂).trans hb ?_
  rw [← hS₂W, hW]
  exact hex.areCohomologous hb hT

end BVBFV
