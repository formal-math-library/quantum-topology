/-
The master equation of a quadratic action on two entries.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ExactChange
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Wick

/-!
# The master equation on two entries

For a quadratic action `S` of degree zero `(ħ²Δ + Ω) eˢ` is the product of `eˢ` with a quadratic
functional.  On two entries this is the contraction of the derivatives of `S` by the odd
symplectic form plus the boundary derivative of `S`, so the master equation is the vanishing of
that bilinear expression.  The contraction is computed on functionals represented by vectors, and
it commutes with the restriction to a symplectic subspace.

## Main results

* `BVBFV.quantumOperator_exp_eq_zero_iff`: the master equation on two entries.
* `BVBFV.derivativePairing_pairing`, `BVBFV.derivativePairing_comp`.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section pairing

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ}

variable (b) in
/-- The symmetric contraction of two families of linear forms by the odd symplectic form. -/
def derivativePairing (φ ψ : ∀ g, V g → ℂ) : ℂ :=
  ∑ᶠ g : ℤ, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
    (φ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
        ψ g (Basis.ofVectorSpace ℝ (V g) i) +
      ψ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
        φ g (Basis.ofVectorSpace ℝ (V g) i))

/-- The contraction over a finite set of degrees which contains those of the space. -/
theorem derivativePairing_eq_sum (hb : IsOddSymplectic b) {s : Finset ℤ}
    (hs : hb.2.1.toFinset ⊆ s) (φ ψ : ∀ g, V g → ℂ) :
    derivativePairing b φ ψ = ∑ g ∈ s, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
      (φ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
          ψ g (Basis.ofVectorSpace ℝ (V g) i) +
        ψ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
          φ g (Basis.ofVectorSpace ℝ (V g) i)) := by
  refine finsum_eq_finsetSum_of_support_subset _ fun g hg => ?_
  by_contra hgs
  refine hg ?_
  have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 fun hn =>
    hgs (hs (hb.2.1.mem_toFinset.2 hn))
  have : IsEmpty (Basis.ofVectorSpaceIndex ℝ (V g)) :=
    ⟨fun i => (Basis.ofVectorSpace ℝ (V g)).ne_zero i (Subsingleton.elim _ _)⟩
  exact finsum_of_isEmpty _

/-- The contraction is symmetric. -/
theorem derivativePairing_comm (φ ψ : ∀ g, V g → ℂ) :
    derivativePairing b φ ψ = derivativePairing b ψ φ :=
  finsum_congr fun _ => finsum_congr fun _ => add_comm _ _

/-- The contraction is linear in its first argument. -/
theorem derivativePairing_sum_left (hb : IsOddSymplectic b) {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (φ : ι → ∀ g, V g → ℂ) (ψ : ∀ g, V g → ℂ) :
    derivativePairing b (fun g v => ∑ j ∈ s, a j * φ j g v) ψ =
      ∑ j ∈ s, a j * derivativePairing b (φ j) ψ := by
  simp only [derivativePairing_eq_sum hb subset_rfl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := hb.1 g
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_mul, mul_add,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The real linear form of one component of a complex one. -/
theorem sum_mul_dualVector (hb : IsOddSymplectic b) (g : ℤ) {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (V g)) (φ : V (-1 - g) →ₗ[ℝ] ℂ) (ψ : V g →ₗ[ℝ] ℂ) :
    ∑ i, φ (dualVector b g (e.coord i)) * ψ (e i) =
      φ (dualVector b g (Complex.reLm ∘ₗ ψ)) +
        Complex.I * φ (dualVector b g (Complex.imLm ∘ₗ ψ)) := by
  rw [← hb.sum_coord_smul_dualVector e, ← hb.sum_coord_smul_dualVector e, map_sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, Complex.real_smul, LinearMap.comp_apply, Complex.reLm_coe, Complex.imLm_coe]
  linear_combination (φ (dualVector b g (e.coord i))) * (Complex.re_add_im (ψ (e i))).symm

/-- **The contraction with the pairing with a vector** is the value at that vector. -/
theorem derivativePairing_pairing (hb : IsOddSymplectic b) {k : ℤ} (u : V k) (c : ℂ)
    {φ : ∀ g, V g → ℂ} (hφ : ∀ g v, φ g v = c * (b g k v u : ℂ)) (ψ : ∀ g, V g →ₗ[ℝ] ℂ) :
    derivativePairing b φ (fun g => ψ g) = 2 * (c * ψ k u) := by
  classical
  set s := hb.2.1.toFinset ∪ {k, -1 - k}
  rw [derivativePairing_eq_sum hb (s := s) Finset.subset_union_left]
  have hfin : ∀ g, Fintype (Basis.ofVectorSpaceIndex ℝ (V g)) := fun g => by
    have := hb.1 g
    exact Fintype.ofFinite _
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have h1 : ∀ g ∈ s, g ≠ k → (∑ i, φ (-1 - g)
      (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
        ψ g (Basis.ofVectorSpace ℝ (V g) i)) = 0 := fun g _ hg =>
    Finset.sum_eq_zero fun i _ => by
      rw [hφ, hb.2.2.1 _ _ (by omega)]
      simp
  have h2 : ∀ g ∈ s, g ≠ -1 - k → (∑ i, ψ (-1 - g)
      (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
        φ g (Basis.ofVectorSpace ℝ (V g) i)) = 0 := fun g _ hg =>
    Finset.sum_eq_zero fun i _ => by
      rw [hφ, hb.2.2.1 _ _ (by omega)]
      simp
  rw [Finset.sum_eq_single k h1 (fun h => absurd (by simp [s]) h),
    Finset.sum_eq_single (-1 - k) h2 (fun h => absurd (by simp [s]) h), two_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · calc _ = c * ψ k (∑ i, b k (-1 - k) u
          (dualVector b k ((Basis.ofVectorSpace ℝ (V k)).coord i)) •
            Basis.ofVectorSpace ℝ (V k) i) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hφ, map_smul, Complex.real_smul, hb.2.2.2.1 (-1 - k) k]
          ring
      _ = _ := by rw [hb.sum_pairing_smul]
  · have key : ∀ (g h : ℤ) (u : V h), g + h = -1 →
        ∑ i, ψ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
          (c * (b g h (Basis.ofVectorSpace ℝ (V g) i) u : ℂ)) = c * ψ h u := by
      intro g h u hgh
      obtain rfl : h = -1 - g := by omega
      have hu : dualVector b g ((b g (-1 - g)).flip u) = u :=
        sub_eq_zero.1 (hb.eq_zero_of_pairing hgh fun v => by
          rw [map_sub, hb.pairing_dualVector, LinearMap.flip_apply, sub_self])
      conv_rhs => rw [← hu, ← hb.sum_coord_smul_dualVector (Basis.ofVectorSpace ℝ (V g)),
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Complex.real_smul, LinearMap.flip_apply]
      ring
    simp only [hφ]
    exact key (-1 - k) k u (by ring)

variable {V₀ : ℤ → Type} [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
  {v : GradedBasis V}

/-- A vector which pairs to zero with the vectors of an adapted family lies in the sum of the
image and the Lagrangian. -/
theorem IsAdapted.exists_sub_mem (h : IsAdapted b Φ L u e f v) (hb : IsOddSymplectic b)
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g))) {k : ℤ} {z : V k}
    (hz : ∀ t, b (e t).1 k (e t).2 z = 0) : ∃ z₀ : V₀ k, z - Φ k z₀ ∈ L k := by
  classical
  obtain ⟨-, -, -, hsymm, -⟩ := hb
  have hW : ∀ g, ∀ x ∈ L g, x ∈ orthogonal b L g ∧
      x ∈ orthogonal b (fun g => LinearMap.range (Φ g)) g := fun g x hx => by
    rw [← (hL g).2] at hx
    exact Submodule.mem_inf.1 hx
  have hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0 := fun g h x hx y hy =>
    mem_orthogonal_iff.1 (hW g x hx).1 h y hy
  have horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0 := fun g x hx h z =>
    mem_orthogonal_iff.1 (hW g x hx).2 h _ ⟨z, rfl⟩
  have hr : Set.range (v k) = Set.range (adaptedFamily Φ u e f k) := Set.ext fun x =>
    (h.range_iff k x).trans (mem_range_adaptedFamily x).symm
  have hzmem : z ∈ Submodule.span ℝ (Set.range (adaptedFamily Φ u e f k)) := by
    rw [← hr, (v k).span_eq]
    trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hzmem
  have hc : ∀ r, c (Sum.inr (Sum.inr r)) = 0 := fun r => by
    have h0 := hz r.1
    have hp := h.pairing_adaptedFamily hsymm hiso horth k r.1
    simp only [map_sum, map_smul, map_add, Fintype.sum_sum_type, smul_eq_mul] at h0
    simp only [fun i => hp (Sum.inl i), fun s => hp (Sum.inr (Sum.inl s)),
      fun s => hp (Sum.inr (Sum.inr s))] at h0
    simpa [← Subtype.ext_iff] using h0
  refine ⟨∑ i, c (Sum.inl i) • u k i, ?_⟩
  simp only [Fintype.sum_sum_type, hc, zero_smul, Finset.sum_const_zero, add_zero, map_sum,
    map_smul]
  simp only [adaptedFamily, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  obtain ⟨r, rfl⟩ := r
  simpa using h.mem r

/-- **The contraction commutes with restriction to a symplectic subspace** on forms vanishing on
a Lagrangian of its orthogonal. -/
theorem derivativePairing_comp (hb : IsOddSymplectic b) (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun g => LinearMap.range (Φ g)))
    (h : IsAdapted b Φ L u e f v) (φ ψ : ∀ g, V g →ₗ[ℝ] ℂ)
    (hφ : ∀ t, φ (e t).1 (e t).2 = 0) (hψ : ∀ t, ψ (e t).1 (e t).2 = 0) :
    derivativePairing b₀ (fun g z => φ g (Φ g z)) (fun g z => ψ g (Φ g z)) =
      derivativePairing b (fun g => φ g) (fun g => ψ g) := by
  classical
  set s := hb.2.1.toFinset ∪ hb₀.2.1.toFinset
  rw [derivativePairing_eq_sum hb₀ (s := s) Finset.subset_union_right,
    derivativePairing_eq_sum hb (s := s) Finset.subset_union_left]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := hb.1 g
  have := hb₀.1 g
  simp only [finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
  have key : ∀ φ ψ : ∀ g, V g →ₗ[ℝ] ℂ, (∀ t, φ (e t).1 (e t).2 = 0) →
      (∀ t, ψ (e t).1 (e t).2 = 0) →
      ∑ i, φ (-1 - g) (Φ _ (dualVector b₀ g ((Basis.ofVectorSpace ℝ (V₀ g)).coord i))) *
          ψ g (Φ g (Basis.ofVectorSpace ℝ (V₀ g) i)) =
        ∑ i, φ (-1 - g) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) *
          ψ g (Basis.ofVectorSpace ℝ (V g) i) := by
    intro φ ψ hφ hψ
    have h1 := sum_mul_dualVector hb₀ g (Basis.ofVectorSpace ℝ (V₀ g)) (φ _ ∘ₗ Φ _) (ψ g ∘ₗ Φ g)
    simp only [LinearMap.comp_apply] at h1
    rw [h1, sum_mul_dualVector hb g]
    have hmain : ∀ ρ : V g →ₗ[ℝ] ℝ, (∀ t (ht : (e t).1 = g), ρ (componentMap g _ (e t).2) = 0) →
        φ (-1 - g) (Φ _ (dualVector b₀ g (ρ ∘ₗ Φ g))) = φ (-1 - g) (dualVector b g ρ) := by
      intro ρ hρ
      set z := dualVector b g ρ
      have hz : ∀ t, b (e t).1 (-1 - g) (e t).2 z = 0 := fun t => by
        by_cases ht : (e t).1 = g
        · rw [← IsAdapted.pairing_componentMap (e t) ht z, hb.pairing_dualVector]
          exact hρ t ht
        · rw [hb.2.2.1 _ _ (by omega)]
          rfl
      obtain ⟨z₀, hz₀⟩ := h.exists_sub_mem hb hL hz
      have hl : φ (-1 - g) (z - Φ _ z₀) = 0 := by
        rw [h.linear_expansion φ hz₀]
        simp [hφ]
      rw [map_sub, sub_eq_zero] at hl
      rw [hl]
      refine congrArg (fun w => φ (-1 - g) (Φ _ w)) (sub_eq_zero.1
        (hb₀.eq_zero_of_pairing (g := g) (by ring) fun w => ?_))
      have h0 : b g (-1 - g) (Φ g w) (z - Φ _ z₀) = 0 := by
        rw [hb.2.2.2.1]
        rw [← (hL _).2] at hz₀
        exact mem_orthogonal_iff.1 (Submodule.mem_inf.1 hz₀).2 g _ ⟨w, rfl⟩
      rw [map_sub, hb.pairing_dualVector, hΦ, sub_eq_zero] at h0
      rw [map_sub, hb₀.pairing_dualVector, LinearMap.comp_apply, h0, sub_self]
    have hcomp : ∀ t, (e t).1 = g → ψ g (componentMap g _ (e t).2) = 0 := fun t ht => by
      have key : ∀ p : Σ k, V k, p.1 = g → ψ g (componentMap g p.1 p.2) = ψ p.1 p.2 := by
        rintro ⟨k, x⟩ (rfl : k = g)
        simp
      rw [key (e t) ht, hψ t]
    rw [← hmain (Complex.reLm ∘ₗ ψ g) fun t ht => by simp [hcomp t ht],
      ← hmain (Complex.imLm ∘ₗ ψ g) fun t ht => by simp [hcomp t ht]]
    rfl
  exact congrArg₂ (· + ·) (key φ ψ hφ hψ) (key ψ φ hψ hφ)

end pairing

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The residual derivatives of a quadratic functional with respect to the first entry. -/
def entryLeft {B : GradedSpace.{0}} {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hS : S ∈ formalFunctionals _ ℂ) (x : ((GradedSpace.ofDegrees V).prod B).Point) (g : ℤ) :
    V g →ₗ[ℝ] ℂ where
  toFun v := S [leftPoint B v, x]
  map_add' v v' := hS.1 [] [x] (Sum.inl ⟨g⟩) v v'
  map_smul' c v := hS.2.1 [] [x] (Sum.inl ⟨g⟩) c v

/-- The value on a pair is linear in a residual second entry. -/
def entryRight {B : GradedSpace.{0}} {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (hS : S ∈ formalFunctionals _ ℂ) (x : ((GradedSpace.ofDegrees V).prod B).Point) (g : ℤ) :
    V g →ₗ[ℝ] ℂ where
  toFun v := S [x, leftPoint B v]
  map_add' v v' := hS.1 [x] [] (Sum.inl ⟨g⟩) v v'
  map_smul' c v := hS.2.1 [x] [] (Sum.inl ⟨g⟩) c v

variable (b ħ S) in
/-- The coefficient of `(ħ²Δ + Ω) eˢ` at two entries. -/
def quadraticMasterPair (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) : ℂ :=
  (ħ : ℂ) ^ 2 / 2 *
      derivativePairing b (fun _ v => S [leftPoint _ v, x]) (fun _ v => S [leftPoint _ v, y]) +
    boundaryCoeff n ħ * derivation (boundaryDerivative P) S [x, y]

/-- **The master equation of a quadratic action on two entries.** -/
theorem quantumOperator_exp_eq_zero_iff (hb : IsOddSymplectic b)
    (hS : S ∈ formalFunctionals _ ℂ) (h2 : ∀ l, l.length ≠ 2 → S l = 0) (hdeg : HasDegree 0 S) :
    quantumOperator b ħ (exp S) = 0 ↔ ∀ x y, quadraticMasterPair b ħ S x y = 0 := by
  classical
  have hev : ∀ a, twist a S = S := fun a => by
    rw [twist_of_hasDegree hdeg, koszulSign_zero_right, one_smul]
  let T : ∀ g, Basis.ofVectorSpaceIndex ℝ (V g) →
      List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ := fun g i =>
    mul (twist g (insertion (leftPoint (boundaryFields P)
        (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) S))
      (insertion (leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i)) S)
  have hfin : ∀ g, Fintype (Basis.ofVectorSpaceIndex ℝ (V g)) := fun g => by
    have := hb.1 g
    exact Fintype.ofFinite _
  set U : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ :=
    ((ħ : ℂ) ^ 2 / 2) • (∑ g ∈ hb.2.1.toFinset, ∑ i, T g i) +
      boundaryCoeff n ħ • derivation (boundaryDerivative P) S with hU
  have hterm : ∀ g i, insertion (leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i))
      (insertion (leftPoint (boundaryFields P)
        (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))) (exp S)) =
        mul (T g i) (exp S) := fun g i => by
    set v := leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i)
    set w := leftPoint (boundaryFields P) (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i))
    have hE : ∀ x, insertion x (exp S) = mul (insertion x S) (exp S) := fun x =>
      funext (exp_cons hev x)
    have hvw : insertion v (insertion w S) = 0 := funext fun l => by
      show S (w :: v :: l) = 0
      rcases l with _ | ⟨z, l⟩
      · exact hdeg _ (by show (-1 - g) + (g + 0) ≠ 0; omega)
      · exact h2 _ (by simp)
    rw [hE w, show insertion v (mul (insertion w S) (exp S)) = _ from
      funext fun l => mul_cons _ _ _ l]
    funext l
    rw [hvw, zero_mul', Pi.zero_apply, zero_add, hE v, ← mul_assoc']
    rfl
  have hlap : laplacian b (exp S) =
      mul ((2⁻¹ : ℂ) • ∑ g ∈ hb.2.1.toFinset, ∑ i, T g i) (exp S) := by
    rw [laplacian_eq_sum hb subset_rfl, smul_mul', finset_sum_mul']
    simp only [finsum_eq_sum_of_fintype, hterm, finset_sum_mul', map_inv₀, map_ofNat]
  have hop : quantumOperator b ħ (exp S) = mul U (exp S) := by
    rw [quantumOperator_eq (exp_mem hS), hlap, derivation_exp _ hev, hU, add_mul', smul_mul', smul_mul',
      smul_mul', smul_smul, div_eq_mul_inv]
  have hlen : ∀ l, l.length ≠ 2 → U l = 0 := fun l hl => by
    simp only [hU, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      derivation_eq_zero_of_length _ h2 l hl, smul_zero, add_zero]
    have key : ∀ g i, T g i l = 0 := fun g i =>
      mul_eq_zero_of_length (i := 1) (j := 1) (fun k hk => mul_eq_zero_of_right _
        (h2 (_ :: k) (by simpa using hk))) (fun k hk => h2 (_ :: k) (by simpa using hk)) l hl
    simp [key]
  have hval : ∀ x y, U [x, y] = quadraticMasterPair b ħ S x y := fun x y => by
    simp only [hU, quadraticMasterPair, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      derivativePairing_eq_sum hb subset_rfl, finsum_eq_sum_of_fintype]
    refine congrArg (fun z => _ * z + _) (Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun i _ => ?_)
    set v := leftPoint (boundaryFields P) (Basis.ofVectorSpace ℝ (V g) i) with hv
    set w := leftPoint (boundaryFields P)
      (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)) with hw
    set dx := ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1
    set dy := ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1
    have key : ∀ p q : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point,
        S [w, p] * S [v, q] ≠ 0 →
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree p.1 = 1 + g ∧
          ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree q.1 = -g := fun p q hne => by
      constructor
      · by_contra h
        exact left_ne_zero_of_mul hne (hdeg _ fun h0 => h (by
          change (-1 - g) + (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree p.1 + 0) = 0
            at h0
          omega))
      · by_contra h
        exact right_ne_zero_of_mul hne (hdeg _ fun h0 => h (by
          change g + (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree q.1 + 0) = 0 at h0
          omega))
    have h1 : koszulSign ℂ g dx * (S [w, x] * S [v, y]) = S [w, x] * S [v, y] := by
      by_cases h0 : S [w, x] * S [v, y] = 0
      · simp [h0]
      · rw [show dx = 1 + g from (key x y h0).1, koszulSign_of_even_mul (by
          rw [add_comm]; exact Int.even_mul_succ_self g), one_mul]
    have h3 : koszulSign ℂ dx dy * (koszulSign ℂ g dy * (S [w, y] * S [v, x])) =
        S [w, y] * S [v, x] := by
      by_cases h0 : S [w, y] * S [v, x] = 0
      · simp [h0]
      · rw [show dy = 1 + g from (key y x h0).1, show dx = -g from (key y x h0).2,
          koszulSign_of_even_mul (a := -g) (by
          rw [neg_mul, add_comm]; exact (Int.even_mul_succ_self g).neg),
          koszulSign_of_even_mul (by rw [add_comm]; exact Int.even_mul_succ_self g),
          one_mul, one_mul]
    have hw0 : S [w] = 0 := h2 _ (by simp)
    have hv0 : S [v] = 0 := h2 _ (by simp)
    simp only [T, mul_cons, mul_nil, twist, insertion, GradedSpace.listDegree, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← hv, ← hw, hw0, hv0, mul_zero,
      zero_add, koszulSign_zero_right, one_mul, h2 [w, x, y] (by simp),
      h2 [v, x, y] (by simp)]
    linear_combination h1 + h3
  rw [hop]
  refine ⟨fun h x y => ?_, fun h => ?_⟩
  · have hx := congrFun h [x, y]
    rw [← hval]
    simpa [mul_cons, insertion, twist, exp_nil, hlen [] (by simp), hlen [x] (by simp),
      hlen [y] (by simp), GradedSpace.listDegree] using hx
  · have : U = 0 := funext fun l => by
      by_cases hl : l.length = 2
      · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
        rw [hval]
        exact h x y
      · exact hlen l hl
    rw [this, zero_mul']

end BVBFV
