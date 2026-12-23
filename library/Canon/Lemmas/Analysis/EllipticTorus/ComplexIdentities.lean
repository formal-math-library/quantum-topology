/-
The algebra of a complex with its Laplacian.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ComplexLaplacian

/-!
# Identities of the Laplacian of a complex

The differential sees only the bundle, raises the degree by one and squares to zero, so the
Laplacian commutes with it and with the projector to the bundle.

## Main results

* `EllipticTorus.SymbolComplex.laplacian_diff`: the Laplacian commutes with the differential.
* `EllipticTorus.SymbolComplex.laplacian_bundle`: it commutes with the projector to the bundle.
-/

open Set DifferentialOperator
open scoped ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

namespace SymbolComplex

variable (C : SymbolComplex ι V) {B : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V}
  {Λ : ((ι → ℝ) → V) → (ι → ℝ) → V} {f : (ι → ℝ) → V}

/-- The projector to the bundle keeps smoothness. -/
theorem contDiffOn_bundle_apply (hf : ContDiffOn ℝ ∞ f C.domain) :
    ContDiffOn ℝ ∞ (fun x => C.bundle x (f x)) C.domain :=
  contDiffOn_clm_apply_real C.contDiffOn_bundle hf

/-- The differential is an operator with smooth coefficients. -/
theorem exists_hasSymbol_diff : ∃ k τ, HasSymbol C.domain k τ C.diff := by
  choose τ hτ using fun p : C.degrees =>
    (C.hasSymbol p).exists_mono (Finset.le_sup (f := C.order) p.2)
  exact ⟨_, _, (HasSymbol.finsetSum Finset.univ fun p _ => hτ p).congr (fun f _ x _ => by
    exact (Finset.sum_coe_sort C.degrees fun p => C.op p f x).symm) fun _ _ _ => rfl⟩

/-- The operators in the opposite direction make an operator with smooth coefficients. -/
theorem exists_hasSymbol_codiff (hB : ∀ p ∈ C.degrees, ∃ k τ, HasSymbol C.domain k τ (B p)) :
    ∃ k τ, HasSymbol C.domain k τ (C.codiff B) := by
  choose k τ hτ using fun p : C.degrees => hB p p.2
  have h : ∀ p : C.degrees, ∃ τ', HasSymbol C.domain (Finset.univ.sup k) τ'
      (fun f x => C.fibre p x (B p (fun y => C.fibre (p + 1) y (f y)) x)) := fun p => by
    have := (HasSymbol.coeff (C.contDiffOn_fibre p)).comp C.isOpen_domain
      ((hτ p).comp C.isOpen_domain (HasSymbol.coeff (C.contDiffOn_fibre (p + 1))))
    simp only [add_zero, zero_add] at this
    exact this.exists_mono (Finset.le_sup (Finset.mem_univ p))
  choose τ' hτ' using h
  exact ⟨_, _, (HasSymbol.finsetSum Finset.univ fun p _ => hτ' p).congr (fun f _ x _ => by
    exact (Finset.sum_coe_sort C.degrees fun p =>
      C.fibre p x (B p (fun y => C.fibre (p + 1) y (f y)) x)).symm) fun _ _ _ => rfl⟩

/-- The value of the operator is a field of the next degree. -/
theorem op_mem (p : ℤ) (hf : ContDiffOn ℝ ∞ f C.domain) {x : ι → ℝ} (hx : x ∈ C.domain) :
    C.bundle x (C.op p f x) = C.op p f x ∧
      ∀ q, C.proj q (C.op p f x) = if q = p + 1 then C.op p f x else 0 := by
  have h := C.op_sandwich p f hf hx
  dsimp only at h
  refine ⟨by rw [h, C.bundle_self x hx], fun q => ?_⟩
  rw [h, ← C.bundle_proj x hx]
  split_ifs with hq
  · rw [hq, C.proj_self]
  · rw [C.proj_ne q (p + 1) hq, _root_.map_zero]

/-- The operator sees only its degree. -/
theorem op_proj (p q : ℤ) (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.op p fun y => C.proj q (f y)) (fun x => if p = q then C.op p f x else 0) C.domain := by
  intro x hx
  have hq : ContDiffOn ℝ ∞ (fun y => C.proj q (f y)) C.domain :=
    contDiffOn_clm_apply_real contDiffOn_const hf
  dsimp only
  rw [C.op_sandwich p _ hq hx, C.op_sandwich p f hf hx]
  dsimp only
  split_ifs with h
  · simp only [h, C.proj_self]
  · simp only [C.proj_ne p q h, _root_.map_zero]
    rw [show (fun _ : ι → ℝ => (0 : V)) = 0 from rfl,
      (C.hasSymbol p).map_zero C.isOpen_domain hx]
    simp

/-- The differential sees only the bundle. -/
theorem diff_bundle (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.diff fun y => C.bundle y (f y)) (C.diff f) C.domain := by
  intro x hx
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [C.op_sandwich p _ (C.contDiffOn_bundle_apply hf) hx, C.op_sandwich p f hf hx]
  simp only [← fibre_apply]
  rw [(C.hasSymbol p).eqOn C.isOpen_domain
    (C.contDiffOn_fibre_apply p (C.contDiffOn_bundle_apply hf)) (C.contDiffOn_fibre_apply p hf)
    (fun y hy => (C.bundle_fibre hy p (f y)).2) hx]

/-- The values of the differential are fields. -/
theorem bundle_diff (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (fun x => C.bundle x (C.diff f x)) (C.diff f) C.domain := fun x hx => by
  dsimp only [diff]
  rw [_root_.map_sum]
  exact Finset.sum_congr rfl fun p _ => (C.op_mem p hf hx).1

/-- The differential raises the degree by one. -/
theorem diff_proj (q : ℤ) (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.diff fun y => C.proj q (f y)) (fun x => C.proj (q + 1) (C.diff f x)) C.domain := by
  intro x hx
  dsimp only [diff]
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [C.op_proj p q hf hx, (C.op_mem p hf hx).2]
  simp [eq_comm]

/-- The operators in the opposite direction see only the bundle. -/
theorem codiff_bundle (hB : ∀ p ∈ C.degrees, ∃ k τ, HasSymbol C.domain k τ (B p))
    (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.codiff B fun y => C.bundle y (f y)) (C.codiff B f) C.domain := by
  intro x hx
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨k, τ, hτ⟩ := hB p hp
  rw [hτ.eqOn C.isOpen_domain (C.contDiffOn_fibre_apply (p + 1) (C.contDiffOn_bundle_apply hf))
    (C.contDiffOn_fibre_apply (p + 1) hf) (fun y hy => (C.bundle_fibre hy (p + 1) (f y)).2) hx]

/-- The values of the operators in the opposite direction are fields. -/
theorem bundle_codiff {x : ι → ℝ} (hx : x ∈ C.domain) :
    C.bundle x (C.codiff B f x) = C.codiff B f x := by
  rw [codiff, _root_.map_sum]
  exact Finset.sum_congr rfl fun p _ => (C.bundle_fibre hx p _).1

/-- The differential squares to zero. -/
theorem diff_diff (hf : ContDiffOn ℝ ∞ f C.domain) : EqOn (C.diff (C.diff f)) 0 C.domain := by
  intro x hx
  refine Finset.sum_eq_zero fun q _ => ?_
  have hsum : ∀ s : Finset ℤ, C.op q (fun y => ∑ p ∈ s, C.op p f y) x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (C.hasSymbol q).map_zero C.isOpen_domain hx
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [(C.hasSymbol q).map_add C.isOpen_domain ((C.hasSymbol a).contDiffOn C.isOpen_domain hf)
        (ContDiffOn.sum fun p _ => (C.hasSymbol p).contDiffOn C.isOpen_domain hf) hx]
      simp only [ih, add_zero]
      by_cases h : q = a + 1
      · subst h
        exact C.op_op a f hf hx
      · have hd := (C.hasSymbol a).contDiffOn C.isOpen_domain hf
        rw [C.op_sandwich q _ hd hx]
        simp only [← fibre_apply]
        rw [(C.hasSymbol q).eqOn C.isOpen_domain (C.contDiffOn_fibre_apply q hd) (g := 0)
          contDiffOn_const (fun y hy => ?_) hx |>.trans ((C.hasSymbol q).map_zero C.isOpen_domain hx)]
        · simp
        · show C.bundle y (C.proj q (C.op a f y)) = 0
          rw [(C.op_mem a hf hy).2, if_neg h, _root_.map_zero]
  exact hsum C.degrees

variable (hB : ∀ p ∈ C.degrees, ∃ k τ, HasSymbol C.domain k τ (B p))
  (hΛ : ∃ k τ, HasSymbol C.domain k τ Λ)

include hΛ in
/-- The part on the complement keeps smoothness. -/
theorem contDiffOn_rest (hf : ContDiffOn ℝ ∞ f C.domain) :
    ContDiffOn ℝ ∞ (C.rest Λ f) C.domain := by
  obtain ⟨k, τ, hτ⟩ := hΛ
  have h := hτ.contDiffOn C.isOpen_domain (hf.sub (C.contDiffOn_bundle_apply hf))
  exact h.sub (C.contDiffOn_bundle_apply h)

include hΛ in
/-- The part on the complement vanishes on fields. -/
theorem rest_eq_zero (hf : ContDiffOn ℝ ∞ f C.domain)
    (h : EqOn (fun x => C.bundle x (f x)) f C.domain) : EqOn (C.rest Λ f) 0 C.domain := by
  obtain ⟨k, τ, hτ⟩ := hΛ
  intro x hx
  have h0 : Λ (fun y => f y - C.bundle y (f y)) x = 0 := by
    rw [hτ.eqOn C.isOpen_domain (hf.sub (C.contDiffOn_bundle_apply hf)) (g := 0) contDiffOn_const
      (fun y hy => sub_eq_zero.2 (h hy).symm) hx, hτ.map_zero C.isOpen_domain hx]
    rfl
  rw [rest, h0, _root_.map_zero, sub_zero]
  rfl

include hB hΛ

/-- The Laplacian commutes with the differential. -/
theorem laplacian_diff (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.laplacian B Λ (C.diff f)) (C.diff (C.laplacian B Λ f)) C.domain := by
  intro x hx
  obtain ⟨k, τ, hQ⟩ := C.exists_hasSymbol_diff
  obtain ⟨k', τ', hR⟩ := C.exists_hasSymbol_codiff hB
  have hO := C.isOpen_domain
  have hQf := hQ.contDiffOn hO hf
  have hRf := hR.contDiffOn hO hf
  have h1 : C.laplacian B Λ (C.diff f) x = C.diff (C.codiff B (C.diff f)) x := by
    rw [laplacian, hR.eqOn hO (hQ.contDiffOn hO hQf) (g := 0) contDiffOn_const
      (fun y hy => C.diff_diff hf hy) hx, hR.map_zero hO hx,
      C.rest_eq_zero hΛ hQf (C.bundle_diff hf) hx]
    simp
  have h2 : C.diff (C.rest Λ f) x = 0 := by
    obtain ⟨l, υ, hυ⟩ := hΛ
    have hg := hυ.contDiffOn hO (hf.sub (C.contDiffOn_bundle_apply hf))
    have hπ := C.contDiffOn_bundle_apply hg
    have hneg : ContDiffOn ℝ ∞
        (fun y => (-1 : ℂ) • C.bundle y (Λ (fun z => f z - C.bundle z (f z)) y)) C.domain :=
      hπ.const_smul (-1 : ℂ)
    rw [show C.rest Λ f = fun y => Λ (fun z => f z - C.bundle z (f z)) y +
        (-1 : ℂ) • C.bundle y (Λ (fun z => f z - C.bundle z (f z)) y) from funext fun y => by
      simp [rest, sub_eq_add_neg], hQ.map_add hO hg hneg hx]
    dsimp only
    rw [hQ.map_smul hO (-1) hπ hx]
    dsimp only
    rw [C.diff_bundle hg hx]
    simp
  rw [h1]
  show _ = C.diff (fun y => C.diff (C.codiff B f) y + C.codiff B (C.diff f) y + C.rest Λ f y) x
  rw [hQ.map_add hO ((hQ.contDiffOn hO hRf).add (hR.contDiffOn hO hQf))
    (C.contDiffOn_rest hΛ hf) hx]
  dsimp only
  rw [hQ.map_add hO (hQ.contDiffOn hO hRf) (hR.contDiffOn hO hQf) hx]
  dsimp only
  rw [C.diff_diff hRf hx, h2]
  simp

/-- The Laplacian commutes with the projector to the bundle. -/
theorem laplacian_bundle (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.laplacian B Λ fun y => C.bundle y (f y))
      (fun x => C.bundle x (C.laplacian B Λ f x)) C.domain := by
  intro x hx
  obtain ⟨k, τ, hQ⟩ := C.exists_hasSymbol_diff
  obtain ⟨k', τ', hR⟩ := C.exists_hasSymbol_codiff hB
  have hO := C.isOpen_domain
  have hπ := C.contDiffOn_bundle_apply hf
  have hrest : C.bundle x (C.rest Λ f x) = 0 := by
    rw [rest, _root_.map_sub, C.bundle_self x hx, sub_self]
  show C.laplacian B Λ (fun y => C.bundle y (f y)) x = C.bundle x (C.laplacian B Λ f x)
  rw [laplacian, laplacian, _root_.map_add, _root_.map_add, hrest,
    C.rest_eq_zero hΛ hπ (fun y hy => C.bundle_self y hy (f y)) hx,
    hQ.eqOn hO (hR.contDiffOn hO hπ) (hR.contDiffOn hO hf) (C.codiff_bundle hB hf) hx,
    hR.eqOn hO (hQ.contDiffOn hO hπ) (hQ.contDiffOn hO hf) (C.diff_bundle hf) hx,
    C.bundle_codiff hx]
  have := C.bundle_diff (hR.contDiffOn hO hf) hx
  dsimp only at this
  rw [this]
  rfl

end SymbolComplex

end EllipticTorus
