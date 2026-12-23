/-
The Laplacian of a complex of differential operators on an open set of coordinate space.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Canon.Lemmas.Analysis.EllipticTorus.SymbolCalculus

/-!
# The Laplacian of a complex with orders varying with the degree

A complex on an open set is given inside a trivial graded bundle by an orthogonal projector and
by operators `op p`, of order `order p` from degree `p` to degree `p + 1`.  With transposed
symbols times powers of the flat Laplacian one gets operators `back p` in the other direction
such that the sum of the two composites and of a power of the flat Laplacian on the complement of
the bundle has one order, commutes with the complex, and is elliptic where the symbols are exact.

## Main definitions

* `EllipticTorus.SymbolComplex`: the complex.
* `EllipticTorus.SymbolComplex.diff`, `EllipticTorus.SymbolComplex.codiff`,
  `EllipticTorus.SymbolComplex.rest`: the three parts of the Laplacian.

## Main results

* `EllipticTorus.SymbolComplex.exists_laplacian`: the Laplacian.
-/

open Set DifferentialOperator
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- A complex of differential operators on an open set inside a trivial graded bundle. -/
structure SymbolComplex (ι : Type*) [Fintype ι] [DecidableEq ι] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] where
  /-- The open set. -/
  domain : Set (ι → ℝ)
  /-- It is open. -/
  isOpen_domain : IsOpen domain
  /-- The degrees in use. -/
  degrees : Finset ℤ
  /-- The projection to a degree. -/
  proj : ℤ → V →L[ℂ] V
  /-- The projections are idempotent. -/
  proj_self : ∀ p v, proj p (proj p v) = proj p v
  /-- Projections to different degrees are orthogonal. -/
  proj_ne : ∀ p q, p ≠ q → ∀ v, proj p (proj q v) = 0
  /-- The projections are self-adjoint. -/
  adjoint_proj : ∀ p, ContinuousLinearMap.adjoint (proj p) = proj p
  /-- The other projections vanish. -/
  proj_eq_zero : ∀ p ∉ degrees, proj p = 0
  /-- The projections sum to one. -/
  sum_proj : ∀ v, ∑ p ∈ degrees, proj p v = v
  /-- The projector to the bundle. -/
  bundle : (ι → ℝ) → V →L[ℂ] V
  /-- It is smooth. -/
  contDiffOn_bundle : ContDiffOn ℝ ∞ bundle domain
  /-- It is idempotent. -/
  bundle_self : ∀ x ∈ domain, ∀ v, bundle x (bundle x v) = bundle x v
  /-- It is self-adjoint. -/
  adjoint_bundle : ∀ x ∈ domain, ContinuousLinearMap.adjoint (bundle x) = bundle x
  /-- It keeps the degree. -/
  bundle_proj : ∀ x ∈ domain, ∀ p v, bundle x (proj p v) = proj p (bundle x v)
  /-- The order in each degree. -/
  order : ℤ → ℕ
  /-- The operator on each degree. -/
  op : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V
  /-- The symbol in each degree. -/
  symbol : ℤ → (ι → ℝ) → (ι → ℝ) → V →L[ℂ] V
  /-- The operators have smooth coefficients. -/
  hasSymbol : ∀ p, HasSymbol domain (order p) (symbol p) (op p)
  /-- They map the fields of a degree to those of the next. -/
  op_sandwich : ∀ p f, ContDiffOn ℝ ∞ f domain → EqOn (op p f)
    (fun x => bundle x (proj (p + 1) (op p (fun y => bundle y (proj p (f y))) x))) domain
  /-- They make a complex. -/
  op_op : ∀ p f, ContDiffOn ℝ ∞ f domain → EqOn (op (p + 1) (op p f)) 0 domain

variable {O : Set (ι → ℝ)} {m : ℕ} {σ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] V}
  {A : ((ι → ℝ) → V) → (ι → ℝ) → V}

omit [CompleteSpace V] in
/-- An operator has every larger order. -/
theorem HasSymbol.exists_mono (h : HasSymbol O m σ A) {m' : ℕ} (hm : m ≤ m') :
    ∃ τ, HasSymbol O m' τ A := by
  classical
  obtain ⟨a, ha, hform, -⟩ := h
  let b : (ι → ℕ) → (ι → ℝ) → V →L[ℂ] V := fun α => if α ∈ multiIndices ι m then a α else 0
  refine ⟨fun x ξ => ∑ α ∈ (multiIndices ι m').filter (fun α => degree α = m'),
    (realMonomial α ξ : ℂ) • b α x, b, fun α => ?_, fun f hf x hx => ?_, fun _ _ _ => rfl⟩
  · by_cases hα : α ∈ multiIndices ι m
    · simpa only [b, if_pos hα] using ha α
    · simp only [b, if_neg hα]
      exact contDiffOn_const
  · rw [hform f hf hx]
    dsimp only
    have hsub : multiIndices ι m ⊆ multiIndices ι m' := fun α hα =>
      mem_multiIndices.2 ((mem_multiIndices.1 hα).trans hm)
    rw [← Finset.sum_subset hsub fun α _ hα => by
      rw [show b α = 0 from if_neg hα]; rfl]
    exact Finset.sum_congr rfl fun α hα => by simp only [b, if_pos hα]

/-- An operator with the adjoint symbol. -/
theorem HasSymbol.exists_adjoint (h : HasSymbol O m σ A) :
    ∃ B, HasSymbol O m (fun x ξ => ContinuousLinearMap.adjoint (σ x ξ)) B := by
  obtain ⟨a, ha, -, hs⟩ := h
  have hadj : IsBoundedLinearMap ℝ fun T : V →L[ℂ] V => ContinuousLinearMap.adjoint T :=
    { map_add := fun S T => _root_.map_add _ S T
      map_smul := fun c T => by
        rw [← Complex.coe_smul, ← Complex.coe_smul, LinearIsometryEquiv.map_smulₛₗ]
        simp
      bound := ⟨1, one_pos, fun T => by simp⟩ }
  refine ⟨_, (HasSymbol.finsetSum ((multiIndices ι m).filter fun α => degree α = m)
    fun α hα => HasSymbol.coeff_multiPartial (hadj.contDiff.comp_contDiffOn (ha α))
      (Finset.mem_filter.1 hα).2).congr (fun _ _ _ _ => rfl) fun x hx ξ => ?_⟩
  rw [hs x hx ξ, _root_.map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearIsometryEquiv.map_smulₛₗ]
  simp

omit [CompleteSpace V] in
/-- A power of the flat Laplacian. -/
theorem exists_hasSymbol_laplacePow (O : Set (ι → ℝ)) (hO : IsOpen O) (k : ℕ) :
    ∃ A : ((ι → ℝ) → V) → (ι → ℝ) → V,
      HasSymbol O (2 * k) (fun _ ξ => (((∑ i, ξ i ^ 2) ^ k : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ V) A := by
  induction k with
  | zero =>
    exact ⟨fun f x => f x, (HasSymbol.coeff (b := fun _ => ContinuousLinearMap.id ℂ V)
      contDiffOn_const).congr (fun f _ x _ => rfl) fun x _ ξ => by simp⟩
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    have hstep := HasSymbol.finsetSum (O := O) (m := 2) Finset.univ fun (i : ι) _ =>
      HasSymbol.coeff_multiPartial (b := fun _ => ContinuousLinearMap.id ℂ V)
        (O := O) contDiffOn_const (α := Pi.single i 2)
        (show degree (Pi.single i 2) = 2 by simp [degree])
    refine ⟨fun f x =>
      ∑ i, ContinuousLinearMap.id ℂ V (multiPartial (Pi.single i 2) (A f) x), ?_⟩
    rw [show 2 * (k + 1) = 2 + 2 * k by ring]
    refine (hstep.comp hO hA).congr (fun _ _ _ _ => rfl) fun x _ ξ => ?_
    rw [← Finset.sum_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, smul_smul,
      pow_succ', Complex.ofReal_mul, Complex.ofReal_sum]
    refine congrArg (· • _) (congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_))
    rw [realMonomial, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

namespace SymbolComplex

variable (C : SymbolComplex ι V)

/-- The projector to the fields of degree `p`. -/
def fibre (p : ℤ) (x : ι → ℝ) : V →L[ℂ] V := C.bundle x ∘L C.proj p

omit [DecidableEq ι] in
/-- Helper for evaluations. -/
theorem fibre_apply [DecidableEq ι] (C : SymbolComplex ι V) (p : ℤ) (x : ι → ℝ) (v : V) :
    C.fibre p x v = C.bundle x (C.proj p v) := rfl

/-- The projector to a degree is smooth. -/
theorem contDiffOn_fibre (p : ℤ) : ContDiffOn ℝ ∞ (C.fibre p) C.domain :=
  ((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).isBoundedBilinearMap
    |>.contDiff.comp₂_contDiffOn C.contDiffOn_bundle contDiffOn_const

/-- The projector to a degree is self-adjoint. -/
theorem adjoint_fibre {x : ι → ℝ} (hx : x ∈ C.domain) (p : ℤ) :
    ContinuousLinearMap.adjoint (C.fibre p x) = C.fibre p x := by
  ext v
  rw [fibre, ContinuousLinearMap.adjoint_comp, C.adjoint_bundle x hx, C.adjoint_proj]
  simp [C.bundle_proj x hx]

/-- The projectors to the degrees are orthogonal idempotents. -/
theorem fibre_fibre {x : ι → ℝ} (hx : x ∈ C.domain) (p q : ℤ) (v : V) :
    C.fibre p x (C.fibre q x v) = if p = q then C.fibre p x v else 0 := by
  rw [fibre_apply, fibre_apply, ← C.bundle_proj x hx, C.bundle_self x hx]
  split_ifs with h
  · rw [h, C.proj_self, fibre_apply]
  · rw [C.proj_ne p q h, map_zero]

/-- The bundle projector absorbs the projector to a degree on either side. -/
theorem bundle_fibre {x : ι → ℝ} (hx : x ∈ C.domain) (p : ℤ) (v : V) :
    C.bundle x (C.fibre p x v) = C.fibre p x v ∧ C.fibre p x (C.bundle x v) = C.fibre p x v := by
  refine ⟨?_, ?_⟩
  · rw [fibre_apply, C.bundle_self x hx]
  · rw [fibre_apply, fibre_apply, C.bundle_proj x hx, C.bundle_self x hx, ← C.bundle_proj x hx]

/-- The multiplication with the projector keeps smoothness. -/
theorem contDiffOn_fibre_apply (p : ℤ) {f : (ι → ℝ) → V} (hf : ContDiffOn ℝ ∞ f C.domain) :
    ContDiffOn ℝ ∞ (fun x => C.fibre p x (f x)) C.domain :=
  contDiffOn_clm_apply_real (C.contDiffOn_fibre p) hf

/-- The operator sees only the fields of its degree. -/
theorem op_fibre (p q : ℤ) {f : (ι → ℝ) → V} (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (C.op p fun x => C.fibre q x (f x)) (fun x => if p = q then C.op p f x else 0)
      C.domain := by
  intro x hx
  have hq := C.contDiffOn_fibre_apply q hf
  dsimp only
  rw [C.op_sandwich p _ hq hx, C.op_sandwich p f hf hx]
  dsimp only
  simp only [← fibre_apply]
  split_ifs with h
  · subst h
    rw [(C.hasSymbol p).eqOn C.isOpen_domain (C.contDiffOn_fibre_apply p hq)
      (C.contDiffOn_fibre_apply p hf)
      (fun y hy => (C.fibre_fibre hy p p (f y)).trans (if_pos rfl)) hx]
  · rw [(C.hasSymbol p).eqOn C.isOpen_domain (C.contDiffOn_fibre_apply p hq) (g := 0)
      contDiffOn_const (fun y hy => (C.fibre_fibre hy p q (f y)).trans (if_neg h)) hx,
      (C.hasSymbol p).map_zero C.isOpen_domain hx]
    simp

/-- The values of the operator are fields of the next degree. -/
theorem fibre_op (p q : ℤ) {f : (ι → ℝ) → V} (hf : ContDiffOn ℝ ∞ f C.domain) :
    EqOn (fun x => C.fibre q x (C.op p f x)) (fun x => if q = p + 1 then C.op p f x else 0)
      C.domain := by
  intro x hx
  dsimp only
  rw [C.op_sandwich p f hf hx]
  dsimp only
  rw [← fibre_apply, C.fibre_fibre hx]
  split_ifs with h <;> simp [h]

/-- The symbol lives on the fields of the two degrees. -/
theorem symbol_sandwich (p : ℤ) {x : ι → ℝ} (hx : x ∈ C.domain) (ξ : ι → ℝ) :
    C.symbol p x ξ = C.fibre (p + 1) x ∘L (C.symbol p x ξ ∘L C.fibre p x) := by
  have h : HasSymbol C.domain (C.order p)
      (fun x ξ => C.fibre (p + 1) x ∘L (C.symbol p x ξ ∘L C.fibre p x))
      fun f x => C.fibre (p + 1) x (C.op p (fun y => C.fibre p y (f y)) x) := by
    have := (HasSymbol.coeff (C.contDiffOn_fibre (p + 1))).comp C.isOpen_domain
      ((C.hasSymbol p).comp C.isOpen_domain (HasSymbol.coeff (C.contDiffOn_fibre p)))
    simpa using this
  exact (C.hasSymbol p).symbol_eq h (fun f hf => C.op_sandwich p f hf) hx ξ

/-- The operator. -/
def diff (f : (ι → ℝ) → V) (x : ι → ℝ) : V := ∑ p ∈ C.degrees, C.op p f x

/-- The part of the Laplacian on the complement of the bundle. -/
def rest (Λ : ((ι → ℝ) → V) → (ι → ℝ) → V) (f : (ι → ℝ) → V) (x : ι → ℝ) : V :=
  Λ (fun y => f y - C.bundle y (f y)) x - C.bundle x (Λ (fun y => f y - C.bundle y (f y)) x)

/-- The operators in the direction opposite to the complex. -/
def codiff (B : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V) (f : (ι → ℝ) → V) (x : ι → ℝ) : V :=
  ∑ p ∈ C.degrees, C.fibre p x (B p (fun y => C.fibre (p + 1) y (f y)) x)

/-- The symbols are exact at a point. -/
def IsExactAt (x : ι → ℝ) : Prop :=
  ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ p v, C.fibre p x v = v → C.symbol p x ξ v = 0 →
    ∃ w, C.symbol (p - 1) x ξ w = v

/-- The squares of the complex with the operators `B` and with the part on the complement. -/
def laplacian (B : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V) (Λ : ((ι → ℝ) → V) → (ι → ℝ) → V)
    (f : (ι → ℝ) → V) (x : ι → ℝ) : V :=
  C.diff (C.codiff B f) x + C.codiff B (C.diff f) x + C.rest Λ f x

/-- **The Laplacian of a complex.**  It has one order, is elliptic where the symbols are exact,
and its parts are as in `EllipticTorus.SymbolComplex.laplacian`. -/
theorem exists_laplacian [FiniteDimensional ℂ V] : ∃ (L : ℕ) (_hL : 0 < L)
    (B : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V) (Λ : ((ι → ℝ) → V) → (ι → ℝ) → V)
    (δ : (ι → ℝ) → (ι → ℝ) → V →L[ℂ] V),
    (∀ p ∈ C.degrees, ∃ k τ, HasSymbol C.domain k τ (B p)) ∧
    (∃ τ, HasSymbol C.domain (2 * L) τ Λ) ∧
    HasSymbol C.domain (2 * L) δ (C.laplacian B Λ) ∧
    ∀ x ∈ C.domain, C.IsExactAt x → ∀ ξ : ι → ℝ, ξ ≠ 0 → ∀ v, δ x ξ v = 0 → v = 0 := by
  classical
  have hO := C.isOpen_domain
  set L := C.degrees.sup C.order + 1
  have hr : ∀ p ∈ C.degrees, C.order p < L := fun p hp =>
    Nat.lt_succ_of_le (Finset.le_sup (f := C.order) hp)
  choose S hS using fun p => (C.hasSymbol p).exists_adjoint
  choose Λk hΛk using fun k => exists_hasSymbol_laplacePow (V := V) C.domain hO k
  let B : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V := fun p f => Λk (L - C.order p) (S p f)
  have hB : ∀ p, HasSymbol C.domain (2 * (L - C.order p) + C.order p)
      (fun x ξ => ((((∑ i, ξ i ^ 2) ^ (L - C.order p) : ℝ)) : ℂ) •
        ContinuousLinearMap.adjoint (C.symbol p x ξ)) (B p) := fun p =>
    ((hΛk _).comp hO (hS p)).congr (fun _ _ _ _ => rfl) fun x _ ξ => by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
  -- the operator from degree `p + 1` to degree `p`
  let R : ℤ → ((ι → ℝ) → V) → (ι → ℝ) → V := fun p f x =>
    C.fibre p x (B p (fun y => C.fibre (p + 1) y (f y)) x)
  let t : ℤ → (ι → ℝ) → ℂ := fun p ξ => ((((∑ i, ξ i ^ 2) ^ (L - C.order p) : ℝ)) : ℂ)
  have hR : ∀ p, HasSymbol C.domain (2 * (L - C.order p) + C.order p)
      (fun x ξ => t p ξ • ContinuousLinearMap.adjoint (C.symbol p x ξ)) (R p) := fun p => by
    have := (HasSymbol.coeff (C.contDiffOn_fibre p)).comp hO
      ((hB p).comp hO (HasSymbol.coeff (C.contDiffOn_fibre (p + 1))))
    simp only [add_zero, zero_add] at this
    refine this.congr (fun _ _ _ _ => rfl) fun x hx ξ => ?_
    conv_lhs => rw [C.symbol_sandwich p hx ξ]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp, C.adjoint_fibre hx,
      C.adjoint_fibre hx, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_assoc]
  -- the two squares and the part on the complement
  have hsq : ∀ p ∈ C.degrees, HasSymbol C.domain (2 * L)
      (fun x ξ => t p ξ • (C.symbol p x ξ ∘L ContinuousLinearMap.adjoint (C.symbol p x ξ) +
        ContinuousLinearMap.adjoint (C.symbol p x ξ) ∘L C.symbol p x ξ))
      fun f x => C.op p (R p f) x + R p (C.op p f) x := fun p hp => by
    have h1 := (C.hasSymbol p).comp hO (hR p)
    have h2 := (hR p).comp hO (C.hasSymbol p)
    have e1 : C.order p + (2 * (L - C.order p) + C.order p) = 2 * L := by
      have := hr p hp; omega
    have e2 : 2 * (L - C.order p) + C.order p + C.order p = 2 * L := by
      have := hr p hp; omega
    rw [e1] at h1
    rw [e2] at h2
    exact (h1.add h2).congr (fun _ _ _ _ => rfl) fun x _ ξ => by
      rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_add]
  let K : (ι → ℝ) → V →L[ℂ] V := fun x => ContinuousLinearMap.id ℂ V - C.bundle x
  have hK : ContDiffOn ℝ ∞ K C.domain := contDiffOn_const.sub C.contDiffOn_bundle
  have hrest : HasSymbol C.domain (2 * L)
      (fun x ξ => ((((∑ i, ξ i ^ 2) ^ L : ℝ)) : ℂ) • (K x ∘L K x)) (C.rest (Λk L)) := by
    have := (HasSymbol.coeff hK).comp hO ((hΛk L).comp hO (HasSymbol.coeff hK))
    simp only [add_zero, zero_add] at this
    exact this.congr (fun _ _ _ _ => rfl) fun x _ ξ => by
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_smul]
  have hsum := (HasSymbol.finsetSum C.degrees hsq).add hrest
  refine ⟨L, Nat.succ_pos _, B, Λk L, _, fun p _ => ⟨_, _, hB p⟩, ⟨_, hΛk L⟩,
    hsum.congr (fun f hf x hx => ?_) fun _ _ _ => rfl, fun x hx hex ξ hξ v hv => ?_⟩
  · have hRd : ∀ p, ContDiffOn ℝ ∞ (R p f) C.domain := fun p => (hR p).contDiffOn hO hf
    have hQd : ∀ p, ContDiffOn ℝ ∞ (C.op p f) C.domain := fun p => (C.hasSymbol p).contDiffOn hO hf
    -- only the matching terms of the composites survive
    have hA : ∀ q, ∀ g : ℤ → (ι → ℝ) → V, (∀ p, ContDiffOn ℝ ∞ (g p) C.domain) →
        ∀ T : ((ι → ℝ) → V) → (ι → ℝ) → V, ∀ k τ, HasSymbol C.domain k τ T →
        (∀ p ∈ C.degrees, p ≠ q → T (g p) x = 0) →
        T (fun y => ∑ p ∈ C.degrees, g p y) x = if q ∈ C.degrees then T (g q) x else 0 := by
      intro q g hg T k τ hT hzero
      have : T (fun y => ∑ p ∈ C.degrees, g p y) x = ∑ p ∈ C.degrees, T (g p) x := by
        clear hzero
        induction C.degrees using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact hT.map_zero hO hx
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          rw [hT.map_add hO (hg a) (ContDiffOn.sum fun p _ => hg p) hx]
          simp only [ih]
      rw [this]
      split_ifs with hq
      · exact Finset.sum_eq_single_of_mem q hq hzero
      · exact Finset.sum_eq_zero fun p hp => hzero p hp fun e => hq (e ▸ hp)
    have e1 : C.diff (C.codiff B f) x = ∑ q ∈ C.degrees, C.op q (R q f) x := by
      refine Finset.sum_congr rfl fun q hq => ?_
      show C.op q (fun y => ∑ p ∈ C.degrees, R p f y) x = _
      rw [hA q (fun p => R p f) hRd (C.op q) _ _ (C.hasSymbol q) fun p _ hpq => ?_, if_pos hq]
      rw [show R p f = fun y => C.fibre p y (B p (fun z => C.fibre (p + 1) z (f z)) y) from rfl,
        C.op_fibre q p ((hB p).contDiffOn hO (C.contDiffOn_fibre_apply _ hf)) hx]
      exact if_neg (Ne.symm hpq)
    have e2 : C.codiff B (C.diff f) x = ∑ q ∈ C.degrees, R q (C.op q f) x := by
      refine Finset.sum_congr rfl fun q hq => ?_
      show R q (fun y => ∑ p ∈ C.degrees, C.op p f y) x = _
      rw [hA q (fun p => C.op p f) hQd (R q) _ _ (hR q) fun p _ hpq => ?_, if_pos hq]
      show C.fibre q x (B q (fun y => C.fibre (q + 1) y (C.op p f y)) x) = 0
      rw [(hB q).eqOn hO (C.contDiffOn_fibre_apply _ (hQd p)) (g := 0) contDiffOn_const
        (fun y hy => (C.fibre_op p (q + 1) hf hy).trans (if_neg fun e => hpq (by omega))) hx,
        (hB q).map_zero hO hx]
      simp
    show C.diff (C.codiff B f) x + C.codiff B (C.diff f) x + C.rest (Λk L) f x = _
    rw [e1, e2, ← Finset.sum_add_distrib]
  · have hs2 : 0 < ∑ i, ξ i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
    have hKK : ContinuousLinearMap.adjoint (K x) = K x := by
      simp only [K, map_sub, C.adjoint_bundle x hx, ContinuousLinearMap.adjoint_id]
    have hre : ∀ T : V →L[ℂ] V, ∀ s : ℝ,
        RCLike.re ⟪v, ((s : ℂ) • (ContinuousLinearMap.adjoint T ∘L T)) v⟫_ℂ = s * ‖T v‖ ^ 2 := by
      intro T s
      rw [smul_apply, inner_smul_right, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    set s : ℤ → ℝ := fun p => (∑ i, ξ i ^ 2) ^ (L - C.order p)
    have h0 : ∑ p ∈ C.degrees, (s p * ‖ContinuousLinearMap.adjoint (C.symbol p x ξ) v‖ ^ 2 +
        s p * ‖C.symbol p x ξ v‖ ^ 2) + (∑ i, ξ i ^ 2) ^ L * ‖K x v‖ ^ 2 = 0 := by
      have := congrArg (fun w => RCLike.re ⟪v, w⟫_ℂ) hv
      simp only [add_apply, sum_apply, inner_add_right, inner_sum, _root_.map_add,
        _root_.map_sum, inner_zero_right, _root_.map_zero, smul_add] at this
      rw [← this]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => congrArg₂ (· + ·) ?_ ?_) ?_
      · conv_rhs => rw [← ContinuousLinearMap.adjoint_adjoint (C.symbol p x ξ)]
        rw [ContinuousLinearMap.adjoint_adjoint]
        have := hre (ContinuousLinearMap.adjoint (C.symbol p x ξ)) (s p)
        rw [ContinuousLinearMap.adjoint_adjoint] at this
        exact this.symm
      · exact (hre (C.symbol p x ξ) (s p)).symm
      · have := hre (K x) ((∑ i, ξ i ^ 2) ^ L)
        rw [hKK] at this
        exact this.symm
    have hnn : ∀ p ∈ C.degrees, 0 ≤ s p * ‖ContinuousLinearMap.adjoint (C.symbol p x ξ) v‖ ^ 2 +
        s p * ‖C.symbol p x ξ v‖ ^ 2 := fun p _ => by positivity
    obtain ⟨hS0, hK0⟩ := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hnn) (by positivity)).1 h0
    have hKv : C.bundle x v = v := by
      have := (mul_eq_zero.1 hK0).resolve_left (pow_pos hs2 L).ne'
      have h : K x v = 0 := norm_eq_zero.1 (eq_zero_of_pow_eq_zero this)
      simp only [K, sub_apply, ContinuousLinearMap.id_apply] at h
      exact (sub_eq_zero.1 h).symm
    have hsym : ∀ p, C.symbol p x ξ v = 0 ∧
        ContinuousLinearMap.adjoint (C.symbol p x ξ) v = 0 := by
      intro p
      by_cases hp : p ∈ C.degrees
      · obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1
          ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hS0 p hp)
        have hsp : s p ≠ 0 := (pow_pos hs2 _).ne'
        exact ⟨norm_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h2).resolve_left hsp)),
          norm_eq_zero.1 (eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h1).resolve_left hsp))⟩
      · have hz : C.fibre p x = 0 := by rw [fibre, C.proj_eq_zero p hp, ContinuousLinearMap.comp_zero]
        rw [C.symbol_sandwich p hx ξ, hz, ContinuousLinearMap.comp_zero,
          ContinuousLinearMap.comp_zero]
        simp
    refine (C.sum_proj v).symm.trans (Finset.sum_eq_zero fun p _ => ?_)
    set u := C.proj p v with hu_def
    have hu : C.fibre p x u = u := by
      rw [fibre_apply, C.proj_self, C.bundle_proj x hx, hKv]
    obtain ⟨w, hw⟩ := hex ξ hξ p u hu (by
      have h1 : C.fibre p x u = C.fibre p x v := by rw [fibre_apply, fibre_apply, C.proj_self]
      have hsand := C.symbol_sandwich p hx ξ
      have h2 : C.symbol p x ξ u = C.symbol p x ξ v := by
        rw [hsand]
        exact congrArg (fun z => C.fibre (p + 1) x (C.symbol p x ξ z)) h1
      rw [h2]
      exact (hsym p).1)
    have hself : ⟪v, u⟫_ℂ = ⟪u, u⟫_ℂ := by
      rw [hu_def]
      conv_lhs => rw [← C.proj_self p v, ← C.adjoint_proj p,
        ContinuousLinearMap.adjoint_inner_right, C.adjoint_proj p]
    refine inner_self_eq_zero.1 (hself.symm.trans ?_)
    rw [← hw, ← ContinuousLinearMap.adjoint_inner_left, (hsym (p - 1)).2, inner_zero_left]

end SymbolComplex

end EllipticTorus
