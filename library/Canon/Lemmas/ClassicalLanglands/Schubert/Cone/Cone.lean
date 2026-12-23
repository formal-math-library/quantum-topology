/-
Closed cones and the dimension of projective sets.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Dimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Closed cones

The irreducible closed subsets of a cone lie in irreducible closed cones, and through every
point of an irreducible closed cone of dimension `d + 1` there is a chain of length `d`
of irreducible closed cones containing that point.

## Main results

* `AffineVariety.exists_isCone_superset`: enlargement to an irreducible cone.
* `AffineVariety.exists_series_isCone`: chains of cones through a point.
-/

open MvPolynomial TopologicalSpace

namespace AffineVariety

variable {k : Type*} [Field k] {σ : Type*}

attribute [local instance] zariskiTopology

/-- A subset stable under multiplication by scalars. -/
def IsCone (C : Set (σ → k)) : Prop := ∀ t : k, ∀ x ∈ C, t • x ∈ C

/-- A non-empty cone contains the origin. -/
theorem IsCone.zero_mem {C : Set (σ → k)} (h : IsCone C) (hne : C.Nonempty) : 0 ∈ C := by
  obtain ⟨x, hx⟩ := hne
  simpa using h 0 x hx

/-- A homogeneous polynomial of degree `e` scales by the `e`-th power. -/
theorem eval_smul_of_isHomogeneous {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e)
    (t : k) (x : σ → k) : eval (t • x) f = t ^ e * eval x f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = e := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- The zeros of a form make a cone. -/
theorem isCone_setOf_eval_eq_zero {f : MvPolynomial σ k} {e : ℕ} (hf : f.IsHomogeneous e) :
    IsCone {x | eval x f = 0} := fun t x hx => by
  show eval (t • x) f = 0
  rw [eval_smul_of_isHomogeneous hf, show eval x f = 0 from hx, mul_zero]

/-- An intersection of two cones is a cone. -/
theorem IsCone.inter {C D : Set (σ → k)} (hC : IsCone C) (hD : IsCone D) : IsCone (C ∩ D) :=
  fun t x hx => ⟨hC t x hx.1, hD t x hx.2⟩

/-- Multiplication by a scalar is continuous. -/
theorem continuous_smul_right (t : k) : Continuous fun x : σ → k => t • x := by
  convert continuous_polynomialMap (fun i : σ => C t * X i) using 1
  ext x i
  simp

/-- The closure of a cone is a cone. -/
theorem IsCone.closure {C : Set (σ → k)} (h : IsCone C) : IsCone (closure C) := fun t _ hx =>
  map_mem_closure (continuous_smul_right t) hx fun y hy => h t y hy

/-- The union of the lines through the points of a set. -/
def lines (C : Set (σ → k)) : Set (σ → k) := {y | ∃ t : k, ∃ x ∈ C, t • x = y}

/-- The lines through a set form a cone. -/
theorem isCone_lines (C : Set (σ → k)) : IsCone (lines C) := by
  rintro s _ ⟨t, x, hx, rfl⟩
  exact ⟨s * t, x, hx, mul_smul s t x⟩

/-- A set lies in the lines through it. -/
theorem subset_lines (C : Set (σ → k)) : C ⊆ lines C := fun x hx => ⟨1, x, hx, one_smul k x⟩

variable [IsAlgClosed k]

/-- The line through a point is irreducible. -/
theorem isIrreducible_line (x : σ → k) : IsIrreducible (Set.range fun t : k => t • x) := by
  have h := isIrreducible_range (τ := Fin 1) fun i => C (x i) * X 0
  convert h using 1
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, _root_.funext fun i => by simp [mul_comm]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s 0, _root_.funext fun i => by simp [mul_comm]⟩

/-- The lines through an irreducible set form an irreducible set. -/
theorem isIrreducible_lines {C : Set (σ → k)} (hC : IsIrreducible C) :
    IsIrreducible (lines C) := by
  refine ⟨hC.nonempty.mono (subset_lines C), ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro A B hA hB hsub
  have hcl : ∀ A : Set (σ → k), IsClosed A → IsClosed {x | ∀ t : k, t • x ∈ A} := fun A hA => by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun t => hA.preimage (continuous_smul_right t)
  have hsub' : C ⊆ {x | ∀ t : k, t • x ∈ A} ∪ {x | ∀ t : k, t • x ∈ B} := fun x hx => by
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 (isIrreducible_line x).2 A B hA hB
      (by rintro _ ⟨t, rfl⟩; exact hsub ⟨t, x, hx, rfl⟩) with h | h
    · exact Or.inl fun t => h ⟨t, rfl⟩
    · exact Or.inr fun t => h ⟨t, rfl⟩
  rcases isPreirreducible_iff_isClosed_union_isClosed.1 hC.2 _ _ (hcl A hA) (hcl B hB) hsub' with
    h | h
  · exact Or.inl fun y ⟨t, x, hx, hy⟩ => hy ▸ h hx t
  · exact Or.inr fun y ⟨t, x, hx, hy⟩ => hy ▸ h hx t

/-- An irreducible closed subset of a closed cone lies in an irreducible closed cone inside it. -/
theorem exists_isCone_superset {Z D : Set (σ → k)} (hZc : IsClosed Z) (hZ : IsCone Z)
    (hD : IsIrreducible D) (h : D ⊆ Z) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ IsCone E ∧ D ⊆ E ∧ E ⊆ Z :=
  ⟨_, isClosed_closure, (isIrreducible_lines hD).closure, (isCone_lines D).closure,
    (subset_lines D).trans subset_closure,
    closure_minimal (fun _ ⟨t, x, hx, hy⟩ => hy ▸ hZ t x (h hx)) hZc⟩

variable [Finite σ]

/-- A closed cone with a point other than the origin has positive dimension. -/
theorem one_le_dimNat {C : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (hC : IsCone C) {x : σ → k} (hx : x ∈ C) (hx0 : x ≠ 0) : 1 ≤ dimNat C := by
  have := t1Space (k := k) (σ := σ)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have := dimNat_lt isClosed_singleton isIrreducible_singleton hCc hCi
    ((Set.singleton_subset_iff.2 (hC.zero_mem ⟨x, hx⟩)).ssubset_of_ne fun he =>
        hx0 (he.superset hx))
  omega

/-- A form cuts an irreducible closed cone in cones of dimension at least one less. -/
theorem exists_isCone_superset_dimNat_le {C D : Set (σ → k)} (hCc : IsClosed C)
    (hCi : IsIrreducible C) (hC : IsCone C) {f : MvPolynomial σ k} {e : ℕ}
    (hf : f.IsHomogeneous e) (hDi : IsIrreducible D) (hDC : D ⊆ C)
    (hDf : ∀ x ∈ D, eval x f = 0) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ IsCone E ∧ D ⊆ E ∧ E ⊆ {x ∈ C | eval x f = 0} ∧
      dimNat C ≤ dimNat E + 1 := by
  obtain ⟨E, hEc, hEi, hDE, hE, hdim⟩ := exists_superset_dimNat_le hCc hCi f hDi hDC hDf
  obtain ⟨E', hE'c, hE'i, hE'cone, hEE', hE'⟩ := exists_isCone_superset
    (Z := {x ∈ C | eval x f = 0}) (hCc.inter (isClosed_setOf_eval_eq_zero f))
    (hC.inter (isCone_setOf_eval_eq_zero hf)) hEi hE
  refine ⟨E', hE'c, hE'i, hE'cone, hDE.trans hEE', hE', ?_⟩
  have := dimNat_mono hEc hEi hE'c hE'i hEE'
  omega

/-- The line through a point has dimension at most one. -/
theorem dimNat_closure_line_le (x : σ → k) :
    dimNat (closure (Set.range fun t : k => t • x)) ≤ 1 := by
  have h := dimNat_closure_range_le (τ := Fin 1) fun i => C (x i) * X 0
  convert (h.trans_eq (Nat.card_fin 1)) using 4
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨fun _ => t, _root_.funext fun i => by simp [mul_comm]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s 0, _root_.funext fun i => by simp [mul_comm]⟩

omit [IsAlgClosed k] in
/-- The span of a point is closed. -/
theorem isClosed_span_singleton (x : σ → k) :
    IsClosed (Submodule.span k {x} : Set (σ → k)) := by
  have : (Submodule.span k {x} : Set (σ → k)) =
      ⋂ φ : {φ : (σ → k) →ₗ[k] k // φ x = 0}, {y | φ.1 y = 0} := by
    ext y
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    refine ⟨fun hy φ hφ => ?_, fun h => ?_⟩
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [map_smul, hφ, smul_zero]
    · by_contra hy
      obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem hy
      exact hφy (h φ (hφ (Submodule.mem_span_singleton_self x)))
  rw [this]
  refine isClosed_iInter fun φ => ?_
  have := Fintype.ofFinite σ
  convert isClosed_setOf_eval_eq_zero (∑ i, C (φ.1 (Pi.basisFun k σ i)) * X i) using 3 with y
  conv_lhs => rw [← (Pi.basisFun k σ).sum_repr y, map_sum]
  simp [map_sum, mul_comm]

omit [IsAlgClosed k] in
/-- A linear form as a homogeneous polynomial. -/
theorem exists_isHomogeneous_eval_eq (φ : (σ → k) →ₗ[k] k) :
    ∃ f : MvPolynomial σ k, f.IsHomogeneous 1 ∧ ∀ y, eval y f = φ y := by
  have := Fintype.ofFinite σ
  refine ⟨∑ i, C (φ (Pi.basisFun k σ i)) * X i,
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i, fun y => ?_⟩
  conv_rhs => rw [← (Pi.basisFun k σ).sum_repr y, map_sum]
  simp [map_sum, mul_comm]

/-- Through a point of an irreducible closed cone of dimension `d + 1` there is a chain
of length `d` of irreducible closed cones containing the point. -/
theorem exists_series_isCone {d : ℕ} {C : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (hC : IsCone C) (hd : dimNat C = d + 1) {x : σ → k} (hx : x ∈ C) :
    ∃ s : LTSeries (IrreducibleCloseds (σ → k)), s.length = d ∧ (s.last : Set (σ → k)) = C ∧
      ∀ i, x ∈ (s i : Set (σ → k)) ∧ IsCone (s i : Set (σ → k)) ∧ (s i : Set (σ → k)) ⊆ C := by
  induction d generalizing C with
  | zero =>
    exact ⟨RelSeries.singleton _ ⟨C, hCi, hCc⟩, rfl, rfl, fun _ => ⟨hx, hC, subset_rfl⟩⟩
  | succ d ih =>
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ C, y ∉ Submodule.span k {x} := by
      by_contra hall
      push Not at hall
      have hsub : C ⊆ closure (Set.range fun t : k => t • x) := fun y hy => by
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hall y hy)
        exact subset_closure ⟨t, rfl⟩
      have := dimNat_mono hCc hCi isClosed_closure (isIrreducible_line x).closure hsub
      have := dimNat_closure_line_le x
      omega
    obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem hyx
    obtain ⟨f, hf, hfe⟩ := exists_isHomogeneous_eval_eq φ
    have hline : ∀ z ∈ Set.range fun t : k => t • x, eval z f = 0 := by
      rintro _ ⟨t, rfl⟩
      rw [hfe, map_smul, show φ x = 0 from hφ (Submodule.mem_span_singleton_self x), smul_zero]
    obtain ⟨E, hEc, hEi, hEcone, hDE, hE, hdim⟩ := exists_isCone_superset_dimNat_le hCc hCi hC hf
      (isIrreducible_line x) (by rintro _ ⟨t, rfl⟩; exact hC t x hx) hline
    have hxE : x ∈ E := hDE ⟨1, one_smul k x⟩
    have hlt := dimNat_lt hEc hEi hCc hCi
      ((hE.trans fun z hz => hz.1).ssubset_of_ne fun he => hφy (by
        rw [← hfe]; exact (hE (he.superset hy)).2))
    obtain ⟨s, hs, hlast, hprop⟩ := ih hEc hEi hEcone (by omega) hxE
    let top : IrreducibleCloseds (σ → k) := ⟨C, hCi, hCc⟩
    have hrel : s.last < top := by
      rw [← SetLike.coe_ssubset_coe, hlast]
      exact (hE.trans fun z hz => hz.1).ssubset_of_ne fun he => hφy (by
        rw [← hfe]; exact (hE (he.superset hy)).2)
    refine ⟨RelSeries.snoc s top hrel, by simp [hs], by simp [top], fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [show RelSeries.snoc s top hrel (Fin.last _) = top from RelSeries.last_snoc s top hrel]
      exact ⟨hx, hC, subset_rfl⟩
    | cast j =>
      rw [show RelSeries.snoc s top hrel j.castSucc = s j from
        RelSeries.snoc_castSucc s top hrel j]
      exact ⟨(hprop j).1, (hprop j).2.1, (hprop j).2.2.trans (hE.trans fun z hz => hz.1)⟩

end AffineVariety
