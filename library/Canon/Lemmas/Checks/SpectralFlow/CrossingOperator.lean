/-
Unbounded self-adjoint operators given on their domain, and the crossing operator of a path.
-/
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The crossing operator

An unbounded operator in a Hilbert space `𝓗` over `𝕜 = ℝ` or `ℂ` is given here by a Hilbert or
Banach space `X`, the inclusion `j : X → 𝓗` of the domain, and a bounded operator `T : X → 𝓗`.  The
crossing operator of a path at a parameter where the operator is `A` and its derivative is `B` is
the compression of `B` to the kernel of `A`.  In its signature every positive eigenvalue counts `1`
and every negative one `-1`.

## Main definitions and results

* `Checks.CrossingSum.ofDomain j T`: the unbounded operator.
* `Checks.CrossingSum.crossingOperator j A B`, `Checks.CrossingSum.signature`.
* `Checks.CrossingSum.exists_split`: the kernel is the sum of a subspace on which an invertible
  crossing operator is positive and one on which it is negative.
-/

open Module Set
open scoped InnerProductSpace

noncomputable section

namespace Checks.CrossingSum

open SpectralFlow

variable {𝕜 : Type*} [RCLike 𝕜]

section Graph

variable {W V : Type*} [AddCommGroup W] [Module 𝕜 W] [AddCommGroup V] [Module 𝕜 V]

/-- The partially defined operator in `V` which sends `f w` to `g w`, for an injective `f`. -/
def ofPair (f g : W →ₗ[𝕜] V) : V →ₗ.[𝕜] V :=
  (LinearMap.range (f.prod g)).toLinearPMap

variable {f : W →ₗ[𝕜] V} (hf : Function.Injective f) (g : W →ₗ[𝕜] V)

include hf in
/-- The domain of the operator is the range of `f`. -/
theorem mem_domain_ofPair {x : V} : x ∈ (ofPair f g).domain ↔ ∃ w, f w = x := by
  have hg : ∀ p ∈ LinearMap.range (f.prod g), p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨w, rfl⟩ hw
    simp only [LinearMap.prod_apply, Function.prod_apply] at hw ⊢
    rw [hf (hw.trans (map_zero f).symm), map_zero]
  constructor
  · rintro ⟨p, ⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨w, rfl⟩, rfl⟩

include hf in
/-- The value of the operator. -/
theorem ofPair_apply (w : W) (hw : f w ∈ (ofPair f g).domain) : ofPair f g ⟨f w, hw⟩ = g w := by
  have hg : ∀ p ∈ LinearMap.range (f.prod g), p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨w, rfl⟩ hw
    simp only [LinearMap.prod_apply, Function.prod_apply] at hw ⊢
    rw [hf (hw.trans (map_zero f).symm), map_zero]
  obtain ⟨w', hw'⟩ := Submodule.mem_graph_toLinearPMap hg ⟨f w, hw⟩
  simp only [LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq] at hw'
  obtain rfl := hf hw'.1
  exact hw'.2.symm

include hf in
/-- The eigenspaces of the operator. -/
theorem eigenspace_ofPair (μ : ℝ) :
    eigenspace (ofPair f g) μ = (LinearMap.ker (g - (μ : 𝕜) • f)).map f := by
  ext x
  rw [mem_eigenspace_iff_ofReal]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨w, rfl⟩ := (mem_domain_ofPair hf g).1 hx
    rw [ofPair_apply hf] at he
    exact ⟨w, by simp [he], rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(mem_domain_ofPair hf g).2 ⟨w, rfl⟩, ?_⟩
    rw [ofPair_apply hf]
    simpa [sub_eq_zero] using hw

end Graph

/-- The **signature** of a symmetric operator, in which every positive eigenvalue counts `1` and
every negative one `-1`, with multiplicity. -/
def signature {V : Type*} [AddCommGroup V] [Module 𝕜 V] (C : V →ₗ.[𝕜] V) : ℤ :=
  (eigenCount C (Ioi 0) : ℤ) - eigenCount C (Iio 0)

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace 𝕜 𝓗]

/-- The unbounded operator in `𝓗` with domain `X`, included by `j`, and values given by `T`. -/
def ofDomain (j T : X →L[𝕜] 𝓗) : 𝓗 →ₗ.[𝕜] 𝓗 :=
  ofPair (j : X →ₗ[𝕜] 𝓗) (T : X →ₗ[𝕜] 𝓗)

/-- The kernel of `A`, as a subspace of the Hilbert space. -/
def kernel (j A : X →L[𝕜] 𝓗) : Submodule 𝕜 𝓗 :=
  (LinearMap.ker (A : X →ₗ[𝕜] 𝓗)).map (j : X →ₗ[𝕜] 𝓗)

/-- The **crossing operator** `ker A → ker A` of a path of operators, where the operator is `A` and
its derivative `B`: an element of the kernel goes to the orthogonal projection of its image under
`B` to the kernel, which has finite dimension and so is its own closure. -/
def crossingOperator [CompleteSpace 𝓗] (j A B : X →L[𝕜] 𝓗) : 𝓗 →ₗ.[𝕜] 𝓗 :=
  ofPair ((j : X →ₗ[𝕜] 𝓗).domRestrict (LinearMap.ker (A : X →ₗ[𝕜] 𝓗)))
    (((kernel j A).topologicalClosure.starProjection ∘L B : X →ₗ[𝕜] 𝓗).domRestrict
      (LinearMap.ker (A : X →ₗ[𝕜] 𝓗)))

/-- A symmetric operator on a space of finite dimension splits it into a positive, a negative and a
zero part. -/
theorem exists_split_of_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {S : E →ₗ[𝕜] E} (hS : S.IsSymmetric) (hinj : Function.Injective S) :
    ∃ P N : Submodule 𝕜 E, finrank 𝕜 P = eigenCount (S.toPMap ⊤) (Ioi 0) ∧
      finrank 𝕜 N = eigenCount (S.toPMap ⊤) (Iio 0) ∧ finrank 𝕜 E = finrank 𝕜 P + finrank 𝕜 N ∧
      ∃ m > 0, (∀ v ∈ P, m * ‖v‖ ^ 2 ≤ RCLike.re ⟪S v, v⟫_𝕜) ∧
        ∀ v ∈ N, m * ‖v‖ ^ 2 ≤ -RCLike.re ⟪S v, v⟫_𝕜 := by
  classical
  set b := hS.eigenvectorBasis rfl with hb
  set l := hS.eigenvalues rfl with hl
  have hbl : ∀ i, S (b.toBasis i) = ((l i : ℝ) : 𝕜) • b.toBasis i := by
    simp [hb, hl, hS.apply_eigenvectorBasis rfl]
  have hl0 : ∀ i, l i ≠ 0 := fun i h0 => by
    have h1 := hbl i
    rw [h0, RCLike.ofReal_zero, zero_smul] at h1
    exact b.toBasis.ne_zero i (hinj (h1.trans (map_zero S).symm))
  -- the quadratic form in the basis
  have hform : ∀ v, RCLike.re ⟪S v, v⟫_𝕜 = ∑ i, l i * ‖b.repr v i‖ ^ 2 := fun v => by
    rw [← b.repr.inner_map_map (S v) v, PiLp.inner_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.eigenvectorBasis_apply_self_apply rfl, RCLike.inner_apply, map_mul (starRingEnd 𝕜),
      RCLike.conj_ofReal,
      mul_left_comm, RCLike.re_ofReal_mul, RCLike.mul_conj]
    norm_cast
  have hnorm : ∀ v, ‖v‖ ^ 2 = ∑ i, ‖b.repr v i‖ ^ 2 := fun v => by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
  obtain ⟨m, hm, hml⟩ : ∃ m > 0, ∀ i, m ≤ |l i| := by
    rcases isEmpty_or_nonempty (Fin (finrank 𝕜 E)) with h | h
    · exact ⟨1, one_pos, fun i => h.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => |l i|
      exact ⟨|l i|, abs_pos.2 (hl0 i), hi⟩
  -- the span of the basis vectors with eigenvalue in a set
  set U : Set ℝ → Submodule 𝕜 E := fun s => Submodule.span 𝕜 (b.toBasis '' {i | l i ∈ s}) with hU
  have hrank : ∀ s, finrank 𝕜 (U s) = eigenCount (S.toPMap ⊤) s := fun s => by
    rw [eigenCount_diagonal_ofReal b.toBasis S l hbl, hU]
    have h1 := finrank_span_eq_card (R := 𝕜)
      (b.toBasis.linearIndependent.comp ((↑) : {i | l i ∈ s} → _) Subtype.val_injective)
    rw [range_comp, Subtype.range_coe] at h1
    rw [h1, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hzero : ∀ s, ∀ v ∈ U s, ∀ i, l i ∉ s → b.repr v i = 0 := fun s v hv i hi => by
    have hle : U s ≤ LinearMap.ker (b.toBasis.coord i) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, hk, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self,
        Finsupp.single_apply, if_neg (by rintro rfl; exact hi hk)]
    simpa using hle hv
  refine ⟨U (Ioi 0), U (Iio 0), hrank _, hrank _, ?_, m, hm, fun v hv => ?_, fun v hv => ?_⟩
  · rw [hrank, hrank, eigenCount_diagonal_ofReal b.toBasis S l hbl,
      eigenCount_diagonal_ofReal b.toBasis S l hbl]
    have h1 := Set.ncard_add_ncard_compl {i | l i ∈ Ioi (0 : ℝ)}
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    have h2 : {i | l i ∈ Iio (0 : ℝ)} = {i | l i ∈ Ioi (0 : ℝ)}ᶜ := by
      ext i
      simp only [mem_compl_iff, mem_ofPred_eq, mem_Ioi, mem_Iio, not_lt]
      exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (hl0 i)⟩
    rw [h2]
    exact h1.symm
  · rw [hform, hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : l i ∈ Ioi (0 : ℝ)
    · exact mul_le_mul_of_nonneg_right ((hml i).trans (abs_of_pos h).le) (sq_nonneg _)
    · rw [hzero _ v hv i h]
      simp
  · rw [hform, hnorm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : l i ∈ Iio (0 : ℝ)
    · rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right ((hml i).trans (abs_of_neg h).le) (sq_nonneg _)
    · rw [hzero _ v hv i h]
      simp

variable [CompleteSpace 𝓗] {j A B : X →L[𝕜] 𝓗}

/-- The crossing operator is the compression of the derivative: it sends an element of the kernel
to the orthogonal projection of its image to the kernel. -/
theorem crossingOperator_apply (hj : Function.Injective j) [(kernel j A).HasOrthogonalProjection]
    {v : X} (hv : A v = 0) :
    ∃ h : j v ∈ (crossingOperator j A B).domain,
      crossingOperator j A B ⟨j v, h⟩ = (kernel j A).starProjection (B v) := by
  have hj' : Function.Injective
      ((j : X →ₗ[𝕜] 𝓗).domRestrict (LinearMap.ker (A : X →ₗ[𝕜] 𝓗))) :=
    hj.comp Subtype.val_injective
  refine ⟨(mem_domain_ofPair hj' _).2 ⟨⟨v, hv⟩, rfl⟩, (ofPair_apply hj' _ ⟨v, hv⟩ _).trans ?_⟩
  refine Submodule.eq_starProjection_of_mem_orthogonal
    ((kernel j A).le_topologicalClosure (Submodule.starProjection_apply_mem _ _)) ?_
  rw [Submodule.orthogonal_closure]
  exact Submodule.sub_starProjection_mem_orthogonal _

/-- **The splitting of the kernel.**  If the derivative is symmetric on the kernel and the crossing
operator is injective, the kernel is the sum of a subspace on which the quadratic form of the
derivative is positive, one dimension for each positive eigenvalue of the crossing operator, and
one on which it is negative. -/
theorem exists_split (hj : Function.Injective j)
    [FiniteDimensional 𝕜 (LinearMap.ker (A : X →ₗ[𝕜] 𝓗))]
    (hB : ∀ v w, A v = 0 → A w = 0 → ⟪B v, j w⟫_𝕜 = ⟪j v, B w⟫_𝕜)
    (htr : eigenspace (crossingOperator j A B) 0 = ⊥) :
    ∃ P N : Submodule 𝕜 X, (∀ v ∈ P, A v = 0) ∧ (∀ v ∈ N, A v = 0) ∧
      finrank 𝕜 P = eigenCount (crossingOperator j A B) (Ioi 0) ∧
      finrank 𝕜 N = eigenCount (crossingOperator j A B) (Iio 0) ∧
      finrank 𝕜 (LinearMap.ker (A : X →ₗ[𝕜] 𝓗)) = finrank 𝕜 P + finrank 𝕜 N ∧
      ∃ m > 0, (∀ v ∈ P, m * ‖v‖ ^ 2 ≤ RCLike.re ⟪B v, j v⟫_𝕜) ∧
        ∀ v ∈ N, m * ‖v‖ ^ 2 ≤ -RCLike.re ⟪B v, j v⟫_𝕜 := by
  set K := LinearMap.ker (A : X →ₗ[𝕜] 𝓗) with hK
  set E := kernel j A with hE
  set e : K ≃ₗ[𝕜] E := K.equivMapOfInjective (j : X →ₗ[𝕜] 𝓗) hj with he
  have : FiniteDimensional 𝕜 E := e.finiteDimensional
  have hev : ∀ v : K, (e v : 𝓗) = j v := fun v => rfl
  set S : E →ₗ[𝕜] E := (E.orthogonalProjectionOnto : 𝓗 →ₗ[𝕜] E) ∘ₗ (B : X →ₗ[𝕜] 𝓗) ∘ₗ K.subtype ∘ₗ
    (e.symm : E →ₗ[𝕜] K) with hS
  have hSe : ∀ v : K, S (e v) = E.orthogonalProjectionOnto (B v) := fun v => by simp [hS]
  have hsymm : S.IsSymmetric := fun x y => by
    obtain ⟨v, rfl⟩ := e.surjective x
    obtain ⟨w, rfl⟩ := e.surjective y
    rw [hSe, hSe, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hev, hev]
    exact hB v w v.2 w.2
  have heig : ∀ μ : ℝ, eigenspace (crossingOperator j A B) μ =
      (eigenspace (S.toPMap ⊤) μ).map E.subtype := fun μ => by
    ext x
    rw [Submodule.mem_map, mem_eigenspace_iff_ofReal]
    constructor
    · rintro ⟨hx, hxμ⟩
      obtain ⟨v, rfl⟩ := (mem_domain_ofPair (f := (j : X →ₗ[𝕜] 𝓗).domRestrict K)
        (hj.comp Subtype.val_injective) _).1 hx
      refine ⟨e v, ?_, rfl⟩
      rw [eigenspace_toPMap_ofReal, End.mem_eigenspace_iff, hSe]
      refine Subtype.ext ?_
      obtain ⟨h1, h2⟩ := crossingOperator_apply (B := B) hj (v := v) v.2
      exact h2.symm.trans hxμ
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [eigenspace_toPMap_ofReal, End.mem_eigenspace_iff, hSe] at hy
      obtain ⟨h1, h2⟩ := crossingOperator_apply (B := B) hj (v := v) v.2
      exact ⟨h1, h2.trans (congrArg Subtype.val hy)⟩
  have hcount : ∀ s, eigenCount (crossingOperator j A B) s = eigenCount (S.toPMap ⊤) s := fun s =>
    eigenCount_eq_of_forall_eigenspace E.subtype E.injective_subtype fun μ _ => heig μ
  have hinj : Function.Injective S := by
    have h0 : eigenspace (S.toPMap ⊤) 0 = ⊥ :=
      Submodule.map_injective_of_injective E.injective_subtype
        ((heig 0).symm.trans (htr.trans (Submodule.map_bot _).symm))
    rw [eigenspace_toPMap_ofReal, RCLike.ofReal_zero, End.eigenspace_zero] at h0
    exact LinearMap.ker_eq_bot.1 h0
  obtain ⟨P, N, hP, hN, hsum, m, hm, h1, h2⟩ := exists_split_of_isSymmetric hsymm hinj
  -- norms on the kernel
  obtain ⟨c, hc0, hc⟩ := ((j : X →ₗ[𝕜] 𝓗).domRestrict K).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.2 (hj.comp Subtype.val_injective))
  have hcn : ∀ v : K, ‖(v : X)‖ ≤ c * ‖j v‖ := fun v => by
    simpa using hc.le_mul_dist v 0
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  set up : Submodule 𝕜 E → Submodule 𝕜 X := fun Q => (Q.comap (e : K →ₗ[𝕜] E)).map K.subtype
  have hup : ∀ Q : Submodule 𝕜 E, finrank 𝕜 (up Q) = finrank 𝕜 Q := fun Q => by
    have h3 := (Submodule.equivMapOfInjective K.subtype K.injective_subtype
      (Q.comap (e : K →ₗ[𝕜] E))).finrank_eq
    rw [← h3]
    have h4 : Q.comap (e : K →ₗ[𝕜] E) = Q.map (e.symm : E →ₗ[𝕜] K) :=
      (Submodule.map_equiv_eq_comap_symm e.symm Q).symm
    rw [h4]
    exact (e.symm.submoduleMap Q).finrank_eq.symm
  have hform : ∀ v : K, RCLike.re ⟪S (e v), e v⟫_𝕜 = RCLike.re ⟪B v, j v⟫_𝕜 := fun v => by
    rw [hSe, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, hev]
  have hscale : ∀ v : K, m / c ^ 2 * ‖(v : X)‖ ^ 2 ≤ m * ‖e v‖ ^ 2 := fun v => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hm)
    rw [← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcn v) 2
  refine ⟨up P, up N, ?_, ?_, ?_, ?_, ?_, m / c ^ 2, by positivity, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rw [hup, hP, hcount]
  · rw [hup, hN, hcount]
  · rw [hup, hup, ← hsum, e.finrank_eq]
  · rintro _ ⟨v, hv, rfl⟩
    exact (hscale v).trans ((h1 _ hv).trans_eq (hform v))
  · rintro _ ⟨v, hv, rfl⟩
    exact (hscale v).trans ((h2 _ hv).trans_eq (congrArg Neg.neg (hform v)))

end Checks.CrossingSum
