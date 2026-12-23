import Canon.Bridge.Proofs.Subfactor.FiniteDepth.RowExtremal
import Canon.Other.Proofs.Lemmas.Subfactor.ExtremePacking
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.Gluing
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelFrame
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TunnelTower

/-!
# The rows of a tunnel

For an extremal first step the relative commutants `S (i + L)′ ∩ S i` of a tunnel, with the
projections `e (i + L)`, are a row with Jones projections and a Markov trace of parameter `λ`. The
expectations are averages over partitions of the unit, so no tower is needed and both parities of
`i` are treated at once.

A row is stationary when its unit falls into a basic ideal, as it does when `1/4 < λ`. Far down a
tunnel with stationary rows `S i` is spanned by products of `S (i + 1)` with the relative commutant,
and projections of the row can be packed.

## Main results

* `Canon.Subfactor.PopaClassification.IsTunnel.isRowData_relComm`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_span_relComm`
* `Canon.Subfactor.PopaClassification.IsTunnel.exists_packing_relComm`
-/

noncomputable section

open scoped ComplexOrder

universe u

namespace Canon.Subfactor.PopaClassification

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {S : ℕ → Subfactor M} {e : ℕ → M} {lam : ℝ}

/-- The average of a relative commutant over an expansion commutes with the larger algebra. -/
theorem IsExpansion.sum_conj_mem {ι : Type*} [Fintype ι] {i n m : ℕ} {b : ι → M}
    (hb : IsExpansion S n m b) (hin : (S n : Set M) ⊆ S i) {x : M} (hx : x ∈ relComm S i m) :
    ∑ k, b k * x * star (b k) ∈ relComm S i n := by
  obtain ⟨hx1, hx2⟩ := mem_relComm_iff.1 hx
  refine mem_relComm_iff.2 ⟨sum_mem fun k _ => mul_mem (mul_mem (hin (hb.1 k)) hx1)
    (star_mem (hin (hb.1 k))), fun t ht => ?_⟩
  rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ l, t * (b l * x * star (b l))
      = ∑ l, ∑ p, b p * x * (((S m).condExp (star (b p) * t * b l) : M) * star (b l)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        conv_lhs => rw [← mul_assoc, ← mul_assoc, hb.2 _ (mul_mem ht (hb.1 l)), Finset.sum_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← mul_assoc (star (b p)), mul_assoc (b p) _ x, hx2 _ ((S m).condExp _).2,
          ← mul_assoc (b p), mul_assoc (b p * x)]
    _ = ∑ p, b p * x * star (b p) * t := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum, hb.sum_condExp_mul (mul_mem (star_mem (hb.1 p)) ht), mul_assoc _
          (star (b p))]

/-- The inclusion of a relative commutant into the next one of its row. -/
def rowIncl {S : ℕ → Subfactor M} (hS : ∀ j, (S (j + 1) : Set M) ⊆ S j) (i L : ℕ) :
    relComm S i (i + L) →⋆ₐ[ℂ] relComm S i (i + (L + 1)) :=
  StarSubalgebra.inclusion (relComm_le_relComm hS le_rfl (Nat.le_succ _))

/-- The trace on a relative commutant of a row. -/
def rowTrace (S : ℕ → Subfactor M) (i L : ℕ) : relComm S i (i + L) →ₗ[ℂ] ℂ :=
  tr.comp (relComm S i (i + L)).subtype.toAlgHom.toLinearMap

/-- The trace of a row is the trace of the factor. -/
theorem rowTrace_apply {i L : ℕ} (x : relComm S i (i + L)) : rowTrace S i L x = tr (x : M) := rfl

namespace IsTunnel

variable (h : IsTunnel S e lam)

include h

/-- A Jones projection lies in the relative commutants from `i ≤ j` to two steps beyond it. -/
theorem proj_mem_relComm {i j : ℕ} (hij : i ≤ j) : e j ∈ relComm S i (j + 2) :=
  mem_relComm_iff.2 ⟨h.subset hij (h.mem j), h.commute j⟩

/-- An element fixed by `e j` on the right that commutes with `S (j + 2)` is the compression of its
average over a partition of the unit. -/
theorem sum_conj_mul_proj {j m : ℕ} {a : Fin m → M} (ha : ∀ k, a k ∈ S (j + 1))
    (hsum : ∑ k, a k * e j * star (a k) = 1) {x : M} (hxe : x * e j = x)
    (hx : ∀ s ∈ S (j + 2), s * x = x * s) :
    (∑ k, a k * x * star (a k)) * e j = x := by
  have hA := h.isExpansion_partition ha hsum
  calc (∑ k, a k * x * star (a k)) * e j
      = ∑ k, a k * ((S (j + 2)).condExp (star (a k) * 1) : M) * x := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_one]
        conv_lhs => rw [← hxe]
        rw [show a k * (x * e j) * star (a k) * e j = a k * (x * (e j * star (a k) * e j)) by
            noncomm_ring, h.corner j _ (star_mem (ha k)),
          h.commute j _ ((S (j + 2)).condExp _).2, ← mul_assoc x, hxe,
          ← hx _ ((S (j + 2)).condExp _).2, mul_assoc]
    _ = x := by rw [← Finset.sum_mul, ← hA.2 1 (one_mem _), one_mul]

/-- The push-down inside a row. -/
theorem exists_relComm_mul_proj {i j : ℕ} (hij : i ≤ j) {x : M}
    (hx : x ∈ relComm S i (j + 2)) : ∃ y ∈ relComm S i (j + 1), x * e j = y * e j := by
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition j
  have hxe : x * e j ∈ relComm S i (j + 2) := mul_mem hx (h.proj_mem_relComm hij)
  refine ⟨_, (h.isExpansion_partition ha hsum).sum_conj_mem (h.subset (by omega)) hxe, ?_⟩
  rw [h.sum_conj_mul_proj ha hsum (by rw [mul_assoc, (h.isStarProjection j).isIdempotentElem.eq])
    (mem_relComm_iff.1 hxe).2]

/-- The corner of `e j` inside a row, given by an average over a partition. -/
theorem exists_relComm_corner {i j : ℕ} (hij : i ≤ j) {y : M}
    (hy : y ∈ relComm S i (j + 1)) {m : ℕ} {a : Fin m → M} (ha : ∀ k, a k ∈ S (j + 1))
    (hsum : ∑ k, a k * e j * star (a k) = 1) :
    (∑ k, a k * (e j * y * e j) * star (a k)) ∈ relComm S i j ∧
      e j * y * e j = (∑ k, a k * (e j * y * e j) * star (a k)) * e j := by
  have hee := (h.isStarProjection j).isIdempotentElem.eq
  constructor
  · obtain ⟨c, hc⟩ := h.exists_mul_star_eq
    have h1 := (h.isExpansion_proj ha hsum hc).sum_conj_mem (h.subset hij) hy
    rw [show ∑ k, a k * (e j * y * e j) * star (a k) =
        ((lam : ℝ) : ℂ) • ∑ k, c • (a k * e j) * y * star (c • (a k * e j)) by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_smul, smul_mul_assoc, smul_mul_smul_comm, hc, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ h.lam_pos.ne', Complex.ofReal_one, one_smul, star_mul,
        (h.isStarProjection j).isSelfAdjoint.star_eq]
      noncomm_ring]
    exact SMulMemClass.smul_mem _ h1
  · refine (h.sum_conj_mul_proj ha hsum (by rw [mul_assoc, hee]) fun s hs => ?_).symm
    have h1 := (mem_relComm_iff.1 hy).2 s (h.antitone (j + 1) hs)
    rw [← mul_assoc, ← mul_assoc, h.commute j s hs, mul_assoc (e j) s y, h1, ← mul_assoc,
      mul_assoc (e j * y), h.commute j s hs, ← mul_assoc]

omit h in
/-- `S i′ ∩ S i` consists of scalars. -/
theorem exists_eq_smul_of_mem_relComm_self {i : ℕ} {x : M} (hx : x ∈ relComm S i i) :
    x = tr x • 1 := by
  obtain ⟨h1, h2⟩ := mem_relComm_iff.1 hx
  rw [← (S i).condExp_eq_trace_of_commute fun a => h2 a a.2]
  exact (congrArg Subtype.val ((S i).condExp_coe ⟨x, h1⟩)).symm

/-- The Markov property of every row of an extremal tunnel. -/
theorem tr_relComm_mul_proj (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) {i j : ℕ}
    {y : M} (hy : y ∈ relComm S i (j + 1)) : tr (y * e j) = (lam : ℂ) * tr y := by
  set q : M := ((S j).condExp y : M) with hq
  have hqm : q ∈ relComm S j (j + 1) := by
    refine mem_relComm_iff.2 ⟨((S j).condExp y).2, fun t ht => ?_⟩
    have h1 := congrArg Subtype.val ((S j).condExp_mul_left ⟨t, h.antitone j ht⟩ y)
    have h2 := congrArg Subtype.val ((S j).condExp_mul_right y ⟨t, h.antitone j ht⟩)
    simp only [MulMemClass.coe_mul] at h1 h2
    rw [← h1, (mem_relComm_iff.1 hy).2 t ht, h2]
  have hy' : tr (y * e j) = tr (q * e j) := by
    rw [tr_mul_comm, tr_mul_comm q]
    exact ((S j).trace_mul_condExp ⟨e j, h.mem j⟩ y).symm
  have hqy : tr q = tr y := (S j).trace_condExp y
  rw [hy', ← hqy]
  obtain ⟨m, a, ha, hsum⟩ := h.exists_partition j
  obtain ⟨c, hc⟩ := h.exists_mul_star_eq
  obtain ⟨hz, hze⟩ := h.exists_relComm_corner le_rfl hqm ha hsum
  set z := ∑ k, a k * (e j * q * e j) * star (a k) with hzdef
  have h1 : ((lam⁻¹ : ℝ) : ℂ) * tr z = ((lam⁻¹ : ℝ) : ℂ) * tr q := by
    rw [← h.sum_tr_step hf hext j _ (h.isExpansion_proj ha hsum hc) q hqm, hzdef, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_smul, smul_mul_assoc, smul_mul_smul_comm, hc, map_smul, smul_eq_mul, star_mul,
      (h.isStarProjection j).isSelfAdjoint.star_eq]
    simp only [mul_assoc]
  have hzq : tr z = tr q :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_ne_zero h.lam_pos.ne')) h1
  calc tr (q * e j) = tr (e j * q * e j) := by
        rw [tr_mul_comm (e j * q), ← mul_assoc, (h.isStarProjection j).isIdempotentElem.eq,
          tr_mul_comm]
    _ = (lam : ℂ) * tr q := by
        rw [hze, exists_eq_smul_of_mem_relComm_self hz, smul_one_mul, map_smul, hzq, smul_eq_mul,
          show tr (e j) = (lam : ℂ) by simpa [tr_one] using h.tr_mul_proj j (one_mem _), mul_comm]

/-- The projection `e (i + L)` in the row `i`. -/
def rowProj (i L : ℕ) : relComm S i (i + (L + 2)) :=
  ⟨e (i + L), h.proj_mem_relComm (Nat.le_add_right i L)⟩

/-- The rows of the tunnel of an extremal subfactor are row data. -/
theorem isRowData_relComm (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) (i : ℕ) :
    IsRowData (A := fun L => relComm S i (i + L)) (h.rowProj i) (rowIncl h.antitone i)
      (rowTrace S i) lam where
  pos := h.lam_pos
  trace_mul_comm _ x y := tr_mul_comm (x : M) y
  trace_pos L x hx := by
    simpa [rowTrace_apply] using tr_star_mul_self_pos (x : M) fun h0 => hx (Subtype.ext h0)
  trace_map _ _ := rfl
  isStarProjection L := ⟨Subtype.ext (h.isStarProjection _).isIdempotentElem.eq,
    Subtype.ext (h.isStarProjection _).isSelfAdjoint.star_eq⟩
  commute L r := Subtype.ext ((mem_relComm_iff.1 r.2).2 (e (i + L)) (h.mem _))
  mul_succ_mul L := Subtype.ext (h.proj_mul_proj_succ_mul_proj (i + L))
  pushdown L x := by
    obtain ⟨y, hy, hxy⟩ := h.exists_relComm_mul_proj (Nat.le_add_right i L) x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  corner L y := by
    obtain ⟨m, a, ha, hsum⟩ := h.exists_partition (i + L)
    obtain ⟨hz, hze⟩ := h.exists_relComm_corner (Nat.le_add_right i L) y.2 ha hsum
    exact ⟨⟨_, hz⟩, Subtype.ext hze⟩
  markov L y := h.tr_relComm_mul_proj hf hext y.2

/-- The algebras of a row are finite dimensional. -/
theorem finiteDimensional_row (i L : ℕ) : FiniteDimensional ℂ (relComm S i (i + L)) :=
  h.finiteDimensional i (i + L) (Nat.le_add_right i L)

/-- Far down, the unit of a stationary row `i` is in the ideal of its first projection `e i`. -/
theorem exists_one_mem_span (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) {i : ℕ}
    (hi : ∃ k, (1 : relComm S i (i + k)) ∈
      basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) k) :
    ∃ n, ∀ m, n ≤ m →
      (1 : M) ∈ Submodule.span ℂ
        {y | ∃ a ∈ relComm S i m, ∃ b ∈ relComm S i m, y = a * e i * b} := by
  obtain ⟨k, hk⟩ := hi
  refine ⟨i + k, fun m hm => ?_⟩
  obtain ⟨L, rfl⟩ : ∃ L, m = i + L := ⟨m - i, by omega⟩
  have hL := (h.isRowData_relComm hf hext i).one_mem_basicIdeal_of_le (by omega : k ≤ L) hk
  rcases L with _ | _ | L
  · simpa using congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hL)
  · simpa using congrArg Subtype.val ((Submodule.mem_bot ℂ).1 hL)
  set V := Submodule.span ℂ
    {y | ∃ a ∈ relComm S i (i + (L + 2)), ∃ b ∈ relComm S i (i + (L + 2)), y = a * e i * b}
  have hmul : ∀ a ∈ relComm S i (i + (L + 2)), ∀ b ∈ relComm S i (i + (L + 2)), ∀ y ∈ V,
      a * y * b ∈ V := by
    intro a ha b hb y hy
    induction hy using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨c, hc, d, hd, rfl⟩ := hy
      exact Submodule.subset_span ⟨a * c, mul_mem ha hc, d * b, mul_mem hd hb, by noncomm_ring⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add, add_mul]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  have hle : ∀ l ≤ L, e (i + l) ∈ relComm S i (i + (L + 2)) := fun l hl =>
    relComm_le_relComm h.antitone le_rfl (by omega) (h.proj_mem_relComm (Nat.le_add_right i l))
  have hchain : ∀ l ≤ L, e (i + l) ∈ V := by
    intro l hl
    induction l with
    | zero => exact Submodule.subset_span ⟨1, one_mem _, 1, one_mem _, by simp⟩
    | succ l ih =>
      rw [← inv_smul_smul₀ h.lam_ne_zero (e (i + (l + 1))), ← Nat.add_assoc,
        ← h.proj_succ_mul_proj_mul_proj_succ]
      exact Submodule.smul_mem _ _ (hmul _ (hle (l + 1) hl) _ (hle (l + 1) hl) _ (ih (by omega)))
  have hall : ∀ x ∈ basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) (L + 2),
      (x : M) ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      exact hmul a a.2 b b.2 _ (hchain L le_rfl)
    | zero => simp
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | smul c _ _ hx => exact Submodule.smul_mem _ c hx
  exact hall 1 hL

/-- When the row `i` is stationary, `S i` is, far down, spanned by products of `S (i + 1)` with
the relative commutant. -/
theorem exists_span_relComm (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal) {i : ℕ}
    (hi : ∃ k, (1 : relComm S i (i + k)) ∈
      basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) k) :
    ∃ n, i + 2 ≤ n ∧ ∀ m, n ≤ m → ∀ y ∈ S i,
      y ∈ Submodule.span ℂ {x | ∃ z ∈ S (i + 1), ∃ a ∈ relComm S i m, x = z * a} := by
  obtain ⟨n, hn⟩ := h.exists_one_mem_span hf hext hi
  refine ⟨max n (i + 2), le_max_right _ _, fun m hm y hy => ?_⟩
  have key : ∀ x ∈ Submodule.span ℂ
      {y | ∃ a ∈ relComm S i m, ∃ b ∈ relComm S i m, y = a * e i * b},
      y * x ∈ Submodule.span ℂ {x | ∃ z ∈ S (i + 1), ∃ a ∈ relComm S i m, x = z * a} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      obtain ⟨z, hz, hze⟩ := h.exists_mul_proj_eq i (mul_mem hy (mem_relComm_iff.1 ha).1)
      refine Submodule.subset_span ⟨z, hz, e i * b, mul_mem (relComm_le_relComm h.antitone le_rfl
        ((le_max_right _ _).trans hm) (h.proj_mem_relComm le_rfl)) hb, ?_⟩
      rw [← mul_assoc, ← mul_assoc, hze, mul_assoc]
    | zero => simp
    | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  simpa using key 1 (hn m ((le_max_left _ _).trans hm))

/-- Projections of a stationary row of total trace at most one can be packed further down the
row. -/
theorem exists_packing_relComm (hf : (S 1).HasFiniteIndex) (hext : (S 1).IsExtremal)
    {i n r : ℕ}
    (hi : ∃ k, (1 : relComm S i (i + k)) ∈
      basicIdeal (A := fun L => relComm S i (i + L)) (h.rowProj i) k)
    (hin : i ≤ n) (P : Fin r → M)
    (hP : ∀ k, P k ∈ relComm S i n ∧ IsStarProjection (P k))
    (hsum : ∑ k, (tr (P k)).re ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N' ≥ n, ∃ w : Fin r → M,
      (∀ k, w k ∈ relComm S i N' ∧ IsStarProjection (star (w k) * w k) ∧
        P k * (star (w k) * w k) = star (w k) * w k ∧
        (tr (P k)).re - (tr (star (w k) * w k)).re ≤ δ) ∧
      ∀ k k', k ≠ k' → star (w k) * w k' = 0 := by
  have hrow := h.isRowData_relComm hf hext i
  have := fun L => h.finiteDimensional_row i L
  obtain ⟨m, rfl⟩ : ∃ m, n = i + m := ⟨n - i, by omega⟩
  obtain ⟨L, hL, w, hw, hort⟩ := Canon.Subfactor.exists_packing_of_extreme (τ := tr (M := M))
    (fun x hx => tr_star_mul_self_pos x hx) tr_mul_comm tr_one (fun L => relComm S i (i + L))
    (fun _ _ hab => relComm_le_relComm h.antitone le_rfl (by omega))
    (fun φ htr hpos L x hx => by
      obtain ⟨c, hc⟩ := hrow.exists_eq_mul_trace
        (fun x => ⟨tr (x : M), Subtype.ext (exists_eq_smul_of_mem_relComm_self x.2)⟩)
        hi
        (fun L => φ.comp (relComm S i (i + L)).subtype.toAlgHom.toLinearMap)
        (fun _ _ => rfl) (fun L x y => htr L x x.2 y y.2) (fun L x => hpos L x x.2)
      have h1 := hc 0 1
      simp only [rowTrace_apply, OneMemClass.coe_one, tr_one, mul_one] at h1
      have h2 := hc L ⟨x, hx⟩
      change φ x = c * tr x at h2
      change φ 1 = c at h1
      rw [h2, h1])
    P hP hsum hδ
  exact ⟨i + L, by omega, w, hw, hort⟩

end IsTunnel

end Canon.Subfactor.PopaClassification

end
