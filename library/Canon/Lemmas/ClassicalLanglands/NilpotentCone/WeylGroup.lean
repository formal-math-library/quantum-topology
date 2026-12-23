/-
A point preserving the grading by a regular semisimple element fixes its centraliser.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.AdjointExponential
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Points fixing a regular element act trivially on the Cartan subalgebra

Let `G = Spec H` be connected and let `h₀` be a tangent vector whose bracket is diagonalisable
with integral eigenvalues, the eigenvectors of nonzero eigenvalue being locally nilpotent and
`T` a variety of points acting trivially on the kernel and supporting its distributions.  Then a
point `z` with `Ad z h₀ = h₀` fixes the kernel pointwise: the dense sets `U⁻ T U⁺` and
`z U⁻ T U⁺` meet, and an equation `Ad (u z τ v) = Ad (u' τ' v')` with `u, u'` lowering and `v, v'`
raising the eigenvalues leaves no room for anything else.

## Main results

* `HopfAlgebra.adjoint_eq_self_of_fixes_regular`: the statement above.
-/

noncomputable section

open Coalgebra WithConv

universe u

namespace HopfAlgebra

section Grading

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] (h₀ : L)

/-- The eigenvectors of the bracket with `h₀` of eigenvalue an integer. -/
def weightPiece (n : ℤ) : Submodule k L :=
  Module.End.eigenspace (LieAlgebra.ad k L h₀) (n : k)

/-- The sum of the pieces with weight in a set. -/
def weightPart (S : Set ℤ) : Submodule k L := ⨆ n ∈ S, weightPiece (k := k) h₀ n

/-- A map is unipotent for the grading, in a direction given by a set of shifts, when on each
piece it is the identity up to shifted pieces. -/
def IsShiftUnipotent (S : Set ℤ) (u : L →ₗ[k] L) : Prop :=
  ∀ n, ∀ x ∈ weightPiece (k := k) h₀ n, u x - x ∈ weightPart (k := k) h₀ {m | m - n ∈ S}

omit [CharZero k] in
/-- Membership in a piece. -/
theorem mem_weightPiece {n : ℤ} {x : L} :
    x ∈ weightPiece (k := k) h₀ n ↔ ⁅h₀, x⁆ = (n : k) • x := by
  simp [weightPiece]

omit [CharZero k] in
/-- The bracket adds weights. -/
theorem lie_mem_weightPiece {m n : ℤ} {x y : L} (hx : x ∈ weightPiece (k := k) h₀ m)
    (hy : y ∈ weightPiece (k := k) h₀ n) : ⁅x, y⁆ ∈ weightPiece (k := k) h₀ (m + n) := by
  rw [mem_weightPiece] at *
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]

omit [CharZero k] in
/-- The part of a larger set is larger. -/
theorem weightPart_mono {S T : Set ℤ} (h : S ⊆ T) :
    weightPart (k := k) h₀ S ≤ weightPart h₀ T :=
  biSup_mono fun _ hn => h hn

omit [CharZero k] in
/-- A piece lies in the parts containing its weight. -/
theorem weightPiece_le_weightPart {S : Set ℤ} {n : ℤ} (h : n ∈ S) :
    weightPiece (k := k) h₀ n ≤ weightPart h₀ S :=
  le_biSup (fun n => weightPiece (k := k) h₀ n) h

omit [CharZero k] in
/-- A unipotent map for shifts in `S` keeps a part stable under the shifts, modulo itself. -/
theorem IsShiftUnipotent.sub_self_mem {S T : Set ℤ} {u : L →ₗ[k] L}
    (hu : IsShiftUnipotent h₀ S u) {T' : Set ℤ} (hT : ∀ n ∈ T, ∀ m, m - n ∈ S → m ∈ T')
    {x : L} (hx : x ∈ weightPart (k := k) h₀ T) : u x - x ∈ weightPart (k := k) h₀ T' := by
  rw [weightPart, iSup_subtype'] at hx
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    exact weightPart_mono h₀ (fun m hm => hT n n.2 m hm) (hu n x hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy

omit [CharZero k] in
/-- Unipotent maps compose, for shifts closed under addition. -/
theorem IsShiftUnipotent.comp {S : Set ℤ} (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) {u v : L →ₗ[k] L}
    (hu : IsShiftUnipotent h₀ S u) (hv : IsShiftUnipotent h₀ S v) :
    IsShiftUnipotent h₀ S (u ∘ₗ v) := by
  intro n x hx
  have h1 := hv n x hx
  have h2 : u (v x - x) - (v x - x) ∈ weightPart (k := k) h₀ {m | m - n ∈ S} :=
    hu.sub_self_mem h₀ (fun a ha m hm => by simpa using hS _ hm _ ha) h1
  have : (u ∘ₗ v) x - x = (u (v x - x) - (v x - x)) + (v x - x) + (u x - x) := by
    simp only [LinearMap.comp_apply, map_sub]; abel
  rw [this]
  exact add_mem (add_mem h2 h1) (hu n x hx)

/-- The pieces are independent. -/
theorem iSupIndep_weightPiece : iSupIndep fun n => weightPiece (k := k) h₀ n :=
  (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad k L h₀)).comp Int.cast_injective

/-- Pieces of disjoint sets of weights meet in zero. -/
theorem disjoint_weightPart {S T : Set ℤ} (h : Disjoint S T) :
    Disjoint (weightPart (k := k) h₀ S) (weightPart h₀ T) :=
  (iSupIndep_weightPiece h₀).disjoint_biSup_biSup h

variable [FiniteDimensional k L]

/-- A map unipotent for positive or for negative shifts is injective. -/
theorem IsShiftUnipotent.injective {S : Set ℤ} (hS : ∀ m ∈ S, 0 < m) (ε : ℤ) (hε : ε ≠ 0)
    {u : L →ₗ[k] L} (hu : IsShiftUnipotent h₀ ((ε * ·) '' S) u)
    (htop : ⨆ n, weightPiece (k := k) h₀ n = ⊤) : Function.Injective u := by
  have hfin : {n : ℤ | weightPiece (k := k) h₀ n ≠ ⊥}.Finite :=
    Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightPiece h₀)
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ n, weightPiece (k := k) h₀ n ≠ ⊥ → ε * n < B ∧ -B < ε * n := by
    obtain ⟨B, hB⟩ := (hfin.image fun n => |ε * n|).bddAbove
    refine ⟨B + 1, fun n hn => ?_⟩
    have := hB ⟨n, hn, rfl⟩
    constructor
    · linarith [le_abs_self (ε * n)]
    · linarith [neg_abs_le (ε * n)]
  let N : L →ₗ[k] L := u - LinearMap.id
  have hstep : ∀ c x, x ∈ weightPart (k := k) h₀ {n | c ≤ ε * n} →
      N x ∈ weightPart (k := k) h₀ {n | c + 1 ≤ ε * n} := fun c x hx =>
    hu.sub_self_mem h₀ (T' := {n | c + 1 ≤ ε * n}) (fun n (hn : c ≤ ε * n) m hm => by
      obtain ⟨a, ha, hea⟩ := hm
      have h1 := hS a ha
      have h2 : 0 < ε * ε := mul_self_pos.2 hε
      have h3 : ε * m = ε * n + ε * ε * a := by
        have hea' : ε * a = m - n := hea
        linear_combination (-ε) * hea'
      change c + 1 ≤ ε * m
      have h4 : 0 < ε * ε * a := mul_pos h2 h1
      omega) hx
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hN : ∀ y, N y = u y - y := fun y => rfl
  have hall : ∀ j : ℕ, x ∈ weightPart (k := k) h₀ {n | -B + j ≤ ε * n} := by
    intro j
    induction j with
    | zero =>
      have hle : ⨆ n, weightPiece (k := k) h₀ n ≤ weightPart h₀ {n | -B + (0 : ℕ) ≤ ε * n} := by
        refine iSup_le fun n => ?_
        by_cases hn : weightPiece (k := k) h₀ n = ⊥
        · rw [hn]; exact bot_le
        · exact weightPiece_le_weightPart h₀ (by simpa using (hB n hn).2.le)
      exact hle (htop ▸ Submodule.mem_top)
    | succ j ih =>
      have h := hstep _ _ ih
      rw [hN, hx, zero_sub] at h
      push_cast
      rw [← add_assoc]
      simpa using h
  have hbot : weightPart (k := k) h₀ {n | -B + (2 * B).toNat ≤ ε * n} = ⊥ := by
    rw [weightPart, iSup_eq_bot]
    intro n
    rw [iSup_eq_bot]
    intro hn
    by_contra hne
    have := hB n hne
    have h2 : 2 * B ≤ ((2 * B).toNat : ℤ) := Int.self_le_toNat _
    change -B + ((2 * B).toNat : ℤ) ≤ ε * n at hn
    omega
  have := hall (2 * B).toNat
  rw [hbot, Submodule.mem_bot] at this
  exact this

end Grading

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The exponential of an eigenvector is unipotent for the shifts that are multiples of its
weight. -/
theorem isShiftUnipotent_adjoint_expPoint (h₀ : PointDerivation k H) {m : ℤ} (hm : m ≠ 0)
    {ξ : PointDerivation k H} (hξm : ξ ∈ weightPiece (k := k) h₀ m)
    (hξ : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) {S : Set ℤ}
    (hS : ∀ j : ℕ, 0 < j → (j : ℤ) * m ∈ S) (s : k) :
    IsShiftUnipotent h₀ S (PointDerivation.adjoint (expPoint ξ hξ s)) := by
  intro n x hx
  have hit : ∀ j : ℕ, (fun y => ⁅ξ, y⁆)^[j] x ∈ weightPiece (k := k) h₀ (n + j * m) := fun j => by
    induction j with
    | zero => simpa using hx
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := lie_mem_weightPiece h₀ hξm ih
      convert this using 2
      push_cast; ring
  obtain ⟨N, hN⟩ : ∃ N : ℕ, weightPiece (k := k) h₀ (n + N * m) = ⊥ := by
    have hfin : {n : ℤ | weightPiece (k := k) h₀ n ≠ ⊥}.Finite :=
      Submodule.finite_ne_bot_of_iSupIndep (iSupIndep_weightPiece h₀)
    by_contra h
    push Not at h
    exact Set.infinite_univ ((hfin.preimage (f := fun j : ℕ => n + j * m) fun a _ b _ hab => by
      simpa [hm] using hab).subset fun j _ => h j)
  have hzero : (fun y => ⁅ξ, y⁆)^[N] x = 0 := by simpa [hN] using hit N
  have hN1 : (fun y => ⁅ξ, y⁆)^[N + 1] x = 0 := by
    rw [Function.iterate_succ_apply', hzero]; exact lie_zero _
  rw [PointDerivation.adjoint_expPoint ξ x hξ s hN1, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one,
    Function.iterate_zero_apply, one_smul, add_sub_cancel_right]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (weightPiece_le_weightPart h₀ ?_ (hit (j + 1)))
  simpa using hS (j + 1) j.succ_pos

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A point fixing `h₀` preserves the pieces. -/
theorem adjoint_mem_weightPiece (h₀ : PointDerivation k H) {z : H →ₐ[k] k}
    (hz : PointDerivation.adjoint z h₀ = h₀) {n : ℤ} {x : PointDerivation k H}
    (hx : x ∈ weightPiece (k := k) h₀ n) :
    PointDerivation.adjoint z x ∈ weightPiece (k := k) h₀ n := by
  rw [mem_weightPiece] at *
  nth_rw 1 [← hz]
  rw [← PointDerivation.adjoint_bracket, hx, map_smul]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A point fixing `h₀` preserves the parts. -/
theorem adjoint_mem_weightPart (h₀ : PointDerivation k H) {z : H →ₐ[k] k}
    (hz : PointDerivation.adjoint z h₀ = h₀) {S : Set ℤ} {x : PointDerivation k H}
    (hx : x ∈ weightPart (k := k) h₀ S) :
    PointDerivation.adjoint z x ∈ weightPart (k := k) h₀ S := by
  rw [weightPart, iSup_subtype'] at hx
  induction hx using Submodule.iSup_induction' with
  | mem n x hx => exact weightPiece_le_weightPart h₀ n.2 (adjoint_mem_weightPiece h₀ hz hx)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- **A point fixing a regular element fixes its centraliser.**  Here `e` is a family of locally
nilpotent eigenvectors of nonzero integral weight which, with the kernel, spans the Lie algebra;
`T` is a variety of points acting trivially on the kernel and supporting the powers of its
members. -/
theorem adjoint_eq_self_of_fixes_regular (h₀ : PointDerivation k H) {ι : Type*} [Finite ι]
    (e : ι → PointDerivation k H) (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    (he : ∀ i, e i ∈ weightPiece (k := k) h₀ (m i))
    (hnil : ∀ i f, ∃ n, (invariantDerivation k H (e i))^[n] f = 0)
    (hspan : weightPiece (k := k) h₀ 0 ⊔ Submodule.span k (Set.range e) = ⊤)
    (T : Set (H →ₐ[k] k))
    (hT : ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ T = Set.range fun h : R →ₐ[k] k => h.comp φ)
    (hTD : ∀ x ∈ weightPiece (k := k) h₀ 0, ∀ n,
      toConv (PointDerivation.toForm k H x) ^ n ∈ pointSpan T)
    (hTfix : ∀ τ ∈ T, ∀ x ∈ weightPiece (k := k) h₀ 0, PointDerivation.adjoint τ x = x)
    {z : H →ₐ[k] k} (hz : PointDerivation.adjoint z h₀ = h₀) {y : PointDerivation k H}
    (hy : y ∈ weightPiece (k := k) h₀ 0) : PointDerivation.adjoint z y = y := by
  classical
  have h00 : h₀ ∈ weightPiece (k := k) h₀ 0 := by rw [mem_weightPiece]; simp
  obtain ⟨d, b, hb⟩ : ∃ (d : ℕ) (b : Fin d → PointDerivation k H),
      Submodule.span k (Set.range b) = weightPiece (k := k) h₀ 0 := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (weightPiece (k := k) h₀ 0))
    exact ⟨s.card, fun i => (s.equivFin.symm i : PointDerivation k H), by
      rw [show (fun i => (s.equivFin.symm i : PointDerivation k H)) =
        (Subtype.val : s → _) ∘ s.equivFin.symm from rfl, Set.range_comp,
        s.equivFin.symm.range_eq_univ, Set.image_univ, Subtype.range_coe_subtype,
        Finset.setOfPred_mem, hs]⟩
  -- the three blocks: negative weights, the torus, positive weights
  let In := {i : ι // m i < 0}
  let Ip := {i : ι // 0 < m i}
  let M : (In ⊕ Fin d) ⊕ Ip → Set (H →ₐ[k] k) :=
    Sum.elim (Sum.elim (fun i => Set.range (expPoint (e i) (hnil i))) fun _ => T)
      fun i => Set.range (expPoint (e i) (hnil i))
  let v : (In ⊕ Fin d) ⊕ Ip → PointDerivation k H :=
    Sum.elim (Sum.elim (fun i => e i) b) fun i => e i
  have : Fintype ι := Fintype.ofFinite ι
  let ln : List ((In ⊕ Fin d) ⊕ Ip) := (Finset.univ : Finset In).toList.map fun i => .inl (.inl i)
  let l0 : List ((In ⊕ Fin d) ⊕ Ip) := (List.finRange d).map fun i => .inl (.inr i)
  let lp : List ((In ⊕ Fin d) ⊕ Ip) := (Finset.univ : Finset Ip).toList.map fun i => .inr i
  have hnd : (ln ++ l0 ++ lp).Nodup := by
    simp only [List.nodup_append, ln, l0, lp, List.mem_map, List.mem_append]
    refine ⟨⟨List.Nodup.map (fun a b h => by simpa using h) (Finset.nodup_toList _),
      List.Nodup.map (fun a b h => by simpa using h) (List.nodup_finRange d), ?_⟩,
      List.Nodup.map (fun a b h => by simpa using h) (Finset.nodup_toList _), ?_⟩
    · rintro _ ⟨a, -, rfl⟩ _ ⟨c, -, rfl⟩; simp
    · rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) _ ⟨c, -, rfl⟩ <;> simp
  have hall : ∀ x, x ∈ ln ++ l0 ++ lp := by
    rintro ((i | i) | i) <;> simp [ln, l0, lp]
  let E := hnd.getEquivOfForallMemList _ hall
  let p : (In ⊕ Fin d) ⊕ Ip → ℕ := fun x => (E.symm x : ℕ)
  have hp : Function.Injective p := Fin.val_injective.comp E.symm.injective
  have hidx : (ln ++ l0 ++ lp).Pairwise fun a b => p a < p b := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have h : ∀ (i : ℕ) (hi : i < (ln ++ l0 ++ lp).length), p (ln ++ l0 ++ lp)[i] = i :=
      fun i hi => congrArg Fin.val (E.symm_apply_apply ⟨i, hi⟩)
    rwa [h i hi, h j hj]
  let _ : LinearOrder ((In ⊕ Fin d) ⊕ Ip) := LinearOrder.lift' p hp
  have hord : (ln ++ l0 ++ lp).Pairwise (· < ·) := hidx
  have hMD : ∀ i n, toConv (PointDerivation.toForm k H (v i)) ^ n ∈ pointSpan (M i) := by
    rintro ((i | i) | i) n
    · exact pow_mem_pointSpan_expPoint _ _ n
    · exact hTD _ (hb ▸ Submodule.subset_span ⟨i, rfl⟩) n
    · exact pow_mem_pointSpan_expPoint _ _ n
  have hexpR : ∀ i, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧
        Set.range (expPoint (e i) (hnil i)) = Set.range fun h : R →ₐ[k] k => h.comp φ := fun i => by
    refine ⟨Polynomial k, inferInstance, inferInstance, expCurve (e i) (hnil i), inferInstance,
      Set.ext fun g => ⟨?_, ?_⟩⟩
    · rintro ⟨s, rfl⟩; exact ⟨Polynomial.aeval s, rfl⟩
    · rintro ⟨h, rfl⟩
      exact ⟨h Polynomial.X, show (Polynomial.aeval (h Polynomial.X)).comp _ = h.comp _ by
        congr 1; ext; simp⟩
  have hMR : ∀ i, ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (φ : H →ₐ[k] R),
      Algebra.FiniteType k R ∧ M i = Set.range fun h : R →ₐ[k] k => h.comp φ := by
    rintro ((i | i) | i)
    exacts [hexpR i, hT, hexpR i]
  have hv : Submodule.span k (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← hspan, ← hb, sup_le_iff, Submodule.span_le, Submodule.span_le]
    constructor
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨.inl (.inr i), rfl⟩
    · rintro _ ⟨i, rfl⟩
      rcases lt_or_gt_of_ne (hm i) with h | h
      · exact Submodule.subset_span ⟨.inl (.inl ⟨i, h⟩), rfl⟩
      · exact Submodule.subset_span ⟨.inr ⟨i, h⟩, rfl⟩
  obtain ⟨a, ha, c, hc, hac⟩ :=
    exists_mul_mem_pointProd v hv M hMD hMR (ln ++ l0 ++ lp) hord hall z
  -- what the adjoint action of such a product looks like
  let Sp : Set ℤ := {j | 0 < j}
  let Sn : Set ℤ := {j | j < 0}
  have htop : ⨆ n, weightPiece (k := k) h₀ n = ⊤ := by
    rw [eq_top_iff, ← hspan, sup_le_iff, Submodule.span_le]
    refine ⟨le_iSup (fun n => weightPiece (k := k) h₀ n) 0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (le_iSup (fun n => weightPiece (k := k) h₀ n) (m i)) (he i)
  have hsplit : ∀ g ∈ pointProd ((ln ++ l0 ++ lp).map M),
      ∃ (u : PointDerivation k H →ₗ[k] PointDerivation k H) (τ : H →ₐ[k] k)
        (w : PointDerivation k H →ₗ[k] PointDerivation k H), IsShiftUnipotent h₀ Sn u ∧ PointDerivation.adjoint τ h₀ = h₀ ∧
        (∀ x ∈ weightPiece (k := k) h₀ 0, PointDerivation.adjoint τ x = x) ∧
        IsShiftUnipotent h₀ Sp w ∧
        ∀ x, PointDerivation.adjoint g x = u (PointDerivation.adjoint τ (w x)) := by
    have happ : ∀ (ls ls' : List (Set (H →ₐ[k] k))), ∀ g ∈ pointProd (ls ++ ls'),
        ∃ g₁ ∈ pointProd ls, ∃ g₂ ∈ pointProd ls', ∀ x, PointDerivation.adjoint g x =
          PointDerivation.adjoint g₁ (PointDerivation.adjoint g₂ x) := by
      intro ls
      induction ls with
      | nil =>
        intro ls' g hg
        exact ⟨_, rfl, g, hg, fun x => (PointDerivation.adjoint_one _).symm⟩
      | cons A ls ih =>
        rintro ls' _ ⟨a, ha, g, hg, rfl⟩
        obtain ⟨g₁, hg₁, g₂, hg₂, heq⟩ := ih ls' g hg
        exact ⟨_, Set.mem_image2_of_mem ha hg₁, g₂, hg₂, fun x => by
          rw [← PointDerivation.adjoint_adjoint, heq, PointDerivation.adjoint_adjoint a g₁]⟩
    have hexp : ∀ (S : Set ℤ), (∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) → ∀ ls : List ι,
        (∀ i ∈ ls, m i ∈ S) →
        ∀ g ∈ pointProd (ls.map fun i => Set.range (expPoint (e i) (hnil i))),
          IsShiftUnipotent h₀ S (PointDerivation.adjoint g) := by
      intro S hS ls
      induction ls with
      | nil =>
        rintro _ g (rfl : g = _) n x -
        rw [show PointDerivation.adjoint (Bialgebra.counitAlgHom k H) x = x from
          PointDerivation.adjoint_one x, sub_self]
        exact zero_mem _
      | cons i ls ih =>
        rintro hls _ ⟨_, ⟨s, rfl⟩, g, hg, rfl⟩
        have h1 : ∀ j : ℕ, 0 < j → (j : ℤ) * m i ∈ S := fun j hj => by
          induction j, hj using Nat.le_induction with
          | base => simpa using hls i List.mem_cons_self
          | succ j _ hj =>
            rw [Nat.cast_succ, add_mul, one_mul]
            exact hS _ hj _ (hls i List.mem_cons_self)
        have := (isShiftUnipotent_adjoint_expPoint h₀ (hm i) (he i) (hnil i) h1 s).comp h₀ hS
          (ih (fun j hj => hls j (List.mem_cons_of_mem _ hj)) g hg)
        intro n x hx
        rw [← PointDerivation.adjoint_adjoint]
        exact this n x hx
    intro g hg
    rw [List.map_append, List.map_append] at hg
    obtain ⟨g₁₂, hg₁₂, g₃, hg₃, e1⟩ := happ _ _ g hg
    obtain ⟨g₁, hg₁, g₂, hg₂, e2⟩ := happ _ _ g₁₂ hg₁₂
    have hτ : ∀ x ∈ weightPiece (k := k) h₀ 0, PointDerivation.adjoint g₂ x = x := by
      simp only [l0, List.map_map] at hg₂
      clear e2 e1
      revert hg₂
      generalize List.finRange d = fd
      intro hg₂
      induction fd generalizing g₂ with
      | nil => intro x _; obtain rfl : g₂ = _ := hg₂; exact PointDerivation.adjoint_one x
      | cons i fd ih =>
        obtain ⟨τ, hτ, g, hg, rfl⟩ := hg₂
        intro x hx
        have hrec : PointDerivation.adjoint g x = x := ih g hg x hx
        rw [← PointDerivation.adjoint_adjoint, hrec]
        exact hTfix τ hτ x hx
    refine ⟨PointDerivation.adjoint g₁, g₂, PointDerivation.adjoint g₃, ?_, hτ h₀ h00, hτ, ?_,
      fun x => by rw [e1, e2]⟩
    · refine hexp Sn (fun a (ha : a < 0) b (hb : b < 0) => show a + b < 0 by omega)
        ((Finset.univ : Finset In).toList.map Subtype.val) ?_ g₁ ?_
      · simp [Sn]
      · simp only [ln, List.map_map] at hg₁
        rw [List.map_map]
        exact hg₁
    · refine hexp Sp (fun a (ha : 0 < a) b (hb : 0 < b) => show 0 < a + b by omega)
        ((Finset.univ : Finset Ip).toList.map Subtype.val) ?_ g₃ ?_
      · simp [Sp]
      · simp only [lp, List.map_map] at hg₃
        rw [List.map_map]
        exact hg₃
  obtain ⟨u, τ, w, hu, hτ, hτ0, hw, hga⟩ := hsplit a ha
  obtain ⟨u', τ', w', hu', hτ', hτ'0, hw', hgc⟩ := hsplit c hc
  -- surjectivity of a unipotent map, with its displacement
  have hSpT : ∀ n ∈ insert (0 : ℤ) Sp, ∀ j, j - n ∈ Sp → j ∈ Sp := fun n hn j (hj : 0 < j - n) => by
    rcases Set.mem_insert_iff.1 hn with rfl | (hn : 0 < n)
    · exact (by omega : 0 < j)
    · exact (by omega : 0 < j)
  have hwinj : Function.Injective w := by
    refine IsShiftUnipotent.injective h₀ (S := Sp) (fun j hj => hj) 1 one_ne_zero ?_ htop
    simpa using hw
  obtain ⟨x, hxy, hxQ⟩ : ∃ x, w x = y ∧ x - y ∈ weightPart (k := k) h₀ Sp := by
    obtain ⟨x, rfl⟩ := (LinearMap.injective_iff_surjective.1 hwinj) y
    refine ⟨x, rfl, ?_⟩
    have hstable : ∀ q ∈ weightPart (k := k) h₀ Sp, w q ∈ weightPart (k := k) h₀ Sp :=
      fun q hq => by
      have := hw.sub_self_mem h₀ (T' := Sp) (fun n hn j hj => hSpT n (Or.inr hn) j hj) hq
      simpa using add_mem this hq
    have hneg : w (w x) - w x ∈ weightPart (k := k) h₀ Sp := hw.sub_self_mem h₀
      (fun n hn j hj => hSpT n hn j hj) (weightPiece_le_weightPart h₀ (Set.mem_insert 0 Sp) hy)
    obtain ⟨⟨q, hq⟩, hqeq⟩ := ((LinearMap.injective_iff_surjective (f := w.restrict hstable)).1
      fun q r hqr => Subtype.ext (hwinj (congrArg Subtype.val hqr))) ⟨_, hneg⟩
    have : x - w x = -q := by
      refine hwinj ?_
      rw [map_sub, map_neg, show w q = w (w x) - w x from congrArg Subtype.val hqeq, neg_sub]
    rw [this]
    exact neg_mem hq
  -- compare the two sides on `x`
  have hkey : PointDerivation.adjoint z (u (PointDerivation.adjoint τ (w x))) =
      u' (PointDerivation.adjoint τ' (w' x)) := by
    rw [← hga, ← hgc, PointDerivation.adjoint_adjoint, hac, ofConv_toConv]
  rw [hxy, hτ0 y hy] at hkey
  have hzy := adjoint_mem_weightPiece h₀ hz hy
  have hleft : PointDerivation.adjoint z (u y) - PointDerivation.adjoint z y ∈
      weightPart (k := k) h₀ Sn := by
    rw [← map_sub]
    exact adjoint_mem_weightPart h₀ hz (weightPart_mono h₀ (fun j hj => by simpa using hj)
      (hu 0 y hy))
  have hright : PointDerivation.adjoint τ' (w' x) - y ∈ weightPart (k := k) h₀ Sp := by
    have hxpart : x ∈ weightPart (k := k) h₀ (insert 0 Sp) := by
      simpa using add_mem (weightPart_mono h₀ (Set.subset_insert _ _) hxQ)
        (weightPiece_le_weightPart h₀ (Set.mem_insert 0 Sp) hy)
    have hq : w' x - y ∈ weightPart (k := k) h₀ Sp := by
      simpa using add_mem (hw'.sub_self_mem h₀ (fun n hn j hj => hSpT n hn j hj) hxpart) hxQ
    have := adjoint_mem_weightPart h₀ hτ' hq
    rwa [map_sub, hτ'0 y hy] at this
  -- u' moves only downwards, so the positive part vanishes
  have hu'inj : Function.Injective u' := by
    refine IsShiftUnipotent.injective h₀ (S := Sp) (fun j hj => hj) (-1) (by norm_num) ?_ htop
    convert hu' using 2
    ext j
    exact ⟨by rintro ⟨a, ha : 0 < a, rfl⟩; change -1 * a < 0; omega,
      fun hj : j < 0 => ⟨-j, (by omega : (0 : ℤ) < -j), by ring⟩⟩
  have hSnT : ∀ n ∈ insert (0 : ℤ) Sn, ∀ j, j - n ∈ Sn → j ∈ Sn := fun n hn j (hj : j - n < 0) => by
    rcases Set.mem_insert_iff.1 hn with rfl | (hn : n < 0)
    · exact (by omega : j < 0)
    · exact (by omega : j < 0)
  set r := PointDerivation.adjoint τ' (w' x) with hr
  have hr0 : r - y = 0 := by
    have hstable : ∀ q ∈ weightPart (k := k) h₀ (insert 0 Sn),
        u' q ∈ weightPart (k := k) h₀ (insert 0 Sn) := fun q hq => by
      simpa using add_mem (weightPart_mono h₀ (Set.subset_insert _ _)
        (hu'.sub_self_mem h₀ (fun n hn j hj => hSnT n hn j hj) hq)) hq
    have hmem : u' r ∈ weightPart (k := k) h₀ (insert 0 Sn) := by
      rw [← hkey]
      simpa using add_mem (weightPart_mono h₀ (Set.subset_insert _ _) hleft)
        (weightPiece_le_weightPart h₀ (Set.mem_insert 0 Sn) hzy)
    obtain ⟨⟨q, hq⟩, hqeq⟩ := ((LinearMap.injective_iff_surjective (f := u'.restrict hstable)).1
      fun q r hqr => Subtype.ext (hu'inj (congrArg Subtype.val hqr))) ⟨_, hmem⟩
    obtain rfl : q = r := hu'inj (congrArg Subtype.val hqeq)
    have : r - y ∈ weightPart (k := k) h₀ (insert 0 Sn) :=
      sub_mem hq (weightPiece_le_weightPart h₀ (Set.mem_insert 0 Sn) hy)
    refine Submodule.disjoint_def.1 (disjoint_weightPart h₀ ?_) _ hright this
    rw [Set.disjoint_left]
    rintro j (hj : 0 < j) (rfl | (hj' : j < 0)) <;> omega
  rw [sub_eq_zero] at hr0
  rw [hr0] at hkey
  have hneg : PointDerivation.adjoint z y - y ∈ weightPart (k := k) h₀ Sn := by
    have h1 : u' y - y ∈ weightPart (k := k) h₀ Sn :=
      weightPart_mono h₀ (fun j hj => by simpa using hj) (hu' 0 y hy)
    have := sub_mem h1 hleft
    rw [hkey] at this
    simpa using this
  refine sub_eq_zero.1 (Submodule.disjoint_def.1 (disjoint_weightPart h₀ (?_ : Disjoint {(0 : ℤ)} Sn))
    _ (weightPiece_le_weightPart h₀ (Set.mem_singleton 0) (sub_mem hzy hy)) hneg)
  rw [Set.disjoint_singleton_left]
  exact fun h => lt_irrefl (0 : ℤ) h

end HopfAlgebra
