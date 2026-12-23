/-
Finite-dimensional representations of two copies of sl_N.
-/
import Canon.Lemmas.ConformalBlock.Integrable.Irreducible
import Canon.Lemmas.ConformalBlock.Integrable.Unique
import Canon.Lemmas.ConformalBlock.Sewing.LowestWeight
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Representations of two copies of `sl_N`

Stable subspaces of a finite-dimensional representation of `sl_N × sl_N` have stable complements.
A non-zero subspace stable under the upper triangular matrices of both copies contains a vector
killed by those with zero diagonal which is an eigenvector of the coroots of both, with values in
`ℕ`; and in a simple representation the vectors killed by them form a line.

## Main definitions

* `LieAlgebra.SpecialLinear.raised`: the vectors killed by the upper root matrices of both copies.
* `LieAlgebra.SpecialLinear.IsPairWeight`: the values of the coroots of both copies on a vector.

## Main results

* `LieAlgebra.SpecialLinear.exists_stable_isCompl_pair`: complete reducibility.
* `LieAlgebra.SpecialLinear.exists_raised_weight`.
* `LieAlgebra.SpecialLinear.raised_eq_span`: in a simple representation they form a line.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In finite dimension an endomorphism shifting the eigenvalues of another by a non-zero amount is
nilpotent. -/
theorem Module.End.exists_pow_eq_zero_of_lie_eq_smul {k V : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {H E : Module.End k V} {c : k}
    (hc : c ≠ 0) (h : ⁅H, E⁆ = c • E) : ∃ m, E ^ m = 0 := by
  by_contra hne
  push Not at hne
  have hpow : ∀ m : ℕ, ⁅H, E ^ m⁆ = ((m : k) * c) • E ^ m := fun m => by
    induction m with
    | zero => simp [LieRing.of_associative_ring_bracket]
    | succ m ih =>
      rw [LieRing.of_associative_ring_bracket] at h ih ⊢
      rw [show H * E ^ (m + 1) - E ^ (m + 1) * H =
          (H * E ^ m - E ^ m * H) * E + E ^ m * (H * E - E * H) by rw [pow_succ]; noncomm_ring,
        ih, h, smul_mul_assoc, mul_smul_comm, ← pow_succ, Nat.cast_succ, add_one_mul, add_smul]
  let T : Module.End k (Module.End k V) := LinearMap.mulLeft k H - LinearMap.mulRight k H
  have hinj : Function.Injective fun m : ℕ => (m : k) * c :=
    fun a b hab => Nat.cast_injective (mul_right_cancel₀ hc hab)
  refine Set.not_injOn_infinite_finite_image Set.infinite_univ
    (T.finite_hasEigenvalue.subset (?_ : (fun m : ℕ => (m : k) * c) '' Set.univ ⊆ _)) hinj.injOn
  rintro _ ⟨m, -, rfl⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hne m⟩
  simpa [T, LieRing.of_associative_ring_bracket] using hpow m

/-- A commuting family of operators has a common eigenvector in each stable non-zero subspace of
finite dimension. -/
theorem Module.End.exists_common_eigenvector {k V ι : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (F : ι → Module.End k V)
    (hF : ∀ i j, Commute (F i) (F j)) {S : Submodule k V} (hS : S ≠ ⊥)
    (hstab : ∀ i, ∀ w ∈ S, F i w ∈ S) : ∃ w ∈ S, w ≠ 0 ∧ ∀ i, ∃ c : k, F i w = c • w := by
  obtain ⟨U, ⟨hUS, hU, hUst⟩, hmin⟩ := wellFounded_lt.has_min
    {U : Submodule k V | U ≤ S ∧ U ≠ ⊥ ∧ ∀ i, ∀ w ∈ U, F i w ∈ U} ⟨S, le_rfl, hS, hstab⟩
  obtain ⟨w, hw, hw0⟩ := U.exists_mem_ne_zero_of_ne_bot hU
  refine ⟨w, hUS hw, hw0, fun i => ?_⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((F i).restrict (hUst i))
  refine ⟨c, Module.End.mem_eigenspace_iff.1 (?_ : w ∈ (F i).eigenspace c)⟩
  by_contra hnot
  refine hmin (U ⊓ (F i).eigenspace c) ⟨inf_le_left.trans hUS, fun h0 => ?_,
    fun j u hu => ⟨hUst j u hu.1, ?_⟩⟩ (lt_of_le_of_ne inf_le_left fun h => hnot (h.ge hw).2)
  · obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
    refine hu0 (Subtype.ext ((Submodule.mem_bot k).1 (h0.le ⟨u.2, ?_⟩)))
    exact Module.End.mem_eigenspace_iff.2
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hu))
  · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← Module.End.mul_apply, (hF i j).eq, Module.End.mul_apply,
      Module.End.mem_eigenspace_iff.1 hu.2, map_smul]

namespace LieAlgebra.SpecialLinear

open AffineLaurent

variable {n : ℕ}

/-- Two copies of `sl_N` have non-degenerate Killing form. -/
theorem isKilling_pair : IsKilling ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun x hx => ?_⟩
  have hK : ∀ y, killingForm ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) x y =
      2 * ((n + 2 : ℕ) : ℂ) * ((x.1.1 * y.1.1).trace + (x.2.1 * y.2.1).trace) := fun y => by
    rw [killingForm, LieModule.traceForm_apply_apply,
      show (LieModule.toEnd ℂ _ _ x).comp (LieModule.toEnd ℂ _ _ y) =
        LinearMap.prodMap ((LieAlgebra.ad ℂ _ x.1).comp (LieAlgebra.ad ℂ _ y.1))
          ((LieAlgebra.ad ℂ _ x.2).comp (LieAlgebra.ad ℂ _ y.2)) from
        LinearMap.ext fun z => rfl, LinearMap.trace_prodMap']
    have h1 := SlTrace.killingForm_sl x.1 y.1
    have h2 := SlTrace.killingForm_sl x.2 y.2
    rw [killingForm, LieModule.traceForm_apply_apply] at h1 h2
    rw [mul_add, ← h1, ← h2]
    rfl
  have hne : 2 * ((n + 2 : ℕ) : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2
      ((Nat.succ_pos _).ne'))
  have hzero : ∀ y, killingForm ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) x y = 0 := fun y => by
    rw [LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl ℂ _ ⊤).1 hx y (LieSubmodule.mem_top y)
  have key : ∀ z : sl (Fin (n + 2)) ℂ, (∀ y : sl (Fin (n + 2)) ℂ, (z.1 * y.1).trace = 0) → z = 0 :=
    fun z hz => traceForm_nondegenerate.1 z fun y => hz y
  exact Prod.ext
    (key _ fun y => by simpa using (mul_eq_zero.1 ((hK (y, 0)).symm.trans (hzero (y, 0)))).resolve_left hne)
    (key _ fun y => by simpa using (mul_eq_zero.1 ((hK (0, y)).symm.trans (hzero (0, y)))).resolve_left hne)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (A : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- A stable subspace of a finite-dimensional representation has a stable complement. -/
theorem exists_stable_isCompl_pair [FiniteDimensional ℂ W] {U : Submodule ℂ W}
    (hU : ∀ z, ∀ w ∈ U, A z w ∈ U) :
    ∃ U' : Submodule ℂ W, (∀ z, ∀ w ∈ U', A z w ∈ U') ∧ IsCompl U U' := by
  have := isKilling_pair (n := n)
  let _ : LieRingModule (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) W := LieRingModule.compLieHom W A
  let _ : LieModule ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) W := LieModule.compLieHom W A
  let U₀ : LieSubmodule ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) W :=
    { U with lie_mem := fun {z m} hm => hU z m hm }
  obtain ⟨U₁, hU₁⟩ := IsKilling.exists_isCompl_lieSubmodule ℂ _ U₀
  exact ⟨U₁.toSubmodule, fun z w hw => U₁.lie_mem (x := z) hw,
    (LieSubmodule.isCompl_toSubmodule (N := U₀)).2 hU₁⟩

/-- The degree element of both copies. -/
def pairDegree : Module.End ℂ W :=
  A (weightCoroot (n + 2), weightCoroot (n + 2))

/-- The vectors killed by the upper root matrices of both copies. -/
def raised : Submodule ℂ W :=
  ⨅ p : {p : Fin (n + 2) × Fin (n + 2) // p.1 < p.2},
    LinearMap.ker (A (single p.1.1 p.1.2 p.2.ne (1 : ℂ), 0)) ⊓
      LinearMap.ker (A (0, single p.1.1 p.1.2 p.2.ne (1 : ℂ)))

/-- The values of the coroots of the two copies at a vector. -/
def IsPairWeight (c d : Fin (n + 1) → ℂ) (w : W) : Prop :=
  ∀ i : Fin (n + 1), A (singleSubSingle i.castSucc i.succ (1 : ℂ), 0) w = c i • w ∧
    A (0, singleSubSingle i.castSucc i.succ (1 : ℂ)) w = d i • w

variable {A}

/-- The raised vectors, spelled out. -/
theorem mem_raised {w : W} :
    w ∈ raised A ↔ ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b →
      A (single a b h (1 : ℂ), 0) w = 0 ∧ A (0, single a b h (1 : ℂ)) w = 0 := by
  simp only [raised, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker]
  exact ⟨fun h a b _ hab => h ⟨(a, b), hab⟩, fun h p => h _ _ _ p.2⟩

/-- The two copies commute. -/
theorem pair_apply_comm (x y : sl (Fin (n + 2)) ℂ) (w : W) :
    A (x, 0) (A (0, y) w) = A (0, y) (A (x, 0) w) := by
  have h := rep_lie_apply A (x, 0) (0, y) w
  rw [LieAlgebra.Prod.bracket_apply, lie_zero, zero_lie, show ((0, 0) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) = 0 from rfl,
    map_zero, LinearMap.zero_apply, eq_comm, sub_eq_zero] at h
  exact h

/-- A subspace containing both slots of the root matrices and of the coroots is everything. -/
theorem eq_top_of_slots_mem
    {C : Submodule ℂ (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ)}
    (hs : ∀ (a b : Fin (n + 2)) (h : a ≠ b),
      (single a b h (1 : ℂ), 0) ∈ C ∧ ((0 : sl (Fin (n + 2)) ℂ), single a b h (1 : ℂ)) ∈ C)
    (hc : ∀ i : Fin (n + 1), (singleSubSingle i.castSucc i.succ (1 : ℂ), 0) ∈ C ∧
      ((0 : sl (Fin (n + 2)) ℂ), singleSubSingle i.castSucc i.succ (1 : ℂ)) ∈ C) : C = ⊤ := by
  refine top_unique fun z _ => ?_
  have key : ∀ T : Submodule ℂ (sl (Fin (n + 2)) ℂ),
      (∀ (a b : Fin (n + 2)) (h : a ≠ b), single a b h (1 : ℂ) ∈ T) →
      (∀ i : Fin (n + 1), singleSubSingle i.castSucc i.succ (1 : ℂ) ∈ T) → ∀ x, x ∈ T := by
    intro T hT hT' x
    have hle : diagonalPart (n + 2) ⊔ Submodule.span ℂ
        (Set.range fun p : {p : Fin (n + 2) × Fin (n + 2) // p.1 ≠ p.2} =>
          single p.1.1 p.1.2 p.2 (1 : ℂ)) ≤ T :=
      sup_le (diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 hT')))
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun p => hT _ _ p.2))
    exact hle (diagonalPart_sup_span_single_eq_top.ge Submodule.mem_top)
  have h1 := key (C.comap (LinearMap.inl ℂ _ _)) (fun a b h => (hs a b h).1)
    (fun i => (hc i).1) z.1
  have h2 := key (C.comap (LinearMap.inr ℂ _ _)) (fun a b h => (hs a b h).2)
    (fun i => (hc i).2) z.2
  simpa using add_mem (Submodule.mem_comap.1 h1) (Submodule.mem_comap.1 h2)

/-- The degree element shifts a root matrix of either copy. -/
theorem pairDegree_apply_single {a b : Fin (n + 2)} (h : a ≠ b) {z}
    (hz : z = (single a b h (1 : ℂ), 0) ∨ z = ((0 : sl (Fin (n + 2)) ℂ), single a b h (1 : ℂ)))
    (w : W) : pairDegree A (A z w) = A z (pairDegree A w) + (((b : ℤ) - a : ℤ) : ℂ) • A z w := by
  have hX : ∀ i j : Fin (n + 2), (j : ℤ) - i ≠ (b : ℤ) - a → (single a b h (1 : ℂ)).1 i j = 0 :=
    fun i j hij => by
      rw [val_single, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hij rfl
  have hb : ⁅((weightCoroot (n + 2), weightCoroot (n + 2)) :
      sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ), z⁆ = (((b : ℤ) - a : ℤ) : ℂ) • z := by
    rcases hz with rfl | rfl <;> simp [LieAlgebra.Prod.bracket_apply, weightCoroot_lie hX]
  have hr := rep_lie_apply A (weightCoroot (n + 2), weightCoroot (n + 2)) z w
  rw [hb, map_smul, LinearMap.smul_apply, eq_sub_iff_add_eq] at hr
  rw [pairDegree, ← hr, add_comm]

/-- Coroot eigenvalues give those of all diagonal matrices. -/
theorem IsPairWeight.exists_eigenvalue {c d : Fin (n + 1) → ℂ} {w : W}
    (hw : IsPairWeight A c d w) {x : sl (Fin (n + 2)) ℂ} (hx : x ∈ diagonalPart (n + 2)) :
    (∃ r : ℂ, A (x, 0) w = r • w) ∧ ∃ r : ℂ, A (0, x) w = r • w := by
  let L : sl (Fin (n + 2)) ℂ →ₗ[ℂ] W :=
    (LinearMap.applyₗ w).comp (A.toLinearMap.comp (LinearMap.inl ℂ _ _))
  let R : sl (Fin (n + 2)) ℂ →ₗ[ℂ] W :=
    (LinearMap.applyₗ w).comp (A.toLinearMap.comp (LinearMap.inr ℂ _ _))
  have h1 : diagonalPart (n + 2) ≤ (Submodule.span ℂ {w}).comap L ⊓
      (Submodule.span ℂ {w}).comap R :=
    diagonalPart_le_span_coroot.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      ⟨Submodule.mem_span_singleton.2 ⟨_, (hw i).1.symm⟩,
        Submodule.mem_span_singleton.2 ⟨_, (hw i).2.symm⟩⟩))
  exact ⟨(Submodule.mem_span_singleton.1 (h1 hx).1).imp fun r hr => hr.symm,
    (Submodule.mem_span_singleton.1 (h1 hx).2).imp fun r hr => hr.symm⟩

/-- A weight vector is an eigenvector of the degree element. -/
theorem IsPairWeight.exists_pairDegree {c d : Fin (n + 1) → ℂ} {w : W}
    (hw : IsPairWeight A c d w) : ∃ δ : ℂ, pairDegree A w = δ • w := by
  obtain ⟨⟨r, hr⟩, s, hs⟩ := hw.exists_eigenvalue (weightCoroot_mem_diagonalPart (N := n + 2))
  exact ⟨r + s, by
    rw [pairDegree, show ((weightCoroot (n + 2), weightCoroot (n + 2)) :
        sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) = (weightCoroot _, 0) + (0, weightCoroot _) by simp,
      map_add, LinearMap.add_apply, hr, hs, add_smul]⟩

/-- Diagonal matrices of both copies keep the raised vectors. -/
theorem apply_mem_raised {x y : sl (Fin (n + 2)) ℂ} (hx : x ∈ diagonalPart (n + 2))
    (hy : y ∈ diagonalPart (n + 2)) {w : W} (hw : w ∈ raised A) : A (x, y) w ∈ raised A := by
  rw [mem_raised] at hw ⊢
  intro a b h hab
  obtain ⟨h1, h2⟩ := hw a b h hab
  have key : ∀ (z : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) (r : ℂ), ⁅(x, y), z⁆ = r • z →
      A z w = 0 → A z (A (x, y) w) = 0 := fun z r hb h0 => by
    have hr := rep_lie_apply A (x, y) z w
    rw [hb, map_smul, LinearMap.smul_apply, h0, map_zero, smul_zero, zero_sub, eq_comm,
      neg_eq_zero] at hr
    exact hr
  exact ⟨key _ (x.1 a a - x.1 b b)
      (by simp [LieAlgebra.Prod.bracket_apply, lie_single_of_mem_diagonalPart hx h]) h1,
    key _ (y.1 a a - y.1 b b)
      (by simp [LieAlgebra.Prod.bracket_apply, lie_single_of_mem_diagonalPart hy h]) h2⟩

/-- The diagonal matrices commute. -/
theorem commute_diagonal {x y x' y' : sl (Fin (n + 2)) ℂ} (hx : x ∈ diagonalPart (n + 2))
    (hy : y ∈ diagonalPart (n + 2)) (hx' : x' ∈ diagonalPart (n + 2))
    (hy' : y' ∈ diagonalPart (n + 2)) : Commute (A (x, y)) (A (x', y')) := by
  have h := A.map_lie (x, y) (x', y')
  rw [LieAlgebra.Prod.bracket_apply] at h
  simp only [diagonalPart_lie_diagonalPart hx hx', diagonalPart_lie_diagonalPart hy hy'] at h
  rw [show ((0, 0) : sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) = 0 from rfl, map_zero,
    LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h
  exact h

variable [FiniteDimensional ℂ W]

/-- The root matrices act nilpotently. -/
theorem exists_pow_slot_eq_zero (a b : Fin (n + 2)) (h : a ≠ b) :
    (∃ m, A (single a b h (1 : ℂ), 0) ^ m = 0) ∧ ∃ m, A (0, single a b h (1 : ℂ)) ^ m = 0 := by
  have hd := lie_single_of_mem_diagonalPart (singleSubSingle_mem_diagonalPart a b) h
  have hval : (singleSubSingle a b (1 : ℂ)).1 a a - (singleSubSingle a b (1 : ℂ)).1 b b = 2 := by
    simp [h, h.symm]
    norm_num
  rw [hval] at hd
  constructor
  · refine Module.End.exists_pow_eq_zero_of_lie_eq_smul (H := A (singleSubSingle a b 1, 0))
      (two_ne_zero' ℂ) ?_
    rw [← LieHom.map_lie, LieAlgebra.Prod.bracket_apply, ← map_smul, Prod.smul_mk]
    simp [hd]
  · refine Module.End.exists_pow_eq_zero_of_lie_eq_smul (H := A (0, singleSubSingle a b 1))
      (two_ne_zero' ℂ) ?_
    rw [← LieHom.map_lie, LieAlgebra.Prod.bracket_apply, ← map_smul, Prod.smul_mk]
    simp [hd]

/-- **A non-zero subspace stable under the upper triangular matrices of both copies has a raised
vector of a weight in natural numbers.** -/
theorem exists_raised_weight {S : Submodule ℂ W} (hS : S ≠ ⊥)
    (hup : ∀ (a b : Fin (n + 2)) (h : a ≠ b), a < b → ∀ w ∈ S,
      A (single a b h (1 : ℂ), 0) w ∈ S ∧ A (0, single a b h (1 : ℂ)) w ∈ S)
    (hdiag : ∀ x ∈ diagonalPart (n + 2), ∀ y ∈ diagonalPart (n + 2), ∀ w ∈ S, A (x, y) w ∈ S) :
    ∃ w ∈ S, w ≠ 0 ∧ w ∈ raised A ∧ ∃ c d : Fin (n + 1) → ℕ,
      IsPairWeight A (fun i => (c i : ℂ)) (fun i => (d i : ℂ)) w := by
  classical
  have hwc := weightCoroot_mem_diagonalPart (N := n + 2)
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.2 hS
  set D := (pairDegree A).restrict (hdiag _ hwc _ hwc) with hD
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image _ Complex.re (Module.End.finite_hasEigenvalue D)
    (let ⟨c, hc⟩ := Module.End.exists_eigenvalue D; ⟨c, hc⟩)
  set T := S ⊓ (pairDegree A).eigenspace t with hT
  have hkill : ∀ {a b : Fin (n + 2)} (h : a ≠ b), a < b → ∀ {z}, ((z = (single a b h (1 : ℂ), 0)) ∨
      z = ((0 : sl (Fin (n + 2)) ℂ), single a b h (1 : ℂ))) → ∀ w ∈ T, A z w = 0 := by
    intro a b h hab z hz w hw
    by_contra hne
    have hmem : A z w ∈ S := by
      rcases hz with rfl | rfl
      exacts [(hup a b h hab w hw.1).1, (hup a b h hab w hw.1).2]
    have he := hmax (t + (((b : ℤ) - a : ℤ) : ℂ)) (Module.End.hasEigenvalue_of_hasEigenvector
      (x := (⟨_, hmem⟩ : S)) ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext ?_),
        fun h0 => hne (congrArg Subtype.val h0)⟩)
    · simp only [Complex.add_re, Complex.intCast_re] at he
      have : (0 : ℝ) < ((b : ℤ) - a : ℤ) := by
        exact_mod_cast sub_pos.2 (show (a : ℤ) < b by exact_mod_cast Fin.lt_def.1 hab)
      linarith
    · show pairDegree A (A z w) = _
      rw [pairDegree_apply_single h hz, Module.End.mem_eigenspace_iff.1 hw.2, map_smul, ← add_smul]
      rfl
  let F : Fin (n + 1) ⊕ Fin (n + 1) → Module.End ℂ W :=
    Sum.elim (fun i => A (singleSubSingle i.castSucc i.succ 1, 0))
      fun i => A (0, singleSubSingle i.castSucc i.succ 1)
  let x : Fin (n + 1) ⊕ Fin (n + 1) → sl (Fin (n + 2)) ℂ :=
    Sum.elim (fun i => singleSubSingle i.castSucc i.succ 1) 0
  let y : Fin (n + 1) ⊕ Fin (n + 1) → sl (Fin (n + 2)) ℂ :=
    Sum.elim 0 fun i => singleSubSingle i.castSucc i.succ 1
  have hx : ∀ i, x i ∈ diagonalPart (n + 2) ∧ y i ∈ diagonalPart (n + 2) ∧ F i = A (x i, y i) := by
    rintro (i | i)
    exacts [⟨singleSubSingle_mem_diagonalPart _ _, zero_mem _, rfl⟩,
      ⟨zero_mem _, singleSubSingle_mem_diagonalPart _ _, rfl⟩]
  have hTne : T ≠ ⊥ := fun h0 => by
    obtain ⟨u, hu, hu0⟩ := Module.End.HasEigenvalue.exists_hasEigenvector (f := D) (μ := t) ht
    exact hu0 (Subtype.ext ((Submodule.mem_bot ℂ).1 (h0.le ⟨u.2, Module.End.mem_eigenspace_iff.2
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hu))⟩)))
  obtain ⟨w, hw, hw0, heig⟩ := Module.End.exists_common_eigenvector F
    (fun i j => by
      rw [(hx i).2.2, (hx j).2.2]
      exact commute_diagonal (hx i).1 (hx i).2.1 (hx j).1 (hx j).2.1) hTne
    fun i u hu => by
      rw [(hx i).2.2]
      refine ⟨hdiag _ (hx i).1 _ (hx i).2.1 u hu.1, Module.End.mem_eigenspace_iff.2 ?_⟩
      rw [pairDegree, ← Module.End.mul_apply,
        (commute_diagonal hwc hwc (hx i).1 (hx i).2.1).eq, Module.End.mul_apply,
        show A (weightCoroot (n + 2), weightCoroot (n + 2)) u = t • u from
          Module.End.mem_eigenspace_iff.1 hu.2, map_smul]
  choose e he using heig
  have hsl2 : ∀ (i : Fin (n + 1)) (s : sl (Fin (n + 2)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ W),
      (s (single i.castSucc i.succ Fin.castSucc_lt_succ.ne (1 : ℂ))) w = 0 →
      (∃ m, s (single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ)) ^ m = 0) → ∀ r : ℂ,
      s (singleSubSingle i.castSucc i.succ 1) w = r • w → ∃ k : ℕ, r = k := by
    intro i s h1 h2 r hr
    have hef : ⁅single i.castSucc i.succ Fin.castSucc_lt_succ.ne (1 : ℂ),
        single i.succ i.castSucc Fin.castSucc_lt_succ.ne' (1 : ℂ)⁆ =
        singleSubSingle i.castSucc i.succ (1 : ℂ) := by
      ext1
      simp [LieRing.of_associative_ring_bracket]
    refine exists_natCast_of_pow_apply_eq_zero s ?_ hw0 h1 (by rw [hef]; exact hr)
      (h2.imp fun m hm => by rw [hm, LinearMap.zero_apply])
    rw [hef, lie_single_of_mem_diagonalPart (singleSubSingle_mem_diagonalPart _ _)]
    simp [Fin.castSucc_lt_succ.ne, Fin.castSucc_lt_succ.ne']
    norm_num
  choose c hc using fun i => hsl2 i (A.comp (LieHom.inl ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ)))
    (hkill (Fin.castSucc_lt_succ (i := i)).ne Fin.castSucc_lt_succ (Or.inl rfl) w hw)
    (exists_pow_slot_eq_zero i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne').1 (e (Sum.inl i)) (he (Sum.inl i))
  choose d hd using fun i => hsl2 i (A.comp (LieHom.inr ℂ (sl (Fin (n + 2)) ℂ) (sl (Fin (n + 2)) ℂ)))
    (hkill (Fin.castSucc_lt_succ (i := i)).ne Fin.castSucc_lt_succ (Or.inr rfl) w hw)
    (exists_pow_slot_eq_zero i.succ i.castSucc (Fin.castSucc_lt_succ (i := i)).ne').2 (e (Sum.inr i)) (he (Sum.inr i))
  exact ⟨w, hw.1, hw0, mem_raised.2 fun a b h hab =>
      ⟨hkill h hab (Or.inl rfl) w hw, hkill h hab (Or.inr rfl) w hw⟩, c, d,
    fun i => ⟨(he (Sum.inl i)).trans (by rw [hc i]), (he (Sum.inr i)).trans (by rw [hd i])⟩⟩

omit [FiniteDimensional ℂ W] in
/-- In a simple representation a raised weight vector spans with the lower eigenspaces of the
degree element. -/
theorem span_sup_lower_eq_top
    (hsimple : ∀ U : Submodule ℂ W, (∀ z, ∀ w ∈ U, A z w ∈ U) → U = ⊥ ∨ U = ⊤)
    {v : W} (hv : v ≠ 0) (hr : v ∈ raised A) {c d : Fin (n + 1) → ℂ} (hw : IsPairWeight A c d v)
    {δ : ℂ} (hδ : pairDegree A v = δ • v) :
    Submodule.span ℂ {v} ⊔ ⨆ j : ℕ, (pairDegree A).eigenspace (δ - ((j : ℂ) + 1)) = ⊤ := by
  set Low := ⨆ j : ℕ, (pairDegree A).eigenspace (δ - ((j : ℂ) + 1))
  let S : Set (sl (Fin (n + 2)) ℂ × sl (Fin (n + 2)) ℂ) :=
    {z | ∃ (a b : Fin (n + 2)) (h : a ≠ b), b < a ∧
      (z = (single a b h (1 : ℂ), 0) ∨ z = ((0 : sl (Fin (n + 2)) ℂ), single a b h (1 : ℂ)))}
  set T : Submodule ℂ W := sInf {U | v ∈ U ∧ ∀ z ∈ S, ∀ w ∈ U, A z w ∈ U}
  have hvT : v ∈ T := Submodule.mem_sInf.2 fun U hU => hU.1
  have hST : ∀ z ∈ S, ∀ w ∈ T, A z w ∈ T := fun z hz w hw =>
    Submodule.mem_sInf.2 fun U hU => hU.2 z hz w (Submodule.mem_sInf.1 hw U hU)
  have hbase : ∀ z, A z v ∈ T := fun z => by
    suffices h : T.comap ((LinearMap.applyₗ v).comp A.toLinearMap) = ⊤ from
      h.ge (Submodule.mem_top (x := z))
    refine eq_top_of_slots_mem (fun a b h => ?_) fun i => ?_
    · rcases lt_or_gt_of_ne h with hab | hba
      · have h0 := mem_raised.1 hr a b h hab
        constructor <;> rw [Submodule.mem_comap]
        · show A (_, _) v ∈ T; rw [h0.1]; exact zero_mem _
        · show A (_, _) v ∈ T; rw [h0.2]; exact zero_mem _
      · exact ⟨hST _ ⟨a, b, h, hba, Or.inl rfl⟩ v hvT, hST _ ⟨a, b, h, hba, Or.inr rfl⟩ v hvT⟩
    · constructor <;> rw [Submodule.mem_comap]
      · show A (_, _) v ∈ T; rw [(hw i).1]; exact T.smul_mem _ hvT
      · show A (_, _) v ∈ T; rw [(hw i).2]; exact T.smul_mem _ hvT
  have hinv : ∀ z, ∀ w ∈ T, A z w ∈ T := by
    suffices hle : T ≤ T ⊓ ⨅ z, T.comap (A z) from
      fun z w hw => (Submodule.mem_iInf _).1 (hle hw).2 z
    refine sInf_le ⟨⟨hvT, (Submodule.mem_iInf _).2 hbase⟩, fun z hz w hw =>
      ⟨hST z hz w hw.1, (Submodule.mem_iInf _).2 fun y => ?_⟩⟩
    have hy : ∀ y, A y w ∈ T := (Submodule.mem_iInf _).1 hw.2
    rw [Submodule.mem_comap,
      show A y (A z w) = A ⁅y, z⁆ w + A z (A y w) by rw [rep_lie_apply A y z w]; abel]
    exact add_mem (hy _) (hST z hz _ (hy y))
  refine top_unique (((hsimple T hinv).resolve_left fun h =>
    hv ((Submodule.mem_bot ℂ).1 (h ▸ hvT))).ge.trans ?_)
  refine sInf_le ⟨Submodule.mem_sup_left (Submodule.mem_span_singleton_self v), fun z hz w hw =>
    Submodule.mem_sup_right ((?_ : Submodule.span ℂ {v} ⊔ Low ≤ Low.comap (A z)) hw)⟩
  obtain ⟨a, b, h, hba, hz⟩ := hz
  obtain ⟨p, hp⟩ : ∃ p : ℕ, ((b : ℤ) - a) = -((p : ℤ) + 1) :=
    ⟨((a : ℕ) - b) - 1, by have := Fin.lt_def.1 hba; omega⟩
  have hshift : ∀ μ, ∀ u ∈ (pairDegree A).eigenspace μ,
      A z u ∈ (pairDegree A).eigenspace (μ - ((p : ℂ) + 1)) := fun μ u hu => by
    rw [Module.End.mem_eigenspace_iff] at hu ⊢
    rw [pairDegree_apply_single h hz, hu, map_smul, hp]
    push_cast
    module
  refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) (iSup_le fun j u hu => ?_)
  · exact Submodule.mem_iSup_of_mem p (hshift δ v (Module.End.mem_eigenspace_iff.2 hδ))
  · refine Submodule.mem_iSup_of_mem (j + p + 1) ?_
    rw [show δ - (((j + p + 1 : ℕ) : ℂ) + 1) = δ - ((j : ℂ) + 1) - ((p : ℂ) + 1) by push_cast; ring]
    exact hshift _ u hu

omit [FiniteDimensional ℂ W] in
/-- The diagonal matrices keep the eigenspaces of the degree element. -/
theorem apply_mem_eigenspace_pairDegree {x y : sl (Fin (n + 2)) ℂ}
    (hx : x ∈ diagonalPart (n + 2)) (hy : y ∈ diagonalPart (n + 2)) {μ : ℂ} {z : W}
    (hz : z ∈ (pairDegree A).eigenspace μ) : A (x, y) z ∈ (pairDegree A).eigenspace μ := by
  have hc : Commute (pairDegree A) (A (x, y)) :=
    commute_diagonal weightCoroot_mem_diagonalPart weightCoroot_mem_diagonalPart hx hy
  rw [Module.End.mem_eigenspace_iff] at hz ⊢
  rw [← Module.End.mul_apply, hc.eq, Module.End.mul_apply, hz, map_smul]

omit [FiniteDimensional ℂ W] in
/-- A non-zero vector in the eigenspaces below `δ` has its eigenvalue among them. -/
theorem exists_eq_of_mem_lower {δ ε : ℂ} {u : W} (hu0 : u ≠ 0)
    (hε : pairDegree A u = ε • u)
    (hu : u ∈ ⨆ j : ℕ, (pairDegree A).eigenspace (δ - ((j : ℂ) + 1))) :
    ∃ j : ℕ, ε = δ - ((j : ℂ) + 1) := by
  by_contra hnot
  push Not at hnot
  have hle : (⨆ j : ℕ, (pairDegree A).eigenspace (δ - ((j : ℂ) + 1))) ≤
      ⨆ (μ : ℂ) (_ : μ ≠ ε), (pairDegree A).eigenspace μ :=
    iSup_le fun j =>
      le_iSup₂ (f := fun (μ : ℂ) (_ : μ ≠ ε) => (pairDegree A).eigenspace μ)
        (δ - ((j : ℂ) + 1)) (hnot j).symm
  exact hu0 (Submodule.disjoint_def.1 ((pairDegree A).eigenspaces_iSupIndep ε) u
    (Module.End.mem_eigenspace_iff.2 hε) (hle hu))

/-- **In a simple representation the raised vectors form a line.** -/
theorem raised_eq_span
    (hsimple : ∀ U : Submodule ℂ W, (∀ z, ∀ w ∈ U, A z w ∈ U) → U = ⊥ ∨ U = ⊤)
    {v : W} (hv : v ≠ 0) (hr : v ∈ raised A) {c d : Fin (n + 1) → ℂ} (hw : IsPairWeight A c d v) :
    raised A = Submodule.span ℂ {v} := by
  obtain ⟨δ, hδ⟩ := hw.exists_pairDegree
  have htop := span_sup_lower_eq_top hsimple hv hr hw hδ
  set Low := ⨆ j : ℕ, (pairDegree A).eigenspace (δ - ((j : ℂ) + 1)) with hLow
  refine le_antisymm (fun w hwr => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hr)
  obtain ⟨_, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := w)))
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  suffices h : raised A ⊓ Low = ⊥ by
    have hy0 : y = 0 := (Submodule.mem_bot ℂ).1 (h.le
      ⟨(Submodule.add_mem_iff_right _ (Submodule.smul_mem _ r hr)).1 hwr, hy⟩)
    simpa [hy0] using Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v)
  by_contra hne
  obtain ⟨u, ⟨hur, huL⟩, hu0, -, c', d', hu⟩ := exists_raised_weight (A := A) hne
    (fun a b h hab u hu => by
      rw [(mem_raised.1 hu.1 a b h hab).1, (mem_raised.1 hu.1 a b h hab).2]
      exact ⟨zero_mem _, zero_mem _⟩)
    fun x hx y hy u hu => ⟨apply_mem_raised hx hy hu.1,
      ((iSup_le fun j z hz => Submodule.mem_iSup_of_mem j
        (apply_mem_eigenspace_pairDegree hx hy hz)) : Low ≤ Low.comap (A (x, y))) hu.2⟩
  obtain ⟨ε, hε⟩ := hu.exists_pairDegree
  obtain ⟨j, hj⟩ := exists_eq_of_mem_lower hu0 hε huL
  have htop' := span_sup_lower_eq_top hsimple hu0 hur hu hε
  have hle : Submodule.span ℂ {u} ⊔ ⨆ i : ℕ, (pairDegree A).eigenspace (ε - ((i : ℂ) + 1)) ≤ Low :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 huL) (iSup_le fun i z hz =>
      Submodule.mem_iSup_of_mem (j + i + 1) (by
        rw [show δ - (((j + i + 1 : ℕ) : ℂ) + 1) = ε - ((i : ℂ) + 1) by rw [hj]; push_cast; ring]
        exact hz))
  have hvL : v ∈ Low := hle (htop'.ge Submodule.mem_top)
  obtain ⟨i, hi⟩ := exists_eq_of_mem_lower hv hδ hvL
  exact Nat.cast_add_one_ne_zero (R := ℂ) i (by linear_combination hi)

end LieAlgebra.SpecialLinear
