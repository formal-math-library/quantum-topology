/-
The homology of a periodic complex with two cuts.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod

/-!
# The homology of a periodic complex with two cuts

One period of a periodic meander is cut by the upper and by the lower cut into two sets of points
`Q` and `R`.  Counting lunes gives matrices `A` on `Q`, `B` on `R` and `u`, `v` from `Q` to `R`,
the last one crossing a period, so that a local system with monodromy `N` turns the complex into
the cone of `u + N v`.  Both `fromBlocks A u 0 B` and `fromBlocks A v 0 B` are acyclic, so `u` and
`v` are isomorphisms on homology.

If the composite of `v` with the inverse of `u` strictly raises a time on one parity class of `Q`,
that class carries no homology, and if the other class has one point more the homology of `Q` is
one line.  Then the cone has twice as much homology as `N + 1` has kernel.

## Main results

* `BorderedFloer.CurveFloer.finrank_ker_eq_range_add_one`: one line of homology.
* `BorderedFloer.CurveFloer.finrank_ker_periodicCone`: the homology of the cone.
* `BorderedFloer.CurveFloer.finrank_ker_periodic_kronecker`: the same for a Kronecker matrix.
-/

open Matrix Module
open scoped Kronecker

namespace BorderedFloer.CurveFloer

variable {Q R m : Type*} [Fintype Q] [Fintype R] [Fintype m]
  {A : Matrix Q Q (ZMod 2)} {B : Matrix R R (ZMod 2)} {u v : Matrix Q R (ZMod 2)}

section Blocks

variable [DecidableEq Q] [DecidableEq R]

/-- The equations of a homotopy of the identity of two blocks. -/
theorem blocks_of_homotopy {K : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1) :
    A * K.toBlocks₁₁ + K.toBlocks₁₁ * A + u * K.toBlocks₂₁ = 1 ∧
      B * K.toBlocks₂₂ + K.toBlocks₂₂ * B + K.toBlocks₂₁ * u = 1 ∧
      B * K.toBlocks₂₁ = K.toBlocks₂₁ * A := by
  rw [← fromBlocks_toBlocks K, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add,
    ← fromBlocks_one, fromBlocks_inj] at h
  obtain ⟨h11, -, h21, h22⟩ := h
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] at h11 h21 h22
  refine ⟨?_, ?_, ?_⟩
  · rw [← h11]; abel
  · rw [← h22]; abel
  · rw [eq_neg_of_add_eq_zero_left h21, ZModModule.neg_eq_self]

/-- A cycle of the first block that `u` sends to a boundary is a boundary. -/
theorem exists_eq_of_vecMul_eq {K : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1) {q : Q → ZMod 2}
    (hq : q ᵥ* A = 0) {r : R → ZMod 2} (hr : q ᵥ* u = r ᵥ* B) : ∃ q', q' ᵥ* A = q := by
  obtain ⟨h11, -, h21⟩ := blocks_of_homotopy h
  refine ⟨q ᵥ* K.toBlocks₁₁ + r ᵥ* K.toBlocks₂₁, ?_⟩
  conv_rhs => rw [← vecMul_one q, ← h11]
  simp only [vecMul_add, add_vecMul, ← vecMul_vecMul, hq, hr, zero_vecMul, zero_add]
  rw [vecMul_vecMul r, vecMul_vecMul r, h21]

/-- Every cycle of the second block comes from one of the first, up to a boundary. -/
theorem exists_eq_vecMul_add {K : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1) {r : R → ZMod 2}
    (hr : r ᵥ* B = 0) : ∃ q r', q ᵥ* A = 0 ∧ r = q ᵥ* u + r' ᵥ* B := by
  obtain ⟨-, h22, h21⟩ := blocks_of_homotopy h
  refine ⟨r ᵥ* K.toBlocks₂₁, r ᵥ* K.toBlocks₂₂, ?_, ?_⟩
  · rw [vecMul_vecMul, ← h21, ← vecMul_vecMul, hr, zero_vecMul]
  · conv_lhs => rw [← vecMul_one r, ← h22]
    simp only [vecMul_add, ← vecMul_vecMul, hr, zero_vecMul, zero_add]
    exact add_comm _ _

end Blocks

/-- A matrix that strictly raises a time on a set of indices is nilpotent there. -/
theorem exists_iterate_vecMul_eq_zero {w : Matrix Q Q (ZMod 2)} {P : Q → Prop} {T : Type*}
    [LinearOrder T] {t : Q → T} (hw : ∀ i j, w i j ≠ 0 → P i → P j ∧ t i < t j)
    {q : Q → ZMod 2} (hq : ∀ i, ¬ P i → q i = 0) : ∃ n, (· ᵥ* w)^[n] q = 0 := by
  classical
  let low : Q → ℕ := fun i => (Finset.univ.filter fun j => t j < t i).card
  have key : ∀ n i, (· ᵥ* w)^[n] q i ≠ 0 → P i ∧ n ≤ low i := by
    intro n
    induction n with
    | zero => exact fun i hi => ⟨not_not.1 fun h => hi (hq i h), Nat.zero_le _⟩
    | succ n ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
      obtain ⟨hPj, hnj⟩ := ih j (left_ne_zero_of_mul hj)
      obtain ⟨hPi, hlt⟩ := hw j i (right_ne_zero_of_mul hj) hPj
      refine ⟨hPi, Nat.succ_le_of_lt (hnj.trans_lt (Finset.card_lt_card ?_))⟩
      refine (Finset.ssubset_iff_of_subset fun l hl => ?_).2 ⟨j, by simp [hlt], by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.trans hlt
  refine ⟨Fintype.card Q + 1, funext fun i => by_contra fun hi => ?_⟩
  have h1 : low i ≤ Fintype.card Q := Finset.card_le_univ _
  have h2 := (key _ i hi).2
  omega

section Parity

variable [DecidableEq Q] [DecidableEq R]

/-- **A parity class on which going round a period raises the time has no homology.** -/
theorem exists_eq_of_parity {K K' : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1)
    (h' : fromBlocks A v 0 B * K' + K' * fromBlocks A v 0 B = 1) (hu : A * u = u * B)
    (hv : A * v = v * B)
    {P : Q → Prop} {T : Type*} [LinearOrder T] {t : Q → T}
    (hw : ∀ i j, (v * K.toBlocks₂₁) i j ≠ 0 → P i → P j ∧ t i < t j)
    {q : Q → ZMod 2} (hqP : ∀ i, ¬ P i → q i = 0) (hq : q ᵥ* A = 0) : ∃ q', q' ᵥ* A = q := by
  obtain ⟨-, h22, h21⟩ := blocks_of_homotopy h
  obtain ⟨n, hn⟩ := exists_iterate_vecMul_eq_zero hw hqP
  clear hqP
  induction n generalizing q with
  | zero => exact ⟨0, by rw [zero_vecMul]; exact hn.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hc : q ᵥ* (v * K.toBlocks₂₁) ᵥ* A = 0 := by
      rw [vecMul_vecMul, Matrix.mul_assoc, ← h21, ← Matrix.mul_assoc, ← hv, Matrix.mul_assoc,
        ← vecMul_vecMul, hq, zero_vecMul]
    obtain ⟨e, he⟩ := ih hc hn
    refine exists_eq_of_vecMul_eq h' hq (r := q ᵥ* v ᵥ* K.toBlocks₂₂ + e ᵥ* u) ?_
    have hvB : q ᵥ* v ᵥ* B = 0 := by
      rw [vecMul_vecMul, ← hv, ← vecMul_vecMul, hq, zero_vecMul]
    conv_lhs => rw [← vecMul_one (q ᵥ* v), ← h22]
    simp only [vecMul_add, add_vecMul, ← vecMul_vecMul, hvB, zero_vecMul, zero_add]
    rw [vecMul_vecMul e, ← hu, ← vecMul_vecMul, he]
    simp only [vecMul_vecMul, Matrix.mul_assoc]

end Parity

/-- A matrix that changes the parity carries the functions on one class to the other. -/
theorem vecMul_supported {P : Q → Prop} (hA : ∀ i j, A i j ≠ 0 → (P i ↔ ¬ P j))
    {q : Q → ZMod 2} (hq : ∀ i, ¬ P i → q i = 0) {j : Q} (hj : P j) : (q ᵥ* A) j = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  exact (hA i j (right_ne_zero_of_mul hne)).1
    (not_not.1 fun h => left_ne_zero_of_mul hne (hq i h)) hj

/-- **A square-zero matrix that changes the parity, without homology in one parity class and with
one index more in the other, has one line of homology.** -/
theorem finrank_ker_eq_range_add_one {P : Q → Prop} [DecidablePred P]
    (hA : ∀ i j, A i j ≠ 0 → (P i ↔ ¬ P j)) (hsq : A * A = 0)
    (hex : ∀ q : Q → ZMod 2, (∀ i, ¬ P i → q i = 0) → q ᵥ* A = 0 → ∃ q', q' ᵥ* A = q)
    (hcard : Fintype.card {i // ¬ P i} = Fintype.card {i // P i} + 1) :
    finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range A.vecMulLinear) + 1 := by
  classical
  let f := A.vecMulLinear
  let supp : (Q → Prop) → Submodule (ZMod 2) (Q → ZMod 2) := fun P =>
    { carrier := {q | ∀ i, ¬ P i → q i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun c q hq i hi => by simp [hq i hi] }
  have hdim : finrank (ZMod 2) (supp P) = Fintype.card {i // P i} := by
    let e : supp P ≃ₗ[ZMod 2] ({i // P i} → ZMod 2) :=
      { toFun := fun q i => q.1 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun g => ⟨fun i => if h : P i then g ⟨i, h⟩ else 0, fun i hi => dif_neg hi⟩
        left_inv := fun q => Subtype.ext <| funext fun i => by
          by_cases h : P i
          · simp [h]
          · simp [h, q.2 i h]
        right_inv := fun g => funext fun i => by simp [i.2] }
    rw [e.finrank_eq, finrank_fintype_fun_eq_card]
  let part : (Q → ZMod 2) → (Q → ZMod 2) := fun q i => if P i then q i else 0
  have hpart : ∀ q, part q ∈ supp P ∧ q - part q ∈ supp fun i => ¬ P i := fun q =>
    ⟨fun i hi => if_neg hi, fun i hi => by simp [part, not_not.1 hi]⟩
  have hA' : ∀ i j, A i j ≠ 0 → ((¬ P i) ↔ ¬¬ P j) := fun i j h => not_congr (hA i j h)
  -- the image of the other class is the set of cycles of this one
  have himage : (supp fun i => ¬ P i).map f = LinearMap.ker f ⊓ supp P := by
    refine le_antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨?_, fun j hj => vecMul_supported hA' hq hj⟩
      show q ᵥ* A ᵥ* A = 0
      rw [vecMul_vecMul, hsq, vecMul_zero]
    · obtain ⟨e, he⟩ := hex q hq.2 hq.1
      refine ⟨e - part e, (hpart e).2, funext fun j => ?_⟩
      show ((e - part e) ᵥ* A) j = q j
      by_cases hj : P j
      · rw [sub_vecMul, Pi.sub_apply, vecMul_supported hA (hpart e).1 hj, sub_zero, he]
      · rw [vecMul_supported hA' (hpart e).2 hj, hq.2 j hj]
  have hrange : LinearMap.range f = (supp P).map f ⊔ (supp fun i => ¬ P i).map f := by
    refine le_antisymm ?_ (sup_le (LinearMap.map_le_range) (LinearMap.map_le_range))
    rintro _ ⟨q, rfl⟩
    rw [← add_sub_cancel (part q) q, map_add]
    exact Submodule.add_mem_sup ⟨_, (hpart q).1, rfl⟩ ⟨_, (hpart q).2, rfl⟩
  have hdisj : (supp P).map f ⊓ (supp fun i => ¬ P i).map f = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨⟨q, hq, rfl⟩, q', hq', he⟩
    funext j
    by_cases hj : P j
    · exact vecMul_supported hA hq hj
    · show f q j = 0
      rw [← he]
      exact vecMul_supported hA' hq' hj
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq ((supp P).map f)
    ((supp fun i => ¬ P i).map f)
  rw [← hrange, hdisj, finrank_bot, add_zero, himage] at h1
  have h2 := (f.domRestrict (supp P)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, hdim] at h2
  rw [(Submodule.equivMapOfInjective (supp P).subtype (supp P).injective_subtype _).finrank_eq,
    Submodule.map_comap_subtype, inf_comm] at h2
  have h3 := f.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h3
  have h4 : Fintype.card Q = Fintype.card {i // P i} + Fintype.card {i // ¬ P i} := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr (Equiv.sumCompl P)).symm
  simp only [f] at h1 h2 h3 ⊢
  omega

/-- A functional that vanishes on the cycles factors through the matrix. -/
theorem exists_dotProduct_vecMul_eq {C : Matrix Q R (ZMod 2)} {φ : Q → ZMod 2}
    (h : ∀ q, q ᵥ* C = 0 → q ⬝ᵥ φ = 0) : ∃ g : R → ZMod 2, C *ᵥ g = φ := by
  classical
  let F : Module.Dual (ZMod 2) (Q → ZMod 2) := ((dotProductBilin (ZMod 2) (ZMod 2)).flip φ)
  have hF : F ∈ (LinearMap.ker C.vecMulLinear).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun q hq => h q hq
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hF
  obtain ⟨G, hG⟩ := hF
  refine ⟨fun j => G (Pi.single j 1), funext fun i => ?_⟩
  have hi := LinearMap.congr_fun hG (Pi.single i 1)
  simp only [LinearMap.dualMap_apply, vecMulLinear_apply, single_vecMul, one_smul] at hi
  rw [show φ i = F (Pi.single i 1) by simp [F], ← hi,
    show C.row i = ∑ j, C i j • Pi.single j (1 : ZMod 2) from (pi_eq_sum_univ' _), map_sum]
  simp [mulVec, dotProduct]

/-- With one line of homology there are a generator and a functional dual to it that kills the
boundaries, and they span the cycles. -/
theorem exists_generator (hsq : A * A = 0)
    (h : finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range A.vecMulLinear) + 1) :
    ∃ a π : Q → ZMod 2, a ᵥ* A = 0 ∧ A *ᵥ π = 0 ∧ a ⬝ᵥ π = 1 ∧
      ∀ q, q ᵥ* A = 0 → ∃ q', q = (q ⬝ᵥ π) • a + q' ᵥ* A := by
  classical
  let f := A.vecMulLinear
  have hle : LinearMap.range f ≤ LinearMap.ker f := by
    rintro _ ⟨q, rfl⟩
    show q ᵥ* A ᵥ* A = 0
    rw [vecMul_vecMul, hsq, vecMul_zero]
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ LinearMap.ker f, a ∉ LinearMap.range f := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    change finrank (ZMod 2) (LinearMap.ker f) = finrank (ZMod 2) (LinearMap.range f) + 1 at h
    rw [le_antisymm hle hall] at h
    omega
  obtain ⟨F, hFa, hF⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha' inferInstance
  let π : Q → ZMod 2 := fun i => F (Pi.single i 1)
  have hFπ : ∀ q, F q = q ⬝ᵥ π := fun q => by
    conv_lhs => rw [pi_eq_sum_univ' q, map_sum]
    simp [dotProduct, π]
  have hπA : A *ᵥ π = 0 := funext fun i => by
    have hmem : F (A.row i) ∈ (LinearMap.range f).map F :=
      ⟨_, ⟨Pi.single i 1, by simp [f]⟩, rfl⟩
    rw [hF, Submodule.mem_bot, hFπ] at hmem
    exact hmem
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have haπ : a ⬝ᵥ π = 1 := h1 _ (hFπ a ▸ hFa)
  have hspan : LinearMap.range f ⊔ (ZMod 2 ∙ a) = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le hle (by simpa using ha)) ?_
    rw [h, Nat.add_one_le_iff]
    exact Submodule.finrank_lt_finrank_of_lt
      (left_lt_sup.2 fun hle' => ha' (hle' (Submodule.mem_span_singleton_self a)))
  refine ⟨a, π, ha, hπA, haπ, fun q hq => ?_⟩
  obtain ⟨_, ⟨q', rfl⟩, _, hy, rfl⟩ := Submodule.mem_sup.1 (hspan.ge hq)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine ⟨q', ?_⟩
  show q' ᵥ* A + c • a = _ • a + q' ᵥ* A
  rw [add_dotProduct, smul_dotProduct, haπ, show f q' = q' ᵥ* A from rfl,
    ← dotProduct_mulVec, hπA, dotProduct_zero]
  simp [add_comm]

section Cone

variable (A B u v) in
/-- The cone of `u + N v` on rows indexed by the local system. -/
def periodicCone (N : Matrix m m (ZMod 2)) :
    (Matrix m Q (ZMod 2) × Matrix m R (ZMod 2)) →ₗ[ZMod 2]
      Matrix m Q (ZMod 2) × Matrix m R (ZMod 2) where
  toFun z := (z.1 * A, z.1 * u + N * z.1 * v + z.2 * B)
  map_add' z w := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, Prod.mk_add_mk]
    congr 1
    abel
  map_smul' c z := by
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [Fintype m] in
/-- Rows that are cycles are boundaries plus multiples of the generator. -/
theorem exists_eq_vecMulVec_add {a π : Q → ZMod 2}
    (h : ∀ q, q ᵥ* A = 0 → ∃ q', q = (q ⬝ᵥ π) • a + q' ᵥ* A) {Z : Matrix m Q (ZMod 2)}
    (hZ : Z * A = 0) : ∃ Z' : Matrix m Q (ZMod 2), Z = vecMulVec (Z *ᵥ π) a + Z' * A := by
  choose q' hq' using fun i => h (Z.row i) (funext fun j => congrFun (congrFun hZ i) j)
  refine ⟨Matrix.of q', Matrix.ext fun i j => ?_⟩
  exact congrFun (hq' i) j

variable [DecidableEq Q] [DecidableEq R]

/-- **The homology of the cone**: twice the kernel of `N + 1`. -/
theorem finrank_ker_periodicCone (hA : A * A = 0) (hB : B * B = 0) (hu : A * u = u * B)
    (hv : A * v = v * B) {K K' : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1)
    (h' : fromBlocks A v 0 B * K' + K' * fromBlocks A v 0 B = 1)
    (hline : finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range A.vecMulLinear) + 1) (N : Matrix m m (ZMod 2)) :
    finrank (ZMod 2) (LinearMap.ker (periodicCone A B u v N)) =
      finrank (ZMod 2) (LinearMap.range (periodicCone A B u v N)) +
        2 * finrank (ZMod 2) (LinearMap.ker (LinearMap.id + N.mulVecLin)) := by
  classical
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨a, π, haA, hAπ, haπ, hQ⟩ := exists_generator hA hline
  obtain ⟨b, hb⟩ : ∃ b, b = a ᵥ* u := ⟨_, rfl⟩
  have hbB : b ᵥ* B = 0 := by rw [hb, vecMul_vecMul, ← hu, ← vecMul_vecMul, haA, zero_vecMul]
  have hR : ∀ r, r ᵥ* B = 0 → ∃ (c : ZMod 2) (r' : R → ZMod 2), r = c • b + r' ᵥ* B := by
    intro r hr
    obtain ⟨q, r', hq, rfl⟩ := exists_eq_vecMul_add h hr
    obtain ⟨q', hq'⟩ := hQ q hq
    refine ⟨q ⬝ᵥ π, q' ᵥ* u + r', ?_⟩
    conv_lhs => rw [hq']
    rw [add_vecMul, smul_vecMul, vecMul_vecMul q', hu, ← vecMul_vecMul, hb, add_vecMul, add_assoc]
  -- the generator stays outside the boundaries
  have hnot : ∀ {w : Matrix Q R (ZMod 2)} {L : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)},
      fromBlocks A w 0 B * L + L * fromBlocks A w 0 B = 1 → ∀ r, a ᵥ* w ≠ r ᵥ* B := by
    intro w L hL r hr
    obtain ⟨q', hq'⟩ := exists_eq_of_vecMul_eq hL haA hr
    rw [← hq', ← dotProduct_mulVec, hAπ, dotProduct_zero] at haπ
    exact zero_ne_one haπ
  let f := B.vecMulLinear
  have hb' : b ∉ LinearMap.range f := by
    rintro ⟨r, hr⟩
    exact hnot h r (hb ▸ hr.symm)
  have hlineR : finrank (ZMod 2) (LinearMap.ker f) = finrank (ZMod 2) (LinearMap.range f) + 1 := by
    have hle : LinearMap.range f ⊔ (ZMod 2 ∙ b) = LinearMap.ker f := by
      refine le_antisymm (sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 hbB))
        fun r hr => ?_
      · rintro _ ⟨r, rfl⟩
        show r ᵥ* B ᵥ* B = 0
        rw [vecMul_vecMul, hB, vecMul_zero]
      · obtain ⟨c, r', rfl⟩ := hR r hr
        exact add_comm (c • b) _ ▸ Submodule.add_mem_sup ⟨r', rfl⟩
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b))
    have hb0 : b ≠ 0 := fun h0 => hb' (h0 ▸ Submodule.zero_mem _)
    rw [← hle, ← finrank_span_singleton (K := ZMod 2) hb0,
      ← Submodule.finrank_sup_add_finrank_inf_eq,
      (Submodule.disjoint_span_singleton' hb0).2 hb' |>.eq_bot, finrank_bot, add_zero]
  obtain ⟨b₁, π₁, hb₁, hBπ₁, hbπ₁, hR₁⟩ := exists_generator hB hlineR
  have hbπ : b ⬝ᵥ π₁ = 1 := by
    obtain ⟨r', hr'⟩ := hR₁ b hbB
    refine (h01 _).resolve_left fun h0 => hb' ⟨r', ?_⟩
    rw [h0, zero_smul, zero_add] at hr'
    exact hr'.symm
  obtain ⟨e, he⟩ : ∃ e, a ᵥ* v = b + e ᵥ* B := by
    obtain ⟨c, e, hce⟩ := hR (a ᵥ* v) (by
      rw [vecMul_vecMul, ← hv, ← vecMul_vecMul, haA, zero_vecMul])
    rcases h01 c with rfl | rfl
    · exact absurd (by simpa using hce) (hnot h' e)
    · exact ⟨e, by simpa using hce⟩
  have hfun : ∀ {w : Matrix Q R (ZMod 2)}, A * w = w * B → a ᵥ* w ⬝ᵥ π₁ = 1 →
      ∃ g, A *ᵥ g = w *ᵥ π₁ + π := by
    intro w hw hwa
    refine exists_dotProduct_vecMul_eq fun q hq => ?_
    obtain ⟨q', hq'⟩ := hQ q hq
    have h2 : q ⬝ᵥ w *ᵥ π₁ = q ⬝ᵥ π := by
      conv_lhs => rw [hq']
      rw [dotProduct_mulVec, add_vecMul, smul_vecMul, add_dotProduct, smul_dotProduct, hwa,
        vecMul_vecMul, hw, ← vecMul_vecMul, ← dotProduct_mulVec, hBπ₁, dotProduct_zero]
      simp
    rw [dotProduct_add, h2, ZModModule.add_self]
  obtain ⟨gu, hgu⟩ := hfun hu (hb ▸ hbπ)
  obtain ⟨gv, hgv⟩ := hfun hv (by
    rw [he, add_dotProduct, hbπ, ← dotProduct_mulVec, hBπ₁, dotProduct_zero, add_zero])
  have hswap : ∀ {w : Matrix Q R (ZMod 2)} {g}, A *ᵥ g = w *ᵥ π₁ + π →
      ∀ Z : Matrix m Q (ZMod 2), (Z * w) *ᵥ π₁ = (Z * A) *ᵥ g + Z *ᵥ π := by
    intro w g hg Z
    rw [← mulVec_mulVec, ← mulVec_mulVec g, hg, mulVec_add, add_assoc, ZModModule.add_self,
      add_zero]
  let D := periodicCone A B u v N
  let T : (m → ZMod 2) →ₗ[ZMod 2] m → ZMod 2 := LinearMap.id + N.mulVecLin
  have hT : ∀ x, T x = x + N *ᵥ x := fun _ => rfl
  -- the comparison with the cone of `N + 1` on the generators
  let G : Matrix m Q (ZMod 2) →ₗ[ZMod 2] m → ZMod 2 :=
    { toFun := fun Z => Z *ᵥ gu + N *ᵥ (Z *ᵥ gv)
      map_add' := fun Z W => by simp only [add_mulVec, mulVec_add]; abel
      map_smul' := fun c Z => by simp [smul_mulVec, mulVec_smul, smul_add] }
  let fst' : Matrix m Q (ZMod 2) →ₗ[ZMod 2] m → ZMod 2 :=
    { toFun := fun Z => Z *ᵥ π
      map_add' := fun Z W => add_mulVec Z W π
      map_smul' := fun c Z => smul_mulVec c Z π }
  let snd' : Matrix m R (ZMod 2) →ₗ[ZMod 2] m → ZMod 2 :=
    { toFun := fun Y => Y *ᵥ π₁
      map_add' := fun Z W => add_mulVec Z W π₁
      map_smul' := fun c Z => smul_mulVec c Z π₁ }
  have hchain : ∀ Z Y, snd' (D (Z, Y)).2 + G (D (Z, Y)).1 = T (fst' Z) := fun Z Y => by
    show (Z * u + N * Z * v + Y * B) *ᵥ π₁ + ((Z * A) *ᵥ gu + N *ᵥ ((Z * A) *ᵥ gv)) = _
    rw [hT, add_mulVec, add_mulVec, ← mulVec_mulVec π₁ Y B, hBπ₁, mulVec_zero, add_zero,
      hswap hgu, Matrix.mul_assoc, ← mulVec_mulVec π₁ N, hswap hgv, mulVec_add]
    show _ = Z *ᵥ π + N *ᵥ (Z *ᵥ π)
    rw [show ∀ p q r s : m → ZMod 2, p + q + (r + s) + (p + r) = q + s from fun p q r s => by
      rw [show p + q + (r + s) + (p + r) = (p + p) + (r + r) + (q + s) by abel,
        ZModModule.add_self, ZModModule.add_self]; abel]
  have hcyc : ∀ z : LinearMap.ker D, fst' z.1.1 ∈ LinearMap.ker T := fun z => by
    have h0 := hchain z.1.1 z.1.2
    rw [Prod.mk.eta, LinearMap.mem_ker.1 z.2] at h0
    simpa using h0.symm
  let Φ : LinearMap.ker D →ₗ[ZMod 2] LinearMap.ker T × ((m → ZMod 2) ⧸ LinearMap.range T) :=
    LinearMap.prod
      (LinearMap.codRestrict _ (fst' ∘ₗ LinearMap.fst _ _ _ ∘ₗ (LinearMap.ker D).subtype) hcyc)
      ((LinearMap.range T).mkQ ∘ₗ
        (snd' ∘ₗ LinearMap.snd _ _ _ + G ∘ₗ LinearMap.fst _ _ _) ∘ₗ (LinearMap.ker D).subtype)
  have hvQ : ∀ x : m → ZMod 2, vecMulVec x (0 : Q → ZMod 2) = 0 :=
    fun x => Matrix.ext fun _ _ => mul_zero _
  have hvR : ∀ x : m → ZMod 2, vecMulVec x (0 : R → ZMod 2) = 0 :=
    fun x => Matrix.ext fun _ _ => mul_zero _
  have hΨ : ∀ x y : m → ZMod 2, D (vecMulVec x a, vecMulVec y b + vecMulVec (N *ᵥ x) e) =
      (0, vecMulVec (T x) b) := fun x y => by
    refine Prod.ext ?_ ?_
    · show vecMulVec x a * A = 0
      rw [vecMulVec_mul, haA, hvQ]
    · show vecMulVec x a * u + N * vecMulVec x a * v + (_ + vecMulVec (N *ᵥ x) e) * B = _
      rw [mul_vecMulVec, vecMulVec_mul, vecMulVec_mul, Matrix.add_mul, vecMulVec_mul,
        vecMulVec_mul, hbB, hvR, zero_add, ← hb, he, vecMulVec_add, hT, add_vecMulVec,
        add_assoc, add_assoc (vecMulVec (N *ᵥ x) b), ZModModule.add_self, add_zero]
  have hsurj : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun ⟨x, y'⟩ => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y'
    let w := (N *ᵥ (x : m → ZMod 2))
    refine ⟨⟨(vecMulVec (x : m → ZMod 2) a,
      vecMulVec (y + G (vecMulVec (x : m → ZMod 2) a) + (e ⬝ᵥ π₁) • w) b + vecMulVec w e), ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, hΨ, LinearMap.mem_ker.1 x.2, zero_vecMulVec]
      rfl
    · refine Prod.ext (Subtype.ext ?_) (congrArg (LinearMap.range T).mkQ ?_)
      · show vecMulVec (x : m → ZMod 2) a *ᵥ π = _
        rw [vecMulVec_mulVec, haπ]
        simp
      · show (vecMulVec _ b + vecMulVec w e) *ᵥ π₁ + G (vecMulVec (x : m → ZMod 2) a) = y
        rw [add_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hbπ]
        simp only [MulOpposite.op_one, one_smul, op_smul_eq_smul]
        rw [show ∀ p q r : m → ZMod 2, p + q + r + r + q = p + (q + q) + (r + r) from
          fun p q r => by abel, ZModModule.add_self, ZModModule.add_self, add_zero, add_zero]
  have hQR : ∀ {Z : Matrix m R (ZMod 2)}, Z * B = 0 →
      ∃ Y : Matrix m R (ZMod 2), Z = vecMulVec (Z *ᵥ π₁) b₁ + Y * B := fun hZ =>
    exists_eq_vecMulVec_add hR₁ hZ
  have hker : LinearMap.ker Φ = (LinearMap.range D).submoduleOf (LinearMap.ker D) := by
    ext z
    constructor
    · intro hz
      have hz1 : fst' z.1.1 = 0 := congrArg Subtype.val (congrArg Prod.fst hz)
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd hz :)
      have hzD := LinearMap.mem_ker.1 z.2
      obtain ⟨Z', hZ'⟩ := exists_eq_vecMulVec_add hQ
        (show z.1.1 * A = 0 from congrArg Prod.fst hzD)
      rw [show z.1.1 *ᵥ π = 0 from hz1, zero_vecMulVec, zero_add] at hZ'
      obtain ⟨Y, hY⟩ : ∃ Y, Y = z.1.2 + (D (Z', 0)).2 := ⟨_, rfl⟩
      have hZ'1 : (D (Z', 0)).1 = z.1.1 := hZ'.symm
      have hzY : z.1 = (0, Y) + D (Z', 0) := by
        refine Prod.ext ?_ ?_
        · simp [hZ'1]
        · show z.1.2 = Y + _
          rw [hY, add_assoc, ZModModule.add_self, add_zero]
      have hDD : ∀ w, D (D w) = 0 := fun w => by
        refine Prod.ext ?_ ?_
        · show w.1 * A * A = 0
          rw [Matrix.mul_assoc, hA, Matrix.mul_zero]
        · show w.1 * A * u + N * (w.1 * A) * v + (w.1 * u + N * w.1 * v + w.2 * B) * B = 0
          simp only [Matrix.add_mul, Matrix.mul_assoc, hu, hv, hB, Matrix.mul_zero, add_zero]
          exact ZModModule.add_self _
      have hYB : Y * B = 0 := by
        have h0 : D (0, Y) = 0 := by rw [hzY, map_add, hDD, add_zero] at hzD; exact hzD
        simpa [D, periodicCone] using congrArg Prod.snd h0
      obtain ⟨Y₁, hY₁⟩ := hQR hYB
      obtain ⟨r, hr⟩ := hR₁ b hbB
      rw [hbπ, one_smul] at hr
      have hb₁' : b₁ = b + r ᵥ* B := by
        rw [hr, add_assoc, ZModModule.add_self, add_zero]
      have hYπ : Y *ᵥ π₁ = T (y + fst' Z') := by
        have h1 := hchain Z' 0
        show snd' Y = _
        rw [map_add, ← h1, hy, hY, map_add, hZ'1]
        show _ = snd' z.1.2 + G z.1.1 + _
        rw [show ∀ p q g : m → ZMod 2, p + g + (q + g) = p + q + (g + g) from
          fun p q g => by abel, ZModModule.add_self, add_zero]
      refine ⟨(Z', 0) + ((vecMulVec (y + fst' Z') a, vecMulVec 0 b +
        vecMulVec (N *ᵥ (y + fst' Z')) e) + (0, vecMulVec (Y *ᵥ π₁) r + Y₁)), ?_⟩
      show D _ = z.1
      rw [map_add, map_add, hΨ, ← hYπ, hzY, add_comm (0, Y) (D (Z', 0))]
      congr 1
      refine Prod.ext ?_ ?_
      · simp [D, periodicCone]
      · show vecMulVec (Y *ᵥ π₁) b +
          ((0 : Matrix m Q (ZMod 2)) * u + N * 0 * v + (vecMulVec (Y *ᵥ π₁) r + Y₁) * B) = Y
        rw [Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add,
          Matrix.add_mul, vecMulVec_mul, ← add_assoc, ← vecMulVec_add, ← hb₁', ← hY₁]
    · rintro ⟨⟨Z, Y⟩, hzw⟩
      have hzw' : D (Z, Y) = z.1 := hzw
      refine Prod.ext (Subtype.ext ?_) ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      · show z.1.1 *ᵥ π = 0
        rw [← hzw', show (D (Z, Y)).1 = Z * A from rfl, ← mulVec_mulVec, hAπ, mulVec_zero]
      · show snd' z.1.2 + G z.1.1 ∈ LinearMap.range T
        rw [← hzw', hchain]
        exact ⟨_, rfl⟩
  have hle : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨w, rfl⟩
    refine LinearMap.mem_ker.2 (Prod.ext ?_ ?_)
    · show w.1 * A * A = 0
      rw [Matrix.mul_assoc, hA, Matrix.mul_zero]
    · show w.1 * A * u + N * (w.1 * A) * v + (w.1 * u + N * w.1 * v + w.2 * B) * B = 0
      simp only [Matrix.add_mul, Matrix.mul_assoc, hu, hv, hB, Matrix.mul_zero, add_zero]
      exact ZModModule.add_self _
  have h1 := Φ.finrank_range_add_finrank_ker
  rw [hsurj, finrank_top, hker, (Submodule.submoduleOfEquivOfLe hle).finrank_eq,
    finrank_prod] at h1
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range T)
  have h3 := T.finrank_range_add_finrank_ker
  show finrank (ZMod 2) (LinearMap.ker D) = finrank (ZMod 2) (LinearMap.range D) +
    2 * finrank (ZMod 2) (LinearMap.ker T)
  omega

/-- **The homology of a periodic complex**, as the matrix of a twisted pairing. -/
theorem finrank_ker_periodic_kronecker [DecidableEq m] (hA : A * A = 0) (hB : B * B = 0)
    (hu : A * u = u * B) (hv : A * v = v * B) {K K' : Matrix (Q ⊕ R) (Q ⊕ R) (ZMod 2)}
    (h : fromBlocks A u 0 B * K + K * fromBlocks A u 0 B = 1)
    (h' : fromBlocks A v 0 B * K' + K' * fromBlocks A v 0 B = 1)
    (hline : finrank (ZMod 2) (LinearMap.ker A.vecMulLinear) =
      finrank (ZMod 2) (LinearMap.range A.vecMulLinear) + 1) (M : Matrix m m (ZMod 2)) :
    let d := (fromBlocks A u 0 B ⊗ₖ (1 : Matrix m m (ZMod 2)) +
      fromBlocks (0 : Matrix Q Q (ZMod 2)) v 0 (0 : Matrix R R (ZMod 2)) ⊗ₖ M).vecMulLinear
    finrank (ZMod 2) (LinearMap.ker d) = finrank (ZMod 2) (LinearMap.range d) +
      2 * finrank (ZMod 2) (LinearMap.ker (1 + M).vecMulLinear) := by
  intro d
  let e : ((Q ⊕ R) × m → ZMod 2) ≃ₗ[ZMod 2] Matrix m Q (ZMod 2) × Matrix m R (ZMod 2) :=
    { toFun := fun z => (Matrix.of fun i q => z (.inl q, i), Matrix.of fun i r => z (.inr r, i))
      map_add' := fun _ _ => Prod.ext (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl)
      map_smul' := fun _ _ => Prod.ext (Matrix.ext fun _ _ => rfl) (Matrix.ext fun _ _ => rfl)
      invFun := fun Z p => p.1.elim (fun q => Z.1 p.2 q) (fun r => Z.2 p.2 r)
      left_inv := fun z => funext fun ⟨p, i⟩ => by cases p <;> rfl
      right_inv := fun _ => rfl }
  have hd : ∀ z, e (d z) = periodicCone A B u v Mᵀ (e z) := fun z => by
    refine Prod.ext (Matrix.ext fun i q => ?_) (Matrix.ext fun i r => ?_)
    · show d z (Sum.inl q, i) = (Matrix.of (fun i q => z (Sum.inl q, i)) * A) i q
      simp [d, vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    · show d z (Sum.inr r, i) = (Matrix.of (fun i q => z (Sum.inl q, i)) * u +
        Mᵀ * Matrix.of (fun i q => z (Sum.inl q, i)) * v +
        Matrix.of (fun i r => z (Sum.inr r, i)) * B) i r
      simp [d, vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Matrix.add_apply, Finset.sum_mul]
      refine (add_right_comm _ _ _).trans (congrArg (· + _) (congrArg (_ + ·) ?_))
      exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by ring
  have he : d = e.symm.toLinearMap ∘ₗ periodicCone A B u v Mᵀ ∘ₗ e.toLinearMap :=
    LinearMap.ext fun z => e.injective (by rw [hd]; simp)
  have hr : finrank (ZMod 2) (LinearMap.range d) =
      finrank (ZMod 2) (LinearMap.range (periodicCone A B u v Mᵀ)) := by
    rw [he, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
      LinearMap.range_comp_of_range_eq_top _ e.range]
  have h1 := d.finrank_range_add_finrank_ker
  have h2 := (periodicCone A B u v Mᵀ).finrank_range_add_finrank_ker
  rw [e.finrank_eq] at h1
  have h3 := finrank_ker_periodicCone hA hB hu hv h h' hline Mᵀ
  have h4 : LinearMap.id + (Mᵀ).mulVecLin = (1 + M).vecMulLinear := LinearMap.ext fun x => by
    simp
  rw [h4] at h3
  omega

end Cone

end BorderedFloer.CurveFloer
