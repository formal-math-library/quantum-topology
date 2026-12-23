import Canon.Lemmas.Cluster.FiniteType.RootLattice
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Pi

/-!
# A root basis determines the Cartan matrix up to renumbering

Let two positive Cartan matrices have the same symmetrizer and let an automorphism of the lattice
carry the simple roots of the second to vectors whose mutual products agree with those of the
second matrix up to sign, respecting the divisibilities that define the roots. Then the two
matrices differ only by a renumbering of the indices: the signs can be switched on a forest, the
roots of the two matrices then correspond, and the number of positive roots sent to negative ones
goes down under simple reflections until simple roots go to simple roots.

## Main declarations

* `Cluster.IntegralMap`: maps that respect the divisibility defining the roots.
* `Cluster.columnOp`: the involution of a column operation of a mutation.
* `Cluster.PosCartan.exists_equiv_of_abs_form`: the renumbering.
-/

namespace Cluster

open Finset

variable {ι : Type*}

/-- A map of integer vectors respects divisibility of the coordinates weighted by `2 d i`. -/
def IntegralMap (d : ι → ℤ) (f : (ι → ℤ) → ι → ℤ) : Prop :=
  ∀ (x : ι → ℤ) (q : ℤ), (∀ i, q ∣ 2 * d i * x i) → ∀ i, q ∣ 2 * d i * f x i

/-- The identity respects the divisibility. -/
theorem integralMap_id (d : ι → ℤ) : IntegralMap d id := fun _ _ h => h

/-- Compositions respect the divisibility. -/
theorem IntegralMap.comp {d : ι → ℤ} {f g : (ι → ℤ) → ι → ℤ} (hf : IntegralMap d f)
    (hg : IntegralMap d g) : IntegralMap d (f ∘ g) :=
  fun x q h => hf (g x) q (hg x q h)

section ColumnOp

variable [Fintype ι] [DecidableEq ι]

/-- The linear involution that sends the unit vector of `k` to its opposite and adds `m j` times
the unit vector of `k` to that of every other `j`. -/
def columnOp (k : ι) (m : ι → ℤ) (hm : m k = 0) : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) :=
  LinearEquiv.ofInvolutive
    (LinearMap.id + LinearMap.smulRight (((∑ j, m j • LinearMap.proj j) -
      (2 : ℤ) • LinearMap.proj k : (ι → ℤ) →ₗ[ℤ] ℤ)) (PosCartan.simpleRoot ι k)) fun x => by
    have hk : (∑ j, m j • LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ) (PosCartan.simpleRoot ι k) = 0 := by
      simp [PosCartan.simpleRoot, Pi.single_apply, hm]
    have hk' : (LinearMap.proj k : (ι → ℤ) →ₗ[ℤ] ℤ) (PosCartan.simpleRoot ι k) = 1 := by
      simp [PosCartan.simpleRoot]
    simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearMap.smulRight_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_smul, hk, hk', smul_eq_mul]
    module

/-- The formula for a column operation. -/
theorem columnOp_apply (k : ι) (m : ι → ℤ) (hm : m k = 0) (x : ι → ℤ) :
    columnOp k m hm x = x + (∑ j, x j * m j - 2 * x k) • PosCartan.simpleRoot ι k := by
  change x + ((∑ j, m j • LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ) x - 2 * x k) •
    PosCartan.simpleRoot ι k = _
  simp [mul_comm]

/-- A column operation at `k` negates the unit vector of `k`. -/
theorem columnOp_simpleRoot_self (k : ι) (m : ι → ℤ) (hm : m k = 0) :
    columnOp k m hm (PosCartan.simpleRoot ι k) = -PosCartan.simpleRoot ι k := by
  funext i
  rw [columnOp_apply]
  simp [PosCartan.simpleRoot, Pi.single_apply, hm]
  split <;> simp

/-- A column operation at `k` adds a multiple of the unit vector of `k` to the other ones. -/
theorem columnOp_simpleRoot_of_ne {k j : ι} (hj : j ≠ k) (m : ι → ℤ) (hm : m k = 0) :
    columnOp k m hm (PosCartan.simpleRoot ι j) =
      PosCartan.simpleRoot ι j + m j • PosCartan.simpleRoot ι k := by
  funext i
  rw [columnOp_apply]
  simp [PosCartan.simpleRoot, Pi.single_apply, hj.symm]

/-- A column operation respects the divisibility when each weighted coefficient is a multiple of
the weight of its index. -/
theorem integralMap_columnOp {d : ι → ℤ} {k : ι} {m : ι → ℤ} (hm : m k = 0)
    (h : ∀ j, d j ∣ d k * m j) : IntegralMap d (columnOp k m hm) := by
  intro x q hx i
  rw [columnOp_apply]
  rcases eq_or_ne i k with rfl | hi
  · simp only [PosCartan.simpleRoot, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, mul_add, mul_sub, mul_sum]
    refine dvd_add (hx i) (dvd_sub (dvd_sum fun j _ => ?_) ?_)
    · obtain ⟨c, hc⟩ := h j
      rw [show 2 * d i * (x j * m j) = 2 * d j * x j * c by linear_combination 2 * x j * hc]
      exact (hx j).mul_right c
    · rw [show 2 * d i * (2 * x i) = 2 * d i * x i * 2 by ring]
      exact (hx i).mul_right 2
  · simpa [PosCartan.simpleRoot, hi] using hx i

/-- A column operation is its own inverse. -/
theorem columnOp_symm (k : ι) (m : ι → ℤ) (hm : m k = 0) :
    (columnOp k m hm).symm = columnOp k m hm := by
  ext x
  rfl

end ColumnOp

namespace PosCartan

variable [Fintype ι] (M M' : PosCartan ι)

/-- The form on the difference of the squares. -/
theorem two_mul_form (x y : ι → ℤ) :
    2 * M.form x y = M.form (x + y) (x + y) - M.form x x - M.form y y := by
  rw [show x + y = x + (1 : ℤ) • y by simp, form_add_smul, add_smul_form, add_smul_form,
    M.form_comm y x]
  ring

section

variable [DecidableEq ι]

/-- A simple reflection preserves the form. -/
theorem form_refl (i : ι) (x y : ι → ℤ) : M.form (M.refl i x) (M.refl i y) = M.form x y := by
  have hq : ∀ z, M.form (M.refl i z) (M.refl i z) = M.form z z := fun z => by
    rw [refl_eq_reflect]
    exact (M.isRoot_simpleRoot i).form_reflect z
  have h := M.two_mul_form (M.refl i x) (M.refl i y)
  rw [← map_add, hq, hq, hq, ← M.two_mul_form] at h
  linarith

/-- A linear map that keeps the products of the simple roots keeps all products. -/
theorem form_map_eq (φ : (ι → ℤ) →ₗ[ℤ] (ι → ℤ))
    (h : ∀ i j, M.form (φ (simpleRoot ι i)) (φ (simpleRoot ι j)) = M'.d i * M'.A i j)
    (x y : ι → ℤ) : M.form (φ x) (φ y) = M'.form x y := by
  have hlin : ∀ (u : ι → ℤ) (s : Finset ι) (c : ι → ℤ) (v : ι → ι → ℤ),
      M.form u (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i * M.form u (v i) := by
    intro u s c v
    induction s using Finset.induction_on with
    | empty => simp [form]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, add_comm, form_add_smul, ih]
      ring
  have hexp : ∀ z : ι → ℤ, φ z = ∑ i, z i • φ (simpleRoot ι i) := by
    intro z
    simp only [← map_smul, ← map_sum]
    congr 1
    ext j
    simp [simpleRoot, Pi.single_apply]
  rw [hexp x, hexp y, M.form_comm, hlin, form]
  refine sum_congr rfl fun i _ => ?_
  rw [M.form_comm, hlin]
  simp only [h, coroot, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  exact sum_congr rfl fun j _ => by ring

variable {M M'}

/-- When every positive root of the second matrix goes to a positive vector under an isomorphism
of the root systems, the isomorphism renumbers the simple roots. -/
theorem exists_equiv_of_positive (φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (hform : ∀ x y, M.form (φ x) (φ y) = M'.form x y)
    (hroot : ∀ x, M'.IsRoot x → M.IsRoot (φ x))
    (hroot' : ∀ x, M.IsRoot x → M'.IsRoot (φ.symm x))
    (hpos : ∀ x, M'.IsRoot x → IsPosVec x → IsPosVec (φ x)) :
    ∃ e : ι ≃ ι, ∀ i j, M'.A i j = M.A (e i) (e j) := by
  have hcol : ∀ i, IsPosVec (φ (simpleRoot ι i)) := fun i =>
    hpos _ (M'.isRoot_simpleRoot i) (isPosVec_simpleRoot i)
  have hinv : ∀ j, IsPosVec (φ.symm (simpleRoot ι j)) := fun j => by
    refine ((hroot' _ (M.isRoot_simpleRoot j)).isPosVec_or_isNegVec).resolve_right fun hn => ?_
    have := hpos _ (hroot' _ (M.isRoot_simpleRoot j)).neg hn
    rw [map_neg, φ.apply_symm_apply, isPosVec_neg] at this
    exact (isPosVec_simpleRoot j).not_isNegVec this
  have hex : ∀ j, ∃ i, φ (simpleRoot ι i) = simpleRoot ι j := by
    intro j
    set z := φ.symm (simpleRoot ι j) with hz
    have hsum : simpleRoot ι j = ∑ i, z i • φ (simpleRoot ι i) := by
      simp only [← map_smul, ← map_sum]
      rw [show ∑ i, z i • simpleRoot ι i = z by ext l; simp [simpleRoot, Pi.single_apply],
        hz, φ.apply_symm_apply]
    obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.1 (hinv j).2
    refine ⟨i, ?_⟩
    have hrt : M.IsRoot (φ (simpleRoot ι i)) := hroot _ (M'.isRoot_simpleRoot i)
    refine (hrt.eq_simpleRoot (i := j) fun l hl => ?_).resolve_right fun h => ?_
    · have h0 := congrFun hsum l
      simp only [simpleRoot, Pi.single_eq_of_ne hl, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at h0
      have := (sum_eq_zero_iff_of_nonneg
        (fun p _ => mul_nonneg ((hinv j).1 p) ((hcol p).1 l))).1 h0.symm i (mem_univ i)
      exact (mul_eq_zero.1 this).resolve_left hi
    · exact (isPosVec_simpleRoot j).not_isNegVec (isPosVec_neg.1 (h ▸ hcol i))
  choose g hg using hex
  have hginj : Function.Injective g := fun a b hab => by
    have h := (hg a).symm.trans (hab ▸ hg b)
    have h' := congrFun h a
    by_contra hne
    simp [simpleRoot, hne] at h'
  let e := Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.1 hginj⟩
  refine ⟨e.symm, fun i j => ?_⟩
  have hs : ∀ i, φ (simpleRoot ι i) = simpleRoot ι (e.symm i) := fun i => by
    rw [← hg (e.symm i), show g (e.symm i) = i from e.apply_symm_apply i]
  have h1 := hform (simpleRoot ι i) (simpleRoot ι i)
  rw [hs, form_simpleRoot_self, form_simpleRoot_self] at h1
  have h2 := hform (simpleRoot ι i) (simpleRoot ι j)
  rw [hs, hs, form_simpleRoot, form_simpleRoot, coroot_simpleRoot, coroot_simpleRoot,
    show M.d (e.symm i) = M'.d i by linarith] at h2
  exact (mul_left_cancel₀ (M'.d_pos i).ne' h2).symm

/-- Two positive Cartan matrices with isomorphic root systems differ by a renumbering. -/
theorem exists_equiv_of_rootIso (φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (hform : ∀ x y, M.form (φ x) (φ y) = M'.form x y)
    (hroot : ∀ x, M'.IsRoot x → M.IsRoot (φ x))
    (hroot' : ∀ x, M.IsRoot x → M'.IsRoot (φ.symm x)) :
    ∃ e : ι ≃ ι, ∀ i j, M'.A i j = M.A (e i) (e j) := by
  classical
  suffices key : ∀ (N : ℕ) (φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)),
      {x | M'.IsRoot x ∧ IsPosVec x ∧ IsNegVec (φ x)}.ncard ≤ N →
      (∀ x y, M.form (φ x) (φ y) = M'.form x y) → (∀ x, M'.IsRoot x → M.IsRoot (φ x)) →
      (∀ x, M.IsRoot x → M'.IsRoot (φ.symm x)) →
      ∃ e : ι ≃ ι, ∀ i j, M'.A i j = M.A (e i) (e j) from
    key _ φ le_rfl hform hroot hroot'
  intro N
  induction N with
  | zero =>
    intro φ hN hform hroot hroot'
    refine exists_equiv_of_positive φ hform hroot hroot' fun x hx hp =>
      (hroot x hx).isPosVec_or_isNegVec.resolve_right fun hn => ?_
    have hfin : {x | M'.IsRoot x ∧ IsPosVec x ∧ IsNegVec (φ x)}.Finite :=
      M'.finite_setOf_isRoot.subset fun y hy => hy.1
    have he : {x | M'.IsRoot x ∧ IsPosVec x ∧ IsNegVec (φ x)} = ∅ :=
      (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hN)
    exact (Set.eq_empty_iff_forall_notMem.1 he) x ⟨hx, hp, hn⟩
  | succ N ih =>
    intro φ hN hform hroot hroot'
    set S := {x | M'.IsRoot x ∧ IsPosVec x ∧ IsNegVec (φ x)} with hS
    have hfin : S.Finite := M'.finite_setOf_isRoot.subset fun y hy => hy.1
    by_cases hneg : ∃ i, IsNegVec (φ (simpleRoot ι i))
    swap
    · push Not at hneg
      refine exists_equiv_of_positive φ hform hroot hroot' fun x hx hp => ?_
      refine ⟨fun l => ?_, fun h0 => hp.2 (φ.map_eq_zero_iff.1 h0)⟩
      have hexp : φ x = ∑ i, x i • φ (simpleRoot ι i) := by
        simp only [← map_smul, ← map_sum]
        congr 1
        ext j
        simp [simpleRoot, Pi.single_apply]
      rw [hexp]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_nonneg fun i _ => mul_nonneg (hp.1 i)
        (((hroot _ (M'.isRoot_simpleRoot i)).isPosVec_or_isNegVec.resolve_right (hneg i)).1 l)
    obtain ⟨i, hi⟩ := hneg
    refine ih ((M'.refl i).trans φ) ?_ (fun x y => ?_) (fun x hx => hroot _ (hx.refl i))
      (fun x hx => ?_)
    · have hmem : simpleRoot ι i ∈ S := ⟨M'.isRoot_simpleRoot i, isPosVec_simpleRoot i, hi⟩
      have hsub : (M'.refl i) '' {x | M'.IsRoot x ∧ IsPosVec x ∧
          IsNegVec (((M'.refl i).trans φ) x)} ⊆ S \ {simpleRoot ι i} := by
        rintro _ ⟨x, ⟨hx, hp, hn⟩, rfl⟩
        have hne : x ≠ simpleRoot ι i := by
          rintro rfl
          rw [LinearEquiv.trans_apply, refl_simpleRoot_self, map_neg, isNegVec_neg] at hn
          exact hn.not_isNegVec hi
        refine ⟨⟨hx.refl i, hx.isPosVec_refl hp hne, hn⟩, fun h => ?_⟩
        have h' := congrArg (M'.refl i) (Set.mem_singleton_iff.1 h)
        rw [refl_refl, refl_simpleRoot_self] at h'
        exact (isPosVec_simpleRoot i).not_isNegVec (isPosVec_neg.1 (h' ▸ hp))
      have h1 := Set.ncard_le_ncard hsub hfin.sdiff
      rw [Set.ncard_image_of_injective _ (M'.refl i).injective,
        Set.ncard_sdiff_singleton_of_mem hmem] at h1
      exact h1.trans (by omega)
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hform, form_refl]
    · exact (hroot' x hx).refl i

/-- On a forest any choice of signs of the symmetrized entries is made negative by a change of
signs at the indices. -/
theorem exists_signs (K : ι → ι → ℤ) (hsym : ∀ i j, K i j = K j i)
    (habs : ∀ i j, |K i j| = |M'.d i * M'.A i j|) :
    ∃ ε : ι → ℤ, (∀ i, ε i * ε i = 1) ∧ ∀ i j, i ≠ j → ε i * ε j * K i j = M'.d i * M'.A i j := by
  classical
  suffices key : ∀ S : Finset ι, ∃ ε : ι → ℤ, (∀ i, ε i * ε i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ε i * ε j * K i j = M'.d i * M'.A i j by
    obtain ⟨ε, hε, h⟩ := key univ
    exact ⟨ε, hε, fun i j => h i (mem_univ i) j (mem_univ j)⟩
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 1, by simp, by simp⟩
  obtain ⟨v, hv, hleaf⟩ : ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, a ≠ v → b ≠ v → M'.A v a ≠ 0 →
      M'.A v b ≠ 0 → a = b := by
    by_contra hc
    push Not at hc
    set x : ι → ℤ := fun i => if i ∈ S then 1 else 0 with hx
    have hx0 : x ≠ 0 := fun h0 => by
      obtain ⟨w, hw⟩ := hne
      simpa [x, hw] using congrFun h0 w
    refine (M'.posDef x hx0).not_ge (sum_nonpos fun i _ => ?_)
    by_cases hi : i ∈ S
    · obtain ⟨a, ha, b, hb, hai, hbi, hAa, hAb, hab⟩ := hc i hi
      have hle : ∀ j, M'.A i j * x j ≤ if j = i then 2 else if j = a then -1 else
          if j = b then -1 else 0 := by
        intro j
        have := M'.offDiag i j
        rcases eq_or_ne j i with rfl | hji
        · simp [x, hi, M'.diag]
        · rw [if_neg hji]
          have h0 := this hji.symm
          by_cases hja : j = a
          · subst hja
            rw [if_pos rfl, hx]
            simp only [ha, if_true, mul_one]
            omega
          · rw [if_neg hja]
            by_cases hjb : j = b
            · subst hjb
              rw [if_pos rfl, hx]
              simp only [hb, if_true, mul_one]
              omega
            · rw [if_neg hjb, hx]
              exact mul_nonpos_of_nonpos_of_nonneg h0 (by dsimp; split <;> norm_num)
      have hs : ∑ j, M'.A i j * x j ≤ 0 := by
        refine (sum_le_sum fun j _ => hle j).trans (le_of_eq ?_)
        rw [← sum_subset (subset_univ {i, a, b}) fun j _ hj => by
          simp only [mem_insert, mem_singleton, not_or] at hj
          simp [hj.1, hj.2.1, hj.2.2]]
        simp [hai.symm, hbi.symm, hab, hai, hbi, hab.symm]
      have hx1 : x i = 1 := by simp [x, hi]
      rw [hx1, one_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (M'.d_pos i).le hs
    · simp [x, hi]
  obtain ⟨ε, hε, hεS⟩ := ih (S.erase v) (erase_ssubset hv)
  have hzero : ∀ j, M'.A v j = 0 → K v j = 0 := fun j hj => by
    simpa [hj] using habs v j
  obtain ⟨s, hs, hsv⟩ : ∃ s : ℤ, s * s = 1 ∧
      ∀ j ∈ S, j ≠ v → s * ε j * K v j = M'.d v * M'.A v j := by
    by_cases hn : ∃ u ∈ S, u ≠ v ∧ M'.A v u ≠ 0
    · obtain ⟨u, hu, huv, hAu⟩ := hn
      rcases abs_eq_abs.1 (habs v u) with h | h
      · refine ⟨ε u, hε u, fun j hj hjv => ?_⟩
        rcases eq_or_ne (M'.A v j) 0 with h0 | h0
        · simp [hzero j h0, h0]
        · obtain rfl := hleaf j hj u hu hjv huv h0 hAu
          rw [hε, one_mul, h]
      · refine ⟨-ε u, by rw [neg_mul_neg]; exact hε u, fun j hj hjv => ?_⟩
        rcases eq_or_ne (M'.A v j) 0 with h0 | h0
        · simp [hzero j h0, h0]
        · obtain rfl := hleaf j hj u hu hjv huv h0 hAu
          rw [neg_mul, neg_mul, hε, one_mul, h, neg_neg]
    · push Not at hn
      exact ⟨1, one_mul 1, fun j hj hjv => by simp [hn j hj hjv, hzero j (hn j hj hjv)]⟩
  refine ⟨Function.update ε v s, fun i => ?_, fun i hi j hj hij => ?_⟩
  · rcases eq_or_ne i v with rfl | h
    · simpa using hs
    · simpa [h] using hε i
  rcases eq_or_ne i v with rfl | hiv
  · rw [Function.update_self, Function.update_of_ne hij.symm]
    exact hsv j hj hij.symm
  rcases eq_or_ne j v with rfl | hjv
  · rw [Function.update_self, Function.update_of_ne hiv, hsym, M'.symm, mul_comm (ε i)]
    exact hsv i hi hiv
  rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
  exact hεS i (mem_erase.2 ⟨hiv, hi⟩) j (mem_erase.2 ⟨hjv, hj⟩) hij

/-- A basis of the lattice that respects the divisibilities of the roots and has, up to sign, the
products of the simple roots of a second matrix with the same symmetrizer shows that the two
matrices differ only by a renumbering. -/
theorem exists_equiv_of_abs_form (hd : M'.d = M.d) (φ : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ))
    (hint : IntegralMap M.d φ) (hint' : IntegralMap M.d φ.symm)
    (hdiag : ∀ i, M.form (φ (simpleRoot ι i)) (φ (simpleRoot ι i)) = 2 * M.d i)
    (habs : ∀ i j, i ≠ j →
      |M.form (φ (simpleRoot ι i)) (φ (simpleRoot ι j))| = |M.d i * M'.A i j|) :
    ∃ e : ι ≃ ι, ∀ i j, M'.A i j = M.A (e i) (e j) := by
  obtain ⟨ε, hε, hεK⟩ := exists_signs (M' := M')
    (fun i j => M.form (φ (simpleRoot ι i)) (φ (simpleRoot ι j))) (fun i j => M.form_comm _ _)
    (fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rw [hdiag, M'.diag, hd, mul_comm]
      · rw [habs i j h, hd])
  let s : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ) := LinearEquiv.ofInvolutive
    { toFun := fun x i => ε i * x i
      map_add' := fun x y => funext fun i => mul_add (ε i) (x i) (y i)
      map_smul' := fun c x => funext fun i => mul_left_comm (ε i) c (x i) }
    (fun x => funext fun i => by
      change ε i * (ε i * x i) = x i
      rw [← mul_assoc, hε, one_mul])
  have hs : IntegralMap M.d s := fun x q h i => by
    change q ∣ 2 * M.d i * (ε i * x i)
    rw [mul_left_comm]
    exact (h i).mul_left (ε i)
  have hse : ∀ i, s (simpleRoot ι i) = ε i • simpleRoot ι i := fun i => funext fun j => by
    change ε j * simpleRoot ι i j = (ε i • simpleRoot ι i) j
    rcases eq_or_ne j i with rfl | h <;> simp [simpleRoot, *]
  have hform : ∀ x y, M.form (φ (s x)) (φ (s y)) = M'.form x y := by
    refine M.form_map_eq M' (s.trans φ).toLinearMap fun i j => ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, hse, map_smul]
    have h2 : ∀ (a b : ℤ) (u w : ι → ℤ), M.form (a • u) (b • w) = a * b * M.form u w := by
      intro a b u w
      rw [show a • u = (0 : ι → ℤ) + a • u by simp, show b • w = (0 : ι → ℤ) + b • w by simp,
        add_smul_form, form_add_smul, form_add_smul]
      simp [form, mul_assoc]
    rw [h2]
    rcases eq_or_ne i j with rfl | h
    · rw [hε, one_mul, hdiag, M'.diag, hd, mul_comm]
    · exact hεK i j h
  refine exists_equiv_of_rootIso (s.trans φ) hform (fun x hx => ⟨?_, ?_⟩) fun x hx => ⟨?_, ?_⟩
  · rw [LinearEquiv.trans_apply, hform]; exact hx.1
  · rw [LinearEquiv.trans_apply, hform]
    exact (hint.comp hs) x _ (hd ▸ hx.2)
  · rw [← hform, ← LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact hx.1
  · rw [← hform, ← LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hd]
    exact (hs.comp hint') x _ hx.2

end

end PosCartan

end Cluster
