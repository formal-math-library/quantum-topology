/-
The principal grading.
-/
import Canon.Lemmas.ComplementaryLemmas.PrincipalFiltration
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Flat.Basic

/-!
# The principal grading of a semisimple Lie algebra

Let `b` be Chevalley generators `h i`, `e i`, `f i` of a Lie algebra `𝔤` over a field `k` of
characteristic zero.  An element `height b` of the Cartan subalgebra has the value one on all simple
roots.  It gives the principal grading of `𝔤`, and of `S ⊗ 𝔤` for every commutative `k`-algebra `S`:
`degree b S m` is the part of degree `m` and `above b S m` the part of degree at least `m`.

* `eq_zero_of_sum_lie`: if the `u i` in `S` are not zero divisors, then `∑ u i ⊗ f i` acts
  injectively on the positive degrees.
* `eq_zero_of_lie_f`: an element of degree at least zero that commutes with all `f i` is zero.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.PrincipalFiltration

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} (b : LieAlgebra.Basis ι H)

/-- An element of the Cartan subalgebra has the value one on all simple roots. -/
theorem exists_weight : ∃ c : ι → k, ∀ i, ∑ j, c j * (b.A i j : k) = 1 := by
  classical
  have h : ((Int.castRingHom k).mapMatrix b.A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.2 b.nondegen.det_ne_zero
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)) 1
  refine ⟨c, fun i => ?_⟩
  rw [← Pi.one_apply (M := fun _ => k) i, ← hc]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The coefficients of the element. -/
def weight : ι → k := (exists_weight b).choose

/-- The element of the Cartan subalgebra with the value one on all simple roots. -/
def height : 𝔤 := ∑ j, weight b j • b.h j

/-- The `e i` have degree one. -/
theorem lie_height_e (i : ι) : ⁅height b, b.e i⁆ = b.e i := by
  have h := (exists_weight b).choose_spec i
  rw [height, sum_lie]
  conv_rhs => rw [← one_smul k (b.e i), ← h, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, b.lie_h_e, mul_smul, Int.cast_smul_eq_zsmul]
  rfl

/-- The `f i` have degree minus one. -/
theorem lie_height_f (i : ι) : ⁅height b, b.f i⁆ = - b.f i := by
  have h := (exists_weight b).choose_spec i
  rw [height, sum_lie]
  conv_rhs => rw [← one_smul k (b.f i), ← h, Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_lie, b.lie_h_f, mul_smul, Int.cast_smul_eq_zsmul, neg_smul, smul_neg]
  rfl

/-- The `h i` have degree zero. -/
theorem lie_height_h (i : ι) : ⁅height b, b.h i⁆ = 0 := by
  rw [height, sum_lie]
  exact Finset.sum_eq_zero fun j _ => by rw [smul_lie, b.lie_h_h, smul_zero]

variable (S : Type*) [CommRing S] [Algebra k S]

/-- The part of degree `m` of `S ⊗ 𝔤`. -/
abbrev degree (m : ℤ) : Submodule k (S ⊗[k] 𝔤) := deg k ((1 : S) ⊗ₜ[k] height b) m

/-- The part of degree at least `m` of `S ⊗ 𝔤`. -/
abbrev above (m : ℤ) : Submodule k (S ⊗[k] 𝔤) := fil k ((1 : S) ⊗ₜ[k] height b) m

variable {S} {b}

/-- The degrees are stable under `S`. -/
theorem smul_mem_degree (s : S) {m : ℤ} {x : S ⊗[k] 𝔤} (hx : x ∈ degree b S m) :
    s • x ∈ degree b S m := by
  rw [mem_deg] at *
  rw [lie_smul, hx, smul_comm]

/-- The filtration is stable under `S`. -/
theorem smul_mem_above (s : S) {m : ℤ} {x : S ⊗[k] 𝔤} (hx : x ∈ above b S m) :
    s • x ∈ above b S m := by
  refine fil_induction (fun x => s • x ∈ above b S m) hx (fun n hn x hx => ?_) ?_
    fun x y hx hy => ?_
  · exact deg_le_fil hn (smul_mem_degree s hx)
  · rw [smul_zero]
    exact zero_mem _
  · rw [smul_add]
    exact add_mem hx hy

/-- The multiples of `e i` have degree one. -/
theorem tmul_e_mem (s : S) (i : ι) : s ⊗ₜ b.e i ∈ degree b S 1 := by
  rw [mem_deg, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_height_e, Int.cast_one, one_smul]

/-- The multiples of `f i` have degree minus one. -/
theorem tmul_f_mem (s : S) (i : ι) : s ⊗ₜ b.f i ∈ degree b S (-1) := by
  rw [mem_deg, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_height_f, Int.cast_neg,
    Int.cast_one, neg_one_smul, tmul_neg]

/-- The multiples of `h i` have degree zero. -/
theorem tmul_h_mem (s : S) (i : ι) : s ⊗ₜ b.h i ∈ degree b S 0 := by
  rw [mem_deg, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, lie_height_h, Int.cast_zero,
    zero_smul, tmul_zero]

omit [CharZero k] in
/-- A family of subspaces that contains the generators and is stable under brackets. -/
theorem iSup_eq_top {G : ℤ → Submodule k (S ⊗[k] 𝔤)}
    (hG : ∀ {m n x y}, x ∈ G m → y ∈ G n → ⁅x, y⁆ ∈ G (m + n))
    (hs : ∀ m (s : S), ∀ x ∈ G m, s • x ∈ G m) (he : ∀ i, 1 ⊗ₜ b.e i ∈ G 1)
    (hf : ∀ i, 1 ⊗ₜ b.f i ∈ G (-1)) : ⨆ m, G m = ⊤ := by
  have h1 (x y : S ⊗[k] 𝔤) (hx : x ∈ ⨆ m, G m) (hy : y ∈ ⨆ m, G m) : ⁅x, y⁆ ∈ ⨆ m, G m := by
    refine Submodule.iSup_induction (motive := fun x => ⁅x, y⁆ ∈ ⨆ m, G m) _ hx (fun m x hx => ?_)
      ?_ fun x x' hx hx' => ?_
    · refine Submodule.iSup_induction (motive := fun y => ⁅x, y⁆ ∈ ⨆ m, G m) _ hy (fun n y hy => ?_)
        ?_ fun y y' hy hy' => ?_
      · exact Submodule.mem_iSup_of_mem _ (hG hx hy)
      · rw [lie_zero]
        exact zero_mem _
      · rw [lie_add]
        exact add_mem hy hy'
    · rw [zero_lie]
      exact zero_mem _
    · rw [add_lie]
      exact add_mem hx hx'
  have h2 (x : 𝔤) : (1 : S) ⊗ₜ x ∈ ⨆ m, G m := by
    have hx : x ∈ LieSubalgebra.lieSpan k 𝔤 (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
      · exact Submodule.mem_iSup_of_mem _ (he i)
      · exact Submodule.mem_iSup_of_mem _ (hf i)
    | zero => rw [tmul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
    | smul c x _ hx => rw [tmul_smul]; exact Submodule.smul_mem _ _ hx
    | lie x y _ _ hx hy =>
      have h3 := h1 _ _ hx hy
      rwa [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at h3
  rw [eq_top_iff]
  rintro x -
  induction x with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul s x =>
    have h3 : s ⊗ₜ[k] x = s • (1 ⊗ₜ x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h3]
    refine Submodule.iSup_induction (motive := fun x => s • x ∈ ⨆ m, G m) _ (h2 x)
      (fun m x hx => ?_) ?_ fun x y hx hy => ?_
    · exact Submodule.mem_iSup_of_mem _ (hs m s x hx)
    · rw [smul_zero]
      exact zero_mem _
    · rw [smul_add]
      exact add_mem hx hy

/-- The degrees span `S ⊗ 𝔤`. -/
theorem iSup_degree (b : LieAlgebra.Basis ι H) : ⨆ m, degree b S m = ⊤ :=
  iSup_eq_top (b := b) lie_mem_deg (fun _ s _ hx => smul_mem_degree s hx) (tmul_e_mem 1)
    (tmul_f_mem 1)

/-- Every element lies in the filtration. -/
theorem exists_mem_above (b : LieAlgebra.Basis ι H) (x : S ⊗[k] 𝔤) : ∃ m, x ∈ above b S m := by
  refine Submodule.iSup_induction (motive := fun x => ∃ m, x ∈ above b S m) (degree b S)
    (by rw [iSup_degree]; trivial) (fun m x hx => ⟨m, deg_le_fil le_rfl hx⟩) ⟨0, zero_mem _⟩ ?_
  rintro x y ⟨m, hx⟩ ⟨n, hy⟩
  exact ⟨min m n, add_mem (fil_anti (min_le_left m n) hx) (fil_anti (min_le_right m n) hy)⟩

/-- There are only finitely many degrees. -/
theorem exists_bound [FiniteDimensional k 𝔤] (b : LieAlgebra.Basis ι H) :
    ∃ M : ℤ, ∀ m, M < m → ∀ x ∈ degree b S m, x = 0 := by
  set P := minpoly k (LieAlgebra.ad k 𝔤 (height b)) with hP
  have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  have h1 : LieAlgebra.ad k (S ⊗[k] 𝔤) (1 ⊗ₜ height b) =
      Module.End.lTensorAlgHom k 𝔤 S (LieAlgebra.ad k 𝔤 (height b)) := by
    refine TensorProduct.ext' fun s x => ?_
    rw [LieAlgebra.ad_apply, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
    rfl
  have h2 : Polynomial.aeval (LieAlgebra.ad k (S ⊗[k] 𝔤) (1 ⊗ₜ height b)) P = 0 := by
    rw [h1, Polynomial.aeval_algHom_apply, hP, minpoly.aeval, map_zero]
  have h3 : (P.rootSet k).Finite := Polynomial.rootSet_finite P k
  obtain ⟨M, hM⟩ := (h3.preimage (Int.cast_injective (α := k)).injOn).bddAbove
  refine ⟨M, fun m hm x hx => by_contra fun hx0 => ?_⟩
  have h4 := Module.End.aeval_apply_of_hasEigenvector (p := P) ⟨hx, hx0⟩
  rw [h2, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hx0] at h4
  exact hm.not_ge (hM ((Polynomial.mem_rootSet_of_ne hP0).2 (by
    rwa [Polynomial.coe_aeval_eq_eval])))

omit [CharZero k] in
/-- An element of `S` that is not a zero divisor acts injectively on `S ⊗ 𝔤`. -/
theorem eq_zero_of_smul {M : Type*} [AddCommGroup M] [Module k M] {u : S}
    (hu : ∀ s, u * s = 0 → s = 0) {x : S ⊗[k] M} (hx : u • x = 0) : x = 0 := by
  have h1 : Function.Injective (LinearMap.mulLeft k u) :=
    (injective_iff_map_eq_zero _).2 fun s hs => hu s hs
  have h2 (x : S ⊗[k] M) : (LinearMap.mulLeft k u).rTensor M x = u • x := by
    induction x with
    | zero => rw [map_zero, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul s x => rfl
  refine (injective_iff_map_eq_zero _).1 (Module.Flat.rTensor_preserves_injective_linearMap (M := M)
    _ h1) x ?_
  rw [h2, hx]

omit [CharZero k] in
/-- The `f i` are independent over `S`. -/
theorem eq_zero_of_sum_tmul (b : LieAlgebra.Basis ι H) {s : ι → S} (h : ∑ i, s i ⊗ₜ[k] b.f i = 0)
    (i : ι) : s i = 0 := by
  have h1 : s i ⊗ₜ[k] b.h i = 0 := by
    have h2 := congr_arg (⁅(1 : S) ⊗ₜ[k] b.e i, ·⁆) h
    rw [lie_sum, lie_zero, Finset.sum_eq_single i] at h2
    · rwa [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, (b.sl2 i).lie_e_f] at h2
    · intro j _ hj
      rw [LieAlgebra.ExtendScalars.bracket_tmul, b.lie_e_f_ne _ _ hj.symm, tmul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  obtain ⟨r, hr⟩ := (LinearMap.toSpanSingleton k 𝔤 (b.h i)).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton k (b.sl2 i).h_ne_zero)
  have h2 : r (b.h i) = 1 := by
    have h3 := LinearMap.congr_fun hr 1
    rwa [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul] at h3
  have h3 := congr_arg (TensorProduct.rid k S ∘ r.lTensor S) h1
  simpa [h2] using h3

/-- **A sum of multiples of the `f i` acts injectively on the positive degrees.** -/
theorem eq_zero_of_sum_lie [FiniteDimensional k 𝔤] (b : LieAlgebra.Basis ι H) {u : ι → S}
    (hu : ∀ i s, u i * s = 0 → s = 0) {n : ℤ} (hn : 0 < n) {x : S ⊗[k] 𝔤} (hx : x ∈ degree b S n)
    (h : ⁅∑ i, u i ⊗ₜ[k] b.f i, x⁆ = 0) : x = 0 := by
  classical
  set p : S ⊗[k] 𝔤 := ∑ i, u i ⊗ₜ[k] b.f i with hp
  set U : S := ∏ i, u i with hU
  have hU0 : ∀ s, U * s = 0 → s = 0 := by
    rw [hU]
    refine Finset.prod_induction _ (fun u : S => ∀ s, u * s = 0 → s = 0) (fun u v hu hv s hs => ?_)
      (fun s hs => by rwa [one_mul] at hs) fun i _ => hu i
    exact hv s (hu _ (by rwa [← mul_assoc]))
  set q : S ⊗[k] 𝔤 := ∑ i, (weight b i • ∏ j ∈ Finset.univ.erase i, u j) ⊗ₜ[k] b.e i with hq
  have hq1 : q ∈ degree b S 1 := sum_mem fun i _ => tmul_e_mem _ i
  have hpq : ⁅p, q⁆ = - (U • (1 ⊗ₜ[k] height b)) := by
    rw [hp, hq, sum_lie_sum, height, tmul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew, (b.sl2 i).lie_e_f, mul_smul_comm,
        Finset.mul_prod_erase _ _ (Finset.mem_univ i), tmul_neg, tmul_smul, smul_tmul', smul_tmul',
        smul_eq_mul, mul_smul_comm, mul_one]
    · intro j _ hj
      rw [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew, b.lie_e_f_ne _ _ hj, neg_zero,
        tmul_zero]
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have step {m c : ℤ} {z : S ⊗[k] 𝔤} (hz : z ∈ degree b S m)
      (h1 : ⁅q, ⁅p, z⁆⁆ = - ((c : k) • U • z)) : ⁅p, ⁅q, z⁆⁆ = - (((m + c : ℤ) : k) • U • z) := by
    rw [leibniz_lie, hpq, h1, neg_lie, smul_lie, mem_deg.1 hz, Int.cast_add, add_smul, neg_add,
      smul_comm U]
  have key (l : ℕ) : ((LieAlgebra.ad k _ q) ^ l) x ∈ degree b S (n + l) ∧ ∃ c : ℤ, 0 ≤ c ∧
      ⁅q, ⁅p, ((LieAlgebra.ad k _ q) ^ l) x⁆⁆ =
        - ((c : k) • U • ((LieAlgebra.ad k _ q) ^ l) x) := by
    induction l with
    | zero =>
      refine ⟨by simpa using hx, 0, le_rfl, ?_⟩
      rw [pow_zero, Module.End.one_apply, h, lie_zero, Int.cast_zero, zero_smul, neg_zero]
    | succ l ih =>
      obtain ⟨h1, c, hc, h2⟩ := ih
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
      refine ⟨?_, n + l + c, by omega, ?_⟩
      · have h3 := lie_mem_deg hq1 h1
        rwa [add_comm, add_assoc, ← Nat.cast_succ] at h3
      · rw [step h1 h2, lie_neg, lie_smul, lie_smul]
  obtain ⟨M, hM⟩ := exists_bound (S := S) b
  have down (l : ℕ) : ((LieAlgebra.ad k _ q) ^ l) x = 0 → x = 0 := by
    induction l with
    | zero => exact id
    | succ l ih =>
      intro h1
      obtain ⟨h2, c, hc, h3⟩ := key l
      have h4 := step h2 h3
      rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply] at h1
      rw [h1, lie_zero, eq_comm, neg_eq_zero, smul_eq_zero_iff_right
        (Int.cast_ne_zero.2 (by omega))] at h4
      exact ih (eq_zero_of_smul hU0 h4)
  exact down (M - n + 1).toNat (hM _ (by omega) _ (key _).1)

omit [CharZero k] in
/-- If only zero commutes with a family of elements of `𝔤`, the same holds in `S ⊗ 𝔤`. -/
theorem eq_zero_of_lie_family {κ : Type*} [Finite κ] {y : κ → 𝔤}
    (hy : ∀ x : 𝔤, (∀ j, ⁅x, y j⁆ = 0) → x = 0) {z : S ⊗[k] 𝔤}
    (hz : ∀ j, ⁅z, (1 : S) ⊗ₜ[k] y j⁆ = 0) : z = 0 := by
  classical
  have := Fintype.ofFinite κ
  let f : 𝔤 →ₗ[k] κ → 𝔤 :=
    LinearMap.pi fun j => (LieModule.toEnd k 𝔤 𝔤 : 𝔤 →ₗ[k] Module.End k 𝔤).flip (y j)
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x hx => hy x fun j => congrFun hx j)
  have key (z : S ⊗[k] 𝔤) :
      ∑ j, (r ∘ₗ LinearMap.single k _ j).lTensor S ⁅z, (1 : S) ⊗ₜ[k] y j⁆ = z := by
    induction z with
    | zero => simp only [zero_lie, map_zero, Finset.sum_const_zero]
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [add_lie, map_add, Finset.sum_add_distrib]
    | tmul s x =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, LinearMap.lTensor_tmul, ← tmul_sum]
      congr 1
      have h1 := LinearMap.congr_fun hr x
      rw [LinearMap.comp_apply, ← Finset.univ_sum_single (f x), map_sum] at h1
      exact h1
  rw [← key z]
  exact Finset.sum_eq_zero fun j _ => by rw [hz, map_zero]

omit [CharZero k] in
/-- A subalgebra generated in degree one lies in the positive degrees. -/
theorem mem_fil_of_mem_lieSpan {ρ : 𝔤} {s : Set 𝔤} (hs : s ⊆ deg k ρ 1) {x : 𝔤}
    (hx : x ∈ LieSubalgebra.lieSpan k 𝔤 s) : x ∈ fil k ρ 1 := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx => exact deg_le_fil le_rfl (hs hx)
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ _ hx
  | lie x y _ _ hx hy => exact fil_anti (by omega) (lie_mem_fil hx hy)

/-- An element of degree zero that commutes with the `f i` is zero. -/
theorem eq_zero_of_lie_height [LieAlgebra.HasTrivialRadical k 𝔤] (b : LieAlgebra.Basis ι H) {x : 𝔤}
    (h0 : ⁅height b, x⁆ = 0) (hf : ∀ i, ⁅x, b.f i⁆ = 0) : x = 0 := by
  have hx : x ∈ iSup ![H.toLieSubmodule, b.borelLower, b.borelUpper] := by
    rw [b.iSup_cartan_borelLower_borelUpper_eq_top]
    trivial
  obtain ⟨a, ha, l, hl, u, hu, rfl⟩ : ∃ᵉ (a ∈ H) (l ∈ LieSubalgebra.lieSpan k 𝔤 (Set.range b.f))
      (u ∈ LieSubalgebra.lieSpan k 𝔤 (Set.range b.e)), a + l + u = x := by
    simpa [LieSubmodule.mem_sup] using! hx
  clear hx
  have hu1 : u ∈ fil k (height b) 1 := mem_fil_of_mem_lieSpan (by
    rintro _ ⟨i, rfl⟩
    exact mem_deg.2 (by rw [lie_height_e, Int.cast_one, one_smul])) hu
  have hl1 : l ∈ fil k (-height b) 1 := mem_fil_of_mem_lieSpan (by
    rintro _ ⟨i, rfl⟩
    exact mem_deg.2 (by rw [neg_lie, lie_height_f, neg_neg, Int.cast_one, one_smul])) hl
  have hH (x : 𝔤) (hx : x ∈ H) : ⁅height b, x⁆ = 0 := by
    rw [← LieSubalgebra.mem_toSubmodule, b.coe_cartan_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact lie_height_h b i
    | zero => rw [lie_zero]
    | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    | smul c x _ hx => rw [lie_smul, hx, smul_zero]
  obtain ⟨N, hN⟩ : ∃ N : Submodule k 𝔤, N = ⨆ μ, ⨆ (_ : μ ≠ (0 : k)),
    (LieAlgebra.ad k 𝔤 (height b)).eigenspace μ := ⟨_, rfl⟩
  have hN0 : ∀ x ∈ N, ⁅height b, x⁆ = 0 → x = 0 := fun x hx h1 =>
    (Submodule.disjoint_def.1 ((LieAlgebra.ad k 𝔤 (height b)).eigenspaces_iSupIndep (0 : k))) x
      (Module.End.mem_eigenspace_iff.2 (h1.trans (zero_smul k x).symm)) (hN ▸ hx)
  have hNμ (μ : k) (hμ : μ ≠ 0) (x : 𝔤) (hx : ⁅height b, x⁆ = μ • x) : x ∈ N := by
    rw [hN]
    exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
      (Module.End.mem_eigenspace_iff.2 hx))
  have hlN : l ∈ N := fil_induction (fun x => x ∈ N) hl1 (fun n hn x hx =>
    hNμ (-n : k) (neg_ne_zero.2 (Int.cast_ne_zero.2 (by omega))) x (by
      rw [neg_smul, ← mem_deg.1 hx, neg_lie, neg_neg])) (zero_mem N) fun _ _ => add_mem
  have huN : u ∈ N := fil_induction (fun x => x ∈ N) hu1 (fun n hn x hx =>
    hNμ (n : k) (Int.cast_ne_zero.2 (by omega)) x (mem_deg.1 hx)) (zero_mem N) fun _ _ => add_mem
  have hlu : l + u = 0 := hN0 _ (add_mem hlN huN) (by
    rwa [add_assoc, lie_add, hH a ha, zero_add] at h0)
  rw [add_assoc, hlu, add_zero] at hf ⊢
  have hae (i : ι) : ⁅a, b.e i⁆ = 0 := by
    have h1 := b.baseSupp_apply_smul_f i ⟨a, ha⟩
    have h2 := b.baseSupp_apply_smul_e i ⟨a, ha⟩
    have h3 : ⁅(⟨a, ha⟩ : H), b.f i⁆ = 0 := hf i
    rw [h3, neg_zero, smul_eq_zero_iff_left (b.sl2 i).f_ne_zero] at h1
    rw [h1, zero_smul] at h2
    exact h2.symm
  have hay (y : 𝔤) : ⁅a, y⁆ = 0 := by
    have hy : y ∈ LieSubalgebra.lieSpan k 𝔤 (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top y
    induction hy using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hx
      · exact hae i
      · exact hf i
    | zero => rw [lie_zero]
    | add x y _ _ hx hy => rw [lie_add, hx, hy, add_zero]
    | smul c x _ hx => rw [lie_smul, hx, smul_zero]
    | lie x y _ _ hx hy => rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]
  have h1 : a ∈ LieAlgebra.center k 𝔤 := (LieModule.mem_maxTrivSubmodule ..).2 fun y => by
    rw [← lie_skew, hay, neg_zero]
  rwa [LieAlgebra.center_eq_bot] at h1

/-- **An element of degree at least zero that commutes with the `f i` is zero.** -/
theorem eq_zero_of_lie_f [FiniteDimensional k 𝔤] [LieAlgebra.HasTrivialRadical k 𝔤]
    (b : LieAlgebra.Basis ι H) {n : ℤ} (hn : 0 ≤ n) {x : S ⊗[k] 𝔤} (hx : x ∈ degree b S n)
    (h : ∀ i, ⁅x, (1 : S) ⊗ₜ[k] b.f i⁆ = 0) : x = 0 := by
  obtain rfl | hn := hn.eq_or_lt
  · refine eq_zero_of_lie_family (y := fun i : Option ι => i.elim (height b) b.f) (fun y hy => ?_)
      fun i => ?_
    · exact eq_zero_of_lie_height b (by rw [← lie_skew, neg_eq_zero]; exact hy none)
        fun i => hy (some i)
    · cases i with
      | none =>
        rw [mem_deg, Int.cast_zero, zero_smul] at hx
        rw [← lie_skew, neg_eq_zero]
        exact hx
      | some i => exact h i
  · refine eq_zero_of_sum_lie b (u := fun _ => 1) (fun _ s hs => by rwa [one_mul] at hs) hn hx ?_
    rw [sum_lie]
    exact Finset.sum_eq_zero fun i _ => by rw [← lie_skew, h, neg_zero]

/-- An element moves up in the filtration if its brackets with the `f i` do. -/
theorem mem_above_succ [FiniteDimensional k 𝔤] [LieAlgebra.HasTrivialRadical k 𝔤] {n : ℤ}
    (hn : 0 ≤ n) {x : S ⊗[k] 𝔤} (hx : x ∈ above b S n)
    (h : ∀ i, ⁅x, (1 : S) ⊗ₜ[k] b.f i⁆ ∈ above b S n) : x ∈ above b S (n + 1) := by
  obtain ⟨y, hy, hxy⟩ := exists_leading hx
  have h1 : y = 0 := eq_zero_of_lie_f b hn hy fun i => by
    refine eq_zero_of_mem (lie_mem_deg hy (tmul_f_mem 1 i)) ?_
    have h2 := sub_mem (h i) (fil_anti (by omega) (lie_mem_fil hxy (deg_le_fil le_rfl
      (tmul_f_mem 1 i))))
    rw [← sub_lie, sub_sub_cancel] at h2
    exact fil_anti (by omega) h2
  rwa [h1, sub_zero] at hxy

end ComplementaryLemmas.PrincipalFiltration
