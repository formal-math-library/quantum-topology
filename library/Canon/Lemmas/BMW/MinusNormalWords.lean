import Canon.Lemmas.BMW.MinusSpan
import Canon.Lemmas.BMW.BrauerIndependence
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Normal words span the algebra with the skein relation `g - g⁻¹ = z (e - 1)`

The normal form of `Canon.Lemmas.BMW.Spanning` is proved for families with the skein relation
`G + H = z (1 + E)`.  Over a ring with a unit `j` of square `-1` the elements `j g i`, `-j (g i)⁻¹`
and `-e i` of Goodman and Hauschild's algebra form such a family.  Over any commutative ring `R`
the ring `R[j]`, `j² = -1`, has an `R`-linear retraction onto `R`, so the normal words in `g i`,
`(g i)⁻¹`, `e i` span that algebra over `R` itself.

## Main results

* `BMWAlgebraB.exists_smul_normalWord`: the normal words of scaled sequences are scaled normal
  words.
* `BWMAlgebra.isFamily_tensor`: the scaled generators form a family after adjoining `j`.
* `BWMAlgebra.span_normalWord_eq_top`: the normal words span `BWMAlgebra R lam δ z n`.
-/

open scoped TensorProduct

namespace BMWAlgebraB

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The normal words of sequences scaled by units are scaled by units. -/
theorem exists_smul_normalWord (cg ch ce : kˣ) (G H E : ℕ → A) :
    ∀ (t : ℕ) (i : NormalIndex t), ∃ c : kˣ,
      normalWord (fun s => (cg : k) • G s) (fun s => (ch : k) • H s) (fun s => (ce : k) • E s)
        t i = (c : k) • normalWord G H E t i
  | 0, _ => ⟨1, by rw [normalWord_zero, normalWord_zero, Units.val_one, one_smul]⟩
  | t + 1, Sum.inl (l, u) => by
    obtain ⟨c, hc⟩ := exists_smul_normalWord cg ch ce G H E t u
    refine ⟨c * cg ^ (t + 1 - (l : ℕ)), ?_⟩
    rw [normalWord_inl, normalWord_inl, hc, descProd_smul, smul_mul_smul_comm, Units.val_mul,
      Units.val_pow_eq_pow_val]
  | t + 1, Sum.inr (l, v) => by
    obtain ⟨c, hc⟩ := exists_smul_normalWord cg ch ce G H E t v
    refine ⟨ch ^ (t - (l : ℕ)) * ce * c, ?_⟩
    rw [normalWord_inr, normalWord_inr, hc, ascProd_smul, smul_mul_smul_comm, smul_mul_smul_comm,
      Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]

end BMWAlgebraB

namespace BWMAlgebra

open BMWAlgebraB (IsFamily normalWord initialSub letter_mem_initialSub)

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) (n : ℕ)

/-- The crossing generators as a sequence: `g i` for `i < n - 1` and `1` otherwise. -/
noncomputable def gSeq (i : ℕ) : BWMAlgebra R lam δ z n :=
  if h : i < n - 1 then (g lam δ z ⟨i, h⟩ : BWMAlgebra R lam δ z n) else 1

/-- The inverse crossings as a sequence: `(g i)⁻¹` for `i < n - 1` and `1` otherwise. -/
noncomputable def gInvSeq (i : ℕ) : BWMAlgebra R lam δ z n :=
  if h : i < n - 1 then
    (((g lam δ z ⟨i, h⟩)⁻¹ : (BWMAlgebra R lam δ z n)ˣ) : BWMAlgebra R lam δ z n)
  else 1

/-- The generators `e i` as a sequence: `e i` for `i < n - 1` and `0` otherwise. -/
noncomputable def eSeq (i : ℕ) : BWMAlgebra R lam δ z n :=
  if h : i < n - 1 then e lam δ z ⟨i, h⟩ else 0

section Adjoined

variable {S : Type*} [CommRing S] [Algebra R S] (j : Sˣ)

/-- After adjoining a unit `j` of square `-1`, the elements `j ⊗ g i`, `-j ⊗ (g i)⁻¹` and
`-1 ⊗ e i` form a family for the relation `G + H = z' (1 + E)`. -/
theorem isFamily_tensor (hj : (j : S) * j = -1) :
    IsFamily (R := S) (A := S ⊗[R] BWMAlgebra R lam δ z n)
      (-j * Units.map (algebraMap R S : R →* S) lam) (-(j : S) * algebraMap R S z)
      (-algebraMap R S δ) (n - 1)
      (fun i => (j : S) ⊗ₜ[R] gSeq lam δ z n i)
      (fun i => (-(j : S)) ⊗ₜ[R] gInvSeq lam δ z n i)
      (fun i => (-1 : S) ⊗ₜ[R] eSeq lam δ z n i) := by
  have hr := relations lam δ z (n := n)
  have hd : ∀ {i k : ℕ}, k = i + 1 ∨ i = k + 1 → Nat.dist i k = 1 := fun h => by
    unfold Nat.dist; omega
  have hf : ∀ {i k : ℕ}, i + 2 ≤ k → 2 ≤ Nat.dist i k := fun h => by
    unfold Nat.dist; omega
  have hi' : (((-j * Units.map (algebraMap R S : R →* S) lam)⁻¹ : Sˣ) : S) =
      (j : S) * algebraMap R S (lam⁻¹ : Rˣ) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_mul, Units.val_neg, Units.coe_map]
    have : algebraMap R S lam * algebraMap R S (lam⁻¹ : Rˣ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [MonoidHom.coe_coe]
    linear_combination (-(algebraMap R S lam * algebraMap R S (lam⁻¹ : Rˣ))) * hj + this
  have hs : ∀ (c : S) (r : R) (x : BWMAlgebra R lam δ z n),
      c ⊗ₜ[R] (r • x) = (algebraMap R S r * c) ⊗ₜ[R] x := fun c r x => by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  refine
    { g_mul_h := fun i hi => ?_
      h_mul_g := fun i hi => ?_
      skein := fun i hi => ?_
      g_comm := fun i k h hk => ?_
      g_e_comm := fun i k h hk => ?_
      e_g_comm := fun i k h hk => ?_
      e_comm := fun i k h hk => ?_
      braid := fun i hi => ?_
      g_mul_e := fun i hi => ?_
      e_mul_g := fun i hi => ?_
      e_mul_e := fun i hi => ?_
      e_e_e := fun i k h hi hk => ?_
      g_g_e := fun i k h hi hk => ?_
      e_g_g := fun i k h hi hk => ?_
      e_g_e := fun i k h hi hk => ?_
      g_e_g := fun i k h hi hk => ?_
      g_e_e := fun i k h hi hk => ?_
      e_e_g := fun i k h hi hk => ?_ }
  all_goals simp only [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul', smul_eq_mul]
  · rw [gSeq, gInvSeq, dif_pos hi, dif_pos hi, Units.mul_inv, mul_neg, hj, neg_neg]
  · rw [gSeq, gInvSeq, dif_pos hi, dif_pos hi, Units.inv_mul, neg_mul, hj, neg_neg]
  · rw [gSeq, gInvSeq, eSeq, dif_pos hi, dif_pos hi, dif_pos hi, TensorProduct.neg_tmul,
      ← sub_eq_add_neg, ← TensorProduct.tmul_sub, hr.skein, hs, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
      mul_neg_one, TensorProduct.tmul_sub, neg_mul, neg_neg, TensorProduct.neg_tmul,
      mul_comm (j : S) (algebraMap R S z)]
    abel
  · rw [gSeq, gSeq, dif_pos (by omega), dif_pos hk]
    exact congrArg _ (hr.g_comm _ _ h)
  · rw [gSeq, eSeq, dif_pos (by omega), dif_pos hk, mul_comm (j : S)]
    exact congrArg _ (hr.g_e_comm _ _ (hf h))
  · rw [gSeq, eSeq, dif_pos (by omega), dif_pos hk, mul_comm (j : S)]
    exact congrArg _ (hr.g_e_comm _ _ (by rw [Nat.dist_comm]; exact hf h)).symm
  · rw [eSeq, eSeq, dif_pos (by omega), dif_pos hk]
    exact congrArg _ (hr.e_comm _ _ h)
  · rw [gSeq, gSeq, dif_pos (by omega), dif_pos hi]
    exact congrArg _ (hr.braid _ _ rfl)
  · rw [gSeq, eSeq, dif_pos hi, dif_pos hi, hr.g_mul_e, hs, hi']
    ring_nf
  · rw [gSeq, eSeq, dif_pos hi, dif_pos hi, hr.e_mul_g, hs, hi']
    ring_nf
  · rw [eSeq, dif_pos hi, hr.e_mul_e, hs]
    ring_nf
  · rw [eSeq, eSeq, dif_pos hi, dif_pos hk, hr.e_e_e _ _ (hd h)]
    ring_nf
  · rw [gSeq, gSeq, eSeq, eSeq, dif_pos hi, dif_pos hk, dif_pos hi, dif_pos hk,
      hr.g_g_e _ _ (hd h), hj]
  · rw [gSeq, gSeq, eSeq, eSeq, dif_pos hi, dif_pos hk, dif_pos hi, dif_pos hk,
      hr.e_g_g _ _ (hd h), mul_assoc, hj]
  · rw [gSeq, eSeq, dif_pos hk, dif_pos hi, hr.e_g_e _ _ (hd h), hs, Units.val_mul,
      Units.val_neg, Units.coe_map]
    simp only [MonoidHom.coe_coe]
    ring_nf
  · rw [gSeq, eSeq, gInvSeq, eSeq, dif_pos hk, dif_pos hi, dif_pos hi, dif_pos hk,
      g_mul_e_mul_g_of_dist lam δ z _ _ (hd h)]
    ring_nf
  · rw [gSeq, eSeq, gInvSeq, eSeq, dif_pos hk, dif_pos hi, dif_pos hi, dif_pos hk,
      g_mul_e_mul_e_of_dist lam δ z _ _ (hd h)]
    ring_nf
  · rw [gSeq, eSeq, gInvSeq, eSeq, dif_pos hk, dif_pos hi, dif_pos hi, dif_pos hk,
      e_mul_e_mul_g_of_dist lam δ z _ _ (hd h)]
    ring_nf

/-- After adjoining a unit `j` of square `-1`, every element of the algebra lies in the
subalgebra generated by the scaled letters. -/
theorem includeRight_mem_initialSub (hj : (j : S) * j = -1) (x : BWMAlgebra R lam δ z n) :
    (1 : S) ⊗ₜ[R] x ∈ initialSub S (fun i => (j : S) ⊗ₜ[R] gSeq lam δ z n i)
      (fun i => (-(j : S)) ⊗ₜ[R] gInvSeq lam δ z n i)
      (fun i => (-1 : S) ⊗ₜ[R] eSeq lam δ z n i) (n - 1) := by
  set U := initialSub S (fun i => (j : S) ⊗ₜ[R] gSeq lam δ z n i)
      (fun i => (-(j : S)) ⊗ₜ[R] gInvSeq lam δ z n i)
      (fun i => (-1 : S) ⊗ₜ[R] eSeq lam δ z n i) (n - 1)
  have key : ∀ (c : S) (y : S ⊗[R] BWMAlgebra R lam δ z n), y ∈ U → c • y ∈ U :=
    fun c y hy => U.smul_mem hy c
  induction x using induction lam δ z with
  | halg r =>
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← algebraMap_smul S r
      ((1 : S) ⊗ₜ[R] (1 : BWMAlgebra R lam δ z n))]
    exact key _ _ (by rw [← Algebra.TensorProduct.one_def]; exact one_mem U)
  | hg i =>
    have h := key (-(j : S)) ((j : S) ⊗ₜ[R] gSeq lam δ z n i)
      (letter_mem_initialSub i.isLt (Or.inl rfl))
    rwa [TensorProduct.smul_tmul', smul_eq_mul, neg_mul, hj, neg_neg, gSeq, dif_pos i.isLt] at h
  | hginv i =>
    have h := key (j : S) ((-(j : S)) ⊗ₜ[R] gInvSeq lam δ z n i)
      (letter_mem_initialSub i.isLt (Or.inr (Or.inl rfl)))
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_neg, hj, neg_neg, gInvSeq,
      dif_pos i.isLt] at h
  | he i =>
    have h := key (-1 : S) ((-1 : S) ⊗ₜ[R] eSeq lam δ z n i)
      (letter_mem_initialSub i.isLt (Or.inr (Or.inr rfl)))
    rwa [TensorProduct.smul_tmul', smul_eq_mul, neg_mul_neg, one_mul, eSeq, dif_pos i.isLt] at h
  | hadd x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
  | hmul x y hx hy =>
    rw [← one_mul (1 : S), ← Algebra.TensorProduct.tmul_mul_tmul]
    exact mul_mem hx hy

end Adjoined

/-- If `R` is a direct summand of a ring `S` with a unit of square `-1`, the normal words in
the generators span Goodman and Hauschild's algebra over `R`. -/
theorem span_normalWord_eq_top_of_retraction {S : Type*} [CommRing S] [Algebra R S] (j : Sˣ)
    (hj : (j : S) * j = -1) (π : S →ₗ[R] R) (hπ : π 1 = 1) :
    Submodule.span R (Set.range (normalWord (gSeq lam δ z n) (gInvSeq lam δ z n)
      (eSeq lam δ z n) (n - 1))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  set W := Submodule.span R (Set.range (normalWord (gSeq lam δ z n) (gInvSeq lam δ z n)
    (eSeq lam δ z n) (n - 1)))
  let ρ : S ⊗[R] BWMAlgebra R lam δ z n →ₗ[R] BWMAlgebra R lam δ z n :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ LinearMap.rTensor _ π
  have hρ : ∀ (c : S) (y : BWMAlgebra R lam δ z n), ρ (c ⊗ₜ y) = π c • y := fun c y => by
    simp [ρ]
  have hmem := (isFamily_tensor lam δ z n j hj).mem_span_normalWord (n - 1) le_rfl _
    (includeRight_mem_initialSub lam δ z n j hj x)
  suffices H : ∀ c : S, ρ (c • ((1 : S) ⊗ₜ[R] x)) ∈ W by
    have h1 := H 1
    rwa [one_smul, hρ, hπ, one_smul] at h1
  have hG : ∀ (d : S) (G : ℕ → BWMAlgebra R lam δ z n), (fun s => d ⊗ₜ[R] G s) =
      fun s => d • (Algebra.TensorProduct.includeRight (R := R) (A := S) (G s)) := fun d G => by
    funext s
    rw [Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  generalize (1 : S) ⊗ₜ[R] x = X at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro c
    rw [hG, hG, hG]
    obtain ⟨u, hu⟩ := BMWAlgebraB.exists_smul_normalWord j (-j) (-1)
      (fun s => Algebra.TensorProduct.includeRight (R := R) (A := S) (gSeq lam δ z n s))
      (fun s => Algebra.TensorProduct.includeRight (R := R) (A := S) (gInvSeq lam δ z n s))
      (fun s => Algebra.TensorProduct.includeRight (R := R) (A := S) (eSeq lam δ z n s))
      (n - 1) i
    simp only [Units.val_neg, Units.val_one] at hu
    rw [hu, ← BMWAlgebraB.map_normalWord, Algebra.TensorProduct.includeRight_apply,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', hρ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | zero => intro c; rw [smul_zero, map_zero]; exact zero_mem _
  | add y y' _ _ hy hy' => intro c; rw [smul_add, map_add]; exact add_mem (hy c) (hy' c)
  | smul d y _ hy => intro c; rw [smul_smul]; exact hy _

/-- Over every commutative ring, for every unit `lam` and all `δ`, `z`, the normal words in the
generators span Goodman and Hauschild's algebra. -/
theorem span_normalWord_eq_top :
    Submodule.span R (Set.range (normalWord (gSeq lam δ z n) (gInvSeq lam δ z n)
      (eSeq lam δ z n) (n - 1))) = ⊤ := by
  refine span_normalWord_eq_top_of_retraction lam δ z n
    (⟨⟨0, 1⟩, ⟨0, -1⟩, QuadraticAlgebra.ext ?_ ?_, QuadraticAlgebra.ext ?_ ?_⟩ :
      (QuadraticAlgebra R (-1) 0)ˣ)
    (QuadraticAlgebra.ext ?_ ?_) (QuadraticAlgebra.reₗ (-1 : R) 0) ?_
  all_goals simp [QuadraticAlgebra.reₗ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

end BWMAlgebra

namespace BWMAlgebra

open BMWAlgebraB (initialSub letter_mem_initialSub)

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The corner at the last cup over a cap: for every element `y` of the algebra on `m + 2`
strands, `e * y * e` is the product of `e` and the image of an element of the algebra on `m`
strands. -/
theorem exists_eLast_mul_mul_eLast (m : ℕ) (y : BWMAlgebra R lam δ z (m + 2)) :
    ∃ c : BWMAlgebra R lam δ z m, eLast lam δ z m * y * eLast lam δ z m =
      incl lam δ z (Nat.le_add_right m 2) c * eLast lam δ z m := by
  let j : (QuadraticAlgebra R (-1) 0)ˣ :=
    ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one],
      by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]⟩
  have hj : (j : QuadraticAlgebra R (-1) 0) * j = -1 := by
    ext <;> simp [j, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have hF := isFamily_tensor (S := QuadraticAlgebra R (-1) 0) lam δ z (m + 2) j hj
  obtain ⟨c', hc', he⟩ := hF.e_mul_mul_e (t := m) (Nat.lt_succ_self m)
    (includeRight_mem_initialSub lam δ z (m + 2) j hj y)
  let Φ := Algebra.TensorProduct.map (AlgHom.id (QuadraticAlgebra R (-1) 0)
    (QuadraticAlgebra R (-1) 0)) (incl lam δ z (Nat.le_add_right m 2))
  have hle : initialSub (QuadraticAlgebra R (-1) 0)
      (fun i => (j : QuadraticAlgebra R (-1) 0) ⊗ₜ[R] gSeq lam δ z (m + 2) i)
      (fun i => (-(j : QuadraticAlgebra R (-1) 0)) ⊗ₜ[R] gInvSeq lam δ z (m + 2) i)
      (fun i => (-1 : QuadraticAlgebra R (-1) 0) ⊗ₜ[R] eSeq lam δ z (m + 2) i) (m - 1) ≤
        Φ.range := by
    refine Algebra.adjoin_le ?_
    rintro x ⟨i, hi, rfl | rfl | rfl⟩
    · exact ⟨(j : QuadraticAlgebra R (-1) 0) ⊗ₜ (g lam δ z (n := m) ⟨i, hi⟩ :
        BWMAlgebra R lam δ z m), by simp [Φ, gSeq, show i < m + 1 by omega]⟩
    · exact ⟨(-(j : QuadraticAlgebra R (-1) 0)) ⊗ₜ
        (((g lam δ z (n := m) ⟨i, hi⟩)⁻¹ : (BWMAlgebra R lam δ z m)ˣ) : BWMAlgebra R lam δ z m),
        by simp [Φ, gInvSeq, show i < m + 1 by omega]⟩
    · exact ⟨(-1 : QuadraticAlgebra R (-1) 0) ⊗ₜ e lam δ z (n := m) ⟨i, hi⟩,
        by simp [Φ, eSeq, show i < m + 1 by omega]⟩
  obtain ⟨X, rfl⟩ := hle hc'
  let re := QuadraticAlgebra.reₗ (-1 : R) 0
  refine ⟨TensorProduct.lid R _ (LinearMap.rTensor _ re (-X)), ?_⟩
  have h2 := congrArg (fun w => TensorProduct.lid R _ (LinearMap.rTensor _ re w)) he
  have hρ : ∀ Y, TensorProduct.lid R _ (LinearMap.rTensor _ re
      (Φ Y * ((-1 : QuadraticAlgebra R (-1) 0) ⊗ₜ[R] eLast lam δ z m))) =
      -(incl lam δ z (Nat.le_add_right m 2) (TensorProduct.lid R _ (LinearMap.rTensor _ re Y)) *
        eLast lam δ z m) := fun Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul c w =>
      simp [Φ, re, QuadraticAlgebra.reₗ, Algebra.TensorProduct.tmul_mul_tmul]
    | add Y Y' hY hY' => simp only [map_add, add_mul, hY, hY', neg_add]
  have hlast : eSeq lam δ z (m + 2) m = eLast lam δ z m := by
    rw [eSeq, dif_pos (by omega)]; rfl
  simp only [hlast, RingHom.coe_coe, AlgHom.toRingHom_eq_coe] at h2
  rw [hρ, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul] at h2
  simpa [re, QuadraticAlgebra.reₗ, QuadraticAlgebra.re_one] using h2

end BWMAlgebra
