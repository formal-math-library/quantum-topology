import Canon.Lemmas.DerivedGeometry.EtaleLift.KoszulOperators
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Koszul complexes with invertible Jacobian

Let `T = R[X₁, …, Xₙ]/(f₁, …, fₙ)` be flat over `R` with invertible Jacobian determinant.  Then the
Koszul complex of `f` on `R[X₁, …, Xₙ]` resolves `T`, for every commutative ring `R`.  After the
faithful base change to `T` there is a rational point, near which `f` is a linear change of the
coordinates, and the homology, being a `T`-module, is a retract of its base change.

## Main results

* `koszulFamily`: the Koszul operators on families indexed by finite sets.
* `koszul_exact_of_isUnit_jacobian`: exactness of the Koszul complex.
-/

open TensorProduct MvPolynomial

namespace DerivedGeometry

section Family

variable (S : Type*) [CommRing S] {n : ℕ}

/-- The sign of moving `i` to its place in `s`. -/
def koszulSign (i : Fin n) (s : Finset (Fin n)) : S :=
  (-1) ^ (s.filter (· < i)).card

theorem koszulSign_mul_self (i : Fin n) (s : Finset (Fin n)) :
    koszulSign S i s * koszulSign S i s = 1 := by
  rw [koszulSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

theorem koszulSign_insert {a i : Fin n} {s : Finset (Fin n)} (ha : a ∉ s) :
    koszulSign S i (insert a s) = if a < i then -koszulSign S i s else koszulSign S i s := by
  unfold koszulSign
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha]), pow_succ, mul_neg_one]
  · rfl

theorem koszulSign_insert_self (i : Fin n) (s : Finset (Fin n)) :
    koszulSign S i (insert i s) = koszulSign S i s := by
  simp [koszulSign, Finset.filter_insert]

variable (N : Type*) [AddCommGroup N] [Module S N]

/-- The contraction by the `i`th basis vector on families indexed by finite sets. -/
def familyContract (i : Fin n) : Module.End S (Finset (Fin n) → N) where
  toFun η s := if i ∈ s then 0 else koszulSign S i s • η (insert i s)
  map_add' η η' := by ext s; dsimp; split_ifs <;> simp [smul_add]
  map_smul' r η := by ext s; dsimp; split_ifs <;> simp [smul_comm r]

/-- The wedge with the `i`th basis vector on families indexed by finite sets. -/
def familyWedge (i : Fin n) : Module.End S (Finset (Fin n) → N) where
  toFun η s := if i ∈ s then koszulSign S i s • η (s.erase i) else 0
  map_add' η η' := by ext s; dsimp; split_ifs <;> simp [smul_add]
  map_smul' r η := by ext s; dsimp; split_ifs <;> simp [smul_comm r]

theorem familyContract_apply (i : Fin n) (η : Finset (Fin n) → N) (s : Finset (Fin n)) :
    familyContract S N i η s = if i ∈ s then 0 else koszulSign S i s • η (insert i s) :=
  rfl

theorem familyWedge_apply (i : Fin n) (η : Finset (Fin n) → N) (s : Finset (Fin n)) :
    familyWedge S N i η s = if i ∈ s then koszulSign S i s • η (s.erase i) else 0 :=
  rfl

variable (n) in
/-- The Koszul operators on families indexed by finite sets: the exterior algebra on `n`
generators with coefficients in `N`. -/
def koszulFamily : KoszulOperators (Finset (Fin n) → N) n (1 : S) where
  c := familyContract S N
  w := familyWedge S N
  c_self i η := by
    ext s
    simp only [familyContract_apply, Finset.mem_insert, true_or, if_true, smul_zero, ite_self,
      Pi.zero_apply]
  c_c i j η := by
    ext s
    by_cases hij : i = j
    · subst hij
      simp [familyContract_apply]
    simp only [Pi.add_apply, familyContract_apply, Pi.zero_apply, Finset.mem_insert,
      Ne.symm hij, hij, false_or]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [hi, hj, if_true, if_false,
      smul_zero, add_zero]
    rw [smul_smul, smul_smul, koszulSign_insert S hi, koszulSign_insert S hj, Finset.insert_comm,
      ← add_smul]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), mul_neg, mul_comm, neg_add_cancel, zero_smul]
    · rw [if_neg (not_lt.2 h.le), if_pos h, mul_neg, mul_comm, add_neg_cancel, zero_smul]
  c_w i j η := by
    ext s
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, familyContract_apply, familyWedge_apply, if_true, one_smul,
        Finset.mem_insert, true_or]
      by_cases hi : i ∈ s
      · simp only [hi, if_true, if_false, Finset.notMem_erase, zero_add, Finset.insert_erase hi]
        rw [smul_smul]
        conv_lhs => arg 1; arg 2; rw [show koszulSign S i (s.erase i) = koszulSign S i s by
          conv_rhs => rw [← Finset.insert_erase hi, koszulSign_insert_self]]
        rw [koszulSign_mul_self, one_smul]
      · simp only [hi, if_false, add_zero, Finset.erase_insert hi, smul_smul,
          koszulSign_insert_self, koszulSign_mul_self, one_smul]
    rw [if_neg hij]
    simp only [Pi.add_apply, familyContract_apply, familyWedge_apply, Pi.zero_apply,
      Finset.mem_insert, Ne.symm hij, false_or, Finset.mem_erase, ne_eq, hij, not_false_eq_true,
      true_and]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp only [hi, hj, if_true, if_false,
      smul_zero, add_zero]
    obtain ⟨t, htj, rfl⟩ : ∃ t, j ∉ t ∧ s = insert j t :=
      ⟨s.erase j, Finset.notMem_erase _ _, (Finset.insert_erase hj).symm⟩
    have hit : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
    rw [Finset.erase_insert_of_ne hij, Finset.erase_insert htj, smul_smul, smul_smul,
      Finset.insert_comm, koszulSign_insert_self, koszulSign_insert S htj,
      koszulSign_insert S hit, koszulSign_insert_self, ← add_smul]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_neg (not_lt.2 h.le), if_pos h, mul_neg, mul_comm, neg_add_cancel, zero_smul]
    · rw [if_pos h, if_neg (not_lt.2 h.le), neg_mul, mul_comm, neg_add_cancel, zero_smul]

/-- The Koszul differential of a family of elements. -/
def koszulDifferential {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    Module.End R (Finset (Fin n) → R) :=
  (koszulFamily R n R).d f n

/-- A family killed by all contractions is supported at the empty set. -/
theorem eq_single_empty {η : Finset (Fin n) → N} (h : ∀ i, familyContract S N i η = 0) :
    η = Pi.single ∅ (η ∅) := by
  ext s
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · rw [Pi.single_eq_same]
  rw [Pi.single_eq_of_ne (Finset.ne_empty_of_mem hi)]
  have h' := congrFun (h i) (s.erase i)
  rw [familyContract_apply, if_neg (Finset.notMem_erase _ _), Finset.insert_erase hi] at h'
  have := congrArg (koszulSign S i (s.erase i) • ·) h'
  simpa only [smul_smul, koszulSign_mul_self, one_smul, Pi.zero_apply, smul_zero] using this

end Family

section Regular

variable {S : Type*} [CommRing S] {ι : Type*} [Finite ι]

/-- A family lies in an ideal times the free module exactly when its values lie in the ideal. -/
theorem mem_ideal_smul_top_pi (I : Ideal S) (η : ι → S) :
    η ∈ I • (⊤ : Submodule S (ι → S)) ↔ ∀ s, η s ∈ I := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h s => ?_, fun h => ?_⟩
  · induction h using Submodule.smul_induction_on' with
    | smul r hr y _ => exact I.mul_mem_right _ hr
    | add u v _ _ hu hv => exact add_mem hu hv
  · rw [show η = ∑ s, η s • Pi.single s (1 : S) by ext t; simp [Pi.single_apply]]
    exact sum_mem fun s _ => Submodule.smul_mem_smul (h s) trivial

/-- The variables are a weakly regular sequence. -/
theorem mem_span_X_of_X_mul {T : Type*} [CommRing T] {n : ℕ} (i : Fin n)
    {p : MvPolynomial (Fin n) T}
    (h : X i * p ∈ Ideal.span (X '' {j : Fin n | j.val < i.val})) :
    p ∈ Ideal.span (X '' {j : Fin n | j.val < i.val}) := by
  rw [MvPolynomial.mem_ideal_span_X_image] at h ⊢
  intro m hm
  obtain ⟨j, hj, hj'⟩ := h (Finsupp.single i 1 + m) (by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hm)
  refine ⟨j, hj, ?_⟩
  have : i ≠ j := fun e => by subst e; exact lt_irrefl _ (show (i : ℕ) < i from hj)
  simpa [Finsupp.single_eq_of_ne this.symm] using hj'

/-- The automorphism moving the origin to the point `s`. -/
noncomputable def translate {T : Type*} [CommRing T] {n : ℕ} (s : Fin n → T) :
    MvPolynomial (Fin n) T →ₐ[T] MvPolynomial (Fin n) T :=
  aeval fun j => X j + C (s j)

/-- The coordinates at a point are a weakly regular sequence. -/
theorem mem_span_sub_of_sub_mul {T : Type*} [CommRing T] {n : ℕ} (s : Fin n → T) (i : Fin n)
    {p : MvPolynomial (Fin n) T}
    (h : (X i - C (s i)) * p ∈
      Ideal.span ((fun j => X j - C (s j)) '' {j : Fin n | j.val < i.val})) :
    p ∈ Ideal.span ((fun j => X j - C (s j)) '' {j : Fin n | j.val < i.val}) := by
  have h₁ : ∀ j, translate s (X j - C (s j)) = X j := fun j => by simp [translate]
  have h₂ : ∀ j, translate (-s) (X j) = X j - C (s j) := fun j => by
    simp [translate, sub_eq_add_neg]
  have h₃ : (translate (-s)).comp (translate s) = AlgHom.id T _ :=
    MvPolynomial.algHom_ext fun j => by simp [translate]
  have hq := Ideal.mem_map_of_mem (translate s) h
  rw [Ideal.map_span, ← Set.image_comp, map_mul, h₁] at hq
  simp only [Function.comp_def, h₁] at hq
  have hp := Ideal.mem_map_of_mem (translate (-s)) (mem_span_X_of_X_mul i hq)
  rw [Ideal.map_span, ← Set.image_comp] at hp
  simp only [Function.comp_def, h₂] at hp
  rwa [← AlgHom.comp_apply, h₃, AlgHom.id_apply] at hp

end Regular

section Koszul

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Every boundary of the vacuum: an element of the ideal, at the empty set, is a boundary. -/
theorem single_mem_range_d (f : Fin n → R) {u : R} (hu : u ∈ Ideal.span (Set.range f)) :
    (Pi.single ∅ u : Finset (Fin n) → R) ∈ LinearMap.range (koszulDifferential f) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨(koszulFamily R n R).w i (Pi.single ∅ 1), ?_⟩
    have h := (koszulFamily R n R).d_w_of_lt f (m := n) i.2 (Pi.single ∅ (1 : R))
    rw [(koszulFamily R n R).d_eq_zero f (v := Pi.single ∅ 1) (fun j _ => ?_), map_zero, add_zero,
      mul_one] at h
    · rw [koszulDifferential, h, ← Pi.single_smul, smul_eq_mul, mul_one]
    · ext t
      show familyContract R R j _ t = 0
      rw [familyContract_apply]
      split_ifs
      · rfl
      · rw [Pi.single_eq_of_ne (Finset.insert_ne_empty _ _), smul_zero]
  | zero => simp
  | add u v _ _ hu hv => rw [Pi.single_add]; exact add_mem hu hv
  | smul a u _ hu => rw [Pi.single_smul]; exact Submodule.smul_mem _ a hu

/-- The components of a boundary lie in the ideal. -/
theorem d_apply_mem (f : Fin n → R) (η : Finset (Fin n) → R) (s : Finset (Fin n)) :
    koszulDifferential f η s ∈ Ideal.span (Set.range f) := by
  rw [koszulDifferential, KoszulOperators.d_apply, Finset.sum_apply]
  exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The differential squares to zero. -/
theorem KoszulOperators.d_d {S E : Type*} [CommRing S] [AddCommGroup E] [Module S E] {D : S}
    (K : KoszulOperators E n D) (x : Fin n → S) (m : ℕ) (v : E) :
    K.d x m (K.d x m v) = 0 := by
  simp only [d_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun a _ => (a.2, a.1)) (fun a _ => ?_) (fun a _ ha he => ha ?_)
    (fun a ha => ?_) (fun a _ => rfl)
  · rw [mul_comm (x a.2), ← smul_add, K.c_c, smul_zero]
  · obtain ⟨a, b⟩ := a
    obtain rfl : b = a := congrArg Prod.fst he
    rw [K.c_self, smul_zero]
  · rw [Finset.mem_product] at ha ⊢
    exact ⟨ha.2, ha.1⟩

/-- A polynomial vanishing at a point is a combination of the coordinates there. -/
theorem exists_eq_sum_mul_sub (s : Fin n → R) (p : MvPolynomial (Fin n) R) :
    ∃ q : Fin n → MvPolynomial (Fin n) R, p - C (eval s p) = ∑ j, q j * (X j - C (s j)) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← ha, ← hb]
    ring
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨fun j => X i * a j + (Pi.single i (C (eval s p)) : Fin n → MvPolynomial (Fin n) R) j, ?_⟩
    simp only [map_mul, eval_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← ha]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]) (by simp),
      Pi.single_eq_same]
    ring

/-- At a rational point of the zero set, cycles of the Koszul complex become boundaries after
multiplication by a polynomial whose value there is a power of the Jacobian determinant. -/
theorem exists_pow_det_smul_mem_range (f : Fin n → MvPolynomial (Fin n) R) (s : Fin n → R)
    (hs : ∀ i, eval s (f i) = 0) (η : Finset (Fin n) → MvPolynomial (Fin n) R)
    (hη : koszulDifferential f η = 0) (hη₀ : η ∅ ∈ Ideal.span (Set.range f)) :
    ∃ (g : MvPolynomial (Fin n) R) (e : ℕ),
      eval s g = (Matrix.of fun i j => eval s (pderiv j (f i))).det ^ e ∧
        g • η ∈ LinearMap.range (koszulDifferential f) := by
  choose P hP using fun i => exists_eq_sum_mul_sub s (f i)
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of P
  set y : Fin n → MvPolynomial (Fin n) R := fun j => X j - C (s j)
  set K := koszulFamily (MvPolynomial (Fin n) R) n (MvPolynomial (Fin n) R)
  have hf : (fun i => ∑ j, M i j * y j) = f := funext fun i => by
    have := hP i
    rw [hs, C_0, sub_zero] at this
    exact this.symm
  have hdet : eval s M.det = (Matrix.of fun i j => eval s (pderiv j (f i))).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    have : pderiv j (f i) = pderiv j (∑ l, M i l * y l) := by rw [← congrFun hf i]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, this, map_sum,
      Derivation.leibniz, map_add, map_sub, y, map_mul, smul_eq_mul, eval_X, eval_C, sub_self,
      zero_mul, add_zero, pderiv_C, sub_zero]
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [pderiv_X_of_ne hl]) (by simp)]
    simp
  obtain ⟨e, ξ, v, -, hv, he⟩ := (K.changeVariables M).exists_pow_smul_eq y
    (fun i v hv => by
      rw [mem_ideal_smul_top_pi] at hv ⊢
      exact fun t => mem_span_sub_of_sub_mul s i (hv t))
    n le_rfl η (fun i hi => absurd i.2 (not_lt.2 hi))
    (by rw [K.d_changeVariables, hf]; exact hη)
  rw [K.d_changeVariables, hf] at he
  refine ⟨M.det ^ (e + 1), e + 1, by rw [map_pow, hdet], ?_⟩
  have hvac : M.det • v = Pi.single ∅ ((M.det • v) ∅) :=
    eq_single_empty _ _ fun i => by rw [map_smul]; exact K.det_smul_c_eq_zero M hv i
  have hu : (M.det • v) ∅ ∈ Ideal.span (Set.range f) := by
    have : v ∅ = M.det ^ e * η ∅ - K.d f n ξ ∅ := by
      rw [eq_sub_iff_add_eq, add_comm]; exact (congrFun he ∅).symm
    rw [Pi.smul_apply, smul_eq_mul, this]
    exact Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ hη₀) (d_apply_mem f ξ ∅))
  rw [pow_succ', mul_smul, he, smul_add, ← map_smul, hvac]
  exact add_mem (LinearMap.mem_range_self _ _) (single_mem_range_d f hu)

end Koszul

section BaseChange

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] {n : ℕ}

/-- Families over `T` are the base change of families over `R`. -/
noncomputable def familyBaseChange (n : ℕ) :
    T ⊗[R] (Finset (Fin n) → MvPolynomial (Fin n) R) ≃ₗ[R]
      (Finset (Fin n) → MvPolynomial (Fin n) T) :=
  piRight R R T (fun _ : Finset (Fin n) => MvPolynomial (Fin n) R) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ =>
      ((algebraTensorAlgEquiv R T).restrictScalars R).toLinearEquiv

theorem familyBaseChange_tmul (t : T) (η : Finset (Fin n) → MvPolynomial (Fin n) R) :
    familyBaseChange n (t ⊗ₜ[R] η) =
      (C t : MvPolynomial (Fin n) T) • fun s => MvPolynomial.map (algebraMap R T) (η s) := by
  ext1 s
  simp [familyBaseChange, smul_eq_C_mul]

/-- The Koszul differential commutes with the change of coefficients. -/
theorem d_map (f : Fin n → MvPolynomial (Fin n) R)
    (η : Finset (Fin n) → MvPolynomial (Fin n) R) :
    koszulDifferential (fun i => MvPolynomial.map (algebraMap R T) (f i))
        (fun s => MvPolynomial.map (algebraMap R T) (η s)) =
      fun s => MvPolynomial.map (algebraMap R T) (koszulDifferential f η s) := by
  ext1 s
  simp only [koszulDifferential, KoszulOperators.d_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
    map_mul, koszulFamily, familyContract_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [koszulSign]

/-- **Exactness of the Koszul complex of a presentation with invertible Jacobian.** If
`T = R[X]/(f)` is flat over `R` and the Jacobian determinant of `f` is a unit of `T`, every cycle
of the Koszul complex of `f` whose component in degree zero lies in `(f)` is a boundary. -/
theorem koszul_exact_of_isUnit_jacobian [Module.Flat R T] (f : Fin n → MvPolynomial (Fin n) R)
    (φ : MvPolynomial (Fin n) R →ₐ[R] T) (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span (Set.range f))
    (hjac : IsUnit (Matrix.of fun i j => φ (pderiv j (f i))).det)
    (η : Finset (Fin n) → MvPolynomial (Fin n) R) (hη : koszulDifferential f η = 0)
    (hη₀ : η ∅ ∈ Ideal.span (Set.range f)) :
    η ∈ LinearMap.range (koszulDifferential f) := by
  set K := koszulFamily (MvPolynomial (Fin n) R) n (MvPolynomial (Fin n) R)
  set m := MvPolynomial.map (σ := Fin n) (algebraMap R T)
  set d := koszulDifferential f
  set Z : Submodule (MvPolynomial (Fin n) R) (Finset (Fin n) → MvPolynomial (Fin n) R) :=
    LinearMap.ker d ⊓ Submodule.comap
      (LinearMap.proj (R := MvPolynomial (Fin n) R)
        (φ := fun _ : Finset (Fin n) => MvPolynomial (Fin n) R) ∅) (Ideal.span (Set.range f))
  set B : Submodule (MvPolynomial (Fin n) R) Z := (LinearMap.range d).comap Z.subtype
  -- The point and the equations over `T`.
  set s : Fin n → T := fun j => φ (X j)
  have heval : ∀ p, eval s (m p) = φ p := fun p => by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact congrArg (fun ψ : MvPolynomial (Fin n) R →ₐ[R] T => ψ p)
      (MvPolynomial.aeval_unique φ).symm
  have hd' : ∀ ξ, koszulDifferential (fun i => m (f i)) (fun t => m (ξ t)) = fun t => m (d ξ t) :=
    d_map f
  -- Boundaries over `T` of a cycle over `R`.
  obtain ⟨g, e, hg, ξ', hξ'⟩ := exists_pow_det_smul_mem_range (fun i => m (f i)) s
    (fun i => by
      rw [heval]
      exact RingHom.mem_ker.1 (hker ▸ Ideal.subset_span ⟨i, rfl⟩))
    (fun t => m (η t)) (by rw [hd', hη]; ext1; simp) (by
      have := Ideal.mem_map_of_mem m hη₀
      rwa [Ideal.map_span, ← Set.range_comp] at this)
  -- The action of `T` on homology.
  have hann : ∀ a ∈ RingHom.ker φ, ∀ h : Z ⧸ B, a • h = 0 := by
    rw [hker]
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      refine fun h => Quotient.inductionOn' h fun z => ?_
      refine (Submodule.Quotient.mk_eq_zero B).2 ⟨K.w i z.1, ?_⟩
      have := K.d_w_of_lt f (m := n) i.2 z.1
      rw [show K.d f n z.1 = 0 from z.2.1, map_zero, add_zero, mul_one] at this
      exact this
    | zero => exact fun h => zero_smul _ h
    | add a b _ _ iha ihb => exact fun h => by rw [add_smul, iha, ihb, add_zero]
    | smul c a _ iha => exact fun h => by rw [smul_eq_mul, mul_smul, iha, smul_zero]
  let σ : T → MvPolynomial (Fin n) R := Function.surjInv hφ
  have hσ : ∀ t p, φ p = t → ∀ h : Z ⧸ B, σ t • h = p • h := fun t p hp h => by
    rw [← sub_eq_zero, ← sub_smul]
    exact hann _ (by rw [RingHom.mem_ker, map_sub, hp, Function.surjInv_eq hφ, sub_self]) h
  let act : T →ₗ[R] Z →ₗ[R] Z ⧸ B :=
    LinearMap.mk₂ R (fun t z => σ t • Submodule.Quotient.mk z)
      (fun t t' z => by
        rw [hσ (t + t') (σ t + σ t') (by simp [map_add, σ, Function.surjInv_eq hφ]), add_smul])
      (fun r t z => by
        rw [hσ (r • t) (r • σ t) (by simp [σ, Function.surjInv_eq hφ]), smul_assoc])
      (fun t z z' => by rw [Submodule.Quotient.mk_add, smul_add])
      (fun r t z => by rw [Submodule.Quotient.mk_smul, smul_comm])
  let Φ : T ⊗[R] Z →ₗ[R] Z ⧸ B := TensorProduct.lift act
  let incl : Z →ₗ[R] _ := Z.subtype.restrictScalars R
  let dZ : (Finset (Fin n) → MvPolynomial (Fin n) R) →ₗ[R] Z :=
    (LinearMap.codRestrict Z d fun ξ => ⟨K.d_d f n ξ, d_apply_mem f ξ ∅⟩).restrictScalars R
  let z : Z := ⟨η, hη, hη₀⟩
  let L : T ⊗[R] MvPolynomial (Fin n) R →ₗ[R] T ⊗[R] Z :=
    LinearMap.lTensor T ((LinearMap.toSpanSingleton _ Z z).restrictScalars R)
  -- `g` times the cycle, in the tensor product.
  have hL : ∀ u, familyBaseChange n (incl.lTensor T (L u)) =
      algebraTensorAlgEquiv R T u • fun t => m (η t) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv, add_smul]
    | tmul t p =>
      simp only [L, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, familyBaseChange_tmul, algebraTensorAlgEquiv_tmul]
      ext1 t'
      simp [incl, z, m, smul_eq_C_mul, mul_assoc]
  have hdcomm : ∀ x, familyBaseChange n (incl.lTensor T (dZ.lTensor T x)) =
      koszulDifferential (fun i => m (f i)) (familyBaseChange n x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul t ξ =>
      simp only [LinearMap.lTensor_tmul, familyBaseChange_tmul, map_smul]
      rw [show (fun s => MvPolynomial.map (algebraMap R T) (ξ s)) = fun s => m (ξ s) from rfl, hd']
      rfl
  have hinj : Function.Injective (incl.lTensor T) :=
    Module.Flat.lTensor_preserves_injective_linearMap incl Subtype.val_injective
  have hζ : L ((algebraTensorAlgEquiv R T).symm g) =
      dZ.lTensor T ((familyBaseChange n).symm ξ') := by
    refine hinj ((familyBaseChange n).injective ?_)
    rw [hL, hdcomm, LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, hξ']
  have hΦd : ∀ x, Φ (dZ.lTensor T x) = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    | tmul t ξ =>
      show σ t • (Submodule.Quotient.mk (dZ ξ) : Z ⧸ B) = 0
      rw [(Submodule.Quotient.mk_eq_zero B).2 ⟨ξ, rfl⟩, smul_zero]
  have hΦL : ∀ u, Φ (L u) =
      σ (eval s (algebraTensorAlgEquiv R T u)) • (Submodule.Quotient.mk z : Z ⧸ B) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero, hσ 0 0 (map_zero φ), zero_smul]
    | add u v hu hv =>
      rw [map_add, map_add, hu, hv, map_add, map_add, ← add_smul]
      exact (hσ _ (σ _ + σ _) (by simp [σ, Function.surjInv_eq hφ]) _).symm
    | tmul t p =>
      show σ t • (Submodule.Quotient.mk (p • z) : Z ⧸ B) = _
      rw [Submodule.Quotient.mk_smul, smul_smul, algebraTensorAlgEquiv_tmul, smul_eq_C_mul,
        map_mul, eval_C, heval]
      exact (hσ _ (σ t * p) (by simp [σ, Function.surjInv_eq hφ]) _).symm
  have hzero := hΦd ((familyBaseChange n).symm ξ')
  rw [← hζ, hΦL, AlgEquiv.apply_symm_apply] at hzero
  -- The value of `g` is a unit.
  have hu : IsUnit (eval s g) := by
    rw [hg]
    simp only [m, MvPolynomial.pderiv_map, heval]
    exact hjac.pow e
  obtain ⟨u, hu⟩ := hu
  have : (Submodule.Quotient.mk z : Z ⧸ B) = 0 := by
    have := congrArg (σ ↑u⁻¹ • ·) hzero
    rwa [smul_zero, smul_smul, ← hσ 1 (σ ↑u⁻¹ * σ (eval s g))
      (by simp [σ, Function.surjInv_eq hφ, ← hu]), hσ 1 1 (map_one φ), one_smul] at this
  obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.mk_eq_zero B).1 this
  exact ⟨ξ, hξ⟩

end BaseChange

end DerivedGeometry
