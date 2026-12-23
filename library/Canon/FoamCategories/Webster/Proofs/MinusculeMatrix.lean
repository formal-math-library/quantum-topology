import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.MinusculeStrand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedEmbedding
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# The algebra of one minuscule red strand is a matrix algebra

The blocks that are paths are joined by crossings of orthogonal labels, whose squares are scalars,
so every block `T^μ_ν` of one minuscule red strand is a full matrix algebra over the field, or
zero.

## Main statements

* `FloerLinks.Webster.exists_algEquiv_matrix_minuscule`: this, in this library's model.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal
open Canon.TensorProductAlgebra (gdim corner e)
open scoped Classical

universe u v

variable {I : Type u} {C : _root_.QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (P : KLRParameters C.toOther k) {μ : I → ℕ} {ν : I →₀ ℕ}

/-- The triple is a red strand followed by a path of its label. -/
def IsPathTriple (C : _root_.QuantumGroup.CartanDatum I) (μ : I → ℕ) (w : Triple ν 1) : Prop :=
  ∃ u : List I, w.1 = none :: u.map some ∧ IsPath C (fun i => (μ i : ℤ)) u

/-- The parameter of two orthogonal labels is a nonzero scalar. -/
theorem exists_evalPair_of_orthogonal {i j : I} (h : C.cartan i j = 0) :
    ∃ c : k, c ≠ 0 ∧ ∀ {A : Type (max u v)} [Ring A] [Algebra k A] (a b : A),
      Canon.KLR.evalPair (P.Q i j) a b = c • 1 := by
  have hij : i ≠ j := fun he => by subst he; rw [C.cartan_diag] at h; omega
  have hu := P.isUnit_coeff hij
  rw [QuantumGroup.CartanDatum.toOther_a, h, neg_zero, Int.toNat_zero, Finsupp.single_zero] at hu
  refine ⟨_, hu.ne_zero, fun a b => ?_⟩
  rw [Canon.KLR.evalPair_eq_sum (S := {0}) (fun m hm => Finset.mem_singleton.2 ?_) a b,
    Finset.sum_singleton]
  · simp
  · have hw := P.isWeightedHomogeneous hij (MvPolynomial.mem_support_iff.1 hm)
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two, CartanDatum.dot,
      C.cartan_diag, h] at hw
    have hi := C.d_pos i
    have hj := C.d_pos j
    have h0 : (m 0 : ℤ) * ((C.d i : ℤ) * 2) = 0 ∧ (m 1 : ℤ) * ((C.d j : ℤ) * 2) = 0 :=
      (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 hw
    ext a
    fin_cases a
    · have := (mul_eq_zero.1 h0.1).resolve_right (by omega)
      simpa using this
    · have := (mul_eq_zero.1 h0.2).resolve_right (by omega)
      simpa using this

/-- The vertical strands of two triples are orthogonal. -/
theorem e_mul_e_of_ne {w z : Triple ν 1} (h : w ≠ z) : e P (fun _ : Fin 1 => μ) w * e P (fun _ :
    Fin 1 => μ) z = 0 := by
  show TensorProductAlgebra.ofStendhal P _ _ _ * TensorProductAlgebra.ofStendhal P _ _ _ = 0
  rw [← map_mul, StendhalAlgebra.e_mul_of_ne P _ h, map_zero]

/-- The vertical strands add up to one. -/
theorem sum_e_eq_one : ∑ w : Triple ν 1, e P (fun _ : Fin 1 => μ) w = 1 := by
  rw [← map_one (TensorProductAlgebra.ofStendhal P (fun _ : Fin 1 => μ) ν), ←
      StendhalAlgebra.sum_e P (fun _ : Fin 1 => μ),
    map_sum]
  rfl

/-- A triple of one red strand is violated or starts with the red strand. -/
theorem isViolated_or_exists (w : Triple ν 1) :
    w.IsViolated ∨ ∃ u : List I, w.1 = none :: u.map some := by
  rcases hw : w.1 with _ | ⟨_ | c, l⟩
  · have := w.length_eq
    simp [hw] at this
  · refine .inr ⟨l.filterMap id, ?_⟩
    have h0 := w.redCount_eq
    rw [hw] at h0
    simp only [redCount] at h0
    congr 1
    clear hw
    induction l with
    | nil => rfl
    | cons s l ih =>
      cases s with
      | none => simp [redCount] at h0
      | some c => simpa [redCount] using ih (by simpa [redCount] using h0)
  · exact .inl ⟨c, l, hw⟩

section
variable (hμ : IsMinusculeWeight C fun i => (μ i : ℤ))
include hμ

/-- The idempotent of a triple that is no path vanishes. -/
theorem e_eq_zero_of_not_isPathTriple {w : Triple ν 1} (h : ¬IsPathTriple C μ w) :
    e P (fun _ : Fin 1 => μ) w = 0 := by
  rcases isViolated_or_exists w with hv | ⟨u, hu⟩
  · exact TensorProductAlgebra.e_eq_zero_of_isViolated P _ hv
  · refine e_eq_zero_of_gdim_eq_zero P ?_
    rw [← blockDim_eq (B := u) (B' := u) w w hu hu, blockDim_minuscule P hμ, minusculeDim,
      if_neg fun h' => h ⟨u, hu, h'.1⟩]

/-- Between paths the diagrams form a line in degree zero. -/
theorem gdim_isPathTriple {w z : Triple ν 1} (hw : IsPathTriple C μ w)
    (hz : IsPathTriple C μ z) : gdim P (fun _ : Fin 1 => μ) w z = 1 := by
  obtain ⟨u, hu, hpu⟩ := hw
  obtain ⟨v, hv, hpv⟩ := hz
  have hperm : v.Perm u := by
    have h := z.2.trans w.2.symm
    rw [hu, hv, Multiset.coe_eq_coe, List.perm_cons] at h
    exact (List.map_perm_map_iff (Option.some_injective I)).1 h
  rw [← blockDim_eq (B := u) (B' := v) w z hu hv, blockDim_minuscule P hμ, minusculeDim,
    if_pos ⟨hpu, hpv, hperm⟩]

/-- The idempotent of a path does not vanish. -/
theorem e_ne_zero_of_isPathTriple {w : Triple ν 1} (hw : IsPathTriple C μ w) :
    e P (fun _ : Fin 1 => μ) w ≠ 0 := fun h => by
  have := gdim_eq_zero_of_e_eq_zero P (z := w) (.inl h)
  rw [gdim_isPathTriple P hμ hw hw] at this
  exact one_ne_zero this

/-- The diagrams between two paths have degree zero. -/
theorem mul_mem_corner_zero {w z : Triple ν 1} (hw : IsPathTriple C μ w)
    (hz : IsPathTriple C μ z) (y : TensorProductAlgebra P (fun _ : Fin 1 => μ) ν) :
    e P (fun _ : Fin 1 => μ) w * y * e P (fun _ : Fin 1 => μ) z ∈ corner P (fun _ : Fin 1 => μ) w
        z 0 := by
  have hy : y ∈ ⨆ n, TensorProductAlgebra.degreePiece P (fun _ : Fin 1 => μ) ν n := by
    rw [(Stendhal.isInternal_quotient_degreePiece P (fun _ : Fin 1 => μ) ν).submodule_iSup_eq_top]
    trivial
  refine Submodule.iSup_induction _ (motive := fun y =>
    e P (fun _ : Fin 1 => μ) w * y * e P (fun _ : Fin 1 => μ) z ∈ corner P (fun _ : Fin 1 => μ) w
        z 0) hy (fun n y hy => ?_)
    (by simp) fun a b ha hb => by rw [mul_add, add_mul]; exact add_mem ha hb
  have hdeg : e P (fun _ : Fin 1 => μ) w * y * e P (fun _ : Fin 1 => μ) z ∈
      TensorProductAlgebra.degreePiece P (fun _ : Fin 1 => μ) ν (0 + n + 0) :=
    SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
      (TensorProductAlgebra.e_mem_degreePiece P (fun _ : Fin 1 => μ) w) hy)
      (TensorProductAlgebra.e_mem_degreePiece P (fun _ : Fin 1 => μ) z)
  rw [zero_add, add_zero] at hdeg
  have hm : e P (fun _ : Fin 1 => μ) w * y * e P (fun _ : Fin 1 => μ) z ∈ corner P (fun _ : Fin 1
      => μ) w z n :=
    ⟨hdeg, by rw [← mul_assoc, ← mul_assoc, TensorProductAlgebra.e_mul_self],
      by rw [mul_assoc, TensorProductAlgebra.e_mul_self]⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact hm
  · have h0 : Module.finrank k (corner P (fun _ : Fin 1 => μ) w z n) = 0 := by
      have := congrArg (fun p => p.coeff n) (gdim_isPathTriple P hμ hw hz)
      rw [TensorProductAlgebra.coeff_gdim, ← LaurentPolynomial.T_zero,
        LaurentPolynomial.T_apply, if_neg hn.symm] at this
      exact_mod_cast this
    rw [Submodule.finrank_eq_zero.1 h0, Submodule.mem_bot] at hm
    rw [hm]
    exact zero_mem _

/-- Every diagram between two paths is a multiple of any nonzero one. -/
theorem exists_smul_eq {w z : Triple ν 1} (hw : IsPathTriple C μ w) (hz : IsPathTriple C μ z)
    {a : TensorProductAlgebra P (fun _ : Fin 1 => μ) ν} (ha : e P (fun _ : Fin 1 => μ) w * a * e P
        (fun _ : Fin 1 => μ) z ≠ 0)
    (y : TensorProductAlgebra P (fun _ : Fin 1 => μ) ν) :
    ∃ c : k, e P (fun _ : Fin 1 => μ) w * y * e P (fun _ : Fin 1 => μ) z = c • (e P (fun _ : Fin 1
        => μ) w * a * e P (fun _ : Fin 1 => μ) z) := by
  have h1 : Module.finrank k (corner P (fun _ : Fin 1 => μ) w z 0) = 1 := by
    have := congrArg (fun p => p.coeff 0) (gdim_isPathTriple P hμ hw hz)
    rw [TensorProductAlgebra.coeff_gdim, ← LaurentPolynomial.T_zero,
      LaurentPolynomial.T_apply, if_pos rfl] at this
    exact_mod_cast this
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1
    (x := ⟨_, mul_mem_corner_zero P hμ hw hz a⟩) (fun h => ha (congrArg Subtype.val h))
    ⟨_, mul_mem_corner_zero P hμ hw hz y⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

end

variable (μ) in
/-- The idempotent of the first triple is a composite through the second. -/
def IsLinked (w z : Triple ν 1) : Prop :=
  ∃ a b : TensorProductAlgebra P (fun _ : Fin 1 => μ) ν, e P (fun _ : Fin 1 => μ) w * a * e P (fun
      _ : Fin 1 => μ) z = a ∧
    e P (fun _ : Fin 1 => μ) z * b * e P (fun _ : Fin 1 => μ) w = b ∧ a * b = e P (fun _ : Fin 1
        => μ) w

/-- A crossing of orthogonal labels links. -/
theorem isLinked_of_swap {w z : Triple ν 1} {A B : List (Option I)} {i j : I}
    (hij : C.cartan i j = 0) (hw : w.1 = A ++ some i :: some j :: B)
    (hz : z.1 = A ++ some j :: some i :: B) : IsLinked P μ w z := by
  obtain ⟨c, hc, hQ⟩ := exists_evalPair_of_orthogonal P hij
  have hzw : w.swap A.length = z := Triple.ext ((Triple.swap_val_append hw rfl).trans hz.symm)
  have hwz : z.swap A.length = w := Triple.ext ((Triple.swap_val_append hz rfl).trans hw.symm)
  let F := TensorProductAlgebra.ofStendhal P (fun _ : Fin 1 => μ) ν
  have hF : ∀ s, e P (fun _ : Fin 1 => μ) s = F (StendhalAlgebra.e P (fun _ : Fin 1 => μ) s) :=
      fun _ => rfl
  have hsq := congrArg F (StendhalAlgebra.tau_sq_black P (fun _ : Fin 1 => μ) (a := A.length) hw
      rfl)
  rw [hQ, smul_mul_assoc, one_mul, map_smul] at hsq
  have hx := congrArg F (StendhalAlgebra.tau_mul_e P (fun _ : Fin 1 => μ) A.length w)
  have hy := congrArg F (StendhalAlgebra.tau_mul_e P (fun _ : Fin 1 => μ) A.length z)
  rw [hzw] at hx
  rw [hwz] at hy
  simp only [map_mul, ← hF] at hsq hx hy
  set τ := F (StendhalAlgebra.tau P (fun _ : Fin 1 => μ) ν A.length)
  have hee : ∀ s : Triple ν 1, e P (fun _ : Fin 1 => μ) s * e P (fun _ : Fin 1 => μ) s = e P (fun
      _ : Fin 1 => μ) s :=
    fun s => TensorProductAlgebra.e_mul_self P (fun _ : Fin 1 => μ) s
  refine ⟨c⁻¹ • (τ * e P (fun _ : Fin 1 => μ) z), τ * e P (fun _ : Fin 1 => μ) w, ?_, ?_, ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, hee, ← mul_assoc, ← hy, mul_assoc,
      hee]
  · rw [mul_assoc, mul_assoc, hee, ← mul_assoc, ← hx, mul_assoc, hee]
  · rw [smul_mul_assoc, mul_assoc τ, ← mul_assoc (e P (fun _ : Fin 1 => μ) z), ← hx, mul_assoc τ
        (e P (fun _ : Fin 1 => μ) w),
      hee, ← mul_assoc, hsq, inv_smul_smul₀ hc]

/-- Links compose. -/
theorem IsLinked.trans {w z t : Triple ν 1} (h : IsLinked P μ w z) (h' : IsLinked P μ z t) :
    IsLinked P μ w t := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨a', b', ha', hb', hab'⟩ := h'
  have hee : ∀ s : Triple ν 1, e P (fun _ : Fin 1 => μ) s * e P (fun _ : Fin 1 => μ) s = e P (fun
      _ : Fin 1 => μ) s :=
    fun s => TensorProductAlgebra.e_mul_self P (fun _ : Fin 1 => μ) s
  have haz : a * e P (fun _ : Fin 1 => μ) z = a := by conv_lhs => rw [← ha, mul_assoc, hee, ha]
  have hwa : e P (fun _ : Fin 1 => μ) w * a = a := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, hee, ha]
  have hat : a' * e P (fun _ : Fin 1 => μ) t = a' := by conv_lhs => rw [← ha', mul_assoc, hee, ha']
  have hbw : b * e P (fun _ : Fin 1 => μ) w = b := by conv_lhs => rw [← hb, mul_assoc, hee, hb]
  have htb : e P (fun _ : Fin 1 => μ) t * b' = b' := by
    conv_lhs => rw [← hb', ← mul_assoc, ← mul_assoc, hee, hb']
  refine ⟨a * a', b' * b, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hwa, mul_assoc, hat]
  · rw [← mul_assoc, htb, mul_assoc, hbw]
  · rw [mul_assoc, ← mul_assoc a', hab', ← mul_assoc, haz, hab]

/-- Paths are linked. -/
theorem isLinked_of_isPathTriple {w z : Triple ν 1} (hw : IsPathTriple C μ w)
    (hz : IsPathTriple C μ z) : IsLinked P μ w z := by
  obtain ⟨u, hu, hpu⟩ := hw
  obtain ⟨v, hv, hpv⟩ := hz
  have hperm : u.Perm v := by
    have h := w.2.trans z.2.symm
    rw [hu, hv, Multiset.coe_eq_coe, List.perm_cons] at h
    exact (List.map_perm_map_iff (Option.some_injective I)).1 h
  suffices ∀ v, Relation.ReflTransGen (OrthogonalSwap C) u v → ∀ z : Triple ν 1,
      z.1 = none :: v.map some → IsLinked P μ w z from
    this v (hpu.reflTransGen_orthogonalSwap hpv hperm) z hv
  intro v hr
  induction hr with
  | refl =>
    intro z hz
    obtain rfl : z = w := Triple.ext (hz.trans hu.symm)
    have hee := TensorProductAlgebra.e_mul_self P (fun _ : Fin 1 => μ) z
    exact ⟨_, _, by rw [hee, hee], by rw [hee, hee], hee⟩
  | @tail v t hr hst ih =>
    intro z hz
    obtain ⟨A, B, i, j, hij, rfl, rfl⟩ := hst
    let s : Triple ν 1 := ⟨none :: (A ++ i :: j :: B).map some, by
      rw [← w.2, hu, Multiset.coe_eq_coe, List.perm_cons]
      exact ((perm_of_reflTransGen hr).map _).symm⟩
    exact (ih s rfl).trans P (isLinked_of_swap P hij (A := none :: A.map some) (B := B.map some)
      (w := s) (by simp [s]) (by simp [hz]))

/-- The algebra of one minuscule red strand in one content is a matrix algebra, of size zero when
there is no path. -/
theorem exists_algEquiv_matrix_otherMinuscule (hμ : IsMinusculeWeight C fun i => (μ i : ℤ)) :
    ∃ n : ℕ, Nonempty (TensorProductAlgebra P (fun _ : Fin 1 => μ) ν ≃ₐ[k] Matrix (Fin n) (Fin n)
        k) := by
  let S := {w : Triple ν 1 // IsPathTriple C μ w}
  suffices h : Nonempty (Matrix S S k ≃ₐ[k] TensorProductAlgebra P (fun _ : Fin 1 => μ) ν) by
    obtain ⟨f⟩ := h
    exact ⟨Fintype.card S,
      ⟨f.symm.trans (Matrix.reindexAlgEquiv k k (Fintype.equivFin S))⟩⟩
  have hee : ∀ w : Triple ν 1, e P (fun _ : Fin 1 => μ) w * e P (fun _ : Fin 1 => μ) w = e P (fun
      _ : Fin 1 => μ) w :=
    fun w => TensorProductAlgebra.e_mul_self P (fun _ : Fin 1 => μ) w
  have hone : ∑ w : S, e P (fun _ : Fin 1 => μ) w.1 = 1 := by
    rw [← sum_e_eq_one P, ← Finset.sum_filter_of_ne (p := IsPathTriple C μ)
      fun w _ h => not_not.1 fun h' => h (e_eq_zero_of_not_isPathTriple P hμ h')]
    exact (Finset.sum_subtype _ (fun w => by simp) fun w => e P (fun _ : Fin 1 => μ) w).symm
  rcases isEmpty_or_nonempty S with hS | ⟨⟨w₀, hw₀⟩⟩
  · have : Subsingleton (TensorProductAlgebra P (fun _ : Fin 1 => μ) ν) :=
      subsingleton_of_zero_eq_one (by rw [← hone, Finset.univ_eq_empty, Finset.sum_empty])
    exact ⟨AlgEquiv.ofBijective (AlgHom.ofLinearMap 0 (Subsingleton.elim _ _)
      fun _ _ => Subsingleton.elim _ _)
      ⟨fun x y _ => Subsingleton.elim x y, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  choose a b ha hb hab using fun w : S => isLinked_of_isPathTriple P w.2 hw₀
  have hwa : ∀ w : S, e P (fun _ : Fin 1 => μ) w.1 * a w = a w := fun w => by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, hee, ha]
  have haz : ∀ w : S, a w * e P (fun _ : Fin 1 => μ) w₀ = a w := fun w => by
    conv_lhs => rw [← ha, mul_assoc, hee, ha]
  have hzb : ∀ w : S, e P (fun _ : Fin 1 => μ) w₀ * b w = b w := fun w => by
    conv_lhs => rw [← hb, ← mul_assoc, ← mul_assoc, hee, hb]
  have hbw : ∀ w : S, b w * e P (fun _ : Fin 1 => μ) w.1 = b w := fun w => by
    conv_lhs => rw [← hb, mul_assoc, hee, hb]
  have he0 := e_ne_zero_of_isPathTriple P hμ hw₀
  have hba : ∀ w z : S, b w * a z = if w = z then e P (fun _ : Fin 1 => μ) w₀ else 0 := fun w z =>
      by
    rcases eq_or_ne w z with rfl | hwz
    · rw [if_pos rfl]
      obtain ⟨c, hc⟩ := exists_smul_eq P hμ hw₀ hw₀ (a := 1)
        (by rwa [mul_one, hee]) (b w * a w)
      rw [mul_one, hee, ← mul_assoc, hzb, mul_assoc, haz] at hc
      have h2 : (b w * a w) * (b w * a w) = b w * a w := by
        rw [mul_assoc, ← mul_assoc (a w), hab, ← mul_assoc, hbw]
      rw [hc, smul_mul_smul_comm, hee] at h2
      have hcc : c * c = c := smul_left_injective k he0 h2
      have hc0 : c ≠ 0 := fun h0 => e_ne_zero_of_isPathTriple P hμ w.2 (by
        have h3 : a w * (b w * a w) * b w = e P (fun _ : Fin 1 => μ) w.1 := by
          rw [← mul_assoc, hab, mul_assoc, hab, hee]
        rw [hc, h0, zero_smul, mul_zero, zero_mul] at h3
        exact h3.symm)
      rw [hc, mul_eq_left₀ hc0 |>.1 hcc, one_smul]
    · rw [if_neg hwz, ← hbw, ← hwa, mul_assoc, ← mul_assoc (e P (fun _ : Fin 1 => μ) w.1),
        e_mul_e_of_ne P (fun h => hwz (Subtype.ext h)), zero_mul, mul_zero]
  let f : Matrix S S k →ₗ[k] TensorProductAlgebra P (fun _ : Fin 1 => μ) ν :=
    { toFun := fun M => ∑ w, ∑ z, M w z • (a w * b z)
      map_add' := fun M N => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c M => by simp [Finset.smul_sum, mul_smul] }
  have hf : ∀ M w z, b w * f M * a z = M w z • e P (fun _ : Fin 1 => μ) w₀ := fun M w z => by
    show b w * (∑ w', ∑ z', M w' z' • (a w' * b z')) * a z = _
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
    rw [Finset.sum_eq_single w, Finset.sum_eq_single z]
    · rw [hba, if_pos rfl, hzb, hba, if_pos rfl]
    · intro z' _ hz'
      rw [hba, if_pos rfl, hzb, hba, if_neg hz', smul_zero]
    · simp
    · intro w' _ hw'
      simp [hba, hw'.symm]
    · simp
  have key : ∀ x (w z : S),
      a w * (b w * x * a z) * b z = e P (fun _ : Fin 1 => μ) w.1 * x * e P (fun _ : Fin 1 => μ)
          z.1 := fun x w z => by
    rw [← hab w, ← hab z]
    simp only [mul_assoc]
  have hsum : ∀ x, x = ∑ w : S, ∑ z : S, a w * (b w * x * a z) * b z := fun x => by
    simp only [key, ← Finset.mul_sum, hone, mul_one, ← Finset.sum_mul, one_mul]
  have hext : ∀ {x y : TensorProductAlgebra P (fun _ : Fin 1 => μ) ν},
      (∀ w z, b w * x * a z = b w * y * a z) → x = y := fun {x y} h => by
    rw [hsum x, hsum y]
    simp only [h]
  have hspan : ∀ x, ∃ M, f M = x := by
    intro x
    choose c hc using fun w z : S => exists_smul_eq P hμ hw₀ hw₀ (a := 1)
      (by rwa [mul_one, hee]) (b w * x * a z)
    refine ⟨Matrix.of c, hext fun w z => ?_⟩
    have h := hc w z
    rw [mul_one, hee, ← mul_assoc, ← mul_assoc, hzb, mul_assoc, haz] at h
    rw [hf, h, Matrix.of_apply]
  refine ⟨AlgEquiv.ofBijective (AlgHom.ofLinearMap f ?_ ?_) ⟨fun M N h => ?_, hspan⟩⟩
  · exact hext fun w z => by
      rw [hf, mul_one, hba, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  · intro M N
    refine hext fun w z => ?_
    rw [hf, ← mul_one (f M), ← hone, Matrix.mul_apply, Finset.sum_smul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hab y, show b w * (f M * (a y * b y) * f N) * a z =
      (b w * f M * a y) * (b y * f N * a z) by simp only [mul_assoc], hf, hf,
      smul_mul_smul_comm, hee]
  · ext w z
    have h' := congrArg (fun x => b w * x * a z) (show f M = f N from h)
    simp only [hf] at h'
    exact smul_left_injective k he0 h'

/-- Each block of the tensor product algebra of one minuscule label is a matrix algebra. -/
theorem exists_algEquiv_matrix_minuscule {Q : I → I → MvPolynomial (Fin 2) k} (hQ :
    _root_.KLR.IsParameterPolynomials C Q)
    (ls : Fin 1 → I → ℕ) (hμ : IsMinusculeWeight C fun i => (ls 0 i : ℤ)) (ν : Multiset I) :
    ∃ n : ℕ, Nonempty
      (_root_.KLR.TensorProductAlgebra Q ls ν ≃ₐ[k] Matrix (Fin n) (Fin n) k) := by
  classical
  obtain ⟨μ, rfl⟩ : ∃ μ : I → ℕ, ls = fun _ => μ :=
    ⟨ls 0, funext fun i => by rw [Fin.fin_one_eq_zero i]⟩
  obtain ⟨n, ⟨f⟩⟩ :=
    exists_algEquiv_matrix_otherMinuscule hQ.toOther (ν := Multiset.toFinsupp ν) hμ
  exact ⟨n, ⟨(_root_.KLR.TensorProductAlgebra.otherEquiv hQ (fun _ => μ)
    (Multiset.toFinsupp_toMultiset ν)).trans f⟩⟩

end FloerLinks.Webster
