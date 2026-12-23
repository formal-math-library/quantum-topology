import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Vertex

/-!
# The symmetry of the three-point vertex

The matrix elements of the field of `a` between `u` and `v` are those of the field of
`exp (L₁) (-1) ^ L₀ a` between `v` and `u`. For a quasi-primary state this is `a` up to a sign.
-/

open VertexOperator VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}

section Shift

variable {x : ℤ → V} (hx : x.HasFiniteSupport) (A : Module.End ℂ V) (k : ℤ)

include hx

theorem hasFiniteSupport_map_sub : Function.HasFiniteSupport fun j => A (x (j - k)) :=
  (hx.fun_comp_of_injective (sub_left_injective (b := k))).fun_comp (map_zero A)

theorem finsum_map_sub : ∑ᶠ j, A (x (j - k)) = A (∑ᶠ j, x j) :=
  (finsum_comp_equiv (Equiv.subRight k) (f := fun j => A (x j))).trans
    (A.toAddMonoidHom.map_finsum hx).symm

end Shift

namespace IsVacuum

variable (H : IsVacuum L c Ω) {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ} (hB : IsContravariant L Ω B)

include H in
theorem commutator_zero {n : ℤ} (v : V) : L 0 (L n v) = L n (L 0 v) - (n : ℂ) • L n v := by
  rw [H.commutator, zero_add, zero_sub, Int.cast_neg, neg_smul, ← sub_eq_add_neg]
  norm_num

include H in
theorem commutator_one {n : ℤ} (v : V) :
    L 1 (L n v) = L n (L 1 v) + (1 - n : ℂ) • L (n + 1) v := by
  rw [H.commutator, add_comm 1 n]
  norm_num

/-- The state `a` has weight `h`, and its field has the transpose which the conformal symmetry
prescribes; `x j` is `L₁ʲ a / j!`. -/
def HasTranspose (h : ℕ) (a : V) : Prop :=
  ∃ x : ℤ → V, x.HasFiniteSupport ∧ (∀ j < 0, x j = 0) ∧ x 0 = a ∧
    (∀ j, L 0 (x j) = (h - j : ℂ) • x j) ∧ (∀ j, L 1 (x j) = (j + 1 : ℂ) • x (j + 1)) ∧
    ∀ u v, H.vertex hB u a v = (-1) ^ h * H.vertex hB v (∑ᶠ j, x j) u

variable {H hB}

/-- The transpose of the field of a derivative. -/
theorem HasTranspose.translation {h : ℕ} {a : V} (ha : H.HasTranspose hB h a) :
    H.HasTranspose hB (h + 1) (L (-1) a) := by
  obtain ⟨x, hx, hx0, rfl, h0, h1, hB'⟩ := ha
  refine ⟨fun j => L (-1) (x (j - 0)) + (2 : ℂ) • L 0 (x (j - 1)) + L 1 (x (j - 2)), ?_,
    fun j hj => ?_, ?_, fun j => ?_, fun j => ?_, fun u v => ?_⟩
  · exact ((hasFiniteSupport_map_sub hx _ _).fun_add
      ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)).fun_add
        (hasFiniteSupport_map_sub hx _ _)
  · dsimp only
    rw [hx0 _ (by omega), hx0 _ (by omega), hx0 _ (by omega), map_zero, map_zero, map_zero,
      smul_zero, add_zero, add_zero]
  · dsimp only
    rw [hx0 (0 - 1) (by norm_num), hx0 (0 - 2) (by norm_num), map_zero, map_zero, smul_zero,
      add_zero, add_zero, sub_zero]
  · dsimp only
    rw [map_add, map_add, map_smul, H.commutator_zero (n := -1), H.commutator_zero (n := 1), h0, h0,
      h0, map_smul, map_smul, map_smul, h0]
    push_cast
    module
  · dsimp only
    rw [map_add, map_add, map_smul, H.commutator_one, H.commutator_one, h1, h1, h1, map_smul,
      map_smul, map_smul, neg_add_cancel, zero_add, sub_add_cancel, add_sub_cancel_right, sub_zero,
      sub_zero, show j - 2 + 1 = j - 1 by ring, show j + 1 - 2 = j - 1 by ring]
    push_cast
    module
  · have hs : ∑ᶠ j, (L (-1) (x (j - 0)) + (2 : ℂ) • L 0 (x (j - 1)) + L 1 (x (j - 2))) =
        L (-1) (∑ᶠ j, x j) + (2 : ℂ) • L 0 (∑ᶠ j, x j) + L 1 (∑ᶠ j, x j) := by
      rw [finsum_add_distrib ((hasFiniteSupport_map_sub hx _ _).fun_add
        ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)) (hasFiniteSupport_map_sub hx _ _),
        finsum_add_distrib (hasFiniteSupport_map_sub hx _ _)
          ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _), ← smul_finsum, finsum_map_sub hx,
        finsum_map_sub hx, finsum_map_sub hx]
    have h2 := H.vertex_one_left hB u (x 0) v
    have h3 := H.vertex_neg_one_left hB v (∑ᶠ j, x j) u
    rw [hB', hB'] at h2
    rw [hs]
    linear_combination -h2 - (-1) ^ h * h3

/-- The transpose of the field of a product with the energy-momentum tensor. -/
theorem HasTranspose.conformal {h : ℕ} {a : V} (ha : H.HasTranspose hB h a) :
    H.HasTranspose hB (h + 2) (L (-2) a) := by
  obtain ⟨x, hx, hx0, rfl, h0, h1, hB'⟩ := ha
  refine ⟨fun j => L (-2) (x (j - 0)) + (3 : ℂ) • L (-1) (x (j - 1)) + (3 : ℂ) • L 0 (x (j - 2)) +
    L 1 (x (j - 3)), ?_, fun j hj => ?_, ?_, fun j => ?_, fun j => ?_, fun u v => ?_⟩
  · exact (((hasFiniteSupport_map_sub hx _ _).fun_add
      ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)).fun_add
        ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)).fun_add
          (hasFiniteSupport_map_sub hx _ _)
  · dsimp only
    rw [hx0 _ (by omega), hx0 _ (by omega), hx0 _ (by omega), hx0 _ (by omega), map_zero, map_zero,
      map_zero, map_zero, smul_zero, add_zero, add_zero, add_zero]
  · dsimp only
    rw [hx0 (0 - 1) (by norm_num), hx0 (0 - 2) (by norm_num), hx0 (0 - 3) (by norm_num), map_zero,
      map_zero, map_zero, smul_zero, add_zero, add_zero, add_zero, sub_zero]
  · dsimp only
    rw [map_add, map_add, map_add, map_smul, map_smul, H.commutator_zero (n := -2),
      H.commutator_zero (n := -1), H.commutator_zero (n := 1), h0, h0, h0, h0, map_smul, map_smul,
      map_smul, map_smul, h0]
    push_cast
    module
  · dsimp only
    rw [map_add, map_add, map_add, map_smul, map_smul, H.commutator_one, H.commutator_one,
      H.commutator_one, h1, h1, h1, h1, map_smul, map_smul, map_smul, map_smul, neg_add_cancel,
      zero_add, sub_add_cancel, add_sub_cancel_right, sub_zero, sub_zero,
      show j - 2 + 1 = j - 1 by ring, show j + 1 - 2 = j - 1 by ring,
      show j - 3 + 1 = j - 2 by ring, show j + 1 - 3 = j - 2 by ring,
      show (-2 : ℤ) + 1 = -1 by norm_num]
    push_cast
    module
  · have hs : ∑ᶠ j, (L (-2) (x (j - 0)) + (3 : ℂ) • L (-1) (x (j - 1)) +
        (3 : ℂ) • L 0 (x (j - 2)) + L 1 (x (j - 3))) = L (-2) (∑ᶠ j, x j) +
          (3 : ℂ) • L (-1) (∑ᶠ j, x j) + (3 : ℂ) • L 0 (∑ᶠ j, x j) + L 1 (∑ᶠ j, x j) := by
      rw [finsum_add_distrib (((hasFiniteSupport_map_sub hx _ _).fun_add
        ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)).fun_add
          ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _)) (hasFiniteSupport_map_sub hx _ _),
        finsum_add_distrib ((hasFiniteSupport_map_sub hx _ _).fun_add
          ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _))
          ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _),
        finsum_add_distrib (hasFiniteSupport_map_sub hx _ _)
          ((hasFiniteSupport_map_sub hx _ _).fun_smul_right _), ← smul_finsum, ← smul_finsum,
        finsum_map_sub hx, finsum_map_sub hx, finsum_map_sub hx, finsum_map_sub hx]
    obtain ⟨K, hK⟩ := H.exists_eq_zero u
    obtain ⟨K', hK'⟩ := H.exists_eq_zero v
    obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, K ≤ N + 2 ∧ K' ≤ N + 2 := ⟨(max K K').toNat, by omega, by omega⟩
    generalize ∑ᶠ j, x j = b at *
    have hsum {w : V} (hw : ∀ n : ℤ, N + 2 ≤ n → L n w = 0) (f : V →ₗ[ℂ] ℂ) :
        ∑ i ∈ Finset.range (N + 3), f (L (i - 1) w) =
          f (L (-1) w) + f (L 0 w) + f (L 1 w) + ∑ i ∈ Finset.range (N + 3), f (L (i + 2) w) := by
      have h' (i : ℕ) : ((i + 1 + 1 + 1 : ℕ) : ℤ) - 1 = i + 2 := by push_cast; ring
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
        ← Finset.sum_subset (Finset.range_mono (Nat.le_add_right N 3)) fun i _ hi => by
          rw [hw _ (by simp at hi; omega), map_zero] ]
      simp only [h']
      norm_num
      ring
    have h2 := H.vertex_conformal hB u (x 0) v (M := N + 3) (fun i hi => hK _ (by omega))
      fun i hi => hK' _ (by omega)
    have h3 := H.vertex_conformal hB v b u (M := N + 3) (fun i hi => hK' _ (by omega))
      fun i hi => hK _ (by omega)
    have h4 := H.vertex_one_left hB v b u
    have h5 := H.vertex_zero_left hB v b u
    have h6 := H.vertex_neg_one_left hB v b u
    simp only [hB', ← Finset.mul_sum] at h2
    have h7 := hsum (fun n hn => hK n (by omega)) (H.vertex hB v b)
    have h8 := hsum (fun n hn => hK' n (by omega)) ((H.vertex hB).flip b |>.flip u)
    simp only [LinearMap.flip_apply] at h8
    rw [hs]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h5 h6 ⊢
    linear_combination h2 + (-1) ^ h * (h4 + h5 + h6 + h8 - h3 - h7)

theorem HasTranspose.smul {h : ℕ} {a : V} (ha : H.HasTranspose hB h a) (r : ℂ) :
    H.HasTranspose hB h (r • a) := by
  obtain ⟨x, hx, hx0, rfl, h0, h1, hB'⟩ := ha
  refine ⟨fun j => r • x j, hx.fun_smul_right _, fun j hj => ?_, rfl, fun j => ?_, fun j => ?_,
    fun u v => ?_⟩ <;> dsimp only
  · rw [hx0 j hj, smul_zero]
  · rw [map_smul, h0, smul_comm]
  · rw [map_smul, h1, smul_comm]
  · rw [← smul_finsum, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hB',
      mul_smul_comm]

theorem HasTranspose.add {h : ℕ} {a b : V} (ha : H.HasTranspose hB h a)
    (hb : H.HasTranspose hB h b) : H.HasTranspose hB h (a + b) := by
  obtain ⟨x, hx, hx0, rfl, h0, h1, hB'⟩ := ha
  obtain ⟨y, hy, hy0, rfl, h0', h1', hB''⟩ := hb
  refine ⟨fun j => x j + y j, hx.fun_add hy, fun j hj => ?_, rfl, fun j => ?_, fun j => ?_,
    fun u v => ?_⟩ <;> dsimp only
  · rw [hx0 j hj, hy0 j hj, add_zero]
  · rw [map_add, h0, h0', smul_add]
  · rw [map_add, h1, h1', smul_add]
  · rw [finsum_add_distrib hx hy, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hB',
      hB'', mul_add]

theorem HasTranspose.descend {h : ℕ} {a : V} (ha : H.HasTranspose hB h a) (k : ℕ) :
    H.HasTranspose hB (h + k + 1) (L (-k - 1) a) := by
  induction k generalizing h a with
  | zero => simpa using ha.translation
  | succ k ih =>
    rcases k.eq_zero_or_pos with rfl | hk
    · simpa using ha.conformal
    · have h1 := H.commutator (-1) (-k - 1) a
      have h2 : L (-(k + 1 : ℕ) - 1) a =
          (k : ℂ)⁻¹ • (L (-1) (L (-k - 1) a) + (-1 : ℂ) • L (-k - 1) (L (-1) a)) := by
        rw [h1, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hk.ne'), if_neg (by omega),
          show -1 + (-(k : ℤ) - 1) = -(k + 1 : ℕ) - 1 by push_cast; ring]
        push_cast
        module
      rw [h2]
      refine ((ih ha).translation.add ?_).smul _
      have h3 := (ih ha.translation).smul (-1)
      rwa [show h + 1 + k + 1 = h + k + 1 + 1 by ring] at h3

variable (H hB)

theorem hasTranspose_vacuum : H.HasTranspose hB 0 Ω := by
  have h0 {j : ℤ} (hj : j ≠ 0) : (if j = 0 then Ω else 0) = 0 := if_neg hj
  refine ⟨fun j => if j = 0 then Ω else 0, (Set.finite_singleton 0).subset fun j hj => ?_,
    fun j hj => if_neg hj.ne, if_pos rfl, fun j => ?_, fun j => ?_, fun u v => ?_⟩
  · by_contra hj'
    exact hj (if_neg hj')
  · dsimp only
    split_ifs with hj
    · rw [H.apply_vacuum 0 (by norm_num), hj, Nat.cast_zero, Int.cast_zero, sub_zero, zero_smul]
    · rw [map_zero, smul_zero]
  · dsimp only
    by_cases hj : j = -1
    · rw [hj, if_neg (by norm_num), map_zero, Int.cast_neg, Int.cast_one, neg_add_cancel, zero_smul]
    · rw [if_neg (by omega : ¬j + 1 = 0), smul_zero]
      split_ifs
      · exact H.apply_vacuum 1 (by norm_num)
      · exact map_zero _
  · rw [finsum_eq_single _ 0 fun j hj => if_neg hj, if_pos rfl, vertex_vacuum, vertex_vacuum,
      hB.symm, pow_zero, one_mul]

theorem hasTranspose_descendant (l : List ℕ) : H.HasTranspose hB (weight l) (descendant L Ω l) := by
  induction l with
  | nil => exact H.hasTranspose_vacuum hB
  | cons n l ih =>
    rw [weight_cons]
    exact ih.descend n

/-- All states of definite weight have transposes. -/
theorem hasTranspose {h : ℕ} {a : V} (ha : L 0 a = (h : ℂ) • a) : H.HasTranspose hB h a := by
  have h' : a ∈ Submodule.span ℂ (descendant L Ω '' {l | (weight l : ℂ) = h}) := by
    rw [← H.eigenspace_eq]
    exact Module.End.mem_eigenspace_iff.2 ha
  clear ha
  induction h' using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    obtain rfl : weight l = h := Nat.cast_injective hl
    exact H.hasTranspose_descendant hB l
  | zero => exact ⟨fun _ => 0, Function.hasFiniteSupport_zero, fun _ _ => rfl, rfl,
      fun _ => by rw [map_zero, smul_zero], fun _ => by rw [map_zero, smul_zero],
      fun u v => by simp⟩
  | add a b _ _ ha hb => exact ha.add hb
  | smul r a _ ha => exact ha.smul r

/-- **The symmetry of the vertex.** -/
theorem vertex_symm {h : ℕ} {a : V} (h0 : L 0 a = (h : ℂ) • a) (h1 : L 1 a = 0) (u v : V) :
    H.vertex hB u a v = (-1) ^ h * H.vertex hB v a u := by
  obtain ⟨x, -, hx0, rfl, -, hx, hB'⟩ := H.hasTranspose hB h0
  have hx1 (j : ℕ) : x (j + 1) = 0 := by
    induction j with
    | zero => simpa [h1] using (hx 0).symm
    | succ j ih =>
      have h2 := hx (j + 1)
      rw [ih, map_zero, eq_comm] at h2
      push_cast at h2 ⊢
      exact (smul_eq_zero.1 h2).resolve_left (by norm_cast)
  rw [hB', finsum_eq_single _ 0 fun j hj => ?_]
  rcases hj.lt_or_gt with hj | hj
  · exact hx0 j hj
  · have h2 := hx1 (j - 1).toNat
    rwa [show ((j - 1).toNat : ℤ) + 1 = j by omega] at h2

include hB in
/-- The modes of a quasi-primary state are their own adjoints, up to the sign of the weight. -/
theorem form_ncoeff {h : ℕ} {a : V} (h0 : L 0 a = (h : ℂ) • a) (h1 : L 1 a = 0) (n : ℤ) (u v : V) :
    B u (ncoeff (H.stateField a) n v) =
      (-1) ^ h * B (ncoeff (H.stateField a) (2 * h - 2 - n) u) v := by
  induction u using H.induction with
  | hadd u u' hu hu' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hu,
      hu', mul_add]
  | h i u hu =>
    induction v using H.induction with
    | hadd v v' hv hv' => rw [map_add, map_add, map_add, hv, hv', mul_add]
    | h j v hv =>
      have hzero {i j : ℕ} {u v : V} (hu : L 0 u = (i : ℂ) • u) (hv : L 0 v = (j : ℂ) • v) {n : ℤ}
          (hn : n ≠ h + j - i - 1) : B u (ncoeff (H.stateField a) n v) = 0 := by
        refine hB.apply_eq_zero hu (H.apply_zero_ncoeff h0 hv n) fun hw => hn ?_
        have h' : (i : ℤ) = h + j - n - 1 := by exact_mod_cast hw
        omega
      rw [hB.symm _ v]
      by_cases hn : n = h + j - i - 1
      · have h2 := H.vertex_symm hB h0 h1 u v
        rwa [vertex_apply, vertex_apply, finsum_eq_single _ n fun m hm => hzero hu hv (hn ▸ hm),
          finsum_eq_single _ (2 * h - 2 - n) fun m hm => hzero hv hu (by omega)] at h2
      · rw [hzero hu hv hn, hzero hv hu (by omega), mul_zero]

/-- **The Ward identity** of a quasi-primary state. -/
theorem vertex_ncoeff {h : ℕ} {a : V} (h0 : L 0 a = (h : ℂ) • a) (h1 : L 1 a = 0) (n : ℤ)
    (u y v : V) : H.vertex hB u y (ncoeff (H.stateField a) n v) +
        ∑ᶠ i : ℕ, Ring.choose (n : ℂ) i * H.vertex hB u (ncoeff (H.stateField a) i y) v =
      (-1) ^ h * H.vertex hB (ncoeff (H.stateField a) (2 * h - 2 - n) u) y v := by
  rw [← finsum_ncoeff_ncoeff, vertex_apply, mul_finsum]
  exact finsum_congr fun k => H.form_ncoeff hB h0 h1 n u _

end IsVacuum

end ComplementaryLemmas.VirasoroVacuum
