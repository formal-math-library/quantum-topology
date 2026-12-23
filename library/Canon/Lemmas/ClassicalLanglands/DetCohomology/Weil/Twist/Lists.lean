import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Generators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Bound
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Fibre

/-!
# Sections of a twist spanning along the fibres of the coordinate

When a line bundle splits at `m`, its twist by `m + 2` has finitely many global sections vanishing
along the poles whose classes span the line bundle along the zeros over the base, and likewise with
zeros and poles exchanged.

## Main statements

* `DetCohomology.Weil.Twisted.nonempty_generators_shift`.
-/

open Module

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P] {r : ℕ} {Q : Charts R P}
  {E : Bundle Q r}

/-- Finitely many elements of a chart span it over the base modulo multiples of the coordinate. -/
theorem TripleCover.exists_span_mod {S : Setting P r} {T : Triple S} {u : Pˣ} {C : Chart R u}
    {SE : Submodule C.ring S.E.carrier} {SY : Submodule C.ring T.Y.carrier}
    (K : TripleCover T SE SY) :
    ∃ (n : ℕ) (a : Fin n → T.Y.carrier), (∀ i, a i ∈ SY) ∧
      ∀ y ∈ SY, ∃ c : Fin n → R, ∃ z ∈ SY, y = ∑ i, c i • a i + (u : P) • z := by
  classical
  obtain ⟨d, hd⟩ := K.coverE.exists_coeff
  have hd' : ∑ k, (d k : P) * K.coverE.f k = 1 := by
    simpa using congrArg (Subtype.val : C.ring → P) hd
  let σ := (Fintype.equivFin (Fin K.coverE.size × Fin C.rank)).symm
  refine ⟨_, fun i ↦ C.basis ((σ i).2, 0) • K.l (σ i).1,
    fun i ↦ Cover.smul_mem_of_mem (C.basis_mem le_rfl _) (K.l_mem _), fun y hy ↦ ?_⟩
  choose q hq e using fun k ↦
    C.exists_eq_sum_add (C.ring.mul_mem (d k).2 (K.ψ_mem k y hy))
  refine ⟨fun i ↦ C.degreeZero ((d (σ i).1 : P) * K.ψ (σ i).1 y) (σ i).2, ∑ k, q k • K.l k,
    SY.sum_mem fun k _ ↦ Cover.smul_mem_of_mem (hq k) (K.l_mem k), ?_⟩
  rw [σ.sum_comp fun x : Fin K.coverE.size × Fin C.rank ↦
      C.degreeZero ((d x.1 : P) * K.ψ x.1 y) x.2 • (C.basis (x.2, 0) • K.l x.1),
    Fintype.sum_prod_type, Finset.smul_sum, ← Finset.sum_add_distrib]
  conv_lhs => rw [← one_smul P y, ← hd', Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul, K.smul_eqY, smul_smul, e k, add_smul, Finset.sum_smul, mul_smul]
  simp only [smul_assoc]

/-- **Sections of a twist spanning along the two fibres**: with coefficients in the base, modulo
multiples of the coordinate, and vanishing on the other fibre. -/
theorem Twisted.nonempty_generators_shift (L : Twisted E) {m : ℕ} (hm : L.SplitsAt m) :
    Nonempty (L.shift (m + 2)).Generators := by
  obtain ⟨n₀, a, ha, hspan₀⟩ := L.cover₀.exists_span_mod
  obtain ⟨n₁, b, hb, hspan₁⟩ : ∃ (n : ℕ) (b : Fin n → L.T.Y.carrier),
      (∀ j, b j ∈ L.shiftY₁ (m + 2)) ∧ ∀ y ∈ L.shiftY₁ (m + 2), ∃ c : Fin n → R,
        ∃ z ∈ L.shiftY₁ (m + 2), y = ∑ j, c j • b j + ((Q.t⁻¹ : Pˣ) : P) • z :=
    (L.shift (m + 2)).cover₁.exists_span_mod
  choose p hp p' hp' e using fun i ↦ hm (((Q.t⁻¹ : Pˣ) : P) • a i)
  choose x hx hxb using hb
  choose q hq q' hq' e' using fun j ↦ hm ((Q.t : P) ^ (m + 1) • x j)
  let v : Fin n₀ → L.T.Y.carrier := fun i ↦ (Q.t : P) ^ (m + 1) • p' i
  let w : Fin n₁ → L.T.Y.carrier := fun j ↦ (Q.t : P) • q j
  have hv : ∀ i, v i = a i - (Q.t : P) • p i := fun i ↦ by
    have := congrArg (fun y ↦ (Q.t : P) • y) (e i)
    simp only [smul_smul, Units.mul_inv, one_smul, smul_add] at this
    rw [this, add_sub_cancel_left]
    exact congrArg (fun c : P ↦ c • p' i) (pow_succ' _ _)
  have hw : ∀ j, w j = b j - (Q.t : P) ^ (m + 1) • q' j := fun j ↦ by
    have := congrArg (fun y ↦ (Q.t : P) • y) (e' j)
    simp only [smul_smul, smul_add, ← pow_succ'] at this
    rw [← hxb j]
    exact eq_sub_of_add_eq this.symm
  have hv₀ : ∀ i, v i ∈ L.Y₀ := fun i ↦ by
    rw [hv]
    exact sub_mem (ha i) (Cover.smul_mem_of_mem Q.zero.coe_mem (hp i))
  have hmem : ∀ y ∈ L.Y₁, (Q.t : P) ^ (m + 1) • y ∈ L.shiftY₁ (m + 2) ∧
      ∃ z ∈ L.shiftY₁ (m + 2), (Q.t : P) ^ (m + 1) • y = ((Q.t⁻¹ : Pˣ) : P) • z := fun y hy ↦ by
    have h₂ : ∃ z ∈ L.shiftY₁ (m + 2),
        (Q.t : P) ^ (m + 1) • y = ((Q.t⁻¹ : Pˣ) : P) • z :=
      ⟨_, ⟨y, hy, rfl⟩, by
        show _ = ((Q.t⁻¹ : Pˣ) : P) • (Q.t : P) ^ (m + 2) • y
        rw [smul_smul, pow_succ' _ (m + 1), ← mul_assoc, Units.inv_mul, one_mul]⟩
    refine ⟨?_, h₂⟩
    obtain ⟨z, hz, h⟩ := h₂
    rw [h]
    exact Cover.smul_mem_of_mem Q.infty.coe_mem hz
  have hw₁ : ∀ j, w j ∈ L.shiftY₁ (m + 2) := fun j ↦ by
    rw [hw, ← hxb j]
    exact sub_mem ⟨x j, hx j, rfl⟩ (hmem _ (hq' j)).1
  have strong₀ : ∀ y ∈ L.Y₀, ∃ c : Fin n₀ → R, ∃ z ∈ L.Y₀, y = ∑ i, c i • v i + (Q.t : P) • z := by
    intro y hy
    obtain ⟨c, z, hz, rfl⟩ := hspan₀ y hy
    refine ⟨c, ∑ i, c i • p i + z, add_mem ((L.Y₀.restrictScalars R).sum_mem fun i _ ↦
      (L.Y₀.restrictScalars R).smul_mem _ (hp i)) hz, ?_⟩
    simp only [hv, smul_sub, Finset.sum_sub_distrib, smul_add, Finset.smul_sum,
      smul_comm (Q.t : P) (c _)]
    abel
  have strong₁ : ∀ y ∈ L.shiftY₁ (m + 2), ∃ c : Fin n₁ → R, ∃ z ∈ L.shiftY₁ (m + 2),
      y = ∑ j, c j • w j + ((Q.t⁻¹ : Pˣ) : P) • z := by
    intro y hy
    obtain ⟨c, z, hz, rfl⟩ := hspan₁ y hy
    choose d hd hd' using fun j ↦ (hmem _ (hq' j)).2
    refine ⟨c, ∑ j, c j • d j + z, add_mem (((L.shiftY₁ (m + 2)).restrictScalars R).sum_mem
      fun j _ ↦ ((L.shiftY₁ (m + 2)).restrictScalars R).smul_mem _ (hd j)) hz, ?_⟩
    simp only [hw, hd', smul_sub, Finset.sum_sub_distrib, smul_add, Finset.smul_sum,
      smul_comm ((Q.t⁻¹ : Pˣ) : P) (c _)]
    abel
  exact ⟨{ n₀ := n₀, n₁ := n₁, v := v, w := w, v_mem₀ := hv₀, w_mem₁ := hw₁
           v_vanish := fun i ↦ (hmem _ (hp' i)).2
           w_vanish := fun j ↦ ⟨q j, hq j, rfl⟩
           gen₀ := strong₀, gen₁ := strong₁ }⟩

end DetCohomology.Weil
