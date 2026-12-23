/-
The Markov rules for the closure of the planar algebra BMW.
-/
import Canon.Lemmas.BMWPlanar.CloseRight
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.Spanning

/-!
# The Markov rules for the closure of the planar algebra BMW

Closing all strings of an element of the `n`-th algebra of the planar algebra BMW gives a closed
network.  Composed with an algebra map from the Birman–Murakami–Wenzl algebra on `n` strands that
takes the generators to the placed boxes, and with any linear form on the closed networks, this
is a linear form `Tr` on the Birman–Murakami–Wenzl algebra that satisfies the Markov rules: for
`u`, `v` in the subalgebra of the first `t` letters

* `δ Tr (u g_t v) = a Tr (u v)`, because closing the string `t + 1` through the crossing makes a
  curl, and every further string gives a closed string;
* `δ Tr (u e_t v) = Tr (u v)`, by the skein relation.

## Main definitions and statements

* `PlanarAlgebraB.Presented.inclPow`, `PlanarAlgebraB.Presented.closure`: adding `m` strings on the
  right, and closing all strings, on the algebras of a planar algebra given by generators and
  relations.
* `PlanarAlgebraB.BMW.closure_one`: the closure of the unit is `δ ^ n` times the empty network.
* `PlanarAlgebraB.BMW.delta_smul_closure_mul_gSeq_mul`,
  `PlanarAlgebraB.BMW.delta_smul_closure_mul_eSeq_mul`: the Markov rules.
-/

namespace PlanarAlgebraB

universe u w

namespace Presented

variable {L : ℕ → Type u} (K : Type w) [CommRing K]
  (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j)))

/-- The map from the `k`-th to the `(k + m)`-th algebra of a planar algebra given by generators
and relations that adds `m` strings on the right. -/
noncomputable def inclPow (k : ℕ) : (m : ℕ) → Presented K R k →ₐ[K] Presented K R (k + m)
  | 0 => AlgHom.id K (Presented K R k)
  | m + 1 => (incl K R (k + m)).comp (inclPow k m)

/-- Closing all strings around the right, the last one innermost, on the algebras of a planar
algebra given by generators and relations. -/
noncomputable def closure : (k : ℕ) → Presented K R k →ₗ[K] Presented K R 0
  | 0 => LinearMap.id
  | k + 1 => (closure k).comp (closeRight K R k)

theorem inclPow_mk_of_ofWord (k m : ℕ) {w : List (Slice L)} (h : Valid false k w k) :
    inclPow K R k m (mk K R k (MonoidAlgebra.of K _ (TangleB.ofWord w h))) =
      mk K R (k + m) (MonoidAlgebra.of K _ (TangleB.ofWord w (h.add_right m))) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show incl K R (k + m) (inclPow K R k m _) = _
    rw [ih, incl_mk_of_tangle]
    rfl

end Presented

namespace BMW

open BMWAlgebraB

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- The closure of an element with `m` straight last strings. -/
theorem closure_inclPow (k m : ℕ) (X : Presented K (relationsWithLoop a x) k) :
    Presented.closure K _ (k + m) (Presented.inclPow K _ k m X) =
      BMWAlgebraB.delta a x ^ m • Presented.closure K _ k X := by
  induction m with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ m ih =>
    show Presented.closure K _ (k + m) (Presented.closeRight K _ (k + m)
      (Presented.incl K _ (k + m) (Presented.inclPow K _ k m X))) = _
    rw [closeRight_incl, map_smul, ih, smul_smul, pow_succ']

/-- The closure of the unit is a power of the value of a closed string. -/
theorem closure_one (n : ℕ) :
    Presented.closure K (relationsWithLoop a x) n 1 = BMWAlgebraB.delta a x ^ n • 1 := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]
    rfl
  | succ n ih =>
    show Presented.closure K _ n (Presented.closeRight K _ n 1) = _
    rw [closeRight_one, map_smul, ih, smul_smul, pow_succ']

/-- The closure of a product with an element in the middle whose last string closes to a
scalar. -/
theorem closure_inclPow_incl_mul_mul_incl (t m : ℕ)
    (U V : Presented K (relationsWithLoop a x) (t + 1))
    (Γ : Presented K (relationsWithLoop a x) (t + 2)) {c : K}
    (hΓ : Presented.closeRight K _ (t + 1) Γ = c • 1) :
    Presented.closure K _ (t + 2 + m) (Presented.inclPow K _ (t + 2) m
        (Presented.incl K _ (t + 1) U * Γ * Presented.incl K _ (t + 1) V)) =
      (BMWAlgebraB.delta a x ^ m * c) • Presented.closure K _ (t + 1) (U * V) := by
  rw [closure_inclPow]
  show BMWAlgebraB.delta a x ^ m • Presented.closure K _ (t + 1) (Presented.closeRight K _ (t + 1)
    (Presented.incl K _ (t + 1) U * Γ * Presented.incl K _ (t + 1) V)) = _
  rw [Presented.closeRight_incl_mul_mul_incl, hΓ, mul_smul_comm, mul_one, smul_mul_assoc,
    map_smul, smul_smul]

/-- The closure of a product of two elements with straight last strings. -/
theorem closure_inclPow_incl_mul_incl (t m : ℕ)
    (U V : Presented K (relationsWithLoop a x) (t + 1)) :
    Presented.closure K _ (t + 2 + m) (Presented.inclPow K _ (t + 2) m
        (Presented.incl K _ (t + 1) U * Presented.incl K _ (t + 1) V)) =
      (BMWAlgebraB.delta a x ^ m * BMWAlgebraB.delta a x) •
        Presented.closure K _ (t + 1) (U * V) := by
  rw [closure_inclPow, ← map_mul]
  show BMWAlgebraB.delta a x ^ m • Presented.closure K _ (t + 1) (Presented.closeRight K _ (t + 1)
    (Presented.incl K _ (t + 1) (U * V))) = _
  rw [closeRight_incl, map_smul, smul_smul]

theorem valid_placeWord (l : Label 2) {i c : ℕ} (h : i + 2 ≤ c) :
    Valid false c (placeWord l i) c :=
  Letter.Fits.valid (l := Letter.box l i) h

/-- A placed box with `m` more straight strings on the right. -/
theorem mk_place_add (l : Label 2) {i k : ℕ} (h : i + 2 ≤ k) (m : ℕ) :
    Presented.mk K (relationsWithLoop a x) (k + m) (MonoidAlgebra.of K _ (place l (k + m) i)) =
      Presented.inclPow K _ k m
        (Presented.mk K (relationsWithLoop a x) k (MonoidAlgebra.of K _ (place l k i))) := by
  rw [place, dif_pos (valid_placeWord l (Nat.le_add_right_of_le h)), place,
    dif_pos (valid_placeWord l h), Presented.inclPow_mk_of_ofWord]

theorem mk_place_succ (l : Label 2) {i k : ℕ} (h : i + 2 ≤ k) :
    Presented.mk K (relationsWithLoop a x) (k + 1) (MonoidAlgebra.of K _ (place l (k + 1) i)) =
      Presented.incl K _ k
        (Presented.mk K (relationsWithLoop a x) k (MonoidAlgebra.of K _ (place l k i))) :=
  mk_place_add a x l h 1

section Rules

variable {t m : ℕ}
  (ψ : BMWAlgebraB K a x (t + 2 + m) →ₐ[K] Presented K (relationsWithLoop a x) (t + 2 + m))
  (hψ : ∀ i : Fin (t + 2 + m - 1),
    ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x (t + 2 + m)) =
        Presented.mk K (relationsWithLoop a x) (t + 2 + m) (MonoidAlgebra.of K _
          (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) (t + 2 + m) i)) ∧
      ψ (((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB K a x (t + 2 + m))ˣ) :
          BMWAlgebraB K a x (t + 2 + m)) =
        Presented.mk K (relationsWithLoop a x) (t + 2 + m) (MonoidAlgebra.of K _
          (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) (t + 2 + m) i)))

include hψ

/-- The subalgebra of the first `t` letters is mapped into the elements whose strings beyond
the first `t + 1` are straight. -/
theorem apply_mem_range_of_mem_initialSub {u : BMWAlgebraB K a x (t + 2 + m)}
    (hu : u ∈ initialSub K (gSeq a x (t + 2 + m)) (gInvSeq a x (t + 2 + m))
      (eSeq a x (t + 2 + m)) t) :
    ψ u ∈ ((Presented.inclPow K (relationsWithLoop a x) (t + 2) m).comp
      (Presented.incl K _ (t + 1))).range := by
  have key : ∀ (l : Label 2) (i : ℕ), i < t →
      Presented.mk K (relationsWithLoop a x) (t + 2 + m) (MonoidAlgebra.of K _
        (place l (t + 2 + m) i)) ∈ ((Presented.inclPow K (relationsWithLoop a x) (t + 2) m).comp
          (Presented.incl K _ (t + 1))).range := by
    intro l i hi
    refine ⟨Presented.mk K _ (t + 1) (MonoidAlgebra.of K _ (place l (t + 1) i)), ?_⟩
    show Presented.inclPow K _ (t + 2) m (Presented.incl K _ (t + 1) _) = _
    rw [← mk_place_succ a x l (by omega), ← mk_place_add a x l (by omega)]
  have hg : ∀ i, i < t → ψ (gSeq a x (t + 2 + m) i) ∈
      ((Presented.inclPow K (relationsWithLoop a x) (t + 2) m).comp
        (Presented.incl K _ (t + 1))).range := by
    intro i hi
    have hin : i < t + 2 + m - 1 := by omega
    rw [gSeq, dif_pos hin, (hψ ⟨i, hin⟩).1]
    exact key _ i hi
  have hh : ∀ i, i < t → ψ (gInvSeq a x (t + 2 + m) i) ∈
      ((Presented.inclPow K (relationsWithLoop a x) (t + 2) m).comp
        (Presented.incl K _ (t + 1))).range := by
    intro i hi
    have hin : i < t + 2 + m - 1 := by omega
    rw [gInvSeq, dif_pos hin, (hψ ⟨i, hin⟩).2]
    exact key _ i hi
  induction hu using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := hy
    · exact hg i hi
    · exact hh i hi
    · have hin : i < t + 2 + m - 1 := by omega
      have e : eSeq a x (t + 2 + m) i = ((x⁻¹ : Kˣ) : K) •
          (gSeq a x (t + 2 + m) i + gInvSeq a x (t + 2 + m) i) - 1 := by
        rw [eSeq, gSeq, gInvSeq, dif_pos hin, dif_pos hin, dif_pos hin, e_eq]
      rw [e, map_sub, map_smul, map_add, map_one]
      exact Subalgebra.sub_mem _
        (Subalgebra.smul_mem _ (Subalgebra.add_mem _ (hg i hi) (hh i hi)) _) (Subalgebra.one_mem _)
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Subalgebra.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ hy hz

/-- The Markov rule for a crossing and for its inverse, the number of strings being written as
`t + 2 + m`. -/
theorem delta_smul_closure_add_mul_gSeq_mul {u v : BMWAlgebraB K a x (t + 2 + m)}
    (hu : u ∈ initialSub K (gSeq a x (t + 2 + m)) (gInvSeq a x (t + 2 + m))
      (eSeq a x (t + 2 + m)) t)
    (hv : v ∈ initialSub K (gSeq a x (t + 2 + m)) (gInvSeq a x (t + 2 + m))
      (eSeq a x (t + 2 + m)) t) :
    BMWAlgebraB.delta a x • Presented.closure K _ (t + 2 + m)
        (ψ (u * gSeq a x (t + 2 + m) t * v)) =
      (a : K) • Presented.closure K _ (t + 2 + m) (ψ (u * v)) ∧
    BMWAlgebraB.delta a x • Presented.closure K _ (t + 2 + m)
        (ψ (u * gInvSeq a x (t + 2 + m) t * v)) =
      ((a⁻¹ : Kˣ) : K) • Presented.closure K _ (t + 2 + m) (ψ (u * v)) := by
  obtain ⟨U, hU'⟩ := apply_mem_range_of_mem_initialSub a x ψ hψ hu
  obtain ⟨V, hV'⟩ := apply_mem_range_of_mem_initialSub a x ψ hψ hv
  have hU : Presented.inclPow K _ (t + 2) m (Presented.incl K _ (t + 1) U) = ψ u := hU'
  have hV : Presented.inclPow K _ (t + 2) m (Presented.incl K _ (t + 1) V) = ψ v := hV'
  have htn : t < t + 2 + m - 1 := by omega
  have huv : Presented.closure K _ (t + 2 + m) (ψ (u * v)) =
      (BMWAlgebraB.delta a x ^ m * BMWAlgebraB.delta a x) •
        Presented.closure K _ (t + 1) (U * V) := by
    have e0 : ψ (u * v) = Presented.inclPow K _ (t + 2) m
        (Presented.incl K _ (t + 1) U * Presented.incl K _ (t + 1) V) := by
      rw [map_mul, map_mul, hU, hV]
    rw [e0, closure_inclPow_incl_mul_incl]
  constructor
  · have hg : ψ (gSeq a x (t + 2 + m) t) = Presented.inclPow K _ (t + 2) m
        (Presented.mk K (relationsWithLoop a x) (t + 2) (MonoidAlgebra.of K _
          (place (if t % 2 = 0 then Label.R else Label.Q) (t + 2) t))) := by
      rw [gSeq, dif_pos htn, (hψ ⟨t, htn⟩).1, mk_place_add a x _ (Nat.le_refl _)]
    have e1 : ψ (u * gSeq a x (t + 2 + m) t * v) = Presented.inclPow K _ (t + 2) m
        (Presented.incl K _ (t + 1) U * Presented.mk K (relationsWithLoop a x) (t + 2)
          (MonoidAlgebra.of K _ (place (if t % 2 = 0 then Label.R else Label.Q) (t + 2) t)) *
          Presented.incl K _ (t + 1) V) := by
      rw [map_mul, map_mul, map_mul, map_mul, hU, hV, hg]
    rw [e1, closure_inclPow_incl_mul_mul_incl a x t m U V _ (closeRight_place_pos a x t), huv,
      smul_smul, smul_smul]
    congr 1
    ring
  · have hg : ψ (gInvSeq a x (t + 2 + m) t) = Presented.inclPow K _ (t + 2) m
        (Presented.mk K (relationsWithLoop a x) (t + 2) (MonoidAlgebra.of K _
          (place (if t % 2 = 0 then Label.Q else Label.R) (t + 2) t))) := by
      rw [gInvSeq, dif_pos htn, (hψ ⟨t, htn⟩).2, mk_place_add a x _ (Nat.le_refl _)]
    have e1 : ψ (u * gInvSeq a x (t + 2 + m) t * v) = Presented.inclPow K _ (t + 2) m
        (Presented.incl K _ (t + 1) U * Presented.mk K (relationsWithLoop a x) (t + 2)
          (MonoidAlgebra.of K _ (place (if t % 2 = 0 then Label.Q else Label.R) (t + 2) t)) *
          Presented.incl K _ (t + 1) V) := by
      rw [map_mul, map_mul, map_mul, map_mul, hU, hV, hg]
    rw [e1, closure_inclPow_incl_mul_mul_incl a x t m U V _ (closeRight_place_neg a x t), huv,
      smul_smul, smul_smul]
    congr 1
    ring

/-- The Markov rule for a cup–cap, the number of strings being written as `t + 2 + m`. -/
theorem delta_smul_closure_add_mul_eSeq_mul {u v : BMWAlgebraB K a x (t + 2 + m)}
    (hu : u ∈ initialSub K (gSeq a x (t + 2 + m)) (gInvSeq a x (t + 2 + m))
      (eSeq a x (t + 2 + m)) t)
    (hv : v ∈ initialSub K (gSeq a x (t + 2 + m)) (gInvSeq a x (t + 2 + m))
      (eSeq a x (t + 2 + m)) t) :
    BMWAlgebraB.delta a x • Presented.closure K _ (t + 2 + m)
        (ψ (u * eSeq a x (t + 2 + m) t * v)) =
      Presented.closure K _ (t + 2 + m) (ψ (u * v)) := by
  obtain ⟨h₁, h₂⟩ := delta_smul_closure_add_mul_gSeq_mul a x ψ hψ hu hv
  have htn : t < t + 2 + m - 1 := by omega
  have e : u * eSeq a x (t + 2 + m) t * v = ((x⁻¹ : Kˣ) : K) •
      (u * gSeq a x (t + 2 + m) t * v + u * gInvSeq a x (t + 2 + m) t * v) - u * v := by
    rw [eSeq, gSeq, gInvSeq, dif_pos htn, dif_pos htn, dif_pos htn, e_eq]
    rw [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
  rw [e, map_sub, map_smul, map_add, map_sub, map_smul, map_add, smul_sub, smul_comm, smul_add,
    h₁, h₂, ← add_smul, smul_smul, ← sub_smul]
  have hc : ((x⁻¹ : Kˣ) : K) * ((a : K) + ((a⁻¹ : Kˣ) : K)) - BMWAlgebraB.delta a x = 1 := by
    rw [BMWAlgebraB.delta]
    ring
  rw [hc, one_smul]

end Rules

section Statement

variable {n : ℕ} (ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n)
  (hψ : ∀ i : Fin (n - 1),
    ψ (BMWAlgebraB.g a x i : BMWAlgebraB K a x n) =
        Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
          (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) ∧
      ψ (((BMWAlgebraB.g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) =
        Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
          (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i)))

include hψ

/-- **The Markov rule for a crossing.**  Let `ψ` be an algebra map from the
Birman–Murakami–Wenzl algebra on `n` strands to the `n`-th algebra of the planar algebra BMW that
takes the generators and their inverses to the placed boxes.  For `u`, `v` in the subalgebra of
the first `t` letters, `δ` times the closure of the image of `u g_t v` is `a` times the closure
of the image of `u v`. -/
theorem delta_smul_closure_mul_gSeq_mul {t : ℕ} (ht : t < n - 1) {u v : BMWAlgebraB K a x n}
    (hu : u ∈ initialSub K (gSeq a x n) (gInvSeq a x n) (eSeq a x n) t)
    (hv : v ∈ initialSub K (gSeq a x n) (gInvSeq a x n) (eSeq a x n) t) :
    BMWAlgebraB.delta a x • Presented.closure K _ n (ψ (u * gSeq a x n t * v)) =
      (a : K) • Presented.closure K _ n (ψ (u * v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = t + 2 + m := ⟨n - (t + 2), by omega⟩
  exact (delta_smul_closure_add_mul_gSeq_mul a x ψ hψ hu hv).1

/-- **The Markov rule for a cup–cap.**  For `u`, `v` in the subalgebra of the first `t` letters,
`δ` times the closure of the image of `u e_t v` is the closure of the image of `u v`. -/
theorem delta_smul_closure_mul_eSeq_mul {t : ℕ} (ht : t < n - 1) {u v : BMWAlgebraB K a x n}
    (hu : u ∈ initialSub K (gSeq a x n) (gInvSeq a x n) (eSeq a x n) t)
    (hv : v ∈ initialSub K (gSeq a x n) (gInvSeq a x n) (eSeq a x n) t) :
    BMWAlgebraB.delta a x • Presented.closure K _ n (ψ (u * eSeq a x n t * v)) =
      Presented.closure K _ n (ψ (u * v)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = t + 2 + m := ⟨n - (t + 2), by omega⟩
  exact delta_smul_closure_add_mul_eSeq_mul a x ψ hψ hu hv

end Statement

end BMW

end PlanarAlgebraB
