import Canon.Lemmas.ComplementaryLemmas.ChevalleyEilenberg.Cartan
import Canon.Lemmas.ComplementaryLemmas.SemiInfinite.VolumeWedge

/-!
# The change of a Lie algebra by a subalgebra of finite codimension

Let `A` be a subalgebra of finite codimension `d` in a Lie algebra `B`, and `v` a volume form on the
quotient on which `A` acts trivially. Then the product with `v` carries the cochains of `A` to
those of `B`, raises degrees by `d` and commutes with the differentials up to the sign `(-1) ^ d`.

## Main results

* `ComplementaryLemmas.SemiInfinite.differential_volumeWedge`: that the product commutes with the
  differentials.
-/

open LieModule.Cohomology ComplementaryLemmas.ChevalleyEilenberg

namespace ComplementaryLemmas.SemiInfinite

section Tuples

variable {α : Type*} {d q : ℕ}

/-- A place of the first tuple is none of the second one. -/
theorem castAdd_ne_natAdd (i : Fin d) (j : Fin q) : Fin.castAdd q i ≠ Fin.natAdd d j := fun h => by
  have h1 := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h1
  omega

/-- A change of the first one of two joined tuples. -/
theorem update_append_left (b : Fin d → α) (a : Fin q → α) (i : Fin d) (z : α) :
    Function.update (Fin.append b a) (Fin.castAdd q i) z =
      Fin.append (Function.update b i z) a := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    by_cases h : j = i
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' =>
        h (Fin.castAdd_injective _ _ h'), Fin.append_left]
  · rw [Fin.append_right, Function.update_of_ne (castAdd_ne_natAdd i j).symm, Fin.append_right]

/-- A change of the second one of two joined tuples. -/
theorem update_append_right (b : Fin d → α) (a : Fin q → α) (i : Fin q) (z : α) :
    Function.update (Fin.append b a) (Fin.natAdd d i) z =
      Fin.append b (Function.update a i z) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · rw [Fin.append_left, Function.update_of_ne (castAdd_ne_natAdd j i), Fin.append_left]
  · rw [Fin.append_right]
    by_cases h : j = i
    · rw [h, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' =>
        h (Fin.natAdd_injective _ _ h'), Fin.append_right]

end Tuples

variable {k A B Q M : Type*} [Field k] [LieRing A] [LieAlgebra k A] [LieRing B] [LieAlgebra k B]
  [AddCommGroup Q] [Module k Q] [AddCommGroup M] [Module k M] [LieRingModule A M] [LieModule k A M]
  [LieRingModule B M] [LieModule k B M] {ι : A →ₗ⁅k⁆ B} {π : B →ₗ[k] Q} {d : ℕ}
  (hι : Function.Injective (ι : A →ₗ[k] B)) (hπ : Function.Exact (ι : A →ₗ[k] B) π)
  (hM : ∀ (x : A) (m : M), ⁅ι x, m⁆ = ⁅x, m⁆) {v : Q [⋀^Fin d]→ₗ[k] k}
  (hv : ∀ (x : A) (b : Fin d → B), ∑ i, v (π ∘ Function.update b i ⁅ι x, b i⁆) = 0)

omit [LieModule k B M] in
include hπ hM hv in
/-- The product with `v` commutes with the derivative along an element of `A`. -/
theorem derivative_volumeWedge {p : ℕ} (w : A [⋀^Fin p]→ₗ[k] M) (x : A) (b : Fin d → B)
    (a : Fin p → A) : ⁅ι x, volumeWedge π hι v p w (Fin.append b (ι ∘ a))⁆ -
      ∑ i, volumeWedge π hι v p w (Function.update (Fin.append b (ι ∘ a)) i
        ⁅ι x, Fin.append b (ι ∘ a) i⁆) =
      v (π ∘ b) • (⁅x, w a⁆ - ∑ i, w (Function.update a i ⁅x, a i⁆)) := by
  have h1 : ∀ (b : Fin d → B) (a : Fin p → A),
    volumeWedge π hι v p w (Fin.append b (ι ∘ a)) = v (π ∘ b) • w a := volumeWedge_append hι hπ v w
  have h2 : ∀ i, Function.update (ι ∘ a) i ⁅ι x, ι (a i)⁆ = ι ∘ Function.update a i ⁅x, a i⁆ :=
    fun i => by rw [← LieHom.map_lie, Function.comp_update]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, update_append_left, update_append_right,
    Function.comp_apply, h2, h1, ← Finset.sum_smul, hv, zero_smul, zero_add, lie_smul, hM,
    ← Finset.smul_sum, smul_sub]

omit [LieRingModule A M] [LieModule k A M] [LieRingModule B M] [LieModule k B M] in
include hπ in
/-- The contraction of the product with an element of `A`. -/
theorem curryLeft_volumeWedge [FiniteDimensional k Q] (hd : Module.finrank k Q = d) {p : ℕ}
    (w : A [⋀^Fin (p + 1)]→ₗ[k] M) (x : A) :
    AlternatingMap.curryLeft (n := d + p) (volumeWedge π hι v (p + 1) w) (ι x) =
      (-1 : ℤ) ^ d • volumeWedge π hι v p (w.curryLeft x) := by
  refine ext_append (ι := (ι : A →ₗ[k] B)) (fun x hx => (hπ x).1 hx) hd fun b a => ?_
  rw [map_vecCons_append, show Matrix.vecCons (ι x) ((ι : A →ₗ[k] B) ∘ a) =
    (ι : A →ₗ[k] B) ∘ Matrix.vecCons x a from (Fin.comp_cons _ _ _).symm,
    volumeWedge_append hι hπ, AlternatingMap.smul_apply, volumeWedge_append hι hπ,
    AlternatingMap.curryLeft_apply_apply]

omit [LieRingModule A M] [LieModule k A M] [LieRingModule B M] [LieModule k B M] in
include hπ in
/-- A form on `B` that is, up to a sign, the product with `v` if its contractions with `A` are. -/
theorem eq_smul_volumeWedge [FiniteDimensional k Q] (hd : Module.finrank k Q = d) {p : ℕ}
    {c : A [⋀^Fin (p + 1)]→ₗ[k] M} {τ : B [⋀^Fin (d + (p + 1))]→ₗ[k] M}
    (h : ∀ x b a, AlternatingMap.curryLeft (n := d + p) τ (ι x) (Fin.append b (ι ∘ a)) =
      v (π ∘ b) • c (Matrix.vecCons x a)) : τ = (-1 : ℤ) ^ d • volumeWedge π hι v (p + 1) c := by
  refine ext_append (ι := (ι : A →ₗ[k] B)) (fun x hx => (hπ x).1 hx) hd fun b a => ?_
  obtain ⟨x, a, rfl⟩ : ∃ y w, Matrix.vecCons y w = a := ⟨a 0, Fin.tail a, Fin.cons_self_tail a⟩
  have h1 := h x b a
  rw [map_vecCons_append, show Matrix.vecCons (ι x) (ι ∘ a) =
    (ι : A →ₗ[k] B) ∘ Matrix.vecCons x a from (Fin.comp_cons _ _ _).symm] at h1
  rw [AlternatingMap.smul_apply, volumeWedge_append hι hπ, ← h1, smul_smul, ← pow_add,
    Even.neg_one_pow ⟨d, rfl⟩, one_smul]

include hπ hM hv in
/-- **The product with an invariant volume form commutes with the differentials** up to a sign. -/
theorem differential_volumeWedge [FiniteDimensional k Q] (hd : Module.finrank k Q = d) : ∀ {p : ℕ}
    (w : A [⋀^Fin p]→ₗ[k] M), alternatingDifferential k B M (d + p) (volumeWedge π hι v p w) =
      (-1 : ℤ) ^ d • volumeWedge π hι v (p + 1) (alternatingDifferential k A M p w) := by
  intro p
  induction p with
  | zero =>
    intro w
    refine eq_smul_volumeWedge hι hπ hd fun x b a => ?_
    refine (alternatingDifferential_vecCons_of_contraction (fun u i hu => ?_) _).trans
      ((derivative_volumeWedge hι hπ hM hv w x b a).trans ?_)
    · have h1 := volumeWedge_append hι hπ v w u Fin.elim0
      rw [show (ι : A →ₗ[k] B) ∘ Fin.elim0 = Fin.elim0 from funext fun i => i.elim0,
        Fin.append_elim0, v.map_coord_zero i ((congrArg π hu).trans ((hπ (ι x)).2 ⟨x, rfl⟩)),
        zero_smul] at h1
      exact h1
    · rw [alternatingDifferential_zero_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
        Subsingleton.elim a ![]]
      rfl
  | succ p ih =>
    intro w
    refine eq_smul_volumeWedge hι hπ hd fun x b a => ?_
    refine (alternatingDifferential_vecCons (n := d + p) (ι x) _ _).trans ?_
    rw [curryLeft_volumeWedge hι hπ hd, map_zsmul, ih, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨d, rfl⟩, one_smul]
    refine (congrArg₂ (· - ·) (derivative_volumeWedge hι hπ hM hv w x b a)
      (volumeWedge_append hι hπ v _ b a)).trans ?_
    rw [← smul_sub, alternatingDifferential_vecCons]

end ComplementaryLemmas.SemiInfinite
