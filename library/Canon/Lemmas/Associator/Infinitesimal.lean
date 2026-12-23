import Canon.Lemmas.DrinfeldCategory.AssociatorEval

/-!
# Infinitesimal symmetries of the associator relations

An infinitesimal symmetry of degree `n` of the associator relations is a primitive noncommutative
polynomial `ψ(A, B)`, homogeneous of degree `n ≥ 2`, that satisfies the linearised two-cycle,
hexagon and pentagon relations and the relation `[ψ(A, B), A] = [ψ(B, C), C]` for `C = -A - B`:
an element of the graded Grothendieck–Teichmüller Lie algebra.  This file proves consequences
for elements of an arbitrary algebra.

## Main definitions

* `Associator.IsInfinitesimalSymmetry n ψ`: the predicate.
-/

open TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace Associator

variable {k : Type*} [CommRing k]

/-- Putting scalar multiples for the variables multiplies a homogeneous polynomial of degree `d`
by the `d`-th power of the scalar. -/
theorem lift_smul_of_mem_gradedPart {S : Type*} [Ring S] [Algebra k S] (c : k) (x y : S) {d : ℕ}
    {p : FreeAlgebra k (Fin 2)} (hp : p ∈ FreeAlgebra.gradedPart k (Fin 2) d) :
    FreeAlgebra.lift k ![c • x, c • y] p = c ^ d • FreeAlgebra.lift k ![x, y] p := by
  rw [FreeAlgebra.gradedPart] at hp
  induction hp using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add a b i _ _ iha ihb => rw [map_add, map_add, iha, ihb, smul_add]
  | mem_mul m hm i a _ ih =>
    have hm' : FreeAlgebra.lift k ![c • x, c • y] m = c • FreeAlgebra.lift k ![x, y] m := by
      induction hm using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        fin_cases j <;> simp
      | zero => simp
      | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb, smul_add]
      | smul r a _ iha => rw [map_smul, map_smul, iha, smul_comm]
    rw [map_mul, map_mul, hm', ih, smul_mul_smul_comm, ← pow_succ']

/-- An infinitesimal symmetry of degree `n` of the associator relations, an element of degree `n`
of the graded Grothendieck–Teichmüller Lie algebra. -/
structure IsInfinitesimalSymmetry (n : ℕ) (ψ : FreeAlgebra k (Fin 2)) : Prop where
  /-- `ψ` is homogeneous of degree `n`. -/
  mem : ψ ∈ FreeAlgebra.gradedPart k (Fin 2) n
  /-- The degree is at least two. -/
  two_le : 2 ≤ n
  /-- `ψ` is primitive. -/
  primitive : freeComul k (Fin 2) ψ = ψ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ψ
  /-- The linearised two-cycle relation. -/
  swap : FreeAlgebra.lift k ![FreeAlgebra.ι k (1 : Fin 2), FreeAlgebra.ι k 0] ψ + ψ = 0
  /-- The linearised hexagon relation. -/
  cyclic :
    FreeAlgebra.lift k
        ![-FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1, FreeAlgebra.ι k 0] ψ +
      FreeAlgebra.lift k
        ![FreeAlgebra.ι k (1 : Fin 2), -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1] ψ +
      ψ = 0
  /-- `[ψ(A, B), A] = [ψ(B, C), C]`. -/
  bracket :
    ⁅ψ, FreeAlgebra.ι k (0 : Fin 2)⁆ =
      ⁅FreeAlgebra.lift k
          ![FreeAlgebra.ι k (1 : Fin 2), -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1] ψ,
        -FreeAlgebra.ι k (0 : Fin 2) - FreeAlgebra.ι k 1⁆
  /-- The linearised pentagon relation. -/
  pentagon :
    FreeAlgebra.lift k ![ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide),
        ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide),
        ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)] ψ =
    FreeAlgebra.lift k ![ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide),
        ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 2 (by decide),
        ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 3 (by decide) +
          ChordDiagram.HorizontalAlgebra.chord k (2 : Fin 4) 3 (by decide)] ψ +
      FreeAlgebra.lift k ![ChordDiagram.HorizontalAlgebra.chord k (0 : Fin 4) 1 (by decide),
        ChordDiagram.HorizontalAlgebra.chord k (1 : Fin 4) 2 (by decide)] ψ

namespace IsInfinitesimalSymmetry

variable {n : ℕ} {ψ : FreeAlgebra k (Fin 2)} {S : Type*} [Ring S] [Algebra k S]

/-- An algebra map carries the value at two elements to the value at their images. -/
theorem map_lift {T : Type*} [Ring T] [Algebra k T] (g : S →ₐ[k] T) (x y : S)
    (p : FreeAlgebra k (Fin 2)) :
    g (FreeAlgebra.lift k ![x, y] p) = FreeAlgebra.lift k ![g x, g y] p := by
  have h : g.comp (FreeAlgebra.lift k ![x, y]) = FreeAlgebra.lift k ![g x, g y] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp
  exact DFunLike.congr_fun h p

/-- An element that commutes with two elements commutes with every value at them. -/
theorem commute_lift {x y z : S} (hx : Commute x z) (hy : Commute y z)
    (p : FreeAlgebra k (Fin 2)) : Commute (FreeAlgebra.lift k ![x, y] p) z := by
  simpa using commute_lift_pair hx hx hy hy p (FreeAlgebra.ι k (0 : Fin 2))

/-- `ψ(y, x) = -ψ(x, y)`. -/
theorem lift_swap (h : IsInfinitesimalSymmetry n ψ) (x y : S) :
    FreeAlgebra.lift k ![y, x] ψ = -FreeAlgebra.lift k ![x, y] ψ := by
  have e := congrArg (FreeAlgebra.lift k ![x, y]) h.swap
  rw [map_add, map_zero, map_lift] at e
  simp only [FreeAlgebra.lift_ι_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  exact eq_neg_of_add_eq_zero_left e

/-- `ψ` is additive on commuting pairs. -/
theorem lift_add_add (h : IsInfinitesimalSymmetry n ψ) {x y w w' : S} (h1 : Commute x w)
    (h2 : Commute x w') (h3 : Commute y w) (h4 : Commute y w') :
    FreeAlgebra.lift k ![x + w, y + w'] ψ =
      FreeAlgebra.lift k ![x, y] ψ + FreeAlgebra.lift k ![w, w'] ψ := by
  have hm : (Algebra.TensorProduct.lift (FreeAlgebra.lift k ![x, y]) (FreeAlgebra.lift k ![w, w'])
      (commute_lift_pair h1 h2 h3 h4)).comp (freeComul k (Fin 2)) =
        FreeAlgebra.lift k ![x + w, y + w'] := by
    refine FreeAlgebra.hom_ext (funext fun i => ?_)
    fin_cases i <;> simp [freeComul]
  rw [← hm, AlgHom.comp_apply, h.primitive, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul]
  simp

variable [Algebra ℚ k]

/-- `ψ` vanishes on commuting elements. -/
theorem lift_eq_zero_of_commute (h : IsInfinitesimalSymmetry n ψ) {x y : S} (hxy : Commute x y) :
    FreeAlgebra.lift k ![x, y] ψ = 0 := by
  have e := h.lift_add_add (Commute.refl x) hxy hxy.symm (Commute.refl y)
  rw [← two_smul k x, ← two_smul k y, lift_smul_of_mem_gradedPart _ _ _ h.mem, ← two_smul k,
    ← sub_eq_zero, ← sub_smul] at e
  have hu : IsUnit ((2 : k) ^ n - 2) := by
    have hne : (2 : ℚ) ^ n - 2 ≠ 0 := by
      have : (2 : ℚ) ^ 1 < 2 ^ n := pow_lt_pow_right₀ (by norm_num) h.two_le
      linarith
    simpa [map_sub, map_pow, map_ofNat] using (isUnit_iff_ne_zero.2 hne).map (algebraMap ℚ k)
  exact hu.smul_eq_zero.1 e

/-- Adding to the second element one that commutes with both does not change the value. -/
theorem lift_add_right (h : IsInfinitesimalSymmetry n ψ) {x y c : S} (hx : Commute x c)
    (hy : Commute y c) :
    FreeAlgebra.lift k ![x, y + c] ψ = FreeAlgebra.lift k ![x, y] ψ := by
  have e := h.lift_add_add (w := (0 : S)) (Commute.zero_right x) hx (Commute.zero_right y) hy
  rwa [add_zero, h.lift_eq_zero_of_commute (Commute.zero_left c), add_zero] at e

/-- `[ψ(x, y), x] = [ψ(y, z), z]` for three elements whose sum commutes with them. -/
theorem lift_bracket (h : IsInfinitesimalSymmetry n ψ) {x y z : S}
    (hx : Commute x (x + y + z)) (hy : Commute y (x + y + z)) :
    ⁅FreeAlgebra.lift k ![x, y] ψ, x⁆ = ⁅FreeAlgebra.lift k ![y, z] ψ, z⁆ := by
  have e := congrArg (FreeAlgebra.lift k ![x, y]) h.bracket
  simp only [Ring.lie_def, map_sub, map_mul, map_lift, map_neg, FreeAlgebra.lift_ι_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at e
  simp only [← Ring.lie_def] at e
  have hc : Commute (-x - y) (x + y + z) := hx.neg_left.sub_left hy
  have hcomm : ⁅FreeAlgebra.lift k ![y, -x - y] ψ, x + y + z⁆ = 0 := by
    rw [Ring.lie_def, (commute_lift hy hc ψ).eq, sub_self]
  have hz : z = -x - y + (x + y + z) := by abel
  rw [hz, h.lift_add_right hy hc, lie_add, hcomm, add_zero]
  exact e

/-- `[ψ(x, y), y] = [ψ(z, x), z]` for three elements whose sum commutes with them. -/
theorem lift_bracket' (h : IsInfinitesimalSymmetry n ψ) {x y z : S}
    (hx : Commute x (x + y + z)) (hy : Commute y (x + y + z)) :
    ⁅FreeAlgebra.lift k ![x, y] ψ, y⁆ = ⁅FreeAlgebra.lift k ![z, x] ψ, z⁆ := by
  rw [h.lift_swap y x, h.lift_swap x z, neg_lie, neg_lie,
    h.lift_bracket (x := y) (y := x) (z := z) (by rwa [add_comm y x]) (by rwa [add_comm y x])]

end IsInfinitesimalSymmetry

end Associator
