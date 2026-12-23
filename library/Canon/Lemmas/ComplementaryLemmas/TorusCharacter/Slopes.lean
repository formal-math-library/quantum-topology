/-
The matrix by which a self-map of the torus acts on loops.
-/
import Canon.Lemmas.Topology.TorusWinding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Slopes of maps of the torus

A continuous map of the torus `(ℝ/ℤ)²` to the circle `ℝ/ℤ` lifts to a map of the plane to the line
that grows by `a * m + b * n` along a lattice vector `(m, n)`. The two integers `a` and `b` are the
slopes of the map. They do not change under homotopies. The slopes of the two coordinates of a map
of the torus to itself are the rows of a matrix, and composition of maps is multiplication of
matrices.

## Main definitions

* `ComplementaryLemmas.TorusMap.HasSlopes u a b`: the map `u` has the slopes `a` and `b`.
* `ComplementaryLemmas.TorusMap.HasMatrix f A`: the rows of `A` are the slopes of the coordinates of `f`.

## Main results

* `ComplementaryLemmas.TorusMap.exists_hasMatrix`: every continuous map has a matrix.
* `ComplementaryLemmas.TorusMap.HasMatrix.eq_of_homotopy`: homotopic maps have the same matrix.
* `ComplementaryLemmas.TorusMap.HasMatrix.comp`: the matrix of a composite is the product.
-/

open TorusWinding unitInterval

noncomputable section

namespace ComplementaryLemmas.TorusMap

/-- Adding an integer to a real number does not change its class in the circle. -/
theorem coe_add_intCast (x : ℝ) (k : ℤ) : ((x + k : ℝ) : UnitAddCircle) = x := by
  have h : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
  rw [AddCircle.coe_add, h, add_zero]

/-- The map `u` of the torus to the circle has the slopes `a` and `b`: a lift of `u` to a map of the
plane to the line grows by `a * m + b * n` along every lattice vector `(m, n)`. -/
def HasSlopes (u : T2 → UnitAddCircle) (a b : ℤ) : Prop :=
  ∃ P : C(ℝ × ℝ, ℝ), (∀ x : ℝ × ℝ, (P x : UnitAddCircle) = u (x.1, x.2)) ∧
    ∀ (x : ℝ × ℝ) (m n : ℤ), P (x.1 + m, x.2 + n) = P x + (a * m + b * n)

/-- Every continuous map of the torus to the circle has slopes. -/
theorem exists_hasSlopes {u : T2 → UnitAddCircle} (hu : Continuous u) : ∃ a b, HasSlopes u a b := by
  let f : C(ℝ × ℝ, UnitAddCircle) := ⟨fun x => u (x.1, x.2), by fun_prop⟩
  have hP : ∀ x : ℝ × ℝ, (liftR f x : UnitAddCircle) = u (x.1, x.2) := coe_liftR f
  have hshift : ∀ (m n : ℤ) (x : ℝ × ℝ), u (((x.1 + m : ℝ) : UnitAddCircle),
      ((x.2 + n : ℝ) : UnitAddCircle)) = u (x.1, x.2) := fun m n x => by
    rw [coe_add_intCast, coe_add_intCast]
  have hconst : ∀ (m n : ℤ) (x y : ℝ × ℝ), liftR f (x.1 + m, x.2 + n) - liftR f x =
      liftR f (y.1 + m, y.2 + n) - liftR f y := fun m n x y =>
    liftR_sub_eq ((liftR f).comp ⟨fun x : ℝ × ℝ => (x.1 + m, x.2 + n), by fun_prop⟩) (liftR f)
      (fun z => (hP _).trans ((hshift m n z).trans (hP z).symm)) x y
  let δ : ℤ × ℤ →+ ℝ :=
    { toFun := fun v => liftR f (0 + v.1, 0 + v.2) - liftR f (0, 0)
      map_zero' := by simp
      map_add' := fun v w => by
        have h := hconst w.1 w.2 (0 + v.1, 0 + v.2) (0, 0)
        simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, ← add_assoc]
        linarith }
  have hint : ∀ v, ∃ k : ℤ, δ v = k := fun v => by
    have h : ((δ v : ℝ) : UnitAddCircle) = 0 := by
      show ((liftR f (0 + v.1, 0 + v.2) - liftR f (0, 0) : ℝ) : UnitAddCircle) = 0
      rw [AddCircle.coe_sub, hP, hP]
      exact sub_eq_zero.2 (hshift v.1 v.2 (0, 0))
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    exact ⟨k, by rw [← hk]; simp⟩
  obtain ⟨a, ha⟩ := hint (1, 0)
  obtain ⟨b, hb⟩ := hint (0, 1)
  refine ⟨a, b, liftR f, hP, fun x m n => ?_⟩
  have h1 : δ (m, n) = m * a + n * b := by
    have : ((m, n) : ℤ × ℤ) = m • ((1, 0) : ℤ × ℤ) + n • ((0, 1) : ℤ × ℤ) := by simp
    rw [this, map_add, map_zsmul, map_zsmul, ha, hb, zsmul_eq_mul, zsmul_eq_mul]
  have h2 : liftR f (x.1 + m, x.2 + n) - liftR f x = δ (m, n) := hconst m n x (0, 0)
  linarith

attribute [local instance] contractibleSpace_I locallyPathConnectedSpace_I

/-- Homotopic maps of the torus to the circle have the same slopes. -/
theorem HasSlopes.eq_of_homotopy {u v : T2 → UnitAddCircle} {a b a' b' : ℤ} (hu : HasSlopes u a b)
    (hv : HasSlopes v a' b') {H : I × T2 → UnitAddCircle} (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = u x) (h1 : ∀ x, H (1, x) = v x) : a = a' ∧ b = b' := by
  obtain ⟨P, hP, hPs⟩ := hu
  obtain ⟨Q, hQ, hQs⟩ := hv
  let f : C(I × (ℝ × ℝ), UnitAddCircle) := ⟨fun p => H (p.1, p.2.1, p.2.2), by fun_prop⟩
  have hf : ∀ p : I × (ℝ × ℝ), (liftR f p : UnitAddCircle) = H (p.1, p.2.1, p.2.2) := coe_liftR f
  have key : ∀ m n : ℤ, liftR f (0, (0 + m, 0 + n)) - liftR f (0, (0, 0)) =
      liftR f (1, (0 + m, 0 + n)) - liftR f (1, (0, 0)) := fun m n =>
    liftR_sub_eq ((liftR f).comp ⟨fun p : I × (ℝ × ℝ) => (p.1, (p.2.1 + m, p.2.2 + n)),
      by fun_prop⟩) (liftR f) (fun p => by
        refine (hf _).trans (Eq.trans ?_ (hf p).symm)
        simp only [ContinuousMap.coe_mk, coe_add_intCast]) (0, (0, 0)) (1, (0, 0))
  have e0 : ∀ x y : ℝ × ℝ, liftR f (0, x) - P x = liftR f (0, y) - P y :=
    liftR_sub_eq ((liftR f).comp ⟨fun x => (0, x), by fun_prop⟩) P
      fun x => (hf _).trans ((h0 _).trans (hP x).symm)
  have e1 : ∀ x y : ℝ × ℝ, liftR f (1, x) - Q x = liftR f (1, y) - Q y :=
    liftR_sub_eq ((liftR f).comp ⟨fun x => (1, x), by fun_prop⟩) Q
      fun x => (hf _).trans ((h1 _).trans (hQ x).symm)
  have h : ∀ m n : ℤ, (a * m + b * n : ℝ) = a' * m + b' * n := fun m n => by
    have h2 := hPs (0, 0) m n
    have h3 := hQs (0, 0) m n
    have h4 := e0 (0 + m, 0 + n) (0, 0)
    have h5 := e1 (0 + m, 0 + n) (0, 0)
    have h6 := key m n
    simp only at h2 h3
    linarith
  have ha := h 1 0
  have hb := h 0 1
  simp only [Int.cast_one, Int.cast_zero, mul_one, mul_zero, add_zero, zero_add] at ha hb
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

/-- The rows of the matrix `A` are the slopes of the coordinates of the map `f` of the torus. -/
def HasMatrix (f : T2 → T2) (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  HasSlopes (fun x => (f x).1) (A 0 0) (A 0 1) ∧ HasSlopes (fun x => (f x).2) (A 1 0) (A 1 1)

/-- Every continuous map of the torus to itself has a matrix. -/
theorem exists_hasMatrix {f : T2 → T2} (hf : Continuous f) : ∃ A, HasMatrix f A := by
  obtain ⟨a, b, h⟩ := exists_hasSlopes hf.fst
  obtain ⟨c, d, h'⟩ := exists_hasSlopes hf.snd
  exact ⟨!![a, b; c, d], h, h'⟩

/-- Homotopic maps of the torus to itself have the same matrix. -/
theorem HasMatrix.eq_of_homotopy {f g : T2 → T2} {A B : Matrix (Fin 2) (Fin 2) ℤ}
    (hf : HasMatrix f A) (hg : HasMatrix g B) {H : I × T2 → T2} (hH : Continuous H)
    (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) : A = B := by
  obtain ⟨h00, h01⟩ := hf.1.eq_of_homotopy hg.1 hH.fst (fun x => congrArg Prod.fst (h0 x))
    fun x => congrArg Prod.fst (h1 x)
  obtain ⟨h10, h11⟩ := hf.2.eq_of_homotopy hg.2 hH.snd (fun x => congrArg Prod.snd (h0 x))
    fun x => congrArg Prod.snd (h1 x)
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-- A continuous map of the torus to itself has only one matrix. -/
theorem HasMatrix.unique {f : T2 → T2} {A B : Matrix (Fin 2) (Fin 2) ℤ} (hf : Continuous f)
    (hA : HasMatrix f A) (hB : HasMatrix f B) : A = B :=
  hA.eq_of_homotopy hB (H := fun p => f p.2) (by fun_prop) (fun _ => rfl) fun _ => rfl

/-- The slopes of a composite. -/
theorem HasSlopes.comp {u : T2 → UnitAddCircle} {f : T2 → T2} {a b : ℤ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hu : HasSlopes u a b) (hf : HasMatrix f A) :
    HasSlopes (fun x => u (f x)) (a * A 0 0 + b * A 1 0) (a * A 0 1 + b * A 1 1) := by
  obtain ⟨P, hP, hPs⟩ := hu
  obtain ⟨⟨Q, hQ, hQs⟩, R, hR, hRs⟩ := hf
  refine ⟨P.comp ⟨fun x => (Q x, R x), by fun_prop⟩, fun x => ?_, fun x m n => ?_⟩
  · refine (hP _).trans (congrArg u ?_)
    exact Prod.ext (hQ x) (hR x)
  · have h := hPs (Q x, R x) (A 0 0 * m + A 0 1 * n) (A 1 0 * m + A 1 1 * n)
    push_cast at h ⊢
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hQs, hRs, h]
    ring

/-- The matrix of a composite is the product of the matrices. -/
theorem HasMatrix.comp {f g : T2 → T2} {A B : Matrix (Fin 2) (Fin 2) ℤ} (hf : HasMatrix f A)
    (hg : HasMatrix g B) : HasMatrix (fun x => f (g x)) (A * B) := by
  constructor <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exacts [hf.1.comp hg, hf.2.comp hg]

/-- A map that is linear in the coordinates has the slopes given by its coefficients. -/
theorem hasSlopes_linear (a b : ℤ) : HasSlopes (fun x => a • x.1 + b • x.2) a b := by
  refine ⟨⟨fun x => a * x.1 + b * x.2, by fun_prop⟩, fun x => ?_, fun x m n => ?_⟩
  · simp only [ContinuousMap.coe_mk, AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  · simp only [ContinuousMap.coe_mk]
    ring

end ComplementaryLemmas.TorusMap

end
