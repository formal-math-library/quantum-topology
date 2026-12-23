import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Primitive idempotents of finite-dimensional von Neumann regular algebras

Let `S` be a finite-dimensional algebra over an algebraically closed field `k` in which every
element is von Neumann regular (`x y x = x` for some `y`), as is every semisimple algebra.
Below every non-zero idempotent `u` there is a non-zero idempotent `e` (that is `u e = e = e u`)
whose corner `e S e` consists of the scalar multiples of `e`.
-/

/-- In a finite-dimensional von Neumann regular algebra over an algebraically closed field,
below every non-zero idempotent `u` there is a non-zero idempotent `e` such that every
`e x e` is a scalar multiple of `e`. -/
theorem exists_idempotent_corner_eq_smul (k : Type*) [Field k] [IsAlgClosed k] (S : Type*)
    [Ring S] [Algebra k S] [FiniteDimensional k S] (hreg : ∀ x : S, ∃ y : S, x * y * x = x)
    (u : S) (hu : u * u = u) (hu0 : u ≠ 0) :
    ∃ e : S, e * e = e ∧ e ≠ 0 ∧ u * e = e ∧ e * u = e ∧ ∀ x : S, ∃ t : k, e * x * e = t • e := by
  classical
  -- an idempotent `e` below `u` for which the dimension `d e` of `e S` is least
  let d : S → ℕ := fun e => Module.finrank k (LinearMap.range (LinearMap.mulLeft k e))
  have hex : ∃ n, ∃ e : S, (e * e = e ∧ e ≠ 0 ∧ u * e = e ∧ e * u = e) ∧ d e = n :=
    ⟨d u, u, ⟨hu, hu0, hu, hu⟩, rfl⟩
  obtain ⟨e, ⟨hee, he0, hue, heu⟩, hen⟩ := Nat.find_spec hex
  have hmin : ∀ f : S, f * f = f → f ≠ 0 → u * f = f → f * u = f → d e ≤ d f :=
    fun f h1 h2 h3 h4 => hen ▸ Nat.find_min' hex ⟨f, ⟨h1, h2, h3, h4⟩, rfl⟩
  refine ⟨e, hee, he0, hue, heu, fun x => ?_⟩
  -- `V = e S`, on which left multiplication by `e x e` has an eigenvector `w`
  set V : Submodule k S := LinearMap.range (LinearMap.mulLeft k e)
  have hmemV : ∀ v : S, v ∈ V ↔ e * v = v := by
    intro v
    constructor
    · rintro ⟨s, rfl⟩
      rw [LinearMap.mulLeft_apply, ← mul_assoc, hee]
    · intro h
      exact ⟨v, h⟩
  have hzV : ∀ v ∈ V, LinearMap.mulLeft k (e * x * e) v ∈ V := by
    intro v _
    rw [hmemV, LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc, ← mul_assoc, hee]
  have : Nontrivial V := ⟨⟨⟨e, (hmemV e).2 hee⟩, 0, fun h => he0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨t, ht⟩ := Module.End.exists_eigenvalue ((LinearMap.mulLeft k (e * x * e)).restrict hzV)
  obtain ⟨w', hw'⟩ := ht.exists_hasEigenvector
  obtain ⟨w, hwV⟩ := w'
  have hw0 : w ≠ 0 := fun h => hw'.2 (Subtype.ext h)
  have hew : e * w = w := (hmemV w).1 hwV
  have hzw : e * x * e * w = t • w := congrArg Subtype.val hw'.apply_eq_smul
  refine ⟨t, ?_⟩
  -- the idempotent `f = w y e` below `e`, killed on the left by `e x e - t e`
  obtain ⟨y, hy⟩ := hreg w
  have hz'w : (e * x * e - t • e) * w = 0 := by
    rw [sub_mul, smul_mul_assoc, hew, hzw, sub_self]
  have hf0 : (w * y) * (w * y) = w * y := by rw [← mul_assoc, hy]
  have hef0 : e * (w * y) = w * y := by rw [← mul_assoc, hew]
  have hz'f0 : (e * x * e - t • e) * (w * y) = 0 := by rw [← mul_assoc, hz'w, zero_mul]
  have hff : (w * y * e) * (w * y * e) = w * y * e := by
    calc (w * y * e) * (w * y * e) = (w * y) * (e * (w * y)) * e := by simp only [mul_assoc]
      _ = w * y * e := by rw [hef0, hf0]
  have hff0 : (w * y * e) * (w * y) = w * y := by
    calc (w * y * e) * (w * y) = (w * y) * (e * (w * y)) := by simp only [mul_assoc]
      _ = w * y := by rw [hef0, hf0]
  have hfne : w * y * e ≠ 0 := by
    intro h
    rw [h, zero_mul] at hff0
    rw [← hff0, zero_mul] at hy
    exact hw0 hy.symm
  have huw : u * w = w := by rw [← hew, ← mul_assoc, hue]
  have huf : u * (w * y * e) = w * y * e := by rw [← mul_assoc, ← mul_assoc, huw]
  have hfu : (w * y * e) * u = w * y * e := by rw [mul_assoc, heu]
  have hef : e * (w * y * e) = w * y * e := by rw [← mul_assoc, hef0]
  -- by minimality `f S = e S`, so `e = f s`
  have hle : LinearMap.range (LinearMap.mulLeft k (w * y * e)) ≤ V := by
    rintro _ ⟨s, rfl⟩
    rw [hmemV, LinearMap.mulLeft_apply, ← mul_assoc, hef]
  have heq : LinearMap.range (LinearMap.mulLeft k (w * y * e)) = V :=
    Submodule.eq_of_le_of_finrank_le hle (hmin _ hff hfne huf hfu)
  have heV : e ∈ LinearMap.range (LinearMap.mulLeft k (w * y * e)) := by
    rw [heq]
    exact (hmemV e).2 hee
  obtain ⟨s, hs⟩ := heV
  rw [LinearMap.mulLeft_apply] at hs
  have hz'e : (e * x * e - t • e) * e = 0 := by
    calc (e * x * e - t • e) * e = (e * x * e - t • e) * (w * y * e * s) := by rw [hs]
      _ = ((e * x * e - t • e) * (w * y)) * (e * s) := by simp only [mul_assoc]
      _ = 0 := by rw [hz'f0, zero_mul]
  rw [sub_mul, smul_mul_assoc, hee, mul_assoc (e * x), hee] at hz'e
  exact sub_eq_zero.1 hz'e
