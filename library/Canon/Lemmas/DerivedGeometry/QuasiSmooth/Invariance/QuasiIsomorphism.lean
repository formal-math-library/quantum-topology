import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Invariance.LinearComplex

/-!
# Quasi-isomorphic semifree algebras satisfy the same amplitude conditions

A quasi-isomorphism `φ : B → A` of semifree algebras has a right inverse `g` up to a path, and
`g` is again a quasi-isomorphism, as the two ends of a path agree on homology. So exactness above
degree one and finiteness in degree one pass both ways.

* `DerivedGeometry.exists_quasiInverse`: the inverse;
* `DerivedGeometry.linearDWith_exact_iff`: exactness with coefficients;
* `DerivedGeometry.isFiniteDegreeOne_iff`: finiteness in degree one.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open Amplitude PathForms

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k} {φ : B ⟶ A}

/-- The two ends of a path through a cycle differ by a boundary. -/
theorem exists_eval_one_eq {n : ℤ} {x : (PathForms.obj A).obj.carrier}
    (hx : x ∈ (PathForms.obj A).obj.deg n) (hdx : (PathForms.obj A).obj.d x = 0) :
    ∃ c ∈ A.obj.deg (n + 1),
      (eval A 1).hom.toAlgHom x = (eval A 0).hom.toAlgHom x + A.obj.d c := by
  obtain ⟨y, hy, -, hdy⟩ := exists_primitive_of_eval_zero
    (x := x - (PathForms.const A).hom.toAlgHom ((eval A 0).hom.toAlgHom x))
    (sub_mem hx ((PathForms.const A).hom.map_mem ((eval A 0).hom.map_mem hx)))
    (by rw [map_sub, eval_const, sub_self])
    (by rw [map_sub, hdx, ← (PathForms.const A).hom.map_d, ← (eval A 0).hom.map_d, hdx, map_zero,
      map_zero, sub_zero])
  refine ⟨(eval A 1).hom.toAlgHom y, (eval A 1).hom.map_mem hy, ?_⟩
  rw [← (eval A 1).hom.map_d, hdy, map_sub, eval_const, add_sub_cancel]

/-- **Quasi-inverse.** A quasi-isomorphism into a semifree algebra has a right inverse up to a
path which is again a quasi-isomorphism. -/
theorem exists_quasiInverse (GA : FreeGenerators A)
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    ∃ (g : A ⟶ B) (H : A ⟶ PathForms.obj A), H ≫ eval A 0 = g ≫ φ ∧ H ≫ eval A 1 = 𝟙 A ∧
      (∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 → ∀ b ∈ B.obj.deg (m + 1),
        g.hom.toAlgHom a = B.obj.d b → ∃ c ∈ A.obj.deg (m + 1), A.obj.d c = a) ∧
      ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 →
        ∃ a ∈ A.obj.deg m, A.obj.d a = 0 ∧ ∃ c ∈ B.obj.deg (m + 1),
          b = g.hom.toAlgHom a + B.obj.d c := by
  obtain ⟨g, H, h₀, h₁⟩ := exists_homotopy_inverse GA φ hinj hsurj
  have he : ∀ (v : Fin 2) (f : A ⟶ A), H ≫ eval A v = f →
      ∀ a, (eval A v).hom.toAlgHom (H.hom.toAlgHom a) = f.hom.toAlgHom a :=
    fun v f h a => by rw [← h]; rfl
  have key : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 → ∃ c ∈ A.obj.deg (m + 1),
      a = φ.hom.toAlgHom (g.hom.toAlgHom a) + A.obj.d c := fun m a ha hda => by
    obtain ⟨c, hc, e⟩ := exists_eval_one_eq (H.hom.map_mem ha)
      (by rw [← H.hom.map_d, hda, map_zero])
    rw [he 1 _ h₁, he 0 _ h₀] at e
    exact ⟨c, hc, e⟩
  refine ⟨g, H, h₀, h₁, fun m a ha hda b hb e => ?_, fun m b hb hdb => ?_⟩
  · obtain ⟨c, hc, hac⟩ := key m a ha hda
    refine ⟨φ.hom.toAlgHom b + c, add_mem (φ.hom.map_mem hb) hc, ?_⟩
    rw [map_add, ← φ.hom.map_d, ← e]
    exact hac.symm
  · have hda : A.obj.d (φ.hom.toAlgHom b) = 0 := by rw [← φ.hom.map_d, hdb, map_zero]
    obtain ⟨c, hc, hac⟩ := key m _ (φ.hom.map_mem hb) hda
    obtain ⟨e, he, hde⟩ := hinj m (b - g.hom.toAlgHom (φ.hom.toAlgHom b))
      (sub_mem hb (g.hom.map_mem (φ.hom.map_mem hb)))
      (by rw [map_sub, hdb, ← g.hom.map_d, hda, map_zero, sub_zero]) c hc
      (by rw [map_sub]; exact sub_eq_iff_eq_add'.2 hac)
    exact ⟨φ.hom.toAlgHom b, φ.hom.map_mem hb, hda, e, he, by rw [hde, add_sub_cancel]⟩

variable (GA : FreeGenerators A) (GB : FreeGenerators B)

/-- **Invariance of exactness with coefficients.** -/
theorem linearDWith_exact_iff
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    (∀ (N : Type u) [AddCommGroup N] [Module B.zeroHomology N] (d : ℕ), 2 ≤ d →
      ∀ z : GB.Index →₀ N, (∀ i, GB.degree i ≠ d → z i = 0) → GB.linearDWith N z = 0 →
        ∃ w : GB.Index →₀ N, (∀ i, GB.degree i ≠ d + 1 → w i = 0) ∧ GB.linearDWith N w = z) ↔
    ∀ (N : Type u) [AddCommGroup N] [Module A.zeroHomology N] (d : ℕ), 2 ≤ d →
      ∀ z : GA.Index →₀ N, (∀ i, GA.degree i ≠ d → z i = 0) → GA.linearDWith N z = 0 →
        ∃ w : GA.Index →₀ N, (∀ i, GA.degree i ≠ d + 1 → w i = 0) ∧ GA.linearDWith N w = z := by
  obtain ⟨g, H, h₀, h₁, gi, gs⟩ := exists_quasiInverse GA hinj hsurj
  obtain ⟨g', H', h₀', h₁', -⟩ := exists_quasiInverse GB gi gs
  exact ⟨exists_linearDWith_eq_of_retraction GA GB h₀ h₁,
    exists_linearDWith_eq_of_retraction GB GA h₀' h₁'⟩

/-- **Invariance of finiteness in degree one.** -/
theorem isFiniteDegreeOne_iff
    (hinj : ∀ (m : ℤ), ∀ b ∈ B.obj.deg m, B.obj.d b = 0 → ∀ a ∈ A.obj.deg (m + 1),
      φ.hom.toAlgHom b = A.obj.d a → ∃ c ∈ B.obj.deg (m + 1), B.obj.d c = b)
    (hsurj : ∀ (m : ℤ), ∀ a ∈ A.obj.deg m, A.obj.d a = 0 →
      ∃ b ∈ B.obj.deg m, B.obj.d b = 0 ∧ ∃ c ∈ A.obj.deg (m + 1),
        a = φ.hom.toAlgHom b + A.obj.d c) :
    IsFiniteDegreeOne GB ↔ IsFiniteDegreeOne GA := by
  obtain ⟨g, H, h₀, h₁, gi, gs⟩ := exists_quasiInverse GA hinj hsurj
  obtain ⟨g', H', h₀', h₁', -⟩ := exists_quasiInverse GB gi gs
  exact ⟨isFiniteDegreeOne_of_retraction GA GB h₀ h₁,
    isFiniteDegreeOne_of_retraction GB GA h₀' h₁'⟩

end DerivedGeometry
