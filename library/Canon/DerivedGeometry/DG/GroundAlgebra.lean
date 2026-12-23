import Canon.DerivedGeometry.DG.Algebra

/-!
# The ground ring as a commutative dg algebra

The ground ring `k`, concentrated in degree zero with zero differential, is the semifree
commutative dg algebra on no generators.  It is an object of the infinity-category of semifree
algebras, the one whose modules are the complexes of `k`-modules.

## Main definitions

* `DerivedGeometry.groundAlgebra k`: the commutative dg algebra `k`;
* `DerivedGeometry.groundVertex k`: the object it gives in `DGAlgebra k`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The grading of the ground ring that is concentrated in degree zero. -/
def groundDeg (n : ℤ) : Submodule k k := if n = 0 then ⊤ else ⊥

/-- An element of a piece of the ground ring outside degree zero vanishes. -/
theorem eq_zero_of_mem_groundDeg {n : ℤ} (hn : n ≠ 0) {x : k} (hx : x ∈ groundDeg k n) :
    x = 0 := by
  simpa [groundDeg, hn] using hx

instance groundDeg.gradedMonoid : SetLike.GradedMonoid (groundDeg k) where
  one_mem := by simp [groundDeg]
  mul_mem i j a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [groundDeg, hi, hj]
      · simp [eq_zero_of_mem_groundDeg k hj hb]
    · simp [eq_zero_of_mem_groundDeg k hi ha]

theorem isInternal_groundDeg : DirectSum.IsInternal (groundDeg k) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun i => ?_)
    (eq_top_iff.2 (le_iSup_of_le 0 (by simp [groundDeg])))
  by_cases hi : i = 0
  · subst hi
    have : ⨆ (j : ℤ) (_ : j ≠ 0), groundDeg k j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [groundDeg, hj]
    simp [this]
  · simp [groundDeg, hi]

noncomputable instance groundDeg.gradedAlgebra : GradedAlgebra (groundDeg k) :=
  { groundDeg.gradedMonoid k with
    toDecomposition := (isInternal_groundDeg k).chooseDecomposition }

/-- The ground ring in degree zero, with zero differential, as a dg algebra. -/
noncomputable abbrev groundDGAlgCat : DGAlgCat.{u} k where
  carrier := k
  deg := groundDeg k
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_mul _ _ := by simp

/-- The ground ring `k` as a commutative dg algebra: it sits in degree zero and its differential
vanishes.

See more: standard textbooks -/
noncomputable abbrev groundAlgebra : CommDGAlgCat.{u} k :=
  ⟨groundDGAlgCat k, fun {m n x y} hx hy => by
    by_cases hm : m = 0
    · simp [hm, mul_comm x y]
    · simp [eq_zero_of_mem_groundDeg k hm hx]⟩

/-- The ground ring is semifree, on no generators. -/
theorem isSemifree_groundAlgebra : IsSemifree (groundAlgebra k) := by
  let : LinearOrder PEmpty.{u + 1} := LinearOrder.lift' (fun i => (i.elim : ℕ)) (fun i => i.elim)
  refine ⟨PEmpty.{u + 1}, this, PEmpty.elim, PEmpty.elim, fun i => i.elim, fun i => i.elim, ?_⟩
  let : Unique {e : PEmpty.{u + 1} →₀ ℕ // ∀ i, Odd (PEmpty.elim i : ℕ) → e i ≤ 1} :=
    { default := ⟨0, fun i => i.elim⟩
      uniq := fun e => Subtype.ext (Finsupp.ext fun i => i.elim) }
  exact ⟨Module.Basis.singleton _ k, fun e => by simp [orderedMonomial, Subsingleton.elim e.1 0]⟩

/-- The ground ring, as an object of the infinity-category of semifree algebras.

See more: standard textbooks -/
noncomputable def groundVertex : (DGAlgebra k) _⦋0⦌ :=
  CoherentNerve.ofOrderFunctor
    ((Functor.const (ULift.{u} (Fin 1))).obj
      (show (semifreeAlgebras k).Obj from ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩))

end DerivedGeometry
