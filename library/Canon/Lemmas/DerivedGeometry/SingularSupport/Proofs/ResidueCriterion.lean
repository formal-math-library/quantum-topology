import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.KilledClasses
import Canon.Lemmas.DerivedGeometry.SingularSupport.TorsionTargets

/-!
# Nilpotence of functions on the singularities at the closed points

A homogeneous function on the singularities of a quasi-smooth algebra is nilpotent on a coherent
module if it is nilpotent on the base changes of the module to the residue fields.

## Main definitions

* `DerivedGeometry.DG.idClass`: the identity in the total module of endomorphisms.

## Main result

* `DerivedGeometry.DG.exists_pow_smul_id_eq_zero_of_residue`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DGModule DG CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The identity in the total module of endomorphisms. -/
abbrev DG.idClass (P : SemifreeModule R.1.obj) : DG.TotalHom P P :=
  DirectSum.of (fun m => homHomology P.toDGModule P.toDGModule m) 0 (homId P.toDGModule)

/-- The algebra underlying a semifree algebra is semifree. -/
private local instance fact_isSemifree_val : Fact (IsSemifree R.1) := ⟨R.2⟩

attribute [local instance] DivisionRing.toRatAlgebra in
/-- A homogeneous function on the singularities is nilpotent on a coherent module if it is so at the
closed points. -/
theorem DG.exists_pow_smul_id_eq_zero_of_residue (hR : IsQuasiSmoothAlgebra R)
    [Algebra.FiniteType k R.1.zeroHomology] {P : SemifreeModule R.1.obj}
    (hP : P.toDGModule.IsCoherent) {d : ℕ} {g : SingularityRing R.1} (hg : g ∈ degreePart R.1 d)
    (h : ∀ m : Ideal R.1.zeroHomology, m.IsMaximal →
      ∃ (K : CommDGAlgCat.{u} k) (v : R.1 ⟶ K) (n : ℕ),
        RingHom.ker (zeroHomologyMap v) = m ∧ IsField K.zeroHomology ∧
          (∀ i : ℤ, i ≠ 0 → (DGModule.self K.obj).HomologyVanishes i) ∧
            totalHomBaseChange v P (g ^ n • idClass P) = 0) :
    ∃ n : ℕ, g ^ n • idClass P = 0 := by
  obtain ⟨θ, -, hθ⟩ := exists_natural_class hg rfl
  have hτ (W : SemifreeModule R.1.obj) (n : ℤ) (y : homHomology P.toDGModule W.toDGModule n) :=
    hθ P W n _ rfl y
  refine (isTorsionClass_iff (hτ P) _).1 (isTorsionTarget_of_isCoherent R.2 hR hP hτ
    (fun m hm => ?_) hP 0 (homId P.toDGModule))
  obtain ⟨K, v, n, rfl, hK, hKv, hv⟩ := h m hm
  have := hK.nontrivial
  exact isTorsionTarget_quotient_ker _ v hKv (isTorsionTarget_restrictScalars (hτ P) v hv _) le_rfl

end DerivedGeometry
