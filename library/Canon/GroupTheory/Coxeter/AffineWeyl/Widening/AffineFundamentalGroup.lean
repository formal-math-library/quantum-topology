import Canon.GroupTheory.Coxeter.AffineWeyl
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace AffineWeyl.Widening.AffineFundamentalGroup

open DihedralGroup

/-- The standard Coxeter system of the infinite dihedral group `U₂`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.

Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
abbrev csU2 : CoxeterSystem CoxeterMatrix.infiniteDihedral CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem

/-- A homomorphism from `U₂` to `DihedralGroup 0`: `sᵢ ↦ sr i`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.

Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
def realisationU2 : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 0 :=
  csU2.lift ⟨fun i => sr ((i : ℕ) : ZMod 0), by
    intro i i'
    fin_cases i <;> fin_cases i' <;>
      simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩

/-- The realisation sends `sᵢ` to `sr i`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.

Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
@[simp] theorem realisationU2_simple (i : Fin 2) :
    realisationU2 (csU2.simple i) = sr ((i : ℕ) : ZMod 0) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The source's assumption fails: `T = ⊤` is not commutative (`s₀ s₁ ≠ s₁ s₀`), so it is not the
(abelian) translation subgroup of `U₂`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.
Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
theorem top_not_commutative :
    ¬ ∀ a ∈ (⊤ : Subgroup CoxeterMatrix.infiniteDihedral.Group),
      ∀ b ∈ (⊤ : Subgroup CoxeterMatrix.infiniteDihedral.Group), a * b = b * a := by
  intro h
  have h' := congrArg realisationU2
    (h (csU2.simple 0) (Subgroup.mem_top _) (csU2.simple 1) (Subgroup.mem_top _))
  simp only [map_mul, realisationU2_simple, sr_mul_sr, r.injEq] at h'
  exact absurd h' (by decide)

/-- The declaration evaluated at `T = ⊤` in `U₂`: `Ω = A_W ⊓ Inn(W)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.
Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
theorem affineFundamentalGroup_top :
    csU2.affineFundamentalGroup ⊤ =
      csU2.diagramAutGroup ⊓
        (MulAut.conj (G := CoxeterMatrix.infiniteDihedral.Group)).range := by
  ext a
  constructor
  · intro ha
    obtain ⟨h1, w, hw⟩ := Subgroup.mem_inf.mp ha
    exact Subgroup.mem_inf.mpr
      ⟨h1, w, MulEquiv.ext fun t ↦ by rw [MulAut.conj_apply, hw t (Subgroup.mem_top t)]⟩
  · intro ha
    obtain ⟨h1, w, rfl⟩ := Subgroup.mem_inf.mp ha
    exact Subgroup.mem_inf.mpr ⟨h1, w, fun t _ ↦ MulAut.conj_apply w t⟩

end AffineWeyl.Widening.AffineFundamentalGroup
