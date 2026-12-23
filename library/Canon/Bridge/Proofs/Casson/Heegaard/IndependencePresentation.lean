/-
The orientations induced by two free bases differ by the sign of the change of first homology.
-/
import Canon.Lemmas.Casson.BasisOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change.WordAutomorphism

/-!
# Change of the free basis, in the words of the other part of the library

The exponent matrix of the words of a second free basis in the first is the matrix of its exponent
sums, so the second basis induces the same orientation when this has positive determinant and the
opposite one when it is negative.

## Main results

* `Bridge.isPresentationOrientation_basisChange`
-/

noncomputable section

open SU2Rep
open Casson.IsCassonOrientation (IsPresentationOrientation)
open Canon.CassonHeegaard (exponentMatrix)
open scoped Manifold

namespace Bridge

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- The words of a second free basis in the first. -/
def changeWords (x x' : FreeGroupBasis (Fin g) Γ) (i : Fin g) : FreeGroup (Fin g) :=
  x.repr (x' i)

/-- The words are the images of the generators under an automorphism. -/
theorem changeWords_eq (x x' : FreeGroupBasis (Fin g) Γ) (i : Fin g) :
    changeWords x x' i = (x'.repr.symm.trans x.repr) (FreeGroup.of i) := by
  rw [changeWords, MulEquiv.trans_apply]
  exact congrArg x.repr (x'.repr.symm_apply_eq.2 (x'.repr_apply_coe i).symm).symm

/-- The exponent matrix of the words is the matrix of the change of basis. -/
theorem exponentMatrix_changeWords (x x' : FreeGroupBasis (Fin g) Γ) :
    exponentMatrix (changeWords x x') = Casson.basisMatrix x x' := by
  ext i k
  let π : Multiplicative (Fin g → ℤ) →* Multiplicative ℤ :=
    AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) k)
  exact (congrArg Multiplicative.toAdd (DFunLike.congr_fun (FreeGroup.ext_hom
    (π.comp (FreeGroup.lift fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))))
    (FreeGroup.lift fun j => Multiplicative.ofAdd (if j = k then (1 : ℤ) else 0)) fun j => by
      simp [π, AddMonoidHom.toMultiplicative, Pi.single_apply, eq_comm]) (x.repr (x' i)))).symm

/-- Two bases induce the same orientation or opposite ones, by the sign of the change of first
homology. -/
theorem isPresentationOrientation_basisChange (x x' : FreeGroupBasis (Fin g) Γ)
    [HasTraceCharts Γ (3 * g - 3)]
    {o : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus Γ)}
    (ho : IsPresentationOrientation x (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o) :
    (0 < (exponentMatrix (changeWords x x')).det →
      IsPresentationOrientation x' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o) ∧
    ((exponentMatrix (changeWords x x')).det < 0 →
      IsPresentationOrientation x' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) (-o)) := by
  rw [exponentMatrix_changeWords]
  exact Casson.isPresentationOrientation_basisChange x x' ho

end Bridge
