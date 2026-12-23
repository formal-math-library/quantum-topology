/-
Factorization homology of a manifold as a colimit over the disks in it.
-/
import Canon.FactorizationHomology.Proofs
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.ColimitVertexMove
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong

/-!
# Factorization homology of one manifold

Ayala and Francis (Definition 3.2) define the factorization homology of a single manifold `M` with
coefficients in a disk algebra `A`: it is an object of the target, a colimit of the diagram
`Disk_{n/M} → Disk_n → V` which sends an embedded disjoint union of disks `D` to `A(D)`.
`FurtherTheory.IsGluedFactorizationHomology` says instead when a functor on all manifolds is
factorization homology.  The two agree: the colimits are, up to equivalence, the values at `M` of
such functors, and there is such a functor as soon as the target has the sifted colimits that the
theorem of Ayala and Francis asks for.

## Main results

* `Checks.IsFactorizationHomologyOf A M v`: the source's definition for one manifold.
* `Checks.isFactorizationHomologyOf_iff`: these are the objects equivalent to the value at `M` of a
  functor that is factorization homology.
* `Checks.isFactorizationHomologyOf_iff_exists`: the same without a functor given beforehand.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FurtherTheory FactorizationHomology

noncomputable section

namespace Checks

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- The diagram `Disk_{n/M} → Disk_n → V` of a disk algebra `A`: it sends an embedding in the
manifold `M` of a disjoint union `D` of copies of `ℝ^n` to the value `A(D)`. -/
def diskDiagram (A : (GluedAlgDisk n q).obj _⦋0⦌) (M : GluedMfld.{u} n) :
    (subcomplexOver (GluedMfldOp.{u} n).2 (GluedDiskOp n) (GluedMfldOp.pt M) : SSet.{u + 1}) ⟶ V :=
  (GluedDiskOp.{u} n).fromPreimage _ ≫ GluedAlgDisk.toHom n q A

/-- The object `v` of `V` is the factorization homology `∫_M A` in the sense of Definition 3.2 of
Ayala and Francis: a colimit of the diagram `Disk_{n/M} → Disk_n → V`. -/
def IsFactorizationHomologyOf (A : (GluedAlgDisk n q).obj _⦋0⦌) (M : GluedMfld.{u} n)
    (v : (underlying q : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ h : (subcomplexOver (GluedMfldOp.{u} n).2 (GluedDiskOp n) (GluedMfldOp.pt M) :
      SSet.{u + 1}) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}),
    (ι₀ ≫ h) ≫ (underlying q).ι = diskDiagram A M ∧ IsColimitCocone h v

variable {A : (GluedAlgDisk n q).obj _⦋0⦌}

/-- **Agreement with the definition for one manifold.**  Let the functor `F` on manifolds be
factorization homology with coefficients in `A`.  An object `v` of the target is the factorization
homology of the manifold `M`, a colimit of `A` over the disks in `M`, exactly when it is equivalent
to `F(M)`. -/
theorem isFactorizationHomologyOf_iff {F : (GluedMfldOp.{u} n).1 ⟶ V}
    (hF : IsGluedFactorizationHomology n q A F) (M : GluedMfld.{u} n)
    (v : (underlying q : SSet.{u + 1}) _⦋0⦌) :
    IsFactorizationHomologyOf A M v ↔
      ∃ (x : (underlying q : SSet.{u + 1}) _⦋0⦌) (e : Edge x v),
        x.1 = F.app _ (GluedMfldOp.pt M).1 ∧ IsInvertibleEdge e := by
  obtain ⟨h', x, he, hx, hcol⟩ := hF.2 M
  have hA : (ι₀ ≫ h') ≫ (underlying q).ι = diskDiagram A M := by
    rw [Category.assoc, he, ← Category.assoc, ι₀_subcomplexOverCocone, diskDiagram, ← hF.1.2]
    rfl
  constructor
  · rintro ⟨h, hh, hv⟩
    obtain ⟨e, hinv⟩ := hcol.exists_isInvertibleEdge hv
      ((cancel_mono (underlying q).ι).1 (hA.trans hh.symm))
    exact ⟨x, e, hx, hinv⟩
  · rintro ⟨y, e, hy, hinv⟩
    obtain rfl : x = y := Subtype.ext (hx.trans hy.symm)
    obtain ⟨c, hc, hv⟩ := hcol.exists_of_invertible_edge e hinv
    exact ⟨c, by rw [hc, hA], hv⟩

/-- **Factorization homology exists and is the colimit over disks.**  For a target with the sifted
colimits that the theorem of Ayala and Francis asks for, an object `v` is a colimit of `A` over the
disks in `M` exactly when it is equivalent to the value at `M` of a functor on manifolds that is
factorization homology with coefficients in `A`. -/
theorem isFactorizationHomologyOf_iff_exists
    (hV : ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      IsCompatibleWithColimitsOfShape K (𝟙 _) q) (A : (GluedAlgDisk n q).obj _⦋0⦌)
    (M : GluedMfld.{u} n) (v : (underlying q : SSet.{u + 1}) _⦋0⦌) :
    IsFactorizationHomologyOf A M v ↔
      ∃ F : (GluedMfldOp.{u} n).1 ⟶ V, IsGluedFactorizationHomology n q A F ∧
        ∃ (x : (underlying q : SSet.{u + 1}) _⦋0⦌) (e : Edge x v),
          x.1 = F.app _ (GluedMfldOp.pt M).1 ∧ IsInvertibleEdge e := by
  refine ⟨fun h => ?_, fun ⟨F, hF, h⟩ => (isFactorizationHomologyOf_iff hF M v).2 h⟩
  obtain ⟨int, -, -, hint, -⟩ := adjoint_equivalence_algDisk_homologyTheory_proved n q hV
  exact ⟨_, hint A, (isFactorizationHomologyOf_iff (hint A) M v).1 h⟩

end Checks

end
