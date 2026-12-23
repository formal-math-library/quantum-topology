/-
The disks over a family of B-manifolds as a product of the disks over its members.
-/
import Canon.Bridge.Proofs.InfinityCat.SliceProducts
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.StratifiedFactorization.MemberFibre

/-!
# The disks over the members of a family of B-manifolds

In the disks over a family of `B`-manifolds those over the identity of its index set are the
product of the disks over its members.

## Main results

* `BManifold.fullSubcomplex_mem_diskFamilies`
* `BManifold.nonempty_disksFibreIso`
-/

open CategoryTheory Simplicial Opposite Limits InfinityCat
open SSet.overVertex (forget idVertex)

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)

/-- The part of the families of `B`-manifolds on the families of disks is `Disk(B)`. -/
theorem fullSubcomplex_mem_diskFamilies :
    (mfldTensor B P).fullSubcomplex_o (fun v => v ∈ diskFamilies B P) = Disk B P := by
  refine Subfunctor.ext (funext fun m => Set.ext fun σ => ⟨fun h v => ?_, fun h i => h _⟩)
  have e : v = SimplexCategory.const ⦋0⦌ m.unop (v.toOrderHom 0) := by
    ext k : 3
    exact congrArg v.toOrderHom (Subsingleton.elim (α := Fin 1) _ _)
  exact e ▸ h _

/-- The disks among the `B`-manifolds, the objects of the underlying ∞-category. -/
abbrev diskPart : (underlying (mfldTensor.proj B P) : SSet.{1}).Subcomplex :=
  (Disk B P).preimage (underlying (mfldTensor.proj B P)).ι

variable {B P}

/-- The disks over an object in the underlying ∞-category. -/
abbrev memberDiskSlice (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    (SSet.overVertex M).Subcomplex :=
  (diskPart B P).preimage (SSet.overVertex.forget M)

/-- In the disks over a family those over the identity of the index set are the product of the
disks over the members. -/
theorem nonempty_disksFibreIso {m : ℕ}
    (x : (fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}) _⦋0⦌) :
    Nonempty ((∏ᶜ fun i : Fin m =>
        (memberDiskSlice ((familyMember (forgetOn B P) m i).app _ x) : SSet.{1})) ≅
      (fibre (slicePart (mfldTensor.proj B P) x.1 (fun v => v ∈ diskFamilies B P))
        (idVertex ((mfldTensor.proj B P).app _ x.1)) : SSet.{1})) := by
  let G : Fin m → ((fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}) ⟶
      (underlying (mfldTensor.proj B P) : SSet.{1})) := familyMember (forgetOn B P) m
  have : IsIso (Pi.lift G) := isIso_pi_lift_familyMember (forgetOn B P) m
  let D := ((mfldTensor B P).fullSubcomplex_o (fun v => v ∈ diskFamilies B P)).preimage
    (fibre (mfldTensor.proj B P) (NFin.pt m)).ι
  have hD : ∀ {d : SimplexCategoryᵒᵖ}
      (σ : (fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}).obj d),
      σ ∈ D.obj d ↔ ∀ i, (G i).app d σ ∈ (diskPart B P).obj d := fun {d} σ => by
    refine Iff.trans ?_ (mem_disk_iff_familyMember σ)
    show σ.1 ∈ ((mfldTensor B P).fullSubcomplex_o (fun v => v ∈ diskFamilies B P)).obj d ↔ _
    rw [fullSubcomplex_mem_diskFamilies]
  have := isIso_pi_lift_sliceProj G x D (fun _ => diskPart B P) hD
  exact ⟨(asIso (Pi.lift (sliceProj G x D (fun _ => diskPart B P) hD))).symm ≪≫
    fibreSlicePartIso (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) x
      ((vertex_mem_fibre_iff _ _ _).1 x.2)⟩

end BManifold

end
