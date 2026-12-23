/-
The disks over a B-manifold as a small sifted shape.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.SmallDisks.Model
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.SiftedShapes

/-!
# The disks over a B-manifold as a small sifted shape

When the disks over a singular manifold form a sifted simplicial set, their small part is a
retract by a right anodyne inclusion, so it is sifted.  The disks over a `B`-manifold with that
singular manifold then have a small sifted final part.

See more: Ayala–Francis–Tanaka, *Factorization homology of stratified spaces*, §2.

## Main results

* `BManifold.isSmallSiftedShape_memberDiskSlice`
-/

open CategoryTheory Simplicial InfinityCat Topology MorphismProperty

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The disks over a `B`-manifold have a small sifted right anodyne part when the disks over its
singular manifold form a sifted simplicial set. -/
theorem isSmallSiftedShape_memberDiskSlice
    [SSet.Quasicategory (fibre snglrTensorNerve.proj (NFin.pt.{1} 1) : SSet.{1})]
    (hf : InfinityCat.IsRightFibration (forgetOn B P))
    (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
    (h : SSet.IsSifted_o
      (baseDiskSlice B P ((fibreBase (forgetOn B P) 1).app _ M) : SSet.{1})) :
    InfinityCat.Rectification.IsSmallSiftedShape (memberDiskSlice M : SSet.{1}) := by
  let p := fibreBase (forgetOn B P) 1
  let T : (SSet.overVertex (p.app _ M)).Subcomplex := baseDiskSlice B P (p.app _ M)
  obtain ⟨K, i, hK, hi, r, hr⟩ := exists_small_rightAnodyne_baseDiskSlice (B := B) (P := P)
    (p.app _ M)
  have hs : SSet.IsSifted_o K :=
    HomologyTheories.isSifted_o_of_retract i r hr (SSet.isCofinal_of_rightAnodyne hi) h
  rw [memberDiskSlice_eq_preimage]
  have hT := rlp_monomorphisms_fromPreimage_baseDiskSlice hf M
  have := hT (⊥ : (T : SSet.{1}).Subcomplex).ι (inferInstance : Mono _)
  have sq₀ : CommSq (SSet.Subcomplex.isInitialBot.to _) (⊥ : (T : SSet.{1}).Subcomplex).ι
      (T.fromPreimage (SSet.overVertex.mapTo p M)) (𝟙 _) :=
    ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨K, i ≫ sq₀.lift, hK, hs,
    SSet.rightAnodyne.comp_mem _ _ hi (SSet.rightAnodyne_of_section hT sq₀.fac_right)⟩

end BManifold
