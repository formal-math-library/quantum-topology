/-
Descent along disks at the models over a B-manifold.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskSlimCocone
import Canon.Bridge.Proofs.FactorizationHomology.Conical.DiskSpaces
import Canon.Bridge.Proofs.FactorizationHomology.Conical.EmbeddingModels

/-!
# Descent along disks at the models over a `B`-manifold

Lift the models over the singular manifold of a `B`-manifold to `B`-manifolds along the right
fibration that forgets structures.  For a functor left Kan extended from disks, the value at a
model is then the colimit of its values at the models of disks in a cover of the model that has a
member around each finite set of points, if the spaces of embeddings are Kan complexes.

## Main results

* `BManifold.isColimitCylinder_diskModels`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet Topology InfinityCat
open TopologicalSpace (Opens)
open SSet.coneSlice (point)
open HomologyTheories (objectVertex)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- The singular manifold of a `B`-manifold as an object. -/
abbrev memberObj (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) : SnglrInfty :=
  point ((underlyingMember B P).app _ M)

/-- The point of the manifold that a point of its singular manifold is. -/
def memberPoint (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)
    (x : (memberObj M).space.carrier) : Points M :=
  ⟨((fibreMark.app _ ((fibreBase (forgetOn B P) 1).app _ M)).obj ⟨⟨0⟩⟩).idx, x⟩

theorem underlyingMember_eq_objectVertex (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    (underlyingMember B P).app _ M = objectVertex (memberObj M) :=
  SSet.coneSlice.vertex_ext rfl

/-- The `B`-manifold over a vertex of singular manifolds. -/
theorem exists_space_eq (v : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    ∃ N : BManifold B, N.space = (memberObj v).space := by
  let w := (fibreBase (forgetOn B P) 1).app _ v
  have hm : snglrMarkedNerve.forget.app _ (fibreMark.app _ w) =
      snglrTensorNerve.map (𝟙 _) v.1.base := (forget_fibreMark w).trans v.1.map_id_base.symm
  exact ⟨(v.1.lift (𝟙 _) _ hm).1, congrArg snglrNerve.space (v.1.over (𝟙 _) _ hm)⟩

/-- A vertex underlies a disk if it has a `B`-structure and finitely many basics cover it by
embeddings with disjoint images. -/
theorem underDisk_of_cover {v : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
    {z : snglrNerve _⦋0⦌} (hz : (memberObj v).space = (point z).space)
    (h : ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr)
      (f : ∀ i, U i ⟶ Snglr.of (point z).space), (∀ i, (U i).toSpace.IsBasic) ∧
        Pairwise (fun i j => Disjoint (Set.range (f i).1) (Set.range (f j).1)) ∧
          ⋃ i, Set.range (f i).1 = Set.univ) :
    UnderDisk B z := by
  obtain ⟨N, hN⟩ := exists_space_eq v
  refine ⟨N, ?_, hN.trans hz⟩
  show ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of N.space), _
  rw [hN.trans hz]
  exact h

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}
  [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]
  [∀ X Y : ConicallySmoothStratifiedSpace, KanComplex (embeddingSpace X Y)]

variable {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  {Φ : CategoryTheory.nerve (Model (memberObj M)) ⟶
    (underlying (mfldTensor.proj B P) : SSet.{1})}

/-- **Descent along disks at a model.**  The value at a model is the colimit of the values at the
models of the disks in the members of a cover. -/
theorem isColimitCylinder_diskModels (hF : F ≫ q = mfldTensor.proj B P)
    (hlan : IsLeftKanExtendedFromDisks B q F)
    (hΦ : ∀ (m : SimplexCategoryᵒᵖ) (c : (CategoryTheory.nerve (Model (memberObj M))).obj m),
      (underlyingMember B P).app m (Φ.app m c) =
        (CoherentNerve.ofNerve SnglrInfty).app m (c ⋙ Model.diagram (memberObj M)))
    (a : Model (memberObj M)) (𝒰 : Set (Opens (memberObj M).space.carrier))
    (hle : ∀ U ∈ 𝒰, U ≤ a.image)
    (hcov : ∀ P : Set (memberObj M).space.carrier, P.Finite → P ⊆ a.image →
      ∃ U ∈ 𝒰, P ⊆ (U : Set _)) :
    IsColimitCylinder
      (coneChain (partIncl (Model.diskModels 𝒰)) a
        (fun c : Model.diskModels 𝒰 => Model.diskModels_le hle c.1 c.2) ≫
          Φ ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ (Φ.app _ (elementVertex a))) := by
  have : Quasicategory (SimplicialNerve SnglrInfty) := ‹Quasicategory snglrNerve›
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q _
  have : ∀ X Y : SnglrInfty, KanComplex (SimplicialCategory.sHom X Y) := fun X Y =>
    inferInstanceAs (KanComplex (embeddingSpace X.space Y.space))
  refine RightFibrationCover.isColimitCylinder_coneChain_of_cover (C := SnglrInfty)
    (Q := UnderDisk B) a (partIncl (Model.diskModels 𝒰)) _
    (fun c => Model.sComp_lift_injective (Model.diskModels_le hle c.1 c.2))
    (underlyingMember_isRightFibration B P) hΦ ?_ ?_ ?_ ?_ _
    (isColimitCylinder_slimCocone_diskSlice hF hlan _)
  · intro c z hz
    obtain ⟨d, ⟨hd, -⟩, he⟩ := c.2
    let v := Φ.app _ (elementVertex c.1)
    have hv : memberObj v = c.1.src :=
      congrArg point (hΦ (op ⦋0⦌) (elementVertex c.1))
    refine underDisk_of_cover (v := v)
      (congrArg (fun X : SnglrInfty => X.space) (hv.trans hz.symm)) ?_
    have hz' : (point z).space = (Model.ofOpens (M := memberObj M) d).src.space := by
      rw [he]
      exact congrArg (fun X : SnglrInfty => X.space) hz
    rw [hz']
    exact Model.exists_basics_ofOpens hd
  · exact fun z => SSet.kanComplex_uliftFunctor.{1} _
  · exact fun t z => SSet.coneSlice.kanComplex_upPart_factorPart _ _
  · rintro z ⟨N, hN, hs⟩
    obtain ⟨C, s, hCs⟩ : ∃ (C : Set (point z).space.carrier)
        (s : ℝ × (point z).space.carrier → (point z).space.carrier),
        IsShrinking (point z).space C s := by
      show ∃ (C : Set (snglrNerve.space z).carrier)
        (s : ℝ × (snglrNerve.space z).carrier → (snglrNerve.space z).carrier),
        IsShrinking (snglrNerve.space z) C s
      rw [← hs]
      obtain ⟨ι, _, U, g, hU, hdisj, hcov⟩ := hN
      exact exists_isShrinking_of_basics (fun i => (g i).2) hU hdisj hcov
    exact Model.isWeakEquivalence_snd_diskModels a 𝒰 hle hcov z hCs

end BManifold

end
