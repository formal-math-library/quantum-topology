/-
The disks over a family of B-manifolds split into those over its members.
-/
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.Transformation
import Canon.Lemmas.StratifiedFactorization.MemberCoCartesian
import Canon.Bridge.Proofs.StratifiedFactorization.MemberSlices

/-!
# The disks over a family split over its members

The pushes along the edges to the members identify the disks over the identity in the slice over
a family of `B`-manifolds with the product of those over its members.

## Main results

* `BManifold.splitsInto_diskFamilies`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
open InfinityCat.Rectification (idPart toSegalNerve)
open InfinityCat.DiskKanExtension Canon.RelativeExtension Topology.SnglrFam Limits

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}

/-- Members keep families of disks. -/
theorem familyMember_mem_diskFamilies {m : ℕ} (i : Fin m)
    (v : (fibre (mfldTensor.proj B P) (NFin.pt m) : SSet.{1}) _⦋0⦌)
    (hv : v.1 ∈ diskFamilies B P) :
    ((familyMember (forgetOn B P) m i).app _ v).1 ∈ diskFamilies B P :=
  (mem_diskFamilies_iff (isOverPt_base (forgetOn B P) v.2)).1 hv i

variable [∀ X Y : SnglrFam, KanComplex (sHom X Y)] [Quasicategory snglrNerve]
  [InnerFibration (forgetOn B P)]

/-- The disks over the identity in the slice over a family of `B`-manifolds split into the disks
over its members. -/
theorem splitsInto_diskFamilies (Q : SSet.{1} → Prop)
    (hQ : ∀ y : (mfldTensor B P) _⦋0⦌, (mfldTensor.proj B P).app _ y = NFin.pt 1 →
      Q (idPart (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) y : SSet.{1}))
    (x : (mfldTensor B P) _⦋0⦌) :
    SplitsInto (mfldTensor.proj B P) (fun v => v ∈ diskFamilies B P) Q x := by
  let π := mfldTensor.proj B P
  let Q₀ : (mfldTensor B P) _⦋0⦌ → Prop := fun v => v ∈ diskFamilies B P
  let n := (vertexObj (π ≫ toSegalNerve) x).card
  have hx : π.app _ x = NFin.pt n := ComposableArrows.ext₀ rfl
  let x' : (fibre π (NFin.pt n) : SSet.{1}) _⦋0⦌ := ⟨x, (vertex_mem_fibre_iff _ _ _).2 hx⟩
  let y : Fin n → (fibre π (NFin.pt 1) : SSet.{1}) _⦋0⦌ := fun i =>
    (familyMember (forgetOn B P) n i).app _ x'
  have hpush : ∀ i : Fin n, ∃ r : (idPart π Q₀ x : SSet.{1}) ⟶ (idPart π Q₀ (y i).1 : SSet.{1}),
      IsCoordinatePush π Q₀ (x := x) i r ∧ ∀ a σ, (r.app a σ).1.1.1 =
        ((familyMember (forgetOn B P) n i).app (op ⦋a.unop.len + 1⦌) (fibreSimplex hx σ)).1 :=
    fun i =>
    isCoordinatePush_of_transformation
      ⟨familyTransformation_comp_proj (forgetOn B P) n i,
        isCoCartesianEdge_familyTransformation (forgetOn B P) n i⟩
      (ι₀_comp_familyTransformation (forgetOn B P) n i)
      (ι₁_comp_familyTransformation (forgetOn B P) n i)
      (fun v hv => familyMember_mem_diskFamilies i v hv) x' i rfl
  choose r hr hr₁ using hpush
  refine ⟨fun i => (y i).1, r, hr, ?_,
    fun i => hQ _ ((vertex_mem_fibre_iff _ _ _).1 (y i).2)⟩
  have : IsIso (Pi.lift r) := by
    refine isIso_pi_lift_of_bijective _ _ (fun a σ σ' h => ?_) fun a w => ?_
    · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact eq_of_memberAt_eq (isOverPt_base (forgetOn B P) (fibreSimplex hx σ).2)
        (isOverPt_base (forgetOn B P) (fibreSimplex hx σ').2) fun i =>
          (hr₁ i a σ).symm.trans ((congrArg (fun z => z.1.1.1) (h i)).trans (hr₁ i a σ'))
    · have hy : ∀ i, π.app _ (y i).1 = NFin.pt 1 := fun i =>
        (vertex_mem_fibre_iff _ _ _).1 (y i).2
      have hw : ∀ i, IsOverPt 1 ((fibreSimplex (hy i) (w i)).1).base := fun i =>
        isOverPt_base (forgetOn B P) (fibreSimplex (hy i) (w i)).2
      obtain ⟨z, hz, hzw⟩ := exists_memberAt_eq (fun i => (fibreSimplex (hy i) (w i)).1) hw
      have hx₀ : IsOverPt n (x : Members snglrMarkedNerve.forget snglrMarkedNerve.member
          (forgetOn B P) (op ⦋0⦌)).base := isOverPt_base (forgetOn B P) x'.2
      have hlast : (mfldTensor B P).map (vertexMap (Fin.last (a.unop.len + 1))).op z = x := by
        refine eq_of_memberAt_eq (isOverPt_map hz _) hx₀ fun i => ?_
        refine (restrict_memberAt z hz i (vertexMap (Fin.last (a.unop.len + 1))).op _).trans ?_
        rw [hzw i]
        exact (w i).1.1.2
      have hdisk : ∀ v : Fin (a.unop.len + 1),
          (mfldTensor B P).map (vertexMap v.castSucc).op z ∈ diskFamilies B P := fun v => by
        refine (mem_diskFamilies_iff (isOverPt_map hz _)).2 fun i => ?_
        refine (congrArg (· ∈ diskFamilies B P) ((restrict_memberAt z hz i (vertexMap v.castSucc).op
          _).trans (congrArg (Members.restrict (vertexMap v.castSucc).op) (hzw i)))).mpr ?_
        exact fibreSimplex_property (hy i) (w i) v
      let z' : (fibre π (NFin.pt n) : SSet.{1}).obj (op ⦋a.unop.len + 1⦌) :=
        ⟨z, mem_of_isOverPt hz⟩
      let p : ((((mfldTensor B P).fullSubcomplex_o Q₀).preimage (fibre π (NFin.pt n)).ι).preimage
          (SSet.overVertex.forget x') : SSet.{1}).obj a :=
        ⟨⟨z', Subtype.ext hlast⟩, fun v => (congrArg Q₀ (map_vertexMap
          (SSet.overVertex.initialFace a.unop) (z : (mfldTensor B P).obj _) v)).mpr (hdisk v)⟩
      refine ⟨(fibreSlicePartMap π Q₀ x' hx).app a p, fun i => ?_⟩
      refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      exact (hr₁ i a _).trans (hzw i)
  exact isCofinal_of_rightAnodyne (SSet.rightAnodyne.of_isIso _)

end BManifold

end
