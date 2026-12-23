/-
Left Kan extensions from disks of B-manifolds, read on slices.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.StratifiedFactorization.MemberInclusion
import Canon.Lemmas.InfinityCat.UnderlyingMap
import Canon.Lemmas.StratifiedFactorization.ManifoldProperty
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.OverVertexTerminal

/-!
# Left Kan extension from disks of B-manifolds, on slices

Taking the singular manifold under a `B`-manifold is a right fibration from the underlying
∞-category, and a `B`-manifold is a disk as soon as its singular manifold underlies one.  So for
a functor left Kan extended from disks the cocone on the slice part over the manifolds
underlying disks is a colimit cylinder.

## Main results

* `BManifold.underlyingMember_isRightFibration`
* `BManifold.isColimitCylinder_slimCocone_diskSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet Topology InfinityCat
open InfinityCat.altSliceOver (slimCocone ofSlimOn mapOn_ι)

noncomputable section

namespace BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop)

/-- The singular manifold under a one-member family of `B`-manifolds. -/
def underlyingMember : (underlying (mfldTensor.proj B P) : SSet.{1}) ⟶ snglrNerve :=
  fibreBase (forgetOn B P) 1 ≫ fibreMark ≫ snglrMarkedNerve.member

/-- Taking the singular manifold under a `B`-manifold is a right fibration. -/
theorem underlyingMember_isRightFibration [IsManifoldProperty P] [Quasicategory snglrNerve] :
    SSet.IsRightFibration_o (underlyingMember B P) :=
  (fibreBase_isRightFibration _ (forgetOn_isRightFibration B P)).comp
    fibreMember_isRightFibration

/-- A vertex of singular manifolds underlies a disk. -/
def UnderDisk (z : snglrNerve _⦋0⦌) : Prop :=
  ∃ N : BManifold B, N ∈ IsDisk B ∧ N.space = snglrNerve.space z

variable {B P}

theorem mem_isDisk_of_space_eq {X Y : BManifold B} (h : X.space = Y.space) (hX : X ∈ IsDisk B) :
    Y ∈ IsDisk B := by
  show ∃ (ι : Type) (_ : Finite ι) (U : ι → Snglr) (f : ∀ i, U i ⟶ Snglr.of Y.space), _
  rw [← h]
  exact hX

/-- A one-member family is one of disks exactly if its manifold underlies a disk. -/
theorem mem_diskFamilies_underlying_iff (v : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    v.1 ∈ diskFamilies B P ↔ UnderDisk B ((underlyingMember B P).app _ v) := by
  let w := (fibreBase (forgetOn B P) 1).app _ v
  have e : v.1.base = snglrTensorNerve.map (𝟙 _) v.1.base :=
    v.1.map_id_base.symm
  constructor
  · intro h
    have hm : snglrMarkedNerve.forget.app _ (fibreMark.app _ w) =
        snglrTensorNerve.map (𝟙 _) v.1.base := (forget_fibreMark w).trans e
    exact ⟨(v.1.lift (𝟙 _) _ hm).1, h _ hm, congrArg snglrNerve.space (v.1.over (𝟙 _) _ hm)⟩
  · rintro ⟨N, hN, hs⟩ m hm
    obtain rfl : m = fibreMark.app _ w := eq_fibreMark w m (hm.trans e.symm)
    exact mem_isDisk_of_space_eq
      (hs.trans (congrArg snglrNerve.space (v.1.over (𝟙 _) _ hm)).symm) hN

variable (B P) in
/-- The part of the underlying ∞-category on the disks. -/
abbrev disksUnder : (underlying (mfldTensor.proj B P) : SSet.{1}).Subcomplex :=
  (Disk B P).preimage (underlying (mfldTensor.proj B P)).ι

theorem disksUnder_eq :
    disksUnder B P = InfinityCat.fullSubcomplex (underlying (mfldTensor.proj B P) : SSet.{1})
      {v | UnderDisk B ((underlyingMember B P).app _ v)} :=
  Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ by
    refine forall_congr' fun i ↦ ?_
    exact mem_diskFamilies_underlying_iff
      ((underlying (mfldTensor.proj B P) : SSet.{1}).map i.op σ))

/-- The disks in the slim slice over a `B`-manifold are the part on the manifolds underlying
disks. -/
theorem preimage_disksUnder_eq_fullSlice
    (p : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    (disksUnder B P).preimage (overVertex.forget p) =
      overVertex.fullSlice p fun v ↦ UnderDisk B ((underlyingMember B P).app _ v) := by
  refine Subfunctor.ext (funext fun m ↦ Set.ext fun σ ↦ ?_)
  rw [disksUnder_eq]
  have hmap : ∀ g : ⦋0⦌ ⟶ m.unop, (underlying (mfldTensor.proj B P) : SSet.{1}).map g.op
      ((overVertex.forget p).app m σ) =
      (overVertex.forget p).app _ ((overVertex p : SSet.{1}).map g.op σ) := fun g ↦
    (NatTrans.naturality_apply (overVertex.forget p) g.op σ).symm
  let Q := fun v ↦ UnderDisk B ((underlyingMember B P).app _ v)
  refine ⟨fun h i ↦ (congrArg Q (hmap _)).mp (h _), fun h g ↦ ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, g = SimplexCategory.const ⦋0⦌ m.unop i :=
    ⟨g.toOrderHom 0, SimplexCategory.eq_const_of_zero g⟩
  exact (congrArg Q (hmap _)).mpr (h i)

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}
  [IsManifoldProperty P] [Quasicategory snglrNerve]
  [∀ X Y : SnglrFam, KanComplex (SimplicialCategory.sHom X Y)]

variable (B P) in
theorem quasicategory_underlying :
    Quasicategory (underlying (mfldTensor.proj B P) : SSet.{1}) :=
  have := innerFibration_mfldTensor_proj B P
  quasicategory_fibre _ _

/-- The cocone of a functor left Kan extended from disks on the part over disks of the slim
slice over a manifold is a colimit cylinder. -/
theorem isColimitCylinder_slimCocone_diskSlice (hF : F ≫ q = mfldTensor.proj B P)
    (hlan : IsLeftKanExtendedFromDisks B q F)
    (p : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) :
    SSet.IsColimitCylinder
      ((overVertex.fullSlice p fun v ↦ UnderDisk B ((underlyingMember B P).app _ v)).ι ▷ Δ[1] ≫
        slimCocone p ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ p) := by
  have := quasicategory_underlying B P
  let D := disksUnder B P
  have : Quasicategory (D : SSet.{1}) := by
    show Quasicategory (disksUnder B P : SSet.{1})
    rw [disksUnder_eq]
    infer_instance
  let G := underlyingMap F hF
  let T := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm p))
  obtain ⟨h, x, he, hx, hcol⟩ := hlan.2 p
  have hh : h = T.ι ▷ Δ[1] ≫ altSliceOver.cocone p ≫ G := by
    refine (cancel_mono (underlying q).ι).1 (he.trans ?_)
    show _ = (T.ι ▷ Δ[1] ≫ altSliceOver.cocone p ≫ G) ≫ (underlying q).ι
    simp only [Category.assoc, G, underlyingMap_ι]
    rfl
  obtain rfl : x = G.app _ p := Subtype.ext hx
  subst hh
  have hcyl := isColimitCocone_iff_isColimitCylinder.1 hcol
  have hk : SSet.ι₁ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone p ≫ G = SSet.const (G.app _ p) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone p), SSet.const_comp,
      SSet.comp_const]
  have h₀ : SSet.ι₀ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone p ≫ G =
      D.fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm p)) ≫ D.ι ≫ G := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone p)]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (SSet.Subcomplex.fromPreimage_ι D _).symm).trans (Category.assoc _ _ _))
  have hs := (altSliceOver.isColimitCylinder_preimage_iff p D hk (D.ι ≫ G) h₀).2 hcyl
  have e : ofSlimOn p D ≫ T.ι =
      (D.preimage (SSet.overVertex.forget p)).ι ≫ altSliceOver.ofSlim p := mapOn_ι _ _ _
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc,
    reassoc_of% (altSliceOver.ofSlim_cocone p)] at hs
  rw [← preimage_disksUnder_eq_fullSlice p]
  exact hs

end BManifold

end
