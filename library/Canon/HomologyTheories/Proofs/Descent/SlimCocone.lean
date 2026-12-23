/-
Left Kan extensions from disks, read on slices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.FactorizationHomology.KanExtension
import Canon.FactorizationHomology.Models.MappingSpaces
import Canon.HomologyTheories.Proofs.Small.MemberSlices
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Left Kan extension from disks, on the slice over a vertex

For a functor on finitary manifolds that is left Kan extended from disks, its cocone on the part
over disks of the slice over a manifold, instead of the fat slice of the definition, is a colimit
cylinder as well.

## Main results

* `HomologyTheories.isColimitCylinder_slimCocone_disksPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat
open FactorizationHomology
open FactorizationHomology.IsFactorizationHomology (mfldVertex diskOver)
open InfinityCat.altSliceOver (slimCocone ofSlimOn mapOn_ι)

universe u

noncomputable section

namespace HomologyTheories

/-- The underlying ∞-category of finitary manifolds is a quasicategory. -/
theorem quasicategory_underlying_proj (n : ℕ) :
    SSet.Quasicategory (underlying (MfldOp.proj.{u} n) : SSet.{u + 1}) := by
  have : SSet.InnerFibration (MfldOp.proj.{u} n) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (MfldOp.proj.{u} n)
  exact quasicategory_fibre _ _

/-- A simplex lies in the disks as soon as its vertices do. -/
theorem disksPart_eq_fullSubcomplex (n : ℕ) :
    disksPart.{u} n = InfinityCat.fullSubcomplex (underlying (MfldOp.proj.{u} n) : SSet.{u + 1})
      {v | v ∈ (disksPart n).obj (op ⦋0⦌)} :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦
    forall_congr' fun _ ↦ (vertex_mem_fullSubcomplex_iff _).symm)

/-- The disks in the underlying ∞-category form a quasicategory. -/
theorem quasicategory_disksPart (n : ℕ) :
    SSet.Quasicategory (disksPart.{u} n : SSet.{u + 1}) := by
  have := quasicategory_underlying_proj.{u} n
  rw [disksPart_eq_fullSubcomplex]
  infer_instance

variable {n : ℕ} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]
  {F : MfldOp.{u} n ⟶ V}

/-- The cocone of a functor left Kan extended from disks on the disks in the slice over a
manifold is a colimit cylinder with the value at the manifold as its end. -/
theorem isColimitCylinder_slimCocone_disksPart (hF : F ≫ q = MfldOp.proj n)
    (hlan : LeftKanExtendedFromDisks n q F) (N : Mfld.{u} n) :
    SSet.IsColimitCylinder
      (((disksPart n).preimage (SSet.overVertex.forget (mfldVertex n N))).ι ▷ Δ[1] ≫
        slimCocone (mfldVertex n N) ≫ underlyingMap F hF)
      ((underlyingMap F hF).app _ (mfldVertex n N)) := by
  have := quasicategory_underlying_proj.{u} n
  have := quasicategory_disksPart.{u} n
  let v := mfldVertex n N
  let G := underlyingMap F hF
  let D := disksPart.{u} n
  let T := D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm v))
  obtain ⟨h, x, he, hx, hcol⟩ := hlan.2 N
  have hh : h = T.ι ▷ Δ[1] ≫ altSliceOver.cocone v ≫ G := by
    refine (cancel_mono (underlying q).ι).1 (he.trans ?_)
    show _ = (T.ι ▷ Δ[1] ≫ altSliceOver.cocone v ≫ G) ≫ (underlying q).ι
    simp only [Category.assoc, G, underlyingMap_ι]
    exact Category.assoc _ _ _
  obtain rfl : x = G.app _ v := Subtype.ext hx
  subst hh
  have hcyl := isColimitCocone_iff_isColimitCylinder.1 hcol
  have hk : SSet.ι₁ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone v ≫ G = SSet.const (G.app _ v) := by
    rw [SSet.ι₁_comp_assoc, reassoc_of% (altSliceOver.ι₁_cocone v), SSet.const_comp,
      SSet.comp_const]
  have h₀ : SSet.ι₀ ≫ T.ι ▷ Δ[1] ≫ altSliceOver.cocone v ≫ G =
      D.fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm v)) ≫ D.ι ≫ G := by
    rw [SSet.ι₀_comp_assoc, reassoc_of% (altSliceOver.ι₀_cocone v)]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (SSet.Subcomplex.fromPreimage_ι D _).symm).trans (Category.assoc _ _ _))
  have hs := (altSliceOver.isColimitCylinder_preimage_iff v D hk (D.ι ≫ G) h₀).2 hcyl
  have e : ofSlimOn v D ≫ T.ι =
      (D.preimage (SSet.overVertex.forget v)).ι ≫ altSliceOver.ofSlim v := mapOn_ι _ _ _
  rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc,
    reassoc_of% (altSliceOver.ofSlim_cocone v)] at hs
  exact hs

end HomologyTheories

end
