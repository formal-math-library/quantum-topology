import Canon.CobordismSingularities.Proofs.Excision.Compression
import Canon.CobordismSingularities.Proofs.Excision.PartsKan
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Collar parts whose top stratum avoids the odd coordinates

In the product of a configuration of the point with a link only the top stratum avoids the odd
coordinates of its own; the doubles of the link use them.  The collar parts with this property
include by a weak equivalence in all collar parts at every index.

## Main definitions

* `CobordismSingularities.Excision.topCompressedSub X`: the top stratum avoids the odd coordinates.

## Main results

* `CobordismSingularities.Excision.compressedSub_le_topCompressedSub`.
* `CobordismSingularities.Excision.isMemberwise_topCompressedSub`.
* `CobordismSingularities.Excision.isWeakEquivalence_topCompressed_collarPart`.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism MonoidalCategory
open CobordismLow.Opens (fieldBord value)
open scoped unitInterval

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The points of the top stratum avoid its odd coordinates. -/
def IsTopCompressed (τ : StructuredFamily (fieldStructure (configType X)) m K a) : Prop :=
  ∀ p : τ.family.total, codim (value τ p) = k + 1 →
    ∀ q ∈ oddCollarCoords k, coordPart n p.1.1.1 q = 0

/-- The moved families keep this. -/
theorem isTopCompressed_compressFamily {u : C(TopologicalSimplex a.len, I)}
    {τ : StructuredFamily (fieldStructure (configType X)) m K a} (h : IsTopCompressed τ) :
    IsTopCompressed (compressFamily u τ) := by
  rintro ⟨y, hy⟩ hc q hq
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hy
  obtain ⟨p, -, rfl, hv⟩ := exists_oldPoint hγ
  refine (congrFun (coordPart_doublePositions (u p.1.2 : ℝ) p.1.1.1) q).trans ?_
  rw [doubleTop_odd _ _ hq, h p ((congrArg codim hv).symm.trans hc) q hq, mul_zero]

variable (X) in
/-- The families whose top stratum avoids its odd coordinates. -/
def topCompressedSub : Local.Sub (fieldBord (configType X)) :=
  Local.Sub.ofMem
    (fun {_ _} τ ↦ IsTopCompressed (τ : StructuredFamily (fieldStructure (configType X)) _ _ _))
    (fun _ τ h p ↦
      h (Opens.basePoint (τ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p))
    fun {_ _} f {L} τ h ↦ (Opens.fieldBord_map_apply f (L := L) τ).symm ▸ fun p ↦
      h (Opens.basePoint (τ : StructuredFamily (fieldStructure (configType X)) _ _ _) _ _ _ p)

variable (X)

/-- Compressed families have compressed top strata. -/
theorem compressedSub_le_topCompressedSub : compressedSub X ≤ topCompressedSub X :=
  fun _ _ _ h p _ q hq ↦ (h p q hq).1

variable {X}

/-- Having a compressed top stratum is decided at the members, so these families form a banded
class kept by restrictions. -/
theorem isMemberwise_topCompressedSub : IsMemberwise (topCompressedSub X) :=
  .of_forall (fun e v ↦ codim v = k + 1 → ∀ q ∈ oddCollarCoords k, coordPart n e.1 q = 0)
    fun _ ↦ Iff.rfl

/-- **Collar parts with compressed top strata include by a weak equivalence.** Both form Kan
complexes, and the motion deforms any collar part into one with compressed top stratum, keeping
those. -/
theorem isWeakEquivalence_topCompressed_collarPart (x : X.Label (Fin.last k).succ)
    (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE
      (Local.Sub.inter_le_left (collarPartSub X x) (topCompressedSub X))).app d) := by
  have hb := isBandedClass_collarPartSub X x
  have hr : IsRestrictionClosed (collarPartSub X x) := isRestrictionClosed_collarPartSub X x
  have hT := isMemberwise_topCompressedSub (X := X)
  let A : (((fieldBord (configType X)).obj d : SSet.{0})).Subcomplex :=
    (Local.Sub.inter (collarPartSub X x) (topCompressedSub X)).set d
  let B : (((fieldBord (configType X)).obj d : SSet.{0})).Subcomplex := (collarPartSub X x).set d
  have : SSet.KanComplex (A : SSet.{0}) := (IsExcisionClass.of_banded (hb.inter hT.isBandedClass)
    (IsRestrictionClosed.inter hr hT.isRestrictionClosed)).kanComplex d
  have : SSet.KanComplex (B : SSet.{0}) := (IsExcisionClass.of_banded hb hr).kanComplex d
  have hkeep : ∀ {L : SimplexCategoryᵒᵖ} (z : ((fieldBord (configType X)).obj d).obj L)
      (v : C(TopologicalSimplex L.unop.len, I)), (collarPartSub X x).Mem z →
      (collarPartSub X x).Mem (d := d) (l := L)
        (compressFamily v (z : StructuredFamily (fieldStructure (configType X)) _ _ _)) :=
    fun _ _ h ↦ ⟨fun γ ↦ isConfigPart_compressFamily (h.1 γ),
      fun γ ↦ isProductPart_compressFamily (h.2 γ)⟩
  let D : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun w ↦ ⟨compressFamily (edgeParam w.2)
          (w.1.1 : StructuredFamily (fieldStructure (configType X)) _ _ _), hkeep w.1.1 _ w.1.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (NatTrans.naturality_apply (B.ι ▷ _ ≫ compressMap X d) f w) }
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 <|
    Canon.isWeakEquivalence_homOfLe_of_deformations (A := A) (B := B)
      (fun _ _ h ↦ h.1) fun l t ↦ ⟨D, ?_, fun L w hw ↦
        ⟨hkeep w.1.1 _ w.1.2, isTopCompressed_compressFamily hw.2⟩, hkeep t.1 _ t.2, ?_⟩
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext
      (compressFamily_zero fun s ↦ Subtype.ext (edgeParam_ι₀ w s))
  · exact compressedSub_le_topCompressedSub X _
      (isCompressed_compressFamily (Or.inr fun s ↦ Subtype.ext (edgeParam_ι₁ t s)))

end CobordismSingularities.Excision
