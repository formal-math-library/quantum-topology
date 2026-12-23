import Canon.CobordismSingularities.Proofs.Excision.Comparison.Export
import Canon.CobordismSingularities.Proofs.Excision.Theorem
import Canon.CobordismSingularities.Reduction.Proofs.Inclusion

/-!
# The shorter datum among the configurations without top stratum

Let a map from the bordisms of a datum of length `k + 1` be presented by all smooth configurations,
and let the bordisms with empty top stratum be the ones whose configurations have no label of
codimension `k + 1`.  Then it takes the bordisms of the shorter datum to the configurations
without top stratum, by a map that every target sees as an equivalence.

## Main definitions

* `CobordismSingularities.Excision.topEmptySub X`: the bordisms with empty top stratum.
* `CobordismSingularities.Excision.belowToConfig`: the shorter datum to the configurations without
  top stratum.

## Main results

* `SmoothPresentation.topEmpty`: the presentation of the bordisms with empty top stratum.
* `isEquivFor_belowToConfig`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

variable {n k : ℕ} (X : SingularityDatum n (k + 1))

/-- The bordisms with empty top stratum as a subdiagram. -/
def topEmptySub : Local.Sub (Functor.uncurry.obj X.bord : Local.Diagram n) :=
  Local.Sub.ofMem (fun {_ _} z ↦ Reduction.TopEmpty z)
    (fun {d _ _} f _ hz ↦ (Reduction.topEmptyPart X.toShape d.2 d.1).map f hz)
    fun {d d'} a {l} z hz γ ↦ by
      show (⋃ β : Fin d.1, ⋃ (_ : a.1.hom.toFun β.succ = γ.succ),
        z.1.2 (Fin.last (k + 1)) β) ∩ _ = ∅
      simp [hz _]

/-- An included bordism has empty top stratum. -/
theorem mem_topEmptySub_inclusion {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.below.bord).obj d).obj L) :
    (topEmptySub X).Mem (((Functor.uncurry.map X.inclusion).app d).app L z) :=
  fun β ↦ by
    show X.toShape.shiftGraphs z.1.2 (Fin.last (k + 1)) β = _
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_last]

/-- The shorter datum as bordisms with empty top stratum. -/
def toTopEmptySub : Functor.uncurry.obj X.below.bord ⟶ (topEmptySub X).toDiagram :=
  Local.Sub.lift (Functor.uncurry.map X.inclusion) (topEmptySub X) (mem_topEmptySub_inclusion X)

/-- The shorter datum is the bordisms with empty top stratum, up to weak equivalences at every
index. -/
theorem isWeakEquivalence_toTopEmptySub (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((toTopEmptySub X).app d) :=
  Reduction.isWeakEquivalence_toTopEmpty (X := X.toShape) ((toTopEmptySub X).app d)
    (fun _ _ ↦ rfl) fun _ q j β ↦ by
      show X.toShape.shiftGraphs q.1.2 _ β = _
      simp only [SingularityShape.shiftGraphs]
      exact congrFun
        (Fin.lastCases_castSucc (motive := fun j ↦ Fin _ → Set (X.toShape.Graph j _)) j) β

variable {X} {f : Functor.uncurry.obj X.bord ⟶ fieldBord (configType X.toShape)}
  (H : SmoothPresentation (univ : Set (Σ j, X.toShape.Label j)) f)
  (hTop : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.bord).obj d).obj L),
    (∀ s, HasLabelsIn ({x | (x.1 : ℕ) ≤ k} : Set (Σ j, X.toShape.Label j))
      (H.members z s)) ↔
      (topEmptySub X).Mem z)

/-- The presentation of the bordisms with empty top stratum. -/
def SmoothPresentation.topEmpty :
    SmoothPresentation ({x | (x.1 : ℕ) ≤ k} : Set (Σ j, X.toShape.Label j))
      ((topEmptySub X).ι ≫ f) :=
  H.restrict (subset_univ _) (topEmptySub X).ι (fun {_ _} _ _ h ↦ Subtype.ext h)
    fun z ↦ ⟨fun ⟨z', hz'⟩ ↦ hz' ▸ (hTop z'.1).2 z'.2,
      fun h ↦ ⟨⟨z, (hTop z).1 h⟩, rfl⟩⟩

include H hTop in
/-- The bordisms of the shorter datum have no top stratum as configurations. -/
theorem mem_lowerSub_inclusion {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.below.bord).obj d).obj L) :
    (lowerSub X.toShape).Mem (((Functor.uncurry.map X.inclusion ≫ f).app d).app L z) :=
  (H.topEmpty hTop).mem isConfigPartOf_lowerSub (((toTopEmptySub X).app d).app L z)

/-- The shorter datum to the configurations without top stratum. -/
def belowToConfig : Functor.uncurry.obj X.below.bord ⟶ (lowerSub X.toShape).toDiagram :=
  Local.Sub.lift (Functor.uncurry.map X.inclusion ≫ f) (lowerSub X.toShape)
    (mem_lowerSub_inclusion H hTop)

/-- Every target sees the shorter datum as the configurations without top stratum. -/
theorem isEquivFor_belowToConfig {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) (hs : ∀ m K, HasConfigSmoothing X.toShape m K) :
    IsEquivFor C (belowToConfig H hTop) :=
  show IsEquivFor C (toTopEmptySub X ≫ Local.Sub.lift _ _
      ((H.topEmpty hTop).mem isConfigPartOf_lowerSub)) from
    IsEquivFor.comp
      (.of_isLocal (Local.isLocal_of_levelwise (isWeakEquivalence_toTopEmptySub X)) hC)
      ((H.topEmpty hTop).isEquivFor hC hs isConfigPartOf_lowerSub)

end CobordismSingularities.Excision
