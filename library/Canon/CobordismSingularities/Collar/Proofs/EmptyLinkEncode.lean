import Canon.CobordismSingularities.Collar.Proofs.StratumDatum
import Canon.CobordismSingularities.Proofs.Excision.Comparison.Export

/-!
# Framed bordisms as the configurations at an empty link

When the bordisms of a datum present the configurations, keeping the labels of the strata, the
framed bordisms of the dimension of a stratum with empty link present the configurations all of
whose labels are the label of that stratum, and the empty ones those without points.  So both are
equivalent to these parts of the configurations, by maps that are the stratum followed by the
encoding.

## Main definitions

* `CobordismSingularities.Collar.KeepsLabels H`: a presentation keeps the labels of the strata.
* `CobordismSingularities.Collar.stratumPresentation`, `emptyPresentation`: the restrictions.

## Main results

* `CobordismSingularities.Collar.isEquivFor_stratum_encode`: the stratum.
* `CobordismSingularities.Collar.isEquivFor_empty_encode`: the empty bordisms.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismLow.Opens (fieldBord)
open CobordismSingularities.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} {X : SingularityDatum n (k + 1)} {x : X.Label (Fin.last (k + 1))}
  {f : Functor.uncurry.obj X.bord ⟶ fieldBord (configType X.toShape)}

/-- The labels of the presented families are those of the strata of the bordisms. -/
def KeepsLabels (H : SmoothPresentation (univ : Set (Σ j, X.toShape.Label j)) f) : Prop :=
  ∀ (S : Set (Σ j, X.toShape.Label j)) {d : Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.bord).obj d).obj L),
    (∀ s, HasLabelsIn S (H.members z s)) ↔
      ∀ j β, ∀ w ∈ z.1.2 j β, (⟨j, w.2.proj.ofTopology⟩ : Σ j, X.toShape.Label j) ∈ S

variable {H : SmoothPresentation (univ : Set (Σ j, X.toShape.Label j)) f}
  (hH : KeepsLabels H) (hE : IsEmptyLink X x)

include hH in
/-- The bordisms of the stratum are those all whose labels are the label of the stratum. -/
theorem exists_stratumMap_eq_iff {d : Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.bord).obj d).obj L) :
    (∃ p, ((stratumMap hE).app d).app L p = z) ↔
      ∀ s, HasLabelsIn ({⟨Fin.last (k + 1), x⟩} : Set (Σ j, X.toShape.Label j))
        (H.members z s) := by
  rw [hH]
  refine (mem_range_stratumMap_iff hE z).trans ⟨?_, fun h => ⟨fun j β => ?_, fun β w hw => ?_⟩⟩
  · rintro ⟨hlow, hlab⟩ j β w hw
    induction j using Fin.lastCases with
    | last =>
      exact mem_singleton_iff.2
        (Sigma.ext rfl (heq_of_eq (congrArg WithTopology.ofTopology (hlab β w hw))))
    | cast j =>
      rw [hlow] at hw
      exact hw.elim
  · refine eq_empty_of_forall_notMem fun w hw => ?_
    exact (Fin.castSucc_lt_last j).ne (congrArg Sigma.fst (mem_singleton_iff.1 (h _ β w hw)))
  · have h' := mem_singleton_iff.1 (h _ β w hw)
    exact congrArg (WithTopology.toTopology ⊥) (eq_of_heq (Sigma.mk.inj_iff.1 h').2)

/-- The presentation of the configurations at the label of the stratum. -/
def stratumPresentation :
    SmoothPresentation ({⟨Fin.last (k + 1), x⟩} : Set (Σ j, X.toShape.Label j))
      (stratumMap hE ≫ f) :=
  H.restrict (subset_univ _) (stratumMap hE) (fun {_ _} => injective_stratumMap hE)
    (exists_stratumMap_eq_iff hH hE)

include hH in
/-- The empty bordisms are those without labels. -/
theorem exists_emptyTuples_eq_iff {d : Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.bord).obj d).obj L) :
    (∃ p, (((emptyTuples (n - (k + 1)) n).ι ≫ stratumMap hE).app d).app L p = z) ↔
      ∀ s, HasLabelsIn (∅ : Set (Σ j, X.toShape.Label j)) (H.members z s) := by
  rw [hH]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩ j β w hw
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨v, hv, -⟩ := (stratumGraphs_last X x _).subset hw
      exact ((hp β).subset hv).elim
    | cast j => exact ((stratumGraphs_castSucc X x _ j).subset hw).elim
  · intro h
    obtain ⟨p, rfl⟩ := (exists_stratumMap_eq_iff hH hE z).2 fun s => (hH _ z).2
      (fun j β w hw => (h j β w hw).elim) s
    refine ⟨⟨p, fun β => eq_empty_of_forall_notMem fun v hv => ?_⟩, rfl⟩
    exact h (Fin.last (k + 1)) β _ ((stratumGraphs_last X x _).symm.subset ⟨v, hv, rfl⟩)

/-- The presentation of the configurations without points. -/
def emptyPresentation :
    SmoothPresentation (∅ : Set (Σ j, X.toShape.Label j))
      (((emptyTuples (n - (k + 1)) n).ι ≫ stratumMap hE) ≫ f) :=
  H.restrict (empty_subset _) ((emptyTuples (n - (k + 1)) n).ι ≫ stratumMap hE)
    (fun {_ _} _ _ h => Subtype.ext (injective_stratumMap hE h))
    (exists_emptyTuples_eq_iff hH hE)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
  {T : Sub (fieldBord (configType X.toShape))}

/-- **The stratum in the configurations**: the framed bordisms of its dimension are equivalent to
the configurations with its label only. -/
theorem isEquivFor_stratum_encode (hC : IsTarget C)
    (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (hT : IsConfigPartOf ({⟨Fin.last (k + 1), x⟩} : Set (Σ j, X.toShape.Label j)) T) :
    IsEquivFor C (Sub.lift (stratumMap hE ≫ f) T ((stratumPresentation hH hE).mem hT)) :=
  (stratumPresentation hH hE).isEquivFor hC hs hT

/-- **The empty bordisms in the configurations**: they are equivalent to those without points. -/
theorem isEquivFor_empty_encode (hC : IsTarget C)
    (hs : ∀ m K, HasConfigSmoothing X.toShape m K)
    (hT : IsConfigPartOf (∅ : Set (Σ j, X.toShape.Label j)) T) :
    IsEquivFor C (Sub.lift (((emptyTuples (n - (k + 1)) n).ι ≫ stratumMap hE) ≫ f) T
      ((emptyPresentation hH hE).mem hT)) :=
  (emptyPresentation hH hE).isEquivFor hC hs hT

end CobordismSingularities.Collar
