import Canon.Bordism.Higher.Postcompose
import Canon.CobordismSingularities.Collar.Proofs.BulkCoord
import Canon.CobordismSingularities.Collar.Proofs.CoordinateMove
import Canon.CobordismSingularities.Collar.Proofs.StratumMap
import Canon.Lemmas.CobordismSingularities.LengthZero

/-!
# The bordisms on a stratum with an empty link

A bordism of a datum all whose strata below the greatest codimension are empty and whose labels
there are all `x`, the link at `x` empty, is a framed bordism moved to the body coordinates of the
stratum.  So these bordisms are the image of the framed bordisms.

## Main results

* `CobordismSingularities.Collar.exists_stratumGraphs_eq`: the bordisms given by framed ones.
* `CobordismSingularities.Collar.mem_range_stratumMap_iff`: the image of `stratumMap`.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local

noncomputable section

namespace CobordismSingularities.Collar

/-- The coordinates of a bordism with free boundary behind the radial one are those of the
stratum. -/
theorem range_wallCoord_succ (k : ℕ) :
    (Set.range fun q => wallCoord k (q + 1)) = stratumCoords (k + 1) (k + 1) := by
  rw [← range_bulkBody]
  refine congrArg Set.range (funext fun q => ?_)
  simp only [wallCoord, bodyCoord, bulkBody]
  omega

variable {n k l M : ℕ} {K : Fin n → ℕ} {X : SingularityDatum n (k + 1)}
  {x : X.Label (Fin.last (k + 1))}

/-- A bordism of the datum whose strata of lower codimension are empty and whose top labels are
all `x` is a framed bordism with that label. -/
theorem exists_stratumGraphs_eq (p : X.toShape.Tuple M K l)
    (hlow : ∀ (j : Fin (k + 1)) β, p.1.2 j.castSucc β = ∅)
    (hlabel : ∀ β, ∀ z ∈ p.1.2 (Fin.last (k + 1)) β, z.2.proj = WithTopology.toTopology ⊥ x) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1)) n M K l,
      q.1.1 = p.1.1 ∧ ∀ j β, p.1.2 j β = stratumGraphs X x (q.1.2 β) j := by
  have h0 := p.2.1 (Fin.last (k + 1))
  simp only [Fin.val_last, Nat.sub_self] at h0
  obtain ⟨q, hqI, hqG⟩ : ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Bundle.Trivial (WithDiscreteTopology (X.Label (Fin.last (k + 1))))
        (EuclideanSpace ℝ (Fin (n - (k + 1))))) (n - (k + 1)) n M K l,
      q.1.1 = p.1.1 ∧ ∀ β, q.1.2 β = p.1.2 (Fin.last (k + 1)) β :=
    ⟨⟨(p.1.1, p.1.2 (Fin.last (k + 1))), (isStratum_zero_iff _ _).1 h0⟩, rfl, fun _ => rfl⟩
  let Φ : ExtSimplex l × TotalSpace (EuclideanSpace ℝ (Fin (n - (k + 1))))
      (Bundle.Trivial (WithDiscreteTopology (X.Label (Fin.last (k + 1))))
        (EuclideanSpace ℝ (Fin (n - (k + 1))))) →
      TotalSpace (EuclideanSpace ℝ (Fin (n - (k + 1))))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n - (k + 1))))) :=
    fun v => TotalSpace.mk' _ PUnit.unit v.2.2
  have hΦ : IsFibrewiseIso Φ := by
    refine ⟨?_, fun _ _ => PUnit.unit,
      fun _ _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - (k + 1)))), continuous_const,
      fun _ => rfl⟩
    refine (Bundle.Trivial.isInducing_toProd PUnit _).continuous_iff.2
      (continuous_const.prodMk ?_)
    exact continuous_snd.comp
      ((Bundle.Trivial.isInducing_toProd _ _).continuous.comp continuous_snd)
  obtain ⟨q₀, hI₀, hG₀⟩ := exists_eq_push (injective_wallCoord_succ k) (q.postcomp Φ hΦ) (by
    rintro β _ ⟨z, hz, rfl⟩ c hc
    rw [hqG] at hz
    exact p.2.2.1 (Fin.last (k + 1)) β z hz c (by
      rw [Fin.val_last, ← range_wallCoord_succ]
      exact hc))
  refine ⟨q₀, hI₀.trans hqI, fun j β => ?_⟩
  induction j using Fin.lastCases with
  | last =>
    rw [stratumGraphs_last]
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := (hG₀ β).subset ⟨z, (hqG β).symm ▸ hz, rfl⟩
      refine ⟨w, hw, Prod.ext (congrArg Prod.fst hwz :) ?_⟩
      exact TotalSpace.ext (hlabel β z hz).symm (congrArg (fun y => y.2.snd) hwz ▸ HEq.rfl)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, hz, hzw⟩ := (hG₀ β).symm.subset ⟨w, hw, rfl⟩
      rw [hqG] at hz
      have e : z = stratumGraph k x w := Prod.ext (congrArg Prod.fst hzw :)
        (TotalSpace.ext (hlabel β z hz) (congrArg (fun y => y.2.snd) hzw ▸ HEq.rfl))
      exact e ▸ hz
  | cast j => exact (hlow j β).trans (stratumGraphs_castSucc X x _ j).symm

/-- The image of the framed bordisms: the bordisms without lower strata all whose labels of the
greatest codimension are `x`. -/
theorem mem_range_stratumMap_iff (hE : IsEmptyLink X x) {U : Index n} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj X.bord).obj U).obj L) :
    (Sub.range (stratumMap hE)).Mem p ↔
      (∀ (j : Fin (k + 1)) β, p.1.2 j.castSucc β = ∅) ∧
        ∀ β, ∀ z ∈ p.1.2 (Fin.last (k + 1)) β, z.2.proj = WithTopology.toTopology ⊥ x := by
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨fun j β => stratumGraphs_castSucc X x _ j, fun β z hz => ?_⟩
    obtain ⟨w, -, rfl⟩ := (stratumGraphs_last X x _).subset hz
    rfl
  · rintro ⟨hlow, hlabel⟩
    obtain ⟨q, hI, hG⟩ := exists_stratumGraphs_eq p hlow hlabel
    exact ⟨q, Subtype.ext (Prod.ext hI (funext fun j => funext fun β => (hG j β).symm))⟩

end CobordismSingularities.Collar
