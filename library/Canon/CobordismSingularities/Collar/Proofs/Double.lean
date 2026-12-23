import Canon.CobordismSingularities.Collar.Proofs.Product
import Canon.Lemmas.CobordismSingularities.Test.Double
import Canon.Lemmas.Bordism.Higher.StrStabilize

/-!
# Doubles of collared bordisms with free boundary

The entries of a tuple of framed bordisms with free boundary and exact collars are framed parts
of disjoint symmetric doubles in a common `ℝ^r`, and the graph of a framed bordism is a framed
part of itself with no reflected coordinate.

## Main results

* `CobordismSingularities.Collar.isFramedPart_zero`: a framed family as a framed part.
* `CobordismSingularities.Collar.exists_double`: the double of one collared half.
* `CobordismSingularities.Collar.exists_doubles`: the doubles of a tuple.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismSingularities.Collar

open Test (halfBundle halfGraph halfFraming IsCollared absPoint)

variable {r d l : ℕ} {k : Fin d → ℕ}

/-- A structured family is the framed part of itself over the orthant of no coordinate. -/
theorem isFramedPart_zero {N : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] (σ : StrSimplex F E r N d k l) :
    IsFramedPart σ.toPBordSimplex 0 σ.graphInf := by
  refine ⟨fun q => σ.total ⟨q.1, q.2.1⟩,
    σ.continuous_total.comp (continuous_subtype_val.subtype_mk _),
    fun x hx _ => ⟨σ.base ⟨x, hx⟩, σ.triv ⟨x, hx⟩, fun q hq => ?_⟩, ?_⟩
  · obtain ⟨⟨x', u⟩, hq'⟩ := q
    obtain rfl : x' = x := hq
    rfl
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨⟨q.1, q.2, fun p hp => absurd hp (Nat.not_lt_zero _)⟩, rfl⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨⟨q.1, q.2.1⟩, rfl⟩

variable {m : ℕ}

/-- **The double of a collared half.**  The part in the half-space of a framed family with an
exact collar is the framed part of a symmetric double, which lies over the family by the
absolute value of the first coordinate. -/
theorem exists_double (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (r + 1) (m + 1) d k l)
    (hc : IsCollared σ.I (σ.graphInf ∩ GraphInf.halfSpace (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) d l)) :
    ∃ D : PBordSimplex (r + 1) (m + 1) d k l, D.I = σ.I ∧ D.M = absPoint ⁻¹' σ.M ∧
      IsSymmetric D.M 1 ∧ IsFramedPart D 1 (σ.graphInf ∩ GraphInf.halfSpace
        (EuclideanSpace ℝ (Fin (m + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) d l) := by
  obtain ⟨hF, hlin, hG⟩ := Test.halfGraph_halfFraming σ
  obtain ⟨D, F', hI, hM, hsym, hF', hlin', hG'⟩ :=
    Test.exists_double (σ := σ.toPBordSimplex) hlin hF (hG.symm ▸ hc)
  refine ⟨D, hI, hM, fun x hx p hp => ?_, ?_⟩
  · obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
    exact hsym x hx
  let φ : orthantBundle D.M 1 → halfBundle D.M := fun q =>
    ⟨q.1, q.2.1, q.2.2 0 (by simp)⟩
  refine ⟨fun q => TotalSpace.mk' _ PUnit.unit (F' (φ q)),
    (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin (m + 1)))).continuous_iff.2
      (continuous_const.prodMk (hF'.comp (continuous_subtype_val.subtype_mk _))),
    fun x hx h0 => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hlin' x hx (h0 0 (by simp))
    exact ⟨PUnit.unit, e, fun q hq => congrArg (TotalSpace.mk' _ PUnit.unit) (he (φ q) hq)⟩
  · rw [← hG, ← hG']
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      refine ⟨⟨q.1, q.2.1, fun p hp => ?_⟩, rfl⟩
      obtain rfl : p = 0 := Fin.ext (Nat.lt_one_iff.1 hp)
      exact q.2.2
    · rintro _ ⟨q, rfl⟩
      exact ⟨φ q, rfl⟩

/-- **The doubles of a tuple.**  The entries of a tuple of framed bordisms with free boundary and
exact collars are framed parts of pairwise disjoint symmetric doubles with its intervals, in a
common `ℝ^r`. -/
theorem exists_doubles {j : ℕ} (p : StableFrBdryTuple m d j k l)
    (hc : ∀ β, IsCollared p.1.1.1 (p.1.1.2 β)) :
    ∃ (r : ℕ) (D : Fin j → PBordSimplex (r + 1) (m + 1) d k l),
      Pairwise (Function.onFun Disjoint fun β => (D β).M) ∧
      ∀ β, (D β).I = p.1.1.1 ∧ IsSymmetric (D β).M 1 ∧ IsFramedPart (D β) 1 (p.1.1.2 β) := by
  obtain ⟨q, hqI, -, hG⟩ := p.1.2
  obtain ⟨⟨r, h⟩, hdisj⟩ := q.2
  choose σ hσI hσG using h
  choose τ hτI hτG using fun β => (σ β).exists_graphInf_eq (Nat.le_succ r)
  have hI : ∀ β, (τ β).I = p.1.1.1 := fun β => (hτI β).trans ((hσI β).trans hqI)
  have hGτ : ∀ β, p.1.1.2 β = (τ β).graphInf ∩ GraphInf.halfSpace
      (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) d l := fun β => by
    rw [hG β, hτG β, hσG β]
  choose D hDI hDM hsym hD using fun β => exists_double (τ β) (by
    rw [hI β, ← hGτ β]
    exact hc β)
  refine ⟨r, D, fun β β' hne => ?_,
    fun β => ⟨(hDI β).trans (hI β), hsym β, by rw [hGτ β]; exact hD β⟩⟩
  show Disjoint (D β).M (D β').M
  rw [hDM β, hDM β']
  refine Disjoint.preimage _ (Disjoint.of_image (f := Total.toInf) ?_)
  rw [← (τ β).image_graphInf, ← (τ β').image_graphInf, hτG, hτG, hσG, hσG]
  exact hdisj hne

end CobordismSingularities.Collar
