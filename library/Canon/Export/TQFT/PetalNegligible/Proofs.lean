/-
Negligible morphisms give zero vectors of petals: proof.
-/
import Canon.Bridge.Proofs.Export.Skein.BoxInsertionBelow
import Canon.Bridge.Proofs.Export.TQFT.StandardColourNull
import Canon.Export.TQFT.PetalNegligible.Statements

/-!
# Negligible Temperley–Lieb morphisms closed by petals: proof

* `Export.petal_vector_comp_negligible_eq_zero_proved`: the theorem.
-/

open scoped Manifold ContDiff

noncomputable section

-- elaborate the theorem to the term of its statement
attribute [local instance 2000] chartedSpaceSelf

namespace Export

universe u

-- the imports bring a second charted structure on spaces; the statement uses the model's own
attribute [local instance 10000] chartedSpaceSelf IsManifold.instOfNatWithTopENat_1
  ContMDiffAdd.toIsManifold

/-- Negligible morphisms give zero state vectors.

Route: threadings of `S_{r-1}` on bands of the handlebody pair to zero with every link outside
(`Export.threadFamily_mem_radical_of_orderOf`), and a linear map that kills them kills a
morphism followed by a negligible endomorphism inserted in a box
(`Export.linearCombination_boxInsertion_eq_zero`). -/
theorem petal_vector_comp_negligible_eq_zero_proved {K : Type u} [Field K] {A : Kˣ} {δ : K}
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) {r : ℕ} (hr : 2 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0) {g N : ℕ}
    {o : Manifold.Orientation (𝓡 3) (standardHandlebodies [g])}
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) Subtype.val)
    {φ : EuclideanSpace ℝ (Fin 3) → standardHandlebodies [g]} {y : Fin N → ℝ}
    {L : TemperleyLiebB.Diagram 0 N → Skein.FramedLink (𝓡 3) (standardHandlebodies [g])}
    (hL : IsBoxInsertion o φ (Fin.elim0 : Fin 0 → ℝ) y L)
    (x : TemperleyLiebB.Diagram 0 N →₀ K) {z : TemperleyLiebB.TL K δ N}
    (hz : TemperleyLiebB.IsNegligible K δ (a := N) (b := N) z) :
    Finsupp.linearCombination K (fun D => StandardStateSpace.ofLink K A (L D))
        (TemperleyLiebB.compose δ x ((TemperleyLiebB.TL.basis K δ N).repr z)) = 0 := by
  obtain rfl : o = standardHandlebodiesOrientation [g] :=
    Manifold.Orientation.eq_restrictOpens_of_preserves ho
  refine linearCombination_boxInsertion_eq_zero (V := StandardStateSpace [g] K A)
    finrank_euclideanSpace_fin hδA hδ hr hA hrK
    (Submodule.mkQ (StandardStateSpace.radical [g] K A)) (fun n b hb P i hP => ?_) x ?_ hL
  · exact (Submodule.Quotient.mk_eq_zero _).2
      (threadFamily_mem_radical_of_orderOf hr hA hrK hb P i hP)
  · exact hz

end Export

end
