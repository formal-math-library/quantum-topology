/-
The Hirzebruch defect satisfies the exchange rule.
-/
import Canon.Lemmas.Bordism.P1.EmptySeam
import Canon.Lemmas.Bordism.P1.ExchangeSignature
import Canon.Lemmas.Bordism.P1.Proofs.ClosedDefect
import Canon.Lemmas.Bordism.P1.Proofs.ExchangeDefect
import Canon.Lemmas.Bordism.P1.SmoothExchange
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ThreeBound
import Canon.Lemmas.Manifold.HalfSpaceEmbedding
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# The exchange rule for the Hirzebruch defect

Closed three-manifolds with p₁-structure are cut along a surface, and the pieces are glued again in
the four possible ways.  The Hirzebruch defects of the results change like the weights of Walker.
So minus a third of the defect is an invariant that satisfies the exchange rule.

## Main results

* `BordismB.exists_bounding`: every closed three-manifold over the half-space bounds.
* `BordismB.P1Cobordism.isExchangeInvariant_defect`: the exchange rule.
-/

open scoped Manifold ContDiff
open Set Function Module Manifold
open BordismB.SignatureQuadric (contMDiffOn_modelProd contMDiff_modelFst contMDiff_modelSnd)

noncomputable section

namespace BordismB

/-- A bounding manifold of a three-manifold has a signature. -/
theorem Bounding.exists_isSignature {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E = 3) {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {o : Manifold.Orientation I P} (W : Bounding I P o) :
    ∃ s : ℤ, IsSignature 1 W.orientation s := by
  obtain ⟨w, hw⟩ := W.exists_isFundamentalCycle
  revert w
  rw [show finrank ℝ E + 1 = 2 * 1 + 2 * 1 by rw [hE]]
  exact fun w hw => exists_isSignature_of_isFundamentalCycle hw

/-- **Every closed three-manifold over the half-space bounds.** -/
theorem exists_bounding {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanHalfSpace 3) P] [IsManifold (𝓡∂ 3) ∞ P] [BoundarylessManifold (𝓡∂ 3) P]
    (o : Manifold.Orientation (𝓡∂ 3) P) : Nonempty (Bounding (𝓡∂ 3) P o) := by
  obtain ⟨M, _, _, _, q, Φ, hΦ⟩ := exists_euclidean_oriented (𝓡∂ 3) finrank_euclideanSpace_fin P o
  have : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace M := Φ.toHomeomorph.compactSpace
  obtain ⟨W, hW⟩ := ({ carrier := M, orientation := q } :
    ClosedOrientedManifold 3).exists_componentwise_bounding
  obtain ⟨W', -⟩ := exists_componentwise_of_diffeomorph
    (ψ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod (EuclideanHalfSpace.expChart 3))
    (contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      ((contMDiffOn_expChart 3 ∞).comp contMDiff_modelSnd.contMDiffOn fun _ _ => trivial))
    (contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      ((contMDiffOn_expChart_symm 3 ∞).comp contMDiff_modelSnd.contMDiffOn fun _ hx => hx.2))
    (fun _ => ⟨trivial, trivial⟩) Φ hΦ W hW
  exact ⟨W'⟩

namespace P1Cobordism

section Families

variable {ι κ : Type*} [Finite ι] [Finite κ] {S : P1Surface} [Nonempty S.manifold.carrier]
  {M : ι → P1Surface} {N : κ → P1Surface} [∀ i, IsEmpty (M i).manifold.carrier]
  [∀ j, IsEmpty (N j).manifold.carrier] {X : ∀ i, P1Cobordism (M i) S}
  {Y : ∀ j, P1Cobordism S (N j)} {C : ∀ i j, P1Cobordism (M i) (N j)}
  {L₀ : ∀ i, (M i).manifold.Lagr} {L : S.manifold.Lagr} {L₁ : ∀ j, (N j).manifold.Lagr}
  {n : ι → κ → ℤ}

/-- **The exchange rule for the Hirzebruch defect**, for the gluings of two families of pieces. -/
theorem defect_exchange (h : ∀ i j, (X i).Glues (Y j) (C i j) (L₀ i) L (L₁ j) (n i j)) (i i' : ι)
    (j j' : κ) :
    (C i j).defect + (C i' j').defect - (C i j').defect - (C i' j).defect =
      -(3 * ((n i j + n i' j' - n i j' - n i' j : ℤ) : ℝ)) := by
  borelize BoundingModel
  choose u f h he using h
  obtain ⟨γ, α, β, δ, hβ, hδ⟩ := exists_smooth_gluings h
  choose hδh hδs hu hf using hδ
  let W i j := (exists_bounding (C i j).bordism.orientation).some
  choose a ha using fun i j => (W i j).exists_isSignature finrank_euclideanSpace_fin
  choose m hm using fun i j => exists_forall_isAdapted (W i j) (hδs i j) 1
  obtain ⟨k, hk⟩ := (finite_range fun p : ι × κ => m p.1 p.2).bddAbove
  choose D hD using fun i j => hm i j k (hk ⟨(i, j), rfl⟩)
  obtain ⟨P, v, v', hP⟩ := BordismB.exists_isGluing (X i).bordism (X i').bordism.reverse
  obtain ⟨Z, hZ, h3⟩ := exists_fillings_three_mul_sub_eq (fun i j => (h i j).1) hβ hu hf one_pos hD
    hP
  choose l l' hZ using hZ
  choose z hz using fun j => (Z j).exists_isSignature finrank_euclideanSpace_fin
  have h4 := h3 j j' _ _ (hz j) (hz j')
  have h5 : n i j + n i' j' - n i j' - n i' j = _ := ExtendedBordismB.weight_exchange (he i j)
    (he i j') (he i' j) (he i' j') (hZ j) (hZ j') (ha i j) (ha i' j).neg_orientation (hz j)
    (ha i j') (ha i' j').neg_orientation (hz j')
  have h6 : ∀ i j, (C i j).defect = _ := fun i j =>
    hirzebruchDefect_eq_of_isAdapted (hδh i j) one_pos (hD i j) (ha i j)
  rw [h5, h6, h6, h6, h6]
  push_cast
  linarith

end Families

/-- **Minus a third of the Hirzebruch defect satisfies the exchange rule.** -/
theorem isExchangeInvariant_defect :
    IsExchangeInvariant fun {M N : P1Surface} (X : P1Cobordism M N) => -(X.defect / 3) where
  congr h := by rw [defect_eq_of_equiv h]
  relabelIn _ _ _ := rfl
  relabelOut _ _ _ := rfl
  sum W W' := by
    rw [defect_sum]
    ring
  exchange {S M M' N N'} _ _ _ _ {A A' Y Y' X₁₁ X₁₂ X₂₁ X₂₂ L₀ L₀' L L₁ L₁' n₁₁ n₁₂ n₂₁ n₂₂}
      h₁₁ h₁₂ h₂₁ h₂₂ := by
    rcases isEmpty_or_nonempty S.manifold.carrier
    · exact exchange_of_isEmpty
        (F := fun {M N : P1Surface} (X : P1Cobordism M N) => -(X.defect / 3))
        (fun h => by rw [defect_eq_of_equiv h]) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun W W' => by rw [defect_sum]; ring) h₁₁ h₁₂ h₂₁ h₂₂
    · have : ∀ b : Bool, IsEmpty (cond b M' M).manifold.carrier := by
        rintro (_ | _) <;> assumption
      have : ∀ b : Bool, IsEmpty (cond b N' N).manifold.carrier := by
        rintro (_ | _) <;> assumption
      have h : X₁₁.defect + X₂₂.defect - X₁₂.defect - X₂₁.defect =
          -(3 * ((n₁₁ + n₂₂ - n₁₂ - n₂₁ : ℤ) : ℝ)) := defect_exchange
        (M := fun b => cond b M' M) (N := fun b => cond b N' N)
        (X := fun | false => A | true => A') (Y := fun | false => Y | true => Y')
        (C := fun | false, false => X₁₁ | false, true => X₁₂ | true, false => X₂₁
                  | true, true => X₂₂)
        (L₀ := fun | false => L₀ | true => L₀') (L₁ := fun | false => L₁ | true => L₁')
        (n := fun | false, false => n₁₁ | false, true => n₁₂ | true, false => n₂₁
                  | true, true => n₂₂)
        (by rintro (_ | _) (_ | _) <;> assumption) false true false true
      push_cast at h
      linarith

end P1Cobordism

end BordismB

end
