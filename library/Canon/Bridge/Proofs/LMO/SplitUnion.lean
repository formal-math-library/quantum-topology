/-
The elements `Ω_n` of a split union of framed links.
-/
import Canon.Bridge.Proofs.Knot.JoinBelow
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.SplitUnion.Links
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaUnion
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaUnique
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlowUpHeights
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.LinkingMatrix
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.RealForm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideCongruence

/-!
# `Ω_n` of a split union

Two framed links on the two sides of a vertical plane are, up to isotopy, one below the other, so
the class `[ι_n Ž]` of their union is the product of theirs.  The indices of inertia add up, so
`Ω_n` is multiplicative as well.

## Main results

* `Canon.SpatialFramedLink.IsSplitUnion.isIotaValue`
* `Canon.SpatialFramedLink.IsSplitUnion.isOmega`
-/

noncomputable section

open scoped ContDiff
open Function Set Matrix

namespace Canon.SpatialFramedLink

namespace IsSplitUnion

open FiniteType FiniteType.LMO

variable {n : ℕ} {A B L : SpatialFramedLink} {x y : TruncatedTrivalentAlgebra ℂ n}

/-- The class `[ι_n Ž]` of a split union is the product of those of its parts. -/
theorem isIotaValue (h : A.IsSplitUnion B L) (hA : IsIotaValue n A x) (hB : IsIotaValue n B y) :
    IsIotaValue n L (x * y) := by
  obtain ⟨A', B', hap, hA', hB', hneg, hpos, hL⟩ := h
  obtain ⟨G₁, J₁, hG₁, hJ₁, rfl⟩ := hA.of_isIsotopic hA'
  obtain ⟨G₂, hG₂, hM₂⟩ := B'.exists_isIsotopic_isMorse
  obtain ⟨c, hapG, hiso, hlow⟩ :=
    exists_isIsotopic_join_below_of_sides hap hneg hpos hG₁.symm hG₂.symm
  obtain ⟨J₂, hJ₂⟩ := (G₂.moved one_ne_zero c).exists_isModifiedKontsevichIntegral
    (isMorse_moved hM₂ c)
  have hv : IsIotaValue n B' (iotaSeries n J₂) :=
    ⟨_, J₂, (isIsotopic_moved G₂ c).symm.trans hG₂, hJ₂, rfl⟩
  rw [(hB.of_isIsotopic hB').unique hv]
  refine IsIotaValue.of_isIsotopic ⟨_, _, hiso.symm, hJ₁.union
    (e := finSumFinEquiv) ?_ (join_framing_left hapG) (join_framing_right hapG) hJ₂,
      iotaSeries_unionSeries _ J₁ J₂⟩ hL.symm
  exact ⟨join_curve_left hapG, join_curve_right hapG, fun p q => hlow p.1 q.1 p.2 q.2⟩

/-- The indices of inertia of a split union are sums. -/
theorem sigma_eq (h : A.IsSplitUnion B L) :
    L.sigmaPos = A.sigmaPos + B.sigmaPos ∧ L.sigmaNeg = A.sigmaNeg + B.sigmaNeg := by
  obtain ⟨A', B', hap, hA, hB, hneg, hpos, hL⟩ := h
  obtain ⟨hAp, hAm⟩ := hA.isIsotopicUnoriented.inertia_eq
  obtain ⟨hBp, hBm⟩ := hB.isIsotopicUnoriented.inertia_eq
  obtain ⟨hLp, hLm⟩ := hL.isIsotopicUnoriented.inertia_eq
  have he := (MatrixCongruent.of_equiv (A'.join B' hap).linkingMatrix
    (joinEquiv hap)).equivalent_realForm
  rw [linkingMatrix_join hap hneg hpos] at he
  obtain ⟨hp, hm⟩ := IntegralForm.sigPos_fromBlocks A'.linkingMatrix B'.linkingMatrix
  simp only [sigmaPos, sigmaNeg] at *
  rw [← hLp, ← hLm, ← he.sigPos_eq, ← he.sigNeg_eq, hp, hm, hAp, hAm, hBp, hBm]
  exact ⟨rfl, rfl⟩

/-- The element `Ω_n` of a split union is the product of those of its parts. -/
theorem isOmega (h : A.IsSplitUnion B L) (hA : IsOmega n A x) (hB : IsOmega n B y) :
    IsOmega n L (x * y) := by
  obtain ⟨a, b, v, ha, hb, hv, rfl⟩ := hA
  obtain ⟨a', b', w, ha', hb', hw, rfl⟩ := hB
  obtain rfl := Units.ext (ha'.unique ha)
  obtain rfl := Units.ext (hb'.unique hb)
  refine ⟨_, _, v * w, ha, hb, h.isIotaValue hv hw, ?_⟩
  obtain ⟨hp, hm⟩ := h.sigma_eq
  simp only [hp, hm, pow_add, Units.val_mul]
  ring

end IsSplitUnion

end Canon.SpatialFramedLink

end
