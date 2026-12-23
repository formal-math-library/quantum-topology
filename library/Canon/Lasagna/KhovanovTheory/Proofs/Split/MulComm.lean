/-
A half turn exchanges the factors of the product of separated links.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SplitMul
import Canon.Lasagna.KhovanovTheory.Proofs.Split.TurnUnion

/-!
# The product and half turns

A half turn about the axis of projection exchanges the factors of the product of separated links
with the Koszul sign: read in a pair of charts and in their half turns it is the identity, and the
product along a union of records is the product along the exchanged union up to that sign.

## Main results

* `Lasagna.GlTwo.SidePair.exists_map_mul_turn`, `Lasagna.GlTwo.map_splitMul_turn`.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Lasagna.GlTwo

variable (so : StateOrders) (k : Type) [Field k] [Module.Flat ℤ k] {L K L' K' : SpaceLink}
  {θ : ℝ → ℝ}

omit [Module.Flat ℤ k] in
/-- A cobordism read as the identity between charts of one record keeps the classes. -/
theorem chartEquiv_map_of_value_eq_id {c : Chart L} {G : Knot.Frame c.record.diagram.toCode}
    {hG : c.record.diagram.IsPlaneRecord G} {T : Knot.LinkCobordism L'.2 G.link} {hT : T.IsTrack}
    {S : Knot.LinkCobordism L.2 L'.2} {r : ℤ}
    (hv : c.value so ⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ S r = LinearMap.id)
    (x : (khovanovSpace so k).space L r) :
    chartEquiv so k ⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ r ((khovanovSpace so k).map S r x) =
      chartEquiv so k c r x :=
  (chartEquiv_map so k c ⟨⟨c.record.diagram, G, hG⟩, T, hT⟩ S r x).trans
    (LinearMap.congr_fun ((congrArg (fun f : khTotal so c.record.diagram r →ₗ[ℤ]
      khTotal so c.record.diagram r => f.baseChange k) hv).trans LinearMap.baseChange_id) _)

/-- **A half turn exchanges the factors with the Koszul sign**, read in a pair of charts and in a
pair of charts of the turned links. -/
theorem SidePair.exists_map_mul_turn {h : IsSeparated L K} {h' : IsSeparated K' L'} {c : ℝ}
    (P : SidePair L K h c) {SL : Knot.LinkCobordism L.2 L'.2} {SK : Knot.LinkCobordism K.2 K'.2}
    {S : Knot.LinkCobordism (L.join K h).2 (K'.join L' h').2}
    (hSL : IsTurnTrack Real.pi θ SL) (hSK : IsTurnTrack Real.pi θ SK)
    (hS : IsTurnTrack Real.pi θ S) {a b n : ℤ} (hab : a + b = n) (hba : b + a = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    ∃ P' : SidePair K' L' h' (-c),
      (khovanovSpace so k).map S n (P.mul so k hab x y) =
        ((-1 : k) ^ (a * b)) • P'.mul so k hba ((khovanovSpace so k).map SK b y)
          ((khovanovSpace so k).map SL a x) := by
  obtain ⟨C, hC, D, hD, T, hT, hDs, hCs, hTu, hvL, hvK, hv⟩ :=
    Chart.exists_turned_union so hSL hSK hS P.left P.right P.left_lt P.right_gt P.union
      P.isLeftOf P.chart.isTrack' P.isUnion.1
  let P' : SidePair K' L' h' (-c) :=
    ⟨⟨_, D, hD⟩, ⟨_, C, hC⟩, hDs, hCs, P.diagram, P.union.swap, P.isLeftOf.turned, T, hTu⟩
  have eL := chartEquiv_map_of_value_eq_id so k (c := P.left)
    (G := (P.left.record.turned Real.pi).frame) (hG := (P.left.record.turned Real.pi).shows')
    (hvL a) x
  have eK := chartEquiv_map_of_value_eq_id so k (c := P.right)
    (G := (P.right.record.turned Real.pi).frame) (hG := (P.right.record.turned Real.pi).shows')
    (hvK b) y
  refine ⟨P', ?_⟩
  refine (chartEquiv so k P'.chart n).injective ?_
  rw [map_smul, SidePair.chartEquiv_mul]
  refine (chartEquiv_map_of_value_eq_id so k (c := P.chart) (hv n) _).trans ?_
  rw [SidePair.chartEquiv_mul, ← eL, ← eK, ← Int.cast_negOnePow]
  dsimp only [P', DrawnRecord.turned]
  exact khProduct_swap so k P.union a b n hab hba _ _

/-- **A half turn exchanges the factors with the Koszul sign.** -/
theorem map_splitMul_turn (h : IsSeparated L K) (h' : IsSeparated K' L')
    {SL : Knot.LinkCobordism L.2 L'.2} {SK : Knot.LinkCobordism K.2 K'.2}
    {S : Knot.LinkCobordism (L.join K h).2 (K'.join L' h').2}
    (hSL : IsTurnTrack Real.pi θ SL) (hSK : IsTurnTrack Real.pi θ SK)
    (hS : IsTurnTrack Real.pi θ S) {a b n : ℤ} (hab : a + b = n) (hba : b + a = n)
    (x : (khovanovSpace so k).space L a) (y : (khovanovSpace so k).space K b) :
    (khovanovSpace so k).map S n (splitMul so k h hab x y) =
      ((-1 : k) ^ (a * b)) • splitMul so k h' hba ((khovanovSpace so k).map SK b y)
        ((khovanovSpace so k).map SL a x) := by
  obtain ⟨c, hL, hK⟩ := id h
  obtain ⟨P⟩ := SidePair.exists_of_lt (h := h) hL hK
  obtain ⟨P', e⟩ := P.exists_map_mul_turn so k (h' := h') hSL hSK hS hab hba x y
  rw [splitMul_eq so k P, splitMul_eq so k P', e]

end Lasagna.GlTwo

end
