/-
Tangles of a gluing which stay in one of the two parts.
-/
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Skein.Relative.LiftedLink
import Canon.Lemmas.WRT.PointStateSpace.Cables

/-!
# Tangles in the parts of a gluing

A tangle of a gluing which ends at the near end and stays off the second part is a tangle of the
first part, and one which ends at the far end and stays off the first part is one of the second.

## Main results

* `GilmerMasbaum.isTangle_preimage_inCollar`: the first part.
* `GilmerMasbaum.isTangle_preimage_outCollar`: the second part.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open BordismB Manifold

namespace GilmerMasbaum

variable {S : ExtendedSurface} (P : WRT.BandedPoints S) {X Y : Type} [TopologicalSpace X]
  [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [IsManifold (𝓡∂ (2 + 1)) ∞ Y]

/-- A tangle which lies in an open set covered by an embedded part, agreeing with it in the
collar, is a tangle of that part. -/
theorem isTangle_preimage_of_part {cX : EuclideanHalfSpace 1 × S.surface.carrier → X}
    (hcX : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ cX)
    (hcX' : Skein.IsCollarMap (𝓡∂ (2 + 1)) (𝓡 2) cX)
    {cY : EuclideanHalfSpace 1 × S.surface.carrier → Y} {i : X → Y} {K : Set Y} {L : Set Y}
    (hi : Injective i) (hK : IsOpen K) (hKi : K ⊆ range i)
    (hloc : ∀ w, i w ∈ K → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i w)
    (hc : ∃ ε : ℝ, 0 < ε ∧ ∀ q, halfLineCoord q.1 < ε → i (cX q) = cY q)
    (hL : P.IsTangle cY L) (hLK : L ⊆ K) : P.IsTangle cX (i ⁻¹' L) := by
  obtain ⟨ε, hε, hc⟩ := hc
  obtain ⟨⟨-, n, m, b, a, hp, rfl⟩, ε', hε', hprod⟩ := hL
  obtain ⟨b', a', hp', hset, -⟩ := hp.exists_lift (ξ := fun j t => cX (halfLineMk 0, P.cable j t))
    hi hK hKi hloc hLK fun j t _ => hc _ (by simpa using hε)
  refine .of_isRelLink hcX hcX' ⟨n, m, b', a', hp', hset.symm⟩ (lt_min hε hε') fun q hq => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hq
  rw [mem_preimage, hc q h1]
  exact hprod q h2

variable {T : ExtendedSurface} {D : BordismB S.surface T.surface}
  {C : BordismB T.surface S.surface} {Z : BordismB S.surface S.surface}
  {i₁ : D.carrier → Z.carrier} {i₂ : C.carrier → Z.carrier}

/-- **A tangle of the near end on the side of the first part** is a tangle of that part. -/
theorem isTangle_preimage_inCollar (h : IsGluing D C Z i₁ i₂) {L : Set Z.carrier}
    (hL : P.IsTangle Z.inCollar L) (hside : ∀ z ∈ L, z ∉ range i₂) :
    P.IsTangle D.inCollar (i₁ ⁻¹' L) := by
  refine isTangle_preimage_of_part P D.isLocalDiffeomorph_inCollar D.isCollarMap_inCollar
    (K := (range i₂)ᶜ) h.injective_left
    (isCompact_range h.continuous_right).isClosed.isOpen_compl
    (fun z hz => ((h.range_union.ge (mem_univ z)).resolve_right hz)) (fun w hw => ?_)
    h.exists_inCollar hL hside
  refine h.isLocalDiffeomorphAt_left w fun hs => hw ?_
  obtain ⟨y, rfl⟩ := (IsGluing.mem_outSeam_iff D w).1 hs
  exact ⟨C.inCollar (halfLineMk 0, y), ((h.eq_iff _ _).2 ⟨y, rfl, rfl⟩).symm⟩

/-- **A tangle of the far end on the side of the second part** is a tangle of that part. -/
theorem isTangle_preimage_outCollar (h : IsGluing D C Z i₁ i₂) {L : Set Z.carrier}
    (hL : P.IsTangle Z.outCollar L) (hside : ∀ z ∈ L, z ∉ range i₁) :
    P.IsTangle C.outCollar (i₂ ⁻¹' L) := by
  refine isTangle_preimage_of_part P C.isLocalDiffeomorph_outCollar C.isCollarMap_outCollar
    (K := (range i₁)ᶜ) h.injective_right
    (isCompact_range h.continuous_left).isClosed.isOpen_compl
    (fun z hz => ((h.range_union.ge (mem_univ z)).resolve_left hz)) (fun w hw => ?_)
    h.exists_outCollar hL hside
  refine h.isLocalDiffeomorphAt_right w fun hs => hw ?_
  obtain ⟨y, rfl⟩ := (IsGluing.mem_inSeam_iff C w).1 hs
  exact ⟨D.outCollar (halfLineMk 0, y), (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩

end GilmerMasbaum

end
