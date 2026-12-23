import Canon.Lemmas.CobordismLow.FramedDiffeo
import Mathlib.Topology.Connected.Clopen

/-!
# Pieces of framed surfaces

An open set which meets a framed surface in a closed set contains each connected part of the
surface that it meets, and the part of the surface in it is again a framed surface. A framed
diffeomorphism carrying such a piece to such a piece restricts to the pieces.

## Main results

* `CobordismLow.FramedSurface.mem_iff_of_isPreconnected`
* `CobordismLow.FramedSurface.IsFramedDiffeo.restrict`
* `CobordismLow.FramedSurface.restrict_eq_of_agreeOn`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

variable {S T : FramedSurface} {U V : Set SurfaceSpace} {K : Set (ℝ × ℝ)}
  {f g : SurfaceSpace → SurfaceSpace}

/-- A connected part of a surface lies in a piece or misses it. -/
theorem mem_iff_of_isPreconnected (hU : IsOpen U) (hcl : IsClosed (S.carrier ∩ U))
    {A : Set SurfaceSpace} (hA : IsPreconnected A) (hAS : A ⊆ S.carrier) {p q : SurfaceSpace}
    (hp : p ∈ A) (hq : q ∈ A) : p ∈ U ↔ q ∈ U := by
  suffices h : ∀ p ∈ A, ∀ q ∈ A, p ∈ U → q ∈ U from ⟨h p hp q hq, h q hq p hp⟩
  intro p hp q hq hpU
  by_contra hqU
  obtain ⟨x, hxA, hxU, hx⟩ := hA U (S.carrier ∩ U)ᶜ hU hcl.isOpen_compl
    (fun x _ ↦ (em (x ∈ U)).imp id fun h ↦ show x ∉ S.carrier ∩ U from fun h' ↦ h h'.2)
    ⟨p, hp, hpU⟩ ⟨q, hq, fun h ↦ hqU h.2⟩
  exact hx ⟨hAS hxA, hxU⟩

/-- The points of a piece of a surface. -/
theorem carrier_restrict (hU : IsOpen U) : (S.restrict hU).carrier = S.carrier ∩ U :=
  Set.ext fun _ ↦ mem_restrict hU

/-- The part of a surface in an open set is a surface that agrees with it there and has no other
points. -/
theorem restrict_eq_of_agreeOn (hU : IsOpen U) (h : AgreeOn U T S) (hT : T.carrier ⊆ U) :
    S.restrict hU = T := by
  refine ext_of_eqOn (Set.ext fun q ↦ ?_) fun q hq ↦ ?_
  · rw [mem_restrict]
    exact ⟨fun hq ↦ (h q hq.2).1.2 hq.1, fun hq ↦ ⟨(h q (hT hq)).1.1 hq, hT hq⟩⟩
  · have hq' := ((mem_restrict hU).1 hq).2
    rw [(agreeOn_restrict hU q hq').2, (h q hq').2]

/-- The differential along a piece of a surface is that along the surface. -/
theorem fderivWithin_restrict (hU : IsOpen U) {p : SurfaceSpace} (hp : p ∈ U)
    (φ : SurfaceSpace → SurfaceSpace) :
    fderivWithin ℝ φ (S.restrict hU).carrier p = fderivWithin ℝ φ S.carrier p :=
  fderivWithin_congr_set (eventuallyEq_set.2 ((agreeOn_restrict hU).eventually_mem_iff hU hp))

/-- The tangent frames of a surface at the points of a piece are those of the piece. -/
theorem isTangentFrame_restrict (hU : IsOpen U) {p : SurfaceSpace} (hp : p ∈ U)
    {v : Fin 2 → SurfaceSpace} (hv : IsTangentFrame S.carrier p v) :
    IsTangentFrame (S.restrict hU).carrier p v := by
  refine ⟨(mem_restrict hU).2 ⟨hv.1, hp⟩, hv.2.1, fun i ↦ ?_⟩
  rw [(agreeOn_restrict hU).tangentConeAt_eq hU hp]
  exact hv.2.2 i

/-- A framed diffeomorphism carrying a piece onto a piece restricts to them. -/
theorem IsFramedDiffeo.restrict (h : IsFramedDiffeo K S T f g) (hU : IsOpen U) (hV : IsOpen V)
    (hf : ∀ p ∈ S.carrier, f p ∈ V ↔ p ∈ U) :
    IsFramedDiffeo K (S.restrict hU) (T.restrict hV) f g := by
  obtain ⟨⟨hmf, hmg, hinv⟩, ⟨hfd, hgd⟩, ⟨hfix, hgfix⟩, H, ⟨hHc, hHd, hHt, hHo⟩, hH0, hH1⟩ := h
  have hg : ∀ p ∈ T.carrier, g p ∈ U ↔ p ∈ V := fun p hp ↦ by
    rw [← hf _ (hmg hp), hinv.2 hp]
  have hsub : ∀ {R : FramedSurface} {W : Set SurfaceSpace} (hW : IsOpen W),
      (R.restrict hW).carrier ⊆ R.carrier := fun hW q hq ↦ ((mem_restrict hW).1 hq).1
  refine ⟨⟨fun p hp ↦ ?_, fun p hp ↦ ?_, hinv.mono (hsub hU) (hsub hV)⟩,
    ⟨hfd.mono (hsub hU), hgd.mono (hsub hV)⟩,
    ⟨fun p hp ↦ hfix p (hsub hU hp), fun p hp ↦ hgfix p (hsub hV hp)⟩, H,
    ⟨hHc.mono (prod_mono_right (hsub hV)), fun τ ↦ (hHd τ).mono (hsub hV),
      fun τ p hp ↦ isTangentFrame_restrict hV ((mem_restrict hV).1 hp).2 (hHt τ p (hsub hV hp)),
      fun τ p hp hpK ↦ (hHo τ p (hsub hV hp) hpK).trans
        (agreeOn_restrict hV p ((mem_restrict hV).1 hp).2).2.symm⟩,
    fun p hp ↦ ?_, fun p hp ↦ (hH1 p (hsub hV hp)).trans
      (agreeOn_restrict hV p ((mem_restrict hV).1 hp).2).2.symm⟩
  · rw [mem_restrict] at hp ⊢
    exact ⟨hmf hp.1, (hf p hp.1).2 hp.2⟩
  · rw [mem_restrict] at hp ⊢
    exact ⟨hmg hp.1, (hg p hp.1).2 hp.2⟩
  · obtain ⟨hpT, hpV⟩ := (mem_restrict hV).1 hp
    have hgU : g p ∈ U := (hg p hpT).2 hpV
    rw [hH0 p hpT]
    funext i
    rw [pushFrame, pushFrame, fderivWithin_restrict hU hgU, (agreeOn_restrict hU (g p) hgU).2]

end FramedSurface

end CobordismLow
