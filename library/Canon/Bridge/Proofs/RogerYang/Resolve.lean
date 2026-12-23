/-
Links with simple ends are combinations of crossingless links with simple ends.
-/
import Canon.Bridge.Proofs.RogerYang.Crossingless
import Canon.Lemmas.Skein.RogerYang.Transfer.Diffeo
import Canon.Lemmas.Skein.RogerYang.Transfer.Lift

/-!
# Resolving the crossings of a link with simple ends

A link with at most one end at every puncture is isotopic to a tangle over the surface with discs
removed, with one end at most over each marked point, so its class is a combination of classes of
crossingless links with the same property.  The surface may live in any universe: a compact one
has a diffeomorphic copy in the lowest.

## Main results

* `Skein.RogerYang.Span.mk_linkOf_mem_span_crossinglessSet`: the resolution.
* `Skein.RogerYang.Span.simpleEndsSet_subset_span_crossinglessSet`: in the form used for
  spanning.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

universe v

namespace Skein.RogerYang.Span

open Straighten

section Small

variable {Sbar : Type} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar] {S : Type*} [TopologicalSpace S]
  {ι : S → Sbar} (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
  (u : ↥(range ι)ᶜ → Rˣ)

omit [TopologicalSpace S] in
/-- Resolution in the lowest universe. -/
theorem mk_linkOf_mem_span_crossinglessSet_small (hV : ((range ι)ᶜ).Finite) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range ι)ᶜ c a) (ha : HasSimpleEnds a) :
    SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (crossinglessSet ι o R s u) := by
  obtain ⟨H⟩ := Holes.nonempty hV
  obtain ⟨c', a', h', hmk, hend⟩ := H.exists_push_eq h
  rw [← mk_eq_of_linkClass_eq hmk]
  refine mk_push_mem_span_crossinglessSet H o R s u _
    ((h'.injective_ends_iff fun _ hx => H.marks_subset_boundary hx).1 fun q q' e => ha ?_)
  show endPoint (a q.1) q.2 = endPoint (a q'.1) q'.2
  have he : ∀ b : Bool, Straighten.endFlip b ((0 : ℝ), (0 : ℝ)) = (Canon.MarkedSurface.endParam b, 0) :=
    fun b => by cases b <;> simp [Straighten.endFlip, Canon.MarkedSurface.endParam]
  rw [← hend, ← hend, he, he]
  exact congrArg Subtype.val e

end Small

variable {Sbar : Type v} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] [CompactSpace Sbar] {S : Type*} [TopologicalSpace S]
  {ι : S → Sbar} (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ)
  (u : ↥(range ι)ᶜ → Rˣ)

omit [TopologicalSpace S] in
/-- **Resolution of the crossings**: the class of a link with at most one end at every puncture is
a combination of classes of crossingless links with that property. -/
theorem mk_linkOf_mem_span_crossinglessSet (hV : ((range ι)ᶜ).Finite) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range ι)ᶜ c a) (ha : HasSimpleEnds a) :
    SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (crossinglessSet ι o R s u) := by
  obtain ⟨S', _, _, _, _, _, ⟨e⟩⟩ := Manifold.exists_diffeomorph_small Sbar
  let ι' : e ⁻¹' range ι → S' := Subtype.val
  have hι : (range ι')ᶜ = e ⁻¹' (range ι)ᶜ := by
    rw [Subtype.range_coe]
    rfl
  obtain ⟨w, hw⟩ : ∃ w : ↥(range ι')ᶜ → Rˣ,
      ∀ (x : S') (hx : x ∈ (range ι')ᶜ) (hx' : x ∈ e ⁻¹' (range ι)ᶜ),
        w ⟨x, hx⟩ = pullVariables e R u ⟨x, hx'⟩ :=
    ⟨fun x => pullVariables e R u ⟨x.1, hι.subset x.2⟩, fun _ _ _ => rfl⟩
  have key : ∀ (V' : Set S') (hV' : V' = e ⁻¹' (range ι)ᶜ) (u' : ↥V' → Rˣ),
      (∀ x (hx : x ∈ V'), u' ⟨x, hx⟩ = pullVariables e R u ⟨x, hV'.subset hx⟩) →
      ∀ {c' : Fin n → ℝ × ℝ → S' × ℝ} {a' : Fin m → ℝ × ℝ → S' × ℝ} (h' : IsLinkParam V' c' a'),
        (fun i => Prod.map e id ∘ c' i) = c → (fun j => Prod.map e id ∘ a' j) = a →
        SkeinModule.mk (pullOrientation e o) R s u' (linkOf h') ∈ Submodule.span R
          {x | ∃ (L : Link V') (n m : ℕ) (c : Fin n → ℝ × ℝ → S' × ℝ)
            (a : Fin m → ℝ × ℝ → S' × ℝ), L.IsCrossingless c a ∧ HasSimpleEnds a ∧
              x = SkeinModule.mk (pullOrientation e o) R s u' L} →
        SkeinModule.mk o R s u (linkOf h) ∈ Submodule.span R (crossinglessSet ι o R s u) := by
    rintro V' rfl u' hu c' a' h' rfl rfl hmem
    obtain rfl : u' = pullVariables e R u := funext fun x => hu x.1 x.2
    have := Submodule.mem_map_of_mem (f := skeinMapDiffeo e o R s u) hmem
    rw [skeinMapDiffeo_mk, Submodule.map_span] at this
    have hL : (linkOf h').mapDiffeo e = linkOf h := Subtype.ext (by
      show Prod.map e id '' bandSystemSet c' a' = _
      rw [← TangleStack.bandSystemSet_comp]
      rfl)
    rw [hL] at this
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨L, n', m', c'', a'', hc, ha', rfl⟩, rfl⟩
    exact ⟨L.mapDiffeo e, n', m', _, _, isCrossingless_mapDiffeo e hc,
      fun q q' hq => ha' (e.injective hq), skeinMapDiffeo_mk e o R s u L⟩
  have hfin : ((range ι')ᶜ).Finite := hι ▸ hV.preimage e.injective.injOn
  have h' : IsLinkParam (range ι')ᶜ (fun i => Prod.map e.symm id ∘ c i)
      (fun j => Prod.map e.symm id ∘ a j) := hι.symm ▸ h.mapDiffeo_symm e
  have hcomp : ∀ f : ℝ × ℝ → Sbar × ℝ, Prod.map e id ∘ Prod.map e.symm id ∘ f = f := fun f =>
    funext fun p => Prod.ext (e.apply_symm_apply (f p).1) rfl
  exact key _ hι w (fun x hx => hw x hx _) h' (funext fun i => hcomp _) (funext fun j => hcomp _)
    (mk_linkOf_mem_span_crossinglessSet_small (ι := ι') (pullOrientation e o) R s w hfin h'
      fun q q' hq => ha (e.symm.injective hq))

omit [TopologicalSpace S] in
/-- The classes of straight links with simple ends are combinations of classes of crossingless
links with simple ends. -/
theorem simpleEndsSet_subset_span_crossinglessSet (hV : ((range ι)ᶜ).Finite)
    (χ : Sbar → OpenPartialHomeomorph Sbar ℂ) :
    simpleEndsSet o R s u χ ⊆ Submodule.span R (crossinglessSet ι o R s u) := by
  rintro _ ⟨n, m, c, a, h, -, ha, rfl⟩
  exact mk_linkOf_mem_span_crossinglessSet o R s u hV h ha

end Skein.RogerYang.Span
