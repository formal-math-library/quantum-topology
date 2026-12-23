/-
Comparisons of adapted drawings of one slice are tangle maps.
-/
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Drawings
import Canon.FoamCategories.Ball.Proofs.LocalComparisons.Soundness
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Existence

/-!
# Comparisons inside a disc

Let two drawings of a link be joined by a chain of moves inside a disc whose map of points puts
every free point on the free arc on which the two charts put it.  The traces of the chain follow
the free arcs as those of the comparison do, so the tangle map of the chain has the class of the
comparison, and with it the power of degree zero.

A drawing whose crossings in the disc have ends on the rim is compared inside the disc with one
that has fewer such ends, provided rim steps do this.  So it is compared with a drawing that has
none, which has the same chart, and between such drawings there are chains.

## Main results

* `FloerLinks.LocalMaps.isLocallyCompared_of_innerChain`: a chain gives the comparison.
* `FloerLinks.LocalMaps.exists_inner_drawing`: a drawing with all crossings in the interior.
* `FloerLinks.LocalMaps.hasLocalComparisons_of_rimSteps`: local comparisons from rim steps.
-/

noncomputable section

open Set GlFoam FoamCat FloerLinks.TraceMatching
open scoped Manifold

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The comparison of two drawings of a link is the class of a tangle map in the set. -/
def IsLocallyCompared (N : ℕ) (U : Set (ℝ × ℝ)) (m : ℕ) {L : Canon.Link} (A B : Drawn L) : Prop :=
  ∃ f : GradedChainMap N A.diagram B.diagram 0,
    TangleMaps.IsTangleMap U m f ∧ IsComparison A B (FoamKom.homMk f)

/-- The ends on the rim of the crossings numbered from `m` on, as nodes of their ladders. -/
def rimCorners (D : GlFoam.DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) :
    Set (Fin D.numCrossings × Fin 8) :=
  {x | m ≤ (x.1 : ℕ) ∧ x.2 < 4 ∧ D.node x.1 x.2 ∉ interior U}

/-- A drawing with crossings on the rim is compared inside the disc, both ways, with one that has
the same chart and the same outside and fewer ends of crossings on the rim. -/
def HasRimSteps (N : ℕ) : Prop :=
  ∀ {L : Canon.Link}, L.IsGeneric → ∀ (A : Drawn L) {U : Set (ℝ × ℝ)} {m : ℕ},
    AgreeOutside A.diagram A.diagram U m → TouchesRimAtEnds A.diagram U →
    (rimCorners A.diagram U m).Nonempty →
    ∃ A' : Drawn L, A'.chart = A.chart ∧ AgreeOutside A.diagram A'.diagram U m ∧
      TouchesRimAtEnds A'.diagram U ∧
      (rimCorners A'.diagram U m).ncard < (rimCorners A.diagram U m).ncard ∧
      IsLocallyCompared N U m A A' ∧ IsLocallyCompared N U m A' A

variable {N : ℕ} {L : Canon.Link}

/-- Traces that put the plain points where the charts put them follow the free arcs. -/
theorem follows_of_joinedIn {A B : Drawn L} {ω : PlaneIsotopy}
    (h : ∀ x ∈ plainSupport A.diagram,
      JoinedIn (freeSupport B.diagram) (ω.toFun 1 x) (B.chart.symm (A.chart x))) :
    Follows A B ω := by
  intro x hx
  rw [image_freeSupport_eq A.draws B.draws]
  obtain ⟨p, hp⟩ := (h x hx).symm
  exact ⟨(p.map B.chart.continuous).cast (B.chart.apply_symm_apply _).symm rfl,
    fun u => mem_image_of_mem B.chart (hp u)⟩

/-- Two families of traces that follow the free arcs have one map. -/
theorem homMk_eq_of_follows {A B : Drawn L} {ψ ψ' : PlaneIsotopy}
    {σ σ' : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
    {F G : GradedChainMap N A.diagram B.diagram 0} (hF : IsTraceMap ψ σ F)
    (hG : IsTraceMap ψ' σ' G) (hψ : Follows A B ψ) (hψ' : Follows A B ψ') :
    FoamKom.homMk (X := A.kom N) (Y := B.kom N) F =
      FoamKom.homMk (X := A.kom N) (Y := B.kom N) G := by
  refine FoamKom.homMk_eq_iff.2 (FoamKom.isHomotopic_of_eq rfl
    (toFun_eq A.apart hF hG fun x hx y hy e => ?_))
  obtain ⟨p, hp⟩ := (hψ x hx).trans (e ▸ (hψ' y hy).symm)
  refine ⟨(p.map A.chart.symm.continuous).cast (A.chart.symm_apply_apply x).symm
    (A.chart.symm_apply_apply y).symm, fun t => ?_⟩
  obtain ⟨z, hz, hzt⟩ := hp t
  show A.chart.symm (p t) ∈ freeSupport A.diagram
  rwa [← hzt, Homeomorph.symm_apply_apply]

/-- A map of traces that follow the free arcs is the comparison. -/
theorem isComparison_of_follows (hL : L.IsGeneric) {A B : Drawn L} {ω : PlaneIsotopy}
    {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
    {F : GradedChainMap N A.diagram B.diagram 0} (hF : IsTraceMap ω σ F) (hω : Follows A B ω) :
    IsComparison A B (FoamKom.homMk F) := by
  obtain ⟨φ, hφ⟩ := (hasComparisons N).exists_comparison hL A B
  obtain ⟨ψ, τ, G, hG, hψ, hGφ⟩ := exists_follower hφ
  exact ((homMk_eq_of_follows hF hG hω hψ).trans hGφ).symm ▸ hφ

/-- **A chain that follows the charts gives the comparison** as a tangle map. -/
theorem isLocallyCompared_of_innerChain (hL : L.IsGeneric) {A B : Drawn L}
    {U : Set (ℝ × ℝ)} {m : ℕ} {s : ℝ × ℝ → ℝ × ℝ}
    (hchain : InnerMoves.InnerChain U m A.diagram B.diagram s)
    (hA : AgreeOutside A.diagram A.diagram U m) (hrim : TouchesRimAtEnds A.diagram U)
    (hs : ∀ x ∈ freeSupport A.diagram,
      JoinedIn (freeSupport B.diagram) (s x) (B.chart.symm (A.chart x))) :
    IsLocallyCompared N U m A B := by
  obtain ⟨-, -, -, ω, ⟨f, F, σ, hf, hF, hfF, -⟩, hω⟩ := hchain.exists_isTraced hA hrim N
  have e : FoamKom.homMk (X := A.kom N) (Y := B.kom N) f = FoamKom.homMk F := hfF
  exact ⟨f, hf, e ▸ isComparison_of_follows hL hF (follows_of_joinedIn fun x hx =>
    (hω x hx).trans (hs x (plainSupport_subset_freeSupport hx)))⟩

/-- Comparisons in one disc follow each other if the middle drawing reaches the rim at ends
alone. -/
theorem IsLocallyCompared.trans {U : Set (ℝ × ℝ)} {m : ℕ} {A B C : Drawn L}
    (h : IsLocallyCompared N U m A B) (h' : IsLocallyCompared N U m B C)
    (hrim : TouchesRimAtEnds B.diagram U) : IsLocallyCompared N U m A C := by
  obtain ⟨f, hf, hφ⟩ := h
  obtain ⟨g, hg, hχ⟩ := h'
  exact ⟨FoamKom.compose f g, hf.compose hg hrim,
    (FoamKom.homMk_compose (X := A.kom N) (Y := B.kom N) (Z := C.kom N) f g).symm ▸ hφ.trans hχ⟩

/-- A comparison inside the disc is a tangle map with the power of degree zero. -/
theorem IsLocallyCompared.exists_tangleMap {U : Set (ℝ × ℝ)} {m : ℕ} {A B : Drawn L}
    (h : IsLocallyCompared N U m A B) (hN : 2 ≤ N) (hL : L.IsGeneric) :
    ∃ f : GradedChainMap N A.diagram B.diagram ((1 - (N : ℤ)) * 0),
      TangleMaps.IsTangleMap U m f ∧ IsPowerNormal 0 f ∧
        IsComparison A B (FoamKom.homMk f) := by
  obtain ⟨f, hf, hφ⟩ := h
  obtain ⟨P, hP, hpow⟩ := hasComparisonPowers hN hL hφ
  have hfp : IsPowerNormal 0 f :=
    hpow.of_isHomotopic B.uncoloured (FoamKom.homMk_eq_iff.1 hP.symm)
  obtain ⟨f', hf', hfp', e⟩ := exists_recast (mul_zero (1 - (N : ℤ))).symm rfl hf hfp
  exact ⟨f', hf', hfp', by rw [e]; exact hφ⟩

/-- Every end of a crossing is one of the first four nodes of its ladder. -/
theorem exists_node_of_mem_corners {D : GlFoam.DrawnDiagram} {c : Fin D.numCrossings}
    {x : ℝ × ℝ} (hx : x ∈ FoamCat.corners D c) : ∃ k : Fin 8, k < 4 ∧ D.node c k = x := by
  rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩ <;> rcases hx with rfl | rfl | rfl | rfl <;>
    first
      | exact ⟨0, by decide, congrArg D.tail hl⟩
      | exact ⟨1, by decide, congrArg D.tail hr⟩
      | exact ⟨2, by decide, congrArg D.head hl⟩
      | exact ⟨3, by decide, congrArg D.head hr⟩

/-- **A drawing with all crossings in the interior.**  With rim steps a drawing has, with the same
chart and outside, one with the crossings in the disc inside it, and comparisons inside the disc
with the one pass to the other. -/
theorem exists_inner_drawing (hstep : HasRimSteps N) (hL : L.IsGeneric) {U : Set (ℝ × ℝ)} {m : ℕ}
    (A : Drawn L) (hA : AgreeOutside A.diagram A.diagram U m)
    (hrim : TouchesRimAtEnds A.diagram U) :
    ∃ A' : Drawn L, A'.chart = A.chart ∧ AgreeOutside A.diagram A'.diagram U m ∧
      InnerMoves.IsInner A'.diagram U m ∧
      ∀ B : Drawn L, (IsLocallyCompared N U m A' B → IsLocallyCompared N U m A B) ∧
        (IsLocallyCompared N U m B A' → IsLocallyCompared N U m B A) := by
  induction hn : (rimCorners A.diagram U m).ncard using Nat.strong_induction_on generalizing A with
  | h n ih =>
    subst hn
    rcases (rimCorners A.diagram U m).eq_empty_or_nonempty with h0 | hne
    · refine ⟨A, rfl, hA, ⟨hA, A.apart, hrim, fun c hc x hx => ?_⟩, fun B => ⟨id, id⟩⟩
      obtain ⟨k, hk, rfl⟩ := exists_node_of_mem_corners hx
      by_contra hx'
      exact eq_empty_iff_forall_notMem.1 h0 (c, k) ⟨hc, hk, hx'⟩
    obtain ⟨A₁, hchart, hagree, hrim₁, hlt, hto, hfrom⟩ := hstep hL A hA hrim hne
    obtain ⟨A', hc', ha', hin, hcomp⟩ :=
      ih _ hlt A₁ (hagree.symm.trans hagree) hrim₁ rfl
    exact ⟨A', hc'.trans hchart, hagree.trans ha', hin, fun B =>
      ⟨fun h => hto.trans ((hcomp B).1 h) hrim₁, fun h => ((hcomp B).2 h).trans hfrom hrim₁⟩⟩

/-- **Local comparisons from rim steps.** -/
theorem hasLocalComparisons_of_rimSteps (hN : 2 ≤ N) (hstep : HasRimSteps N) :
    HasLocalComparisons N := by
  intro L₀ L₁ T c r a b X Y W K t hS A B o ρ m h
  obtain ⟨hρ, hagree, hrimA, hrimB, hcA, hcB, hend, hcircle⟩ := h
  have hL := W.drawing.generic
  obtain ⟨A', eA, hA', hinA, hfromA⟩ :=
    exists_inner_drawing hstep hL A (hagree.trans hagree.symm) hrimA
  obtain ⟨B', eB, hB', hinB, hfromB⟩ :=
    exists_inner_drawing hstep hL B (hagree.symm.trans hagree) hrimB
  have h' : SectionsAdapted K t t A' B' o ρ m :=
    ⟨hρ, hA'.symm.trans (hagree.trans hB'), hinA.rim, hinB.rim, eA ▸ hcA, eB ▸ hcB,
      by rw [eA, eB]; exact hend, by rw [eA, eB]; exact hcircle⟩
  obtain ⟨s, hchain, hs⟩ := exists_innerChain_drawings hS h' hinA hinB
  exact ((hfromA B).1 ((hfromB A').2
    (isLocallyCompared_of_innerChain hL hchain hinA.agree hinA.rim hs))).exists_tangleMap hN hL

end FloerLinks.LocalMaps

end
