/-
Flattened graphs of doubled links and their contents on the two sides of the cut.
-/
import Canon.Bridge.Proofs.CGP.Exists.GraphLift
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.HalfDrawing
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples

/-!
# The flattened graphs of doubled links

A doubled link carries one colour for each circle, one for each component of the upper link and
one for each component of the lower.  Laid flat by a map that commutes with the reflection, it is
a cut graph: the content above the plane depends on the upper link alone, and the reflection, with
the colours of the two sides exchanged, takes the graph of a pair to that of the pair exchanged.

## Main definitions

* `Canon.doubledColour`, `Canon.doubledFlip`: the colours and their exchange.
* `Canon.IsCutMap`: a map laying the circles and a set off the plane flat.
* `Canon.IsCutMap.flatGraph`: the flattened graph of a doubled link.

## Main results

* `Canon.IsCutMap.isCut_flatGraph`, `Canon.IsCutMap.restrict_upper_eq`,
  `Canon.IsCutMap.ofGraph_mirrored_substitute`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle (NoCoupon)
open Skein (RibbonPicture SpacePicture IsCut IsStraightRow columnBox)

private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

private abbrev Graph (κ : Type) : Type :=
  ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) E

/-- The colours of a doubled link: the circles, then the upper link, then the lower. -/
def doubledColour (g a b : ℕ) : Fin (g + (a + b)) → Fin g ⊕ Bool × ℕ :=
  Fin.append Sum.inl
    (Fin.append (fun j => Sum.inr (true, (j : ℕ))) fun j => Sum.inr (false, (j : ℕ)))

/-- The exchange of the colours of the two sides. -/
def doubledFlip (g : ℕ) : Fin g ⊕ Bool × ℕ → Fin g ⊕ Bool × ℕ :=
  Sum.map _root_.id (Prod.map (fun c => !c) _root_.id)

/-- The colours of a doubled link are different. -/
theorem injective_doubledColour (g a b : ℕ) : Injective (doubledColour g a b) := by
  refine Fin.append_injective_iff.2 ⟨Sum.inl_injective, Fin.append_injective_iff.2
    ⟨fun i j h => Fin.ext (by simpa using h), fun i j h => Fin.ext (by simpa using h),
      fun i j h => by simp at h⟩, fun i j h => ?_⟩
  induction j using Fin.addCases <;> simp at h

/-- A graph without coupons shows the ribbons of its loops. -/
theorem Skein.RibbonPicture.ofGraph_eq_iUnion {κ : Type} (G : Graph κ) :
    RibbonPicture.ofGraph G.1 = (⋃ i,
      RibbonPicture.strandRibbon (G.1.loop i) univ (G.1.loopColour i), ∅) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, fun h => ?_⟩)
    (eq_empty_of_forall_notMem fun c _ => c.2.box.elim)
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    · exact mem_iUnion.2 ⟨i, t, ht, r, hr, rfl⟩
    · exact (Fin.cast G.numEdges_eq_zero i).elim0
  · obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 h
    exact ⟨.inl i, t, ht, r, hr, rfl⟩

/-- Graphs without coupons with the same loops in the same colours show the same picture and are
isotopic. -/
theorem ClosedEmbeddedRibbonGraph.same_of_loops {κ : Type} {G H : Graph κ}
    (e : Fin G.1.numLoops ≃ Fin H.1.numLoops) (hloop : ∀ i t, H.1.loop (e i) t = G.1.loop i t)
    (hcol : ∀ i, H.1.loopColour (e i) = G.1.loopColour i) :
    RibbonPicture.ofGraph H.1 = RibbonPicture.ofGraph G.1 ∧ G.IsIsotopic H := by
  have hl : ∀ i, H.1.loop (e i) = G.1.loop i := fun i => funext (hloop i)
  refine ⟨?_, ClosedEmbeddedRibbonGraph.IsIsotopic.of_hasPieces ⟨e,
    (finCongr G.numEdges_eq_zero).trans (finCongr H.numEdges_eq_zero).symm,
    { toFun := fun c => (G.1.label c).box.elim
      invFun := fun c => (H.1.label c).box.elim
      left_inv := fun c => (G.1.label c).box.elim
      right_inv := fun c => (H.1.label c).box.elim },
    hcol, fun i => (Fin.cast G.numEdges_eq_zero i).elim0, fun c => (G.1.label c).box.elim,
    hloop, fun i => (Fin.cast G.numEdges_eq_zero i).elim0, fun c => (G.1.label c).box.elim⟩⟩
  rw [RibbonPicture.ofGraph_eq_iUnion, RibbonPicture.ofGraph_eq_iUnion]
  refine Prod.ext ((iUnion_congr fun i => ?_).trans
    (e.surjective.iUnion_comp fun i => RibbonPicture.strandRibbon (H.1.loop i) univ
      (H.1.loopColour i))).symm rfl
  rw [hl, hcol]

/-- The reflection on tangent vectors. -/
theorem tangentMap_cutReflection (z v : E) :
    tangentMap (𝓡 3) (𝓡 3) cutReflection (⟨z, v⟩ : TangentBundle (𝓡 3) E) =
      ⟨cutReflection z, cutReflection v⟩ := by
  let A : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := cutReflection
      map_add' := fun v w => by
        ext j; fin_cases j <;> simp [cutReflection]; ring
      map_smul' := fun a v => by
        ext j; fin_cases j <;> simp [cutReflection] }
  show (⟨cutReflection z, mfderiv (𝓡 3) (𝓡 3) A z v⟩ : TangentBundle (𝓡 3) E) = _
  rw [mfderiv_eq_fderiv, A.fderiv]
  rfl

variable {g : ℕ}

/-- A map that commutes with the reflection, lays the circles in a column and pushes a set away
from the plane. -/
structure IsCutMap (U : CutAxis g) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ ψ
  injective : Injective ψ
  immersed : ∀ z, Injective (mfderiv (𝓡 3) (𝓡 3) ψ z)
  comm : ∀ z, ψ (cutReflection z) = cutReflection (ψ z)
  pos : ∀ z, 0 < z 1 ↔ 0 < ψ z 1
  bound : ∀ z ∈ S ∪ (cutCircles U).toLink.image, |ψ z 0| < 1 ∧ |ψ z 1| < 5 / 2 ∧ |ψ z 2| < 1
  far : ∀ z ∈ S, 1 < |ψ z 1|

namespace IsCutMap

variable {U : CutAxis g} {S : Set (EuclideanSpace ℝ (Fin 3))}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hψ : IsCutMap U S ψ)
  {L L' : SpatialFramedLink} (h : L.IsHalfLink U) (h' : L'.IsHalfLink U)

/-- The flattened coloured graph of a doubled link. -/
def flatGraph :
    ClosedEmbeddedRibbonGraph (Fin g ⊕ Bool × ℕ) (NoCoupon (Fin g ⊕ Bool × ℕ)) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) :=
  (((doubledLink h h').toFramedLink.toRibbonGraph
      (doubledColour g L.numComponents L'.numComponents))).map hψ.smooth hψ.injective hψ.immersed

/-- The flattened circles. -/
def flatCircles :
    ClosedEmbeddedRibbonGraph (Fin g ⊕ Bool × ℕ) (NoCoupon (Fin g ⊕ Bool × ℕ)) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3)) :=
  (((cutCircles U).toFramedLink.toRibbonGraph Sum.inl)).map hψ.smooth hψ.injective hψ.immersed

/-- The first `g` bands of a doubled link are those of the circles. -/
private lemma doubledLink_circle (i : Fin g) :
    (doubledLink h h').toFramedLink.band (Fin.castAdd (L.numComponents + L'.numComponents) i :) =
      (cutCircles U).toFramedLink.band i :=
  funext fun t => congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E))
    (congrFun (SpatialFramedLink.join_curve_left (h.isApart_join h') i) t)
    (congrFun (SpatialFramedLink.join_framing_left (h.isApart_join h') i) t)

/-- The next bands of a doubled link are those of the upper link. -/
private lemma doubledLink_upper (i : Fin L.numComponents) :
    (doubledLink h h').toFramedLink.band (Fin.natAdd g (Fin.castAdd L'.numComponents i) :) =
      L.toFramedLink.band i :=
  funext fun t => congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E))
    (congrFun ((SpatialFramedLink.join_curve_right (h.isApart_join h') _).trans
      (SpatialFramedLink.join_curve_left (h.isApart_cutMirror h') i)) t)
    (congrFun ((SpatialFramedLink.join_framing_right (h.isApart_join h') _).trans
      (SpatialFramedLink.join_framing_left (h.isApart_cutMirror h') i)) t)

/-- The last bands of a doubled link are those of the mirrored lower link. -/
private lemma doubledLink_lower (i : Fin L'.numComponents) :
    (doubledLink h h').toFramedLink.band (Fin.natAdd g (Fin.natAdd L.numComponents i) :) =
      L'.cutMirror.toFramedLink.band i :=
  funext fun t => congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E))
    (congrFun ((SpatialFramedLink.join_curve_right (h.isApart_join h') _).trans
      (SpatialFramedLink.join_curve_right (h.isApart_cutMirror h') i)) t)
    (congrFun ((SpatialFramedLink.join_framing_right (h.isApart_join h') _).trans
      (SpatialFramedLink.join_framing_right (h.isApart_cutMirror h') i)) t)

/-- What one link contributes, flattened, in the colours of a side. -/
private def part (ψ : E → E) (F : SpatialFramedLink) (c : Fin F.numComponents → Fin g ⊕ Bool × ℕ) :
    Set (Skein.RibbonPoint (Fin g ⊕ Bool × ℕ) (𝓡 3) E) :=
  ⋃ i, RibbonPicture.strandRibbon
    (fun t => tangentMap (𝓡 3) (𝓡 3) ψ (F.toFramedLink.band i t)) univ (c i)

/-- The picture of the flattened graph is the union of its three coloured parts. -/
private lemma ofGraph_flatGraph :
    RibbonPicture.ofGraph (hψ.flatGraph h h').1 =
      (part ψ (cutCircles U) Sum.inl ∪ (part ψ L (fun j => Sum.inr (true, (j : ℕ))) ∪
        part ψ L'.cutMirror (fun j => Sum.inr (false, (j : ℕ)))), ∅) := by
  rw [RibbonPicture.ofGraph_eq_iUnion]
  refine Prod.ext ?_ rfl
  let col := doubledColour g L.numComponents L'.numComponents
  change (⋃ i : Fin (g + (L.numComponents + L'.numComponents)), RibbonPicture.strandRibbon
    (fun t => tangentMap (𝓡 3) (𝓡 3) ψ ((doubledLink h h').toFramedLink.band i t)) univ (col i)) = _
  have hl : ∀ i, col (Fin.castAdd _ i) = Sum.inl i := fun i => Fin.append_left ..
  have hu : ∀ i, col (Fin.natAdd g (Fin.castAdd _ i)) = Sum.inr (true, (i : ℕ)) := fun i =>
    (Fin.append_right ..).trans (Fin.append_left ..)
  have hd : ∀ i, col (Fin.natAdd g (Fin.natAdd _ i)) = Sum.inr (false, (i : ℕ)) := fun i =>
    (Fin.append_right ..).trans (Fin.append_right ..)
  ext d
  constructor
  · intro hd'
    obtain ⟨i, hd'⟩ := mem_iUnion.1 hd'
    induction i using Fin.addCases with
    | left i =>
      rw [doubledLink_circle, hl] at hd'
      exact .inl (mem_iUnion.2 ⟨i, hd'⟩)
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        rw [doubledLink_upper, hu] at hd'
        exact .inr (.inl (mem_iUnion.2 ⟨i, hd'⟩))
      | right i =>
        rw [doubledLink_lower, hd] at hd'
        exact .inr (.inr (mem_iUnion.2 ⟨i, hd'⟩))
  · rintro (hd' | hd' | hd') <;> obtain ⟨i, hd'⟩ := mem_iUnion.1 hd'
    · change Fin g at i
      refine mem_iUnion.2 ⟨Fin.castAdd _ i, ?_⟩
      rwa [doubledLink_circle, hl]
    · change Fin L.numComponents at i
      refine mem_iUnion.2 ⟨Fin.natAdd _ (Fin.castAdd _ i), ?_⟩
      rwa [doubledLink_upper, hu]
    · change Fin L'.numComponents at i
      refine mem_iUnion.2 ⟨Fin.natAdd _ (Fin.natAdd _ i), ?_⟩
      rwa [doubledLink_lower, hd]

/-- The picture of the flattened circles is their coloured part. -/
private lemma ofGraph_flatCircles :
    RibbonPicture.ofGraph hψ.flatCircles.1 = (part ψ (cutCircles U) Sum.inl, ∅) :=
  RibbonPicture.ofGraph_eq_iUnion _

/-- A point of a flattened part projects to the image of a point of one of its curves. -/
private lemma mem_part {ψ : E → E} {F : SpatialFramedLink}
    {c : Fin F.numComponents → Fin g ⊕ Bool × ℕ}
    {d : Skein.RibbonPoint (Fin g ⊕ Bool × ℕ) (𝓡 3) E} (hd : d ∈ part ψ F c) :
    ∃ i t, d.framed.proj = ψ (F.curve i t) := by
  obtain ⟨i, t, -, r, -, rfl⟩ := mem_iUnion.1 hd
  exact ⟨i, t, rfl⟩

variable (hL : ∀ i t, L.curve i t ∈ S) (hL' : ∀ i t, cutReflection (L'.curve i t) ∈ S)

include h h' hL hL' in
/-- A ribbon point of the flattened graph is on the circles, above height `1` on the upper link, or
below `-1`. -/
private lemma classify {d : Skein.RibbonPoint (Fin g ⊕ Bool × ℕ) (𝓡 3) E}
    (hd : d ∈ (RibbonPicture.ofGraph (hψ.flatGraph h h').1).ribbons) :
    d ∈ part ψ (cutCircles U) Sum.inl ∨
      (d ∈ part ψ L (fun j => Sum.inr (true, (j : ℕ))) ∧ 1 < d.framed.proj 1) ∨
        d.framed.proj 1 < -1 := by
  rw [ofGraph_flatGraph] at hd
  rcases hd with hd | hd | hd
  · exact .inl hd
  · obtain ⟨i, t, e⟩ := mem_part hd
    refine .inr (.inl ⟨hd, ?_⟩)
    rw [e]
    have := hψ.far _ (hL i t)
    rwa [abs_of_pos ((hψ.pos _).1 (h.pos i t))] at this
  · obtain ⟨i, t, e⟩ := mem_part hd
    change Fin L'.numComponents at i
    refine .inr (.inr ?_)
    rw [e, L'.cutMirror_curve, hψ.comm]
    have h1 := hψ.far _ (hL' i (-t))
    rw [hψ.comm] at h1
    have h2 := (hψ.pos _).1 (h'.pos i (-t))
    simp only [cutReflection] at h1 ⊢
    simp at h1 ⊢
    rw [abs_of_pos h2] at h1
    exact h1

include hL hL' in
/-- The flattened graph is cut, with the row of the circles. -/
theorem isCut_flatGraph {s : List (TangleEnd (Fin g ⊕ Bool × ℕ))} {x : Fin s.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph hψ.flatCircles.1) s x (-1) 1) :
    IsCut (hψ.flatGraph h h') s x (-1) 1 := by
  constructor
  · refine hrow.congr (Prod.ext (Set.ext fun d => ?_)
      ((eq_empty_of_forall_notMem fun c _ => c.2.box.elim).trans
        (eq_empty_of_forall_notMem fun c _ => c.2.box.elim).symm))
    constructor
    · rintro ⟨hd, hm⟩
      rcases hψ.classify h h' hL hL' hd with hc | ⟨-, hc⟩ | hc
      · exact ⟨by rw [ofGraph_flatCircles]; exact hc, hm⟩
      · linarith [hm.2.2.2]
      · linarith [hm.2.2.1]
    · rintro ⟨hd, hm⟩
      rw [ofGraph_flatCircles] at hd
      exact ⟨by rw [ofGraph_flatGraph]; exact .inl hd, hm⟩
  · intro z hz
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · rw [ofGraph_flatGraph] at hd
      rcases hd with hd | hd | hd <;> obtain ⟨i, t, e⟩ := mem_part hd <;>
        show |d.framed.proj 0| < 1 ∧ |d.framed.proj 1| < 5 / 2 ∧ |d.framed.proj 2| < 1
      · rw [e]; exact hψ.bound _ (.inr (mem_iUnion.2 ⟨i, t, rfl⟩))
      · rw [e]; exact hψ.bound _ (.inl (hL i t))
      · rw [e]
        change Fin L'.numComponents at i
        rw [L'.cutMirror_curve]
        exact hψ.bound _ (.inl (hL' i _))
    · obtain ⟨c, -, -⟩ := mem_iUnion₂.1 hz
      exact c.2.box.elim

include hL hL' in
/-- The content above the plane does not depend on the lower link. -/
theorem restrict_upper_eq {L'' : SpatialFramedLink} (h'' : L''.IsHalfLink U)
    (hL'' : ∀ i t, cutReflection (L''.curve i t) ∈ S) :
    (RibbonPicture.ofGraph (hψ.flatGraph h h').1).restrict (columnBox (1 / 2) (5 / 2)) =
      (RibbonPicture.ofGraph (hψ.flatGraph h h'').1).restrict (columnBox (1 / 2) (5 / 2)) := by
  refine Prod.ext (Set.ext fun d => ?_) ((eq_empty_of_forall_notMem fun c _ => c.2.box.elim).trans
    (eq_empty_of_forall_notMem fun c _ => c.2.box.elim).symm)
  constructor
  · rintro ⟨hd, hm⟩
    refine ⟨?_, hm⟩
    rcases hψ.classify h h' hL hL' hd with hc | ⟨hc, -⟩ | hc
    · rw [ofGraph_flatGraph]; exact .inl hc
    · rw [ofGraph_flatGraph]; exact .inr (.inl hc)
    · linarith [hm.2.2.1]
  · rintro ⟨hd, hm⟩
    refine ⟨?_, hm⟩
    rcases hψ.classify h h'' hL hL'' hd with hc | ⟨hc, -⟩ | hc
    · rw [ofGraph_flatGraph]; exact .inl hc
    · rw [ofGraph_flatGraph]; exact .inr (.inl hc)
    · linarith [hm.2.2.1]

/-- Reflected, with the colours of the sides exchanged, the graph of a pair is that of the pair
exchanged. -/
theorem ofGraph_mirrored_substitute :
    RibbonPicture.ofGraph (((hψ.flatGraph h' h).mirrored.substitute (doubledFlip g)
        fun {_ _} box => box.elim : ClosedEmbeddedRibbonGraph _ (NoCoupon _) (𝓡 3) _)).1 =
        RibbonPicture.ofGraph (hψ.flatGraph h h').1 ∧
      (hψ.flatGraph h h').IsIsotopic ((hψ.flatGraph h' h).mirrored.substitute (doubledFlip g)
        fun {_ _} box => box.elim) := by
  have hd : MDifferentiable (𝓡 3) (𝓡 3) ψ := hψ.smooth.mdifferentiable (by simp)
  have hR : MDifferentiable (𝓡 3) (𝓡 3) cutReflection :=
    contMDiff_cutReflection.mdifferentiable (by simp)
  have hT : ∀ v, tangentMap (𝓡 3) (𝓡 3) cutReflection (tangentMap (𝓡 3) (𝓡 3) ψ v) =
      tangentMap (𝓡 3) (𝓡 3) ψ (tangentMap (𝓡 3) (𝓡 3) cutReflection v) := fun v => by
    rw [← comp_apply (f := tangentMap (𝓡 3) (𝓡 3) cutReflection), ← tangentMap_comp hR hd,
      show cutReflection ∘ ψ = ψ ∘ cutReflection from funext fun z => (hψ.comm z).symm,
      tangentMap_comp hd hR]
    rfl
  let e : Fin (g + (L.numComponents + L'.numComponents)) ≃
      Fin (g + (L'.numComponents + L.numComponents)) :=
    finSumFinEquiv.symm.trans
      (((Equiv.refl _).sumCongr finAddFlip).trans finSumFinEquiv)
  refine ClosedEmbeddedRibbonGraph.same_of_loops e (fun i t => ?_) fun i => ?_
  · show tangentMap (𝓡 3) (𝓡 3) cutReflection (tangentMap (𝓡 3) (𝓡 3) ψ
      ((doubledLink h' h).toFramedLink.band (e i) (-t))) =
      tangentMap (𝓡 3) (𝓡 3) ψ ((doubledLink h h').toFramedLink.band i t)
    rw [hT]
    congr 1
    have hmirror : ∀ (F : SpatialFramedLink) (j : Fin F.numComponents) (t : ℝ),
        tangentMap (𝓡 3) (𝓡 3) cutReflection (F.toFramedLink.band j (-t)) =
          F.cutMirror.toFramedLink.band j t := fun F j t =>
      (tangentMap_cutReflection _ _).trans
        (congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E)) (F.cutMirror_curve j t).symm
          (F.cutMirror_framing j t).symm)
    revert i
    change ∀ i : Fin (g + (L.numComponents + L'.numComponents)), _
    intro i
    induction i using Fin.addCases with
    | left i =>
      rw [show e (Fin.castAdd _ i) = Fin.castAdd _ i by simp [e], doubledLink_circle,
        doubledLink_circle]
      refine (tangentMap_cutReflection _ _).trans
        (congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E))
          (cutReflection_cutCircle _ _ t) ?_)
      ext j
      fin_cases j <;> simp [cutReflection, cutCircles]
    | right i =>
      induction i using Fin.addCases with
      | left i =>
        rw [show e (Fin.natAdd _ (Fin.castAdd _ i)) = Fin.natAdd _ (Fin.natAdd _ i) by
          simp [e, finAddFlip], doubledLink_lower, doubledLink_upper]
        have h1 := hmirror L.cutMirror i t
        refine h1.trans ?_
        refine congrArg₂ (fun a b => (⟨a, b⟩ : TangentBundle (𝓡 3) E)) ?_ ?_
        · refine (L.cutMirror.cutMirror_curve i t).trans
            ((congrArg cutReflection (L.cutMirror_curve i (-t))).trans ?_)
          rw [cutReflection_cutReflection, neg_neg]
        · refine (L.cutMirror.cutMirror_framing i t).trans
            ((congrArg cutReflection (L.cutMirror_framing i (-t))).trans ?_)
          rw [cutReflection_cutReflection, neg_neg]
      | right i =>
        rw [show e (Fin.natAdd _ (Fin.natAdd _ i)) = Fin.natAdd _ (Fin.castAdd _ i) by
          simp [e, finAddFlip], doubledLink_upper, doubledLink_lower]
        exact hmirror L' i t
  · show doubledFlip g (doubledColour g L'.numComponents L.numComponents (e i)) =
      doubledColour g L.numComponents L'.numComponents i
    revert i
    change ∀ i : Fin (g + (L.numComponents + L'.numComponents)), _
    intro i
    induction i using Fin.addCases with
    | left i => simp [e, doubledFlip, doubledColour]
    | right i =>
      induction i using Fin.addCases <;> simp [e, doubledFlip, doubledColour, finAddFlip]

end IsCutMap

end Canon

end
