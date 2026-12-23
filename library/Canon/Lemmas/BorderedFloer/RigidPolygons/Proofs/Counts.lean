/-
The rigid domains of a nice diagram of the torus are the counted polygons of its code.
-/
import Canon.Lemmas.BorderedFloer.RigidPolygons.CornerIndex
import Canon.Lemmas.BorderedFloer.RigidPolygons.Generators
import Canon.Lemmas.BorderedFloer.RigidPolygons.PositiveDomains
import Canon.Lemmas.BorderedFloer.TorusPart.Algebra
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap
import Canon.Lemmas.FloerAnalysis.INV.NiceStabilisation
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.RigidCells
import Canon.Lemmas.FurtherProofs.BorderedSlides.ChordSubalgebra

/-!
# Rigid domains and counted polygons

The type D structure of a bordered three-manifold with torus boundary counts polygons in a nice
diagram.  They are its rigid domains: the domains of index one without chords or with one chord
between different arcs, which are embedded polygons.

## Main results

* `BorderedFloer.RigidPolygons.exists_equiv_labelCount`: the counts agree.
-/

open Set Metric HeegaardFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
open FloerTheory.BorderedPairing FloerTheory.BorderedUniqueness FurtherProofs
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {n : H.Surface → ℤ}
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}
  (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w)

include hγ h

/-- **A cell** joins different generators; its coefficients are at most one, with no corner at a
common point of the generators and one at each of the others. -/
theorem atCorners_of_cell (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {x y : H.Generator} {X Y : Finset (Fin m)} (hx : x.1 = pt '' X) (hy : y.1 = pt '' Y)
    {ρs : List (Finset (Fin (4 * 1) × Fin (4 * 1)))}
    (C : FloerTheory.BorderedNice.Cell H x y ρs n) : X ≠ Y ∧ (∀ d, atCorners c n d ≤ 1) ∧
      (∀ p ∈ X ∩ Y, ∀ j, atCorners c n (p, j) = 0) ∧
      ∀ p ∈ X \ Y ∪ Y \ X, ∑ j, atCorners c n (p, j) = 1 := by
  have hpt : ∀ {z : H.Generator} {Z : Finset (Fin m)}, z.1 = pt '' Z → ∀ {p}, pt p ∈ z.1 ↔ p ∈ Z :=
    fun hz _ => by rw [hz, h.1.1.mem_set_image, Finset.mem_coe]
  have hchart : ∀ {z : H.Generator} {Z : Finset (Fin m)}, z.1 = pt '' Z → ∀ {p}, p ∈ Z →
      Manifold3.IsCrossingChart univ H.alphaSet H.betaSet (pt p) (c p) := by
    intro z Z hz p hp
    refine CodeDomain.isCrossingChart h (hγ.union_eq H) (iUnion_range_upperCircles H) ?_
    rintro rfl
    have hB := h.1.2.2.1
    rw [iUnion_range_upperCircles H] at hB
    exact hB (z.2.1 ((hpt hz).2 hp)).2
  refine ⟨?_, fun d => C.le_one (quadrantPoint_notMem hγ h d), fun p hp j => ?_, fun p hp => ?_⟩
  · rintro rfl
    have := C.bot_eq.subset ⟨0, C.sides_pos, rfl⟩
    rw [hx, hy] at this
    exact this.2 this.1
  · obtain ⟨hpX, hpY⟩ := Finset.mem_inter.1 hp
    have hoff := C.common (pt p) ⟨(hpt hx).2 hpX, (hpt hy).2 hpY⟩
    have hclosed : IsClosed (C.param '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn C.continuousOn).isClosed
    have hcl := FloerAnalysis.INV.mem_closure_of_cornerSet_subset (hchart hx hpX)
      (Subset.refl (cornerSet (c p) j))
    obtain ⟨a, haK, ha⟩ := mem_closure_iff.1 hcl _ hclosed.isOpen_compl hoff
    have ha' := cornerSet_subset_cornerComponent (isLoopPairAt_iff.2 hγ) matching_loopEnds h
      (p, j) ha
    rw [← apply_of_mem hγ h hn ha', C.domain_eq a (connectedComponentIn_subset _ _ ha'),
      indicator_of_notMem fun hb => haK (image_mono ball_subset_closedBall hb)]
  · obtain ⟨hA, hB⟩ := EmbeddedDomain.curveUnion_curves (H := H)
    have hp' : Manifold3.IsCrossingChart univ H.alphaSet H.betaSet (pt p) (c p) :=
      (Finset.mem_union.1 hp).elim (fun hp => hchart hx (Finset.mem_sdiff.1 hp).1)
        fun hp => hchart hy (Finset.mem_sdiff.1 hp).1
    have hconv := C.convex (pt p) <| by
      simpa only [mem_union, mem_sdiff, hpt hx, hpt hy, Finset.mem_union, Finset.mem_sdiff] using hp
    rw [pointMeasureAt_eq_sum hA hB hn hp'] at hconv
    have : ((∑ j, atCorners c n (p, j) : ℤ) : ℚ) = 1 := by
      linarith [show ((∑ j, atCorners c n (p, j) : ℤ) : ℚ) =
        ((∑ j, n (FloerAnalysis.quadrantPoint (c p) j) : ℤ) : ℚ) from rfl]
    exact_mod_cast this

/-- **The counted polygons of a code are the rigid domains** of its nice diagram, modulo two: those
without corners at the extra point and those with the corners of one chord between different
arcs. -/
theorem exists_equiv_labelCount (hnice : IsNiceBordered H) :
    ∃ e : BorderedGenerators p₀ low up ≃ H.Generator, (∀ x, (e x).1 = pt '' x.1 ∧
        H.occupied (e x) = {if generatorIdem low x.1 = 0 then 0 else 1}) ∧
      ∀ x y, ((rigidDomains H (e x) (e y) []).ncard : ZMod 2) = labelCount p₀ edge P ∅ x.1 y.1 ∧
        ∀ ρ ∈ properChords torusCircle, ((rigidDomains H (e x) (e y) [{ρ}]).ncard : ZMod 2) =
          labelCount p₀ edge P (TorusPart.chordLabels ρ) x.1 y.1 := by
  obtain ⟨e, he⟩ := exists_generatorEquiv hγ h
  obtain ⟨e₀, z₀, hd⟩ := FurtherTheory.BorderedCode.exists_isBorderedDiagram H hγ
  have hcode := isLoopCode_of_isBorderedCodeAt h hd (hasSmallFaces hγ h hnice)
  refine ⟨e, he, fun x y => ?_⟩
  have key : ∀ {ρs : List (Finset (Fin (4 * 1) × Fin (4 * 1)))} {J : Finset (ZMod 4)},
      (∀ i : Fin (4 * 1 + 1), sectorProfile ρs i = if -(i.val : ZMod 4) ∈ J then 1 else 0) →
      (∀ n : H.Surface → ℤ, H.embeddedIndex (e x) (e y) n ρs =
        H.embeddedIndex (e x) (e y) n [] + if J = ∅ then 0 else 1 / 2) →
      (∀ n ∈ rigidDomains H (e x) (e y) ρs,
        Nonempty (FloerTheory.BorderedNice.Cell H (e x) (e y) ρs n)) →
      ((rigidDomains H (e x) (e y) ρs).ncard : ZMod 2) = labelCount p₀ edge P J x.1 y.1 := by
    intro ρs J hJ hindex hcell
    have hbij := bijOn_atCorners hγ h hnice (he x).1 (he y).1 hJ fun n hn h₀ => by
      have h4 := four_mul_embeddedIndex hγ h hnice hn h₀ (he x).1 (he y).1
      rw [hindex, ← @Int.cast_inj ℚ, ← h4]
      split_ifs
      · constructor <;> intro h <;> push_cast at * <;> linarith
      · constructor <;> intro h <;> push_cast at * <;> linarith
    rw [← natCast_card_labelledPolygons, ← ncard_rigidCorners hcode (up_edge h hd) x.2 y.2,
      ← hbij.image_eq, hbij.injOn.ncard_image]
    intro N hN
    obtain ⟨n, hn, rfl⟩ := hbij.surjOn hN
    obtain ⟨C⟩ := hcell n hn
    exact atCorners_of_cell hγ h hn.2.1.eq_on_regions (he x).1 (he y).1 C
  refine ⟨key (fun i => by simp [sectorProfile_nil]) (fun n => by simp) fun n hn =>
    BorderedRigid.nonempty_cell_nil Nice.cap one_pos hnice hn, fun ρ hρ => key (fun i => ?_)
      (fun n => ?_) fun n hn =>
    BorderedRigid.nonempty_cell_singleton Nice.cap one_pos hnice hρ.1 hρ.2 hn⟩
  · have key : ∀ (ρ : Fin 4 × Fin 4) (i : Fin 5), ((ρ.1 : ℕ) < i ∧ (i : ℕ) ≤ ρ.2) ↔
        -(i.val : ZMod 4) ∈ TorusPart.chordLabels ρ := by decide
    rw [sectorProfile_singleton]
    exact if_congr (key ρ i) rfl rfl
  · have key : ∀ ρ : Fin 4 × Fin 4, ρ.1 < ρ.2 → TorusPart.chordLabels ρ ≠ ∅ := by decide
    rw [embeddedIndex_singleton _ _ _ hρ.1, if_neg (key ρ hρ.1)]

end BorderedFloer.RigidPolygons

end
