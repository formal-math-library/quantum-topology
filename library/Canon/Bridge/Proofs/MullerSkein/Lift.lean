import Canon.Bridge.Proofs.MullerSkein.LiftHeight
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Mathlib.Topology.Separation.Connected

/-!
# The vertical lift of a link to a tangle of the marked surface

Over each curve of a link of a marked surface of the other part of the library stands the vertical band of
half-width `r` at the heights `h`.  For valid heights and width (`Canon.MarkedSurface.IsLiftHeight`)
these bands form a tangle of the thickened surface with ends over the marked points.

## Main definitions and results

* `Canon.MarkedSurface.liftTangle`: the tangle;
* `Canon.MarkedSurface.isotopicB_liftTangle`: two choices with the same order of the ends at each
  marked point give isotopic tangles;
* `Canon.MarkedSurface.liftTangle_field_eq`: with heights read from one field, links with the same
  points give the same tangle.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- The band of half-width `r` standing over a curve of a link at the height `h`. -/
def liftBand (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ) (i : Fin L.numCurves) :
    ℝ × ℝ → S.carrier × ℝ :=
  _root_.Skein.verticalBand (L.curve i) (h i) r

/-- The closed bands over the loops of a link. -/
abbrev liftLoop (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (i : Fin (Fintype.card (LoopIndex L))) : ℝ × ℝ → S.carrier × ℝ :=
  _root_.Skein.verticalBand (L.curve (loopOf L i)) (h (loopOf L i)) r

/-- The bands with ends over the arcs of a link. -/
abbrev liftArc (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (r : ℝ)
    (i : Fin (Fintype.card (ArcIndex L))) : ℝ × ℝ → S.carrier × ℝ :=
  _root_.Skein.verticalBand (L.curve (arcOf L i)) (h (arcOf L i)) r

namespace IsLiftHeight

variable {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}

/-- Meeting points of the curves have heights more than a width apart, except equal
parameters. -/
lemma separated (H : IsLiftHeight L h r) {i j : Fin L.numCurves} {s t : ℝ}
    (hs : s ∈ paramDomain (L.isArc i)) (ht : t ∈ paramDomain (L.isArc j))
    (e : L.curve i s = L.curve j t) :
    (i = j ∧ ∃ k : ℤ, t = s + k ∧ (L.isArc i = true → t = s)) ∨
      r + r < |h i s - h j t| := by
  rcases mem_innerDomain_or_eq_endParam hs with hs' | ⟨hi, a, rfl⟩
  · have hm : L.curve j t ∉ S.marked := e ▸ L.isTransverse.notMem_marked hs'
    have ht' := CurveDiagram.mem_innerDomain_of_notMem_marked ht hm
    by_cases hd : i = j ∧ ∃ k : ℤ, t = s + k
    · obtain ⟨rfl, k, hk⟩ := hd
      refine .inl ⟨rfl, k, hk, fun hi => ?_⟩
      rw [hi] at hs' ht'
      have h1 : (k : ℝ) < 1 := by linarith [hs'.1, ht'.2]
      have h2 : (-1 : ℝ) < k := by linarith [hs'.2, ht'.1]
      obtain rfl : k = 0 := by
        have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        omega
      simpa using hk
    · exact .inr (by linarith [H.crossing_gap i j s hs' t ht' e hd])
  · have hm : L.curve j t ∈ S.marked := e ▸ L.isTransverse.end_mem_marked hi a
    obtain ⟨hj, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 hm
    by_cases hd : i = j ∧ a = b
    · obtain ⟨rfl, rfl⟩ := hd
      exact .inl ⟨rfl, 0, by simp, fun _ => rfl⟩
    · exact .inr (by linarith [H.end_gap i hi a j hj b e hd])

/-- An arc is on the boundary exactly at its ends. -/
lemma curve_mem_boundary_iff (hS : S.BoundaryMarked) (L : Link S) {i : Fin L.numCurves} {t : ℝ}
    (hi : L.isArc i = true) (ht : t ∈ Icc (0 : ℝ) 1) :
    L.curve i t ∈ (𝓡∂ 2).boundary S.carrier ↔ t = 0 ∨ t = 1 := by
  refine ⟨fun hb => ?_, ?_⟩
  · have ht' : t ∈ paramDomain (L.isArc i) := by rw [hi]; exact ht
    rcases mem_innerDomain_or_eq_endParam ht' with h' | ⟨-, b, rfl⟩
    · exact absurd hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (L.isTransverse.isInteriorPoint h'))
    · cases b <;> simp [endParam]
  · rintro (rfl | rfl)
    · exact hS (L.isTransverse.end_mem_marked hi false)
    · exact hS (L.isTransverse.end_mem_marked hi true)

/-- A parameter in the unit interval is a parameter of every arc. -/
lemma mem_icc_param (L : Link S) (j : Fin (Fintype.card (ArcIndex L))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ paramDomain (L.isArc (arcOf L j)) := by
  rw [arcOf_isArc]; exact ht

/-- Every real is a parameter of every loop. -/
lemma mem_univ_param (L : Link S) (i : Fin (Fintype.card (LoopIndex L))) (t : ℝ) :
    t ∈ paramDomain (L.isArc (loopOf L i)) := by
  rw [loopOf_isArc]; exact mem_univ t

/-- Different numbers of arcs give different curves. -/
lemma arcOf_injective (L : Link S) : Function.Injective (arcOf L) := fun _ _ e =>
  (Fintype.equivFin (ArcIndex L)).symm.injective (Subtype.ext e)

/-- Different numbers of loops give different curves. -/
lemma loopOf_injective (L : Link S) : Function.Injective (loopOf L) := fun _ _ e =>
  (Fintype.equivFin (LoopIndex L)).symm.injective (Subtype.ext e)

/-- The bands over the curves parametrise a tangle with ends over the marked points. -/
theorem isTangleParam (hS : S.BoundaryMarked) (H : IsLiftHeight L h r) :
    _root_.Skein.IsTangleParam (𝓡∂ 2) (S.marked : Set S.carrier) (liftLoop L h r)
      (liftArc L h r) := by
  have hcl : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (L.curve (loopOf L i)) := fun i => by
    have := L.isTransverse.contMDiffOn (loopOf L i)
    rw [loopOf_isArc] at this
    exact contMDiffOn_univ.1 this
  have hsep := fun {i j : Fin L.numCurves} {s t : ℝ} => H.separated (i := i) (j := j) (s := s)
    (t := t)
  refine _root_.Skein.isTangleParam_verticalArcs (I := 𝓡∂ 2) ?_ ?_ ?_ ?_ ?_
    (fun _ => H.width_pos) ?_ ?_ ?_ ?_
  · refine _root_.Skein.isBandFamily_verticalBand (fun _ => H.width_pos) hcl (fun i => ?_)
      (fun i => L.isTransverse.periodic (loopOf_isArc L i))
      (fun i => H.periodic _ (loopOf_isArc L i)) (fun i t h0 => ?_) (fun i j s t e => ?_)
      (fun i t => L.isTransverse.isInteriorPoint ?_)
    · have := H.contDiffOn (loopOf L i)
      rw [loopOf_isArc] at this
      exact contDiffOn_univ.1 this
    · refine L.isTransverse.2.2.1 (loopOf L i) t (mem_univ_param L i t) ?_
      rw [curveVelocityWithin, loopOf_isArc]
      show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve (loopOf L i)) univ t (1 : ℝ) = 0
      rw [mfderivWithin_univ, h0]
      rfl
    · rcases hsep (mem_univ_param L i s) (mem_univ_param L j t) e with ⟨hij, k, hk, -⟩ | hg
      · exact .inl ⟨loopOf_injective L hij, k, hk⟩
      · exact .inr hg
    · rw [loopOf_isArc]; exact mem_univ t
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, s, σ, hσ, rfl⟩ hmem
    replace hσ : σ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hσ
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 hmem
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    rcases hsep (mem_icc_param L j hp.1) (mem_univ_param L i s) e1 with ⟨hij, -⟩ | hg
    · have h1 := arcOf_isArc L j
      rw [hij, loopOf_isArc] at h1
      exact Bool.false_ne_true h1
    · exact absurd (_root_.Skein.abs_sub_le_of_verticalArc_eq H.width_pos.le H.width_pos.le hp.2
        hσ e2) (not_le.2 hg)
  · intro j
    have := L.isTransverse.contMDiffOn (arcOf L j)
    rwa [arcOf_isArc] at this
  · intro j t ht h0
    refine L.isTransverse.2.2.1 (arcOf L j) t (mem_icc_param L j ht) ?_
    rw [curveVelocityWithin, arcOf_isArc]
    show mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (L.curve (arcOf L j)) (Icc 0 1) t (1 : ℝ) = 0
    rw [h0]
    rfl
  · intro j
    have := H.contDiffOn (arcOf L j)
    rwa [arcOf_isArc] at this
  · intro j j' t ht t' ht' e
    rcases hsep (mem_icc_param L j ht) (mem_icc_param L j' ht') e with ⟨hij, -, -, htt⟩ | hg
    · exact .inl ⟨arcOf_injective L hij, (htt (arcOf_isArc L j)).symm⟩
    · exact .inr hg
  · exact fun j t ht => curve_mem_boundary_iff hS L (arcOf_isArc L j) ht
  · exact fun j => ⟨L.isTransverse.end_mem_marked (arcOf_isArc L j) false,
      L.isTransverse.end_mem_marked (arcOf_isArc L j) true⟩
  · intro j j' t ht t' ht' hcomp
    have hI : ∀ {x : ℝ}, x ∈ ({0, 1} : Set ℝ) → x ∈ Icc (0 : ℝ) 1 := by
      rintro x (rfl | rfl) <;> simp
    have hmem : ∀ j, ∀ x ∈ ({0, 1} : Set ℝ), L.curve (arcOf L j) x ∈ S.marked := by
      rintro j x (rfl | rfl)
      · exact L.isTransverse.end_mem_marked (arcOf_isArc L j) false
      · exact L.isTransverse.end_mem_marked (arcOf_isArc L j) true
    have e : L.curve (arcOf L j) t = L.curve (arcOf L j') t' := by
      have h1 := mem_connectedComponentIn (F := (S.marked : Set S.carrier)) (hmem j t ht)
      rw [hcomp] at h1
      by_contra hne
      exact IsPreconnected.infinite_of_nontrivial isPreconnected_connectedComponentIn
        ⟨_, h1, _, mem_connectedComponentIn (hmem j' t' ht'), hne⟩
        (S.marked.finite_toSet.subset (connectedComponentIn_subset _ _))
    rcases hsep (mem_icc_param L j (hI ht)) (mem_icc_param L j' (hI ht')) e with
      ⟨hij, -, -, htt⟩ | hg
    · exact .inl ⟨arcOf_injective L hij, (htt (arcOf_isArc L j)).symm⟩
    · exact .inr hg

end IsLiftHeight

/-- The tangle of the marked surface over a link, at valid heights and width. -/
def liftTangle (hS : S.BoundaryMarked) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ}
    (H : IsLiftHeight L h r) : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier) :=
  ⟨(_root_.Skein.bandSystemSet (liftLoop L h r) (liftArc L h r),
      _root_.Skein.bandEnds (liftArc L h r) fun _ _ => ()),
    _, _, _, _, fun _ _ => (), H.isTangleParam hS, rfl, rfl⟩

/-- The points of the lift: over each curve, a segment of the vertical line. -/
lemma mem_liftTangle_iff (hS : S.BoundaryMarked) {L : Link S} {h : Fin L.numCurves → ℝ → ℝ}
    {r : ℝ} (H : IsLiftHeight L h r) {p : S.carrier × ℝ} :
    p ∈ (liftTangle hS H).1.1 ↔
      ∃ i, ∃ t ∈ paramDomain (L.isArc i), ∃ s ∈ Icc (-1 : ℝ) 1, liftBand L h r i (t, s) = p := by
  constructor
  · rintro (⟨i, t, s, hs, rfl⟩ | hp)
    · exact ⟨_, t, IsLiftHeight.mem_univ_param L i t, s, abs_le.1 hs, rfl⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, q.1, IsLiftHeight.mem_icc_param L j hq.1, q.2, hq.2, rfl⟩
  · rintro ⟨i, t, ht, s, hs, rfl⟩
    rcases hi : L.isArc i
    · refine .inl ⟨Fintype.equivFin (LoopIndex L) ⟨i, hi⟩, t, s, abs_le.2 hs, ?_⟩
      simp [liftLoop, liftBand, loopOf]
    · refine .inr (mem_iUnion.2 ⟨Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, (t, s), ?_, ?_⟩)
      · rw [hi] at ht
        exact ⟨ht, hs⟩
      · simp [liftArc, liftBand, arcOf]

/-- The ends of the lift are its points over the marked points. -/
lemma mem_liftTangle_ends_iff (hS : S.BoundaryMarked) {L : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r) (l : Unit)
    {p : S.carrier × ℝ} :
    p ∈ (liftTangle hS H).1.2 l ↔ p ∈ (liftTangle hS H).1.1 ∧ p.1 ∈ S.marked := by
  constructor
  · rintro ⟨j, s, hs, hp⟩
    have hp' : ∃ b : Bool, liftArc L h r j (endParam b, s) = p := by
      rcases hp with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨false, e⟩
      · exact ⟨true, e⟩
    obtain ⟨b, rfl⟩ := hp'
    refine ⟨.inr (mem_iUnion.2 ⟨j, _, ⟨?_, hs⟩, rfl⟩), ?_⟩
    · cases b <;> simp [endParam]
    · exact L.isTransverse.end_mem_marked (arcOf_isArc L j) b
  · rintro ⟨hp, hm⟩
    obtain ⟨i, t, ht, s, hs, rfl⟩ := (mem_liftTangle_iff hS H).1 hp
    obtain ⟨hi, b, rfl⟩ := (L.isTransverse.mem_marked_iff ht).1 hm
    refine ⟨Fintype.equivFin (ArcIndex L) ⟨i, hi⟩, s, hs, ?_⟩
    cases b
    · exact .inl ⟨Subsingleton.elim _ _, by simp [liftArc, arcOf, liftBand, endParam]⟩
    · exact .inr ⟨Subsingleton.elim _ _, by simp [liftArc, arcOf, liftBand, endParam]⟩

/-- Lifts with the same points are the same tangle. -/
lemma liftTangle_eq_of_bands_eq (hS : S.BoundaryMarked) {L L' : Link S}
    {h : Fin L.numCurves → ℝ → ℝ} {r : ℝ} (H : IsLiftHeight L h r)
    {h' : Fin L'.numCurves → ℝ → ℝ} {r' : ℝ} (H' : IsLiftHeight L' h' r')
    (e : (liftTangle hS H).1.1 = (liftTangle hS H').1.1) :
    liftTangle hS H = liftTangle hS H' := by
  refine Subtype.ext (Prod.ext e (funext fun l => Set.ext fun p => ?_))
  rw [mem_liftTangle_ends_iff, mem_liftTangle_ends_iff, e]

/-- Two choices of heights and width with the same order of the ends at each marked point give
isotopic tangles. -/
theorem isotopicB_liftTangle (hS : S.BoundaryMarked) {L : Link S}
    {h h' : Fin L.numCurves → ℝ → ℝ} {r r' : ℝ} (H : IsLiftHeight L h r)
    (H' : IsLiftHeight L h' r')
    (hord : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) →
      (h i (endParam a) < h j (endParam b) ↔ h' i (endParam a) < h' j (endParam b))) :
    (liftTangle hS H).IsotopicB (liftTangle hS H') := by
  set hu : ℝ → Fin L.numCurves → ℝ → ℝ := fun u i t => (1 - u) * h i t + u * h' i t
  set ru : ℝ → ℝ := fun u => (1 - u) * r + u * r'
  have e0 : ∀ i, hu 0 i = h i := fun i => by funext t; simp [hu]
  have e1 : ∀ i, hu 1 i = h' i := fun i => by funext t; simp [hu]
  refine ⟨_, _, fun u => liftLoop L (hu u) (ru u), fun u => liftArc L (hu u) (ru u),
    fun _ _ => (), ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu' => (H.lerp H' hord hu').isTangleParam hS, ?_, ?_⟩
  · have hl := L.isTransverse.contMDiffOn (loopOf L i)
    rw [loopOf_isArc] at hl
    have h1 := H.contDiffOn (loopOf L i)
    have h2 := H'.contDiffOn (loopOf L i)
    rw [loopOf_isArc] at h1 h2
    refine ((contMDiffOn_univ.1 hl).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.comp contDiff_snd))).prodMk
      (contMDiff_iff_contDiff.2 ?_)
    have := contDiffOn_univ.1 h1
    have := contDiffOn_univ.1 h2
    simp only [hu, ru]
    fun_prop
  · have hl := L.isTransverse.contMDiffOn (arcOf L j)
    rw [arcOf_isArc] at hl
    have h1 := H.contDiffOn (arcOf L j)
    have h2 := H'.contDiffOn (arcOf L j)
    rw [arcOf_isArc] at h1 h2
    have hmap : ∀ q ∈ (univ : Set ℝ) ×ˢ _root_.Skein.bandRect, (q : ℝ × ℝ × ℝ).2.1 ∈
        Icc (0 : ℝ) 1 := fun q hq => hq.2.1
    have hpr : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
    refine (hl.comp (contMDiff_iff_contDiff.2 hpr).contMDiffOn hmap).prodMk
      (contMDiffOn_iff_contDiffOn.2 ?_)
    exact (((contDiffOn_const.sub contDiffOn_fst).mul (h1.comp hpr.contDiffOn hmap)).add
      (contDiffOn_fst.mul (h2.comp hpr.contDiffOn hmap))).add
      ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).mul
          (contDiff_snd.comp contDiff_snd)).contDiffOn
  · simp [liftTangle, funext e0, ru]
  · simp [liftTangle, funext e1, ru]

/-- With heights read from one field and one width, links with the same points have the same
lift. -/
theorem liftTangle_field_eq (hS : S.BoundaryMarked) {L L' : Link S}
    {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ} (hG : IsLineField S G)
    (himg : L.image = L'.image) {r : ℝ} (H : IsLiftHeight L (fieldHeight G L) r)
    (H' : IsLiftHeight L' (fieldHeight G L') r) : liftTangle hS H = liftTangle hS H' := by
  refine liftTangle_eq_of_bands_eq hS H H' (Set.ext fun p => ?_)
  have key : ∀ (A A' : Link S) (HA : IsLiftHeight A (fieldHeight G A) r)
      (HA' : IsLiftHeight A' (fieldHeight G A') r), A.image = A'.image →
      p ∈ (liftTangle hS HA).1.1 → p ∈ (liftTangle hS HA').1.1 := by
    intro A A' HA HA' e hp
    obtain ⟨i, t, ht, s, hs, rfl⟩ := (mem_liftTangle_iff hS HA).1 hp
    have hu : A.IsStrandDirection i t
        ((bif decide (t = 1) then (-1 : ℝ) else 1) •
          curveVelocityWithin S (A.isArc i) (A.curve i) t) := by
      refine ⟨_, by cases decide (t = 1) <;> norm_num, fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩, rfl⟩
      · simp [h0]
      · simp [h1]
    obtain ⟨k, a, ha, hax, ρ, hρ, -, hρe⟩ :=
      (CurveDiagram.directions_eq_of_image_sdiff_eq (D := A.toCurveDiagram)
        (D' := A'.toCurveDiagram) isClosed_empty (by rw [e]) (notMem_empty (A.curve i t))).le
        (show _ ∈ A.directions (A.curve i t) from ⟨i, t, ht, rfl, hu⟩)
    refine (mem_liftTangle_iff hS HA').2 ⟨k, a, ha, s, hs, ?_⟩
    have hh : fieldHeight G A' k a = fieldHeight G A i t := by
      have h1 := hG.smul (A.curve i t) (curveVelocityWithin S (A.isArc i) (A.curve i) t)
        (bif decide (t = 1) then (-1 : ℝ) else 1) (by cases decide (t = 1) <;> norm_num)
      rw [hρe, hG.smul _ _ _ hρ] at h1
      simp only [fieldHeight, hax]
      exact h1
    simp [liftBand, _root_.Skein.verticalBand, hax, hh]
  exact ⟨key L L' H H' himg, key L' L H' H himg.symm⟩

end Canon.MarkedSurface
