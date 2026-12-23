/-
The colour of a curve of one pattern at the points of another.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Crossings

/-!
# Colours of curves

A closed curve of a pattern on a tetrahedron colours the points of its triangles off the curve mod
2. On an edge the colour counts the points of the curve from a vertex, whatever the triangle, and
along an arc of the other pattern it changes exactly at the crossings with the curve. So two curves
of two reduced patterns cross at most once in each triangle and an even number of times.

## Main definitions

* `SmithConjecture.Exchange.curveBit`, `SmithConjecture.Exchange.placeBit`: the colour.
* `SmithConjecture.Exchange.crossingsOn`: the crossings of two curves.

## Main results

* `SmithConjecture.Exchange.Setting.curveBit_onArc`: the colour along an arc.
* `SmithConjecture.Exchange.Setting.even_crossingsOn`: two curves cross evenly often.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {T F : Finset V} {C C' : Finset (Finset V × ℤ)} {x z : Finset V × ℤ}

/-- A curve is closed under the arcs of its tetrahedron. -/
theorem isClosedIn_of_mem (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T) : P.IsClosedIn T C := by
  obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hC
  exact Pattern.isClosedIn_curve hT y

/-- A curve of a reduced pattern meets an edge once. -/
theorem eq_of_mem_curve (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hx : x ∈ C) (hz : z ∈ C) (he : x.1 = z.1) : x = z := by
  obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hC
  obtain ⟨hx', hyx⟩ := Pattern.mem_curve.1 hx
  obtain ⟨hz', hyz⟩ := Pattern.mem_curve.1 hz
  exact congrArg Subtype.val (hR T hT ⟨x, hx'⟩ ⟨z, hz'⟩
    (Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm hyx) hyz) he)

/-- Two curves with a common point are one. -/
theorem curves_eq_of_mem (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T) (hC' : C' ∈ P.curvesIn T)
    (hx : x ∈ C) (hx' : x ∈ C') : C = C' := by
  obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hC
  obtain ⟨y', rfl⟩ := (Pattern.mem_curvesIn hT).1 hC'
  obtain ⟨_, e⟩ := Pattern.curve_eq_of_mem hT hx
  obtain ⟨_, e'⟩ := Pattern.curve_eq_of_mem hT hx'
  exact e.symm.trans e'

/-- A function that is constant along the arcs of a curve is constant on it. -/
theorem curve_const {M : Type*} (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (g : Finset V × ℤ → M) (hg : ∀ F w, P.IsIncidence F w → F ⊆ T → w ∈ C →
      g (P.partner F w) = g w) (hx : x ∈ C) (hz : z ∈ C) : g x = g z := by
  classical
  obtain ⟨y, rfl⟩ := (Pattern.mem_curvesIn hT).1 hC
  have hcl := Pattern.isClosedIn_curve (P := P) hT y
  have hsub : P.IsClosedIn T {w ∈ P.curve hT y | g w = g y} := by
    refine ⟨fun w hw => hcl.mem_pts w (Finset.mem_filter.1 hw).1,
      fun w hw => hcl.subset w (Finset.mem_filter.1 hw).1, fun w hw F hF hFT => ?_⟩
    obtain ⟨hw, e⟩ := Finset.mem_filter.1 hw
    exact Finset.mem_filter.2 ⟨hcl.partner_mem w hw F hF hFT, (hg F w
      (Pattern.isIncidence_of_mem_trianglesAt (hcl.mem_pts w hw) hF) hFT hw).trans e⟩
  have key := hsub.curve_subset hT (Finset.mem_filter.2 ⟨Pattern.self_mem_curve hT y, rfl⟩)
  exact (Finset.mem_filter.1 (key hx)).2.trans (Finset.mem_filter.1 (key hz)).2.symm

/-- The ends of the arcs of a curve in a triangle, one for each arc. -/
def arcEnds (P : K.Pattern) (C : Finset (Finset V × ℤ)) (F : Finset V) :
    Finset (Finset V × ℤ) :=
  {z ∈ C | (F, z) ∈ P.arcs}

/-- Membership in the ends. -/
theorem mem_arcEnds : z ∈ arcEnds P C F ↔ z ∈ C ∧ (F, z) ∈ P.arcs :=
  Finset.mem_filter

/-- An end in the arcs of a triangle is an incidence. -/
theorem isIncidence_of_mem_arcs (h : (F, x) ∈ P.arcs) : P.IsIncidence F x :=
  Pattern.mem_incidences.1 (Finset.mem_filter.1 h).1

/-- Sums over the points of a curve on a rim are sums over both ends of its arcs. -/
theorem sum_rim (hC : P.IsClosedIn T C) (hF : F ∈ K.triangles) (hFT : F ⊆ T)
    (g : Finset V × ℤ → ZMod 2) :
    ∑ w ∈ C with w.1 ⊆ F, g w = ∑ w ∈ arcEnds P C F, (g w + g (P.partner F w)) := by
  have inc : ∀ w ∈ {w ∈ C | w.1 ⊆ F}, P.IsIncidence F w := fun w hw =>
    ⟨hF, hC.mem_pts w (Finset.mem_filter.1 hw).1, (Finset.mem_filter.1 hw).2⟩
  have hmem : ∀ w ∈ C, P.IsIncidence F w → P.partner F w ∈ C := fun w hw hi =>
    hC.partner_mem w hw F (Finset.mem_filter.2 ⟨hF, hi.2.2⟩) hFT
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun w => (F, w) ∈ P.arcs),
    Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun w => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, arcEnds]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (isIncidence_of_mem_arcs h.2).2.2⟩, h.2⟩⟩
  · refine Finset.sum_nbij' (P.partner F) (P.partner F) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨hw, hn⟩ := Finset.mem_filter.1 hw
      exact mem_arcEnds.2 ⟨hmem w (Finset.mem_filter.1 hw).1 (inc w hw),
        (Pattern.mem_arcs_partner_iff (inc w hw)).2 hn⟩
    · intro w hw
      obtain ⟨hw, ha⟩ := mem_arcEnds.1 hw
      have hi := isIncidence_of_mem_arcs ha
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hmem w hw hi, hi.partner.2.2⟩,
        fun h => (Pattern.mem_arcs_partner_iff hi).1 h ha⟩
    · exact fun w hw => (inc w (Finset.mem_filter.1 hw).1).partner_partner
    · exact fun w hw => (isIncidence_of_mem_arcs (mem_arcEnds.1 hw).2).partner_partner
    · intro w hw
      rw [(inc w (Finset.mem_filter.1 hw).1).partner_partner]

/-- A curve of a reduced pattern has at most one arc in a triangle. -/
theorem eq_of_mem_arcEnds (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hFT : F ⊆ T) (hx : x ∈ arcEnds P C F) (hz : z ∈ arcEnds P C F) : x = z := by
  obtain ⟨hxC, hxa⟩ := mem_arcEnds.1 hx
  obtain ⟨hzC, hza⟩ := mem_arcEnds.1 hz
  have ix := isIncidence_of_mem_arcs hxa
  have iz := isIncidence_of_mem_arcs hza
  have hcl := isClosedIn_of_mem hT hC
  have hxp := hcl.partner_mem x hxC F (Finset.mem_filter.2 ⟨ix.1, ix.2.2⟩) hFT
  have hzp := hcl.partner_mem z hzC F (Finset.mem_filter.2 ⟨iz.1, iz.2.2⟩) hFT
  have one := fun {a b} => eq_of_mem_curve hR hT hC (x := a) (z := b)
  have nofar : x ≠ P.partner F z := fun e =>
    (Pattern.mem_arcs_partner_iff iz).1 (e ▸ hxa) hza
  by_contra hne
  obtain ⟨lo, hi, r, h₁, h₂, h₃, hxe, rfl⟩ :=
    exists_edge_triangle (card_of_mem_triangles ix.1) ix.2.2 (P.card_fst ix.2.1)
  have hne' : z.1 ≠ {lo, hi} := fun e => hne (one hxC hzC (hxe.trans e.symm))
  have hne'' : (P.partner {lo, hi, r} z).1 ≠ {lo, hi} :=
    fun e => nofar (one hxC hzp (hxe.trans e.symm))
  have k₁ := other_side h₁.ne h₂ h₃ iz.2.2 (P.card_fst iz.2.1) hne'
  have k₂ := other_side h₁.ne h₂ h₃ iz.partner.2.2 (P.card_fst iz.partner.2.1) hne''
  have k₃ := other_side h₁.ne h₂ h₃ ix.partner.2.2 (P.card_fst ix.partner.2.1)
    (hxe ▸ hR.partner_fst_ne ix)
  have hzz := hR.partner_fst_ne iz
  have hmeet : z.1 = (P.partner {lo, hi, r} x).1 ∨
      (P.partner {lo, hi, r} z).1 = (P.partner {lo, hi, r} x).1 := by
    rcases k₁ with e₁ | e₁ <;> rcases k₂ with e₂ | e₂ <;> rcases k₃ with e₃ | e₃ <;> simp_all
  rcases hmeet with e | e
  · exact nofar (by rw [one hzC hxp e, ix.partner_partner])
  · exact hne (iz.partner_inj ix (one hzp hxp e)).symm

/-- The colour of the curve `C` at a point of the triangle `F` of the tetrahedron `T`. -/
def curveBit (Q : K.Pattern) (s : Finset V × ℤ → ℝ) (T : Finset V) (C : Finset (Finset V × ℤ))
    (F : Finset V) (q : V → ℝ) : ZMod 2 :=
  if h : F.Nonempty then
    vertexColour T C (F.min' h) +
      ∑ z ∈ arcEnds Q C F, (sideBit Q s F z q + sideBit Q s F z (Pi.single (F.min' h) 1))
  else 0

open Classical in
/-- The colour of the curve `C` at the place `τ` of the edge `e`. -/
def placeBit (s : Finset V × ℤ → ℝ) (T : Finset V) (C : Finset (Finset V × ℤ)) (e : Finset V)
    (τ : ℝ) : ZMod 2 :=
  (if h : e.Nonempty then vertexColour T C (e.min' h) else 0) +
    (({c ∈ C | c.1 = e ∧ s c < τ}.card : ℕ) : ZMod 2)

/-- The colour depends only on the coordinates in the triangle. -/
theorem curveBit_congr {q q' : V → ℝ} (h : ∀ v ∈ F, q v = q' v) :
    curveBit Q s T C F q = curveBit Q s T C F q' := by
  unfold curveBit sideBit
  split_ifs
  · refine congrArg (_ + ·) (Finset.sum_congr rfl fun z hz => ?_)
    rw [arcSide_congr (isIncidence_of_mem_arcs (mem_arcEnds.1 hz).2) h]
  · rfl

open Classical in
/-- The sides at the two ends of an edge differ by the ends of the arc on it. -/
theorem sideBit_vertex (hR : Q.IsReduced) (hs : IsPlacing Q s) (hz : Q.IsIncidence F z)
    {p q : V} (hpq : p < q) (he : {p, q} ⊆ F) :
    sideBit Q s F z (Pi.single q 1) = sideBit Q s F z (Pi.single p 1) +
      (if ({p, q} : Finset V) = z.1 then 1 else 0) +
      (if ({p, q} : Finset V) = (Q.partner F z).1 then 1 else 0) := by
  have h := sideBit_location hR hs hz hpq he (τ := 1) ⟨zero_le_one, le_rfl⟩
    (fun h => (hs.lt_one z hz.2.1).ne h.2.symm)
    (fun h => (hs.lt_one _ hz.partner.2.1).ne h.2.symm)
  simp only [hs.lt_one z hz.2.1, hs.lt_one _ hz.partner.2.1, and_true] at h
  rw [← h]
  refine congrArg signBit (arcSide_congr hz fun v _ => ?_)
  rw [location_eq_combine hpq]
  ring

open Classical in
/-- **The colour on an edge** does not depend on the triangle. -/
theorem curveBit_location (hR : Q.IsReduced) (hs : IsPlacing Q s) (hT : T ∈ K.tets)
    (hC : Q.IsClosedIn T C) (hF : F ∈ K.triangles) (hFT : F ⊆ T) {e : Finset V} (he : e ⊆ F)
    (he2 : e.card = 2) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hoff : ∀ c ∈ C, c.1 = e → s c ≠ τ) :
    curveBit Q s T C F (location e τ) = placeBit s T C e τ := by
  obtain ⟨lo, hi, hlt, rfl⟩ : ∃ lo hi, lo < hi ∧ e = {lo, hi} :=
    let ⟨lo, hi, r, h₁, _, _, h, _⟩ := exists_edge_triangle (card_of_mem_triangles hF) he he2
    ⟨lo, hi, h₁, h⟩
  have hFne : F.Nonempty := ⟨lo, he (by simp)⟩
  rw [curveBit, dif_pos hFne, placeBit, dif_pos (insert_nonempty _ _),
    show ({lo, hi} : Finset V).min' (insert_nonempty _ _) = lo from
      le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ (by simp [hlt.le]))]
  set m := F.min' hFne
  have hmF : m ∈ F := Finset.min'_mem _ _
  have hend : ∀ z ∈ arcEnds Q C F, Q.IsIncidence F z ∧ z ∈ C ∧ Q.partner F z ∈ C := fun z hz => by
    obtain ⟨hz, ha⟩ := mem_arcEnds.1 hz
    have hi := isIncidence_of_mem_arcs ha
    exact ⟨hi, hz, hC.partner_mem z hz F (Finset.mem_filter.2 ⟨hF, hi.2.2⟩) hFT⟩
  have count : ∀ (e' : Finset V), e' ⊆ F → ∀ (R : Finset V × ℤ → Prop),
      (({c ∈ C | c.1 = e' ∧ R c}.card : ℕ) : ZMod 2) = ∑ z ∈ arcEnds Q C F,
        ((if e' = z.1 ∧ R z then 1 else 0) +
          if e' = (Q.partner F z).1 ∧ R (Q.partner F z) then 1 else 0) := by
    intro e' he' R
    rw [← sum_rim hC hF hFT fun c => if e' = c.1 ∧ R c then (1 : ZMod 2) else 0, Finset.sum_boole,
      Finset.filter_filter]
    refine congrArg (fun n : Finset _ => ((n.card : ℕ) : ZMod 2)) (Finset.filter_congr fun c _ =>
      ⟨fun h => ⟨h.1 ▸ he', h.1.symm, h.2⟩, fun h => ⟨h.2.1.symm, h.2.2⟩⟩)
  have hbase : vertexColour T C m + ∑ z ∈ arcEnds Q C F, (sideBit Q s F z (Pi.single lo 1) +
      sideBit Q s F z (Pi.single m 1)) = vertexColour T C lo := by
    rcases (F.min'_le lo (he (by simp))).lt_or_eq with hm | hm
    · have hsub : ({m, lo} : Finset V) ⊆ F := by
        simp [Finset.insert_subset_iff, hmF, he (show lo ∈ ({lo, hi} : Finset V) by simp)]
      rw [← hC.vertexColour_add hT (hFT hmF) (hFT (he (by simp))) hm]
      congr 1
      have hcnt := count _ hsub fun _ => True
      simp only [and_true] at hcnt
      rw [hcnt]
      refine Finset.sum_congr rfl fun z hz => ?_
      have solve : ∀ a i j : ZMod 2, a + i + j + a = i + j := by decide
      simp only [sideBit_vertex hR hs (hend z hz).1 hm hsub]
      exact solve _ _ _
    · rw [show m = lo from hm]
      simp [CharTwo.add_self_eq_zero]
  rw [count _ he fun c => s c < τ, ← hbase, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun z hz => ?_)
  obtain ⟨hi', h₁, h₂⟩ := hend z hz
  rw [sideBit_location hR hs hi' hlt he ⟨hτ.1.le, hτ.2.le⟩
    (fun h => hoff z h₁ h.1.symm h.2.symm) (fun h => hoff _ h₂ h.1.symm h.2.symm)]
  have solve : ∀ a b i j : ZMod 2, a + i + j + b = a + b + (i + j) := by decide
  exact solve _ _ _ _

/-- The colour of a curve of `Q` at the points of `P`. -/
theorem Setting.curveBit_end (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : Q.IsClosedIn T C)
    (hx : P.IsIncidence F x) (hFT : F ⊆ T) :
    curveBit Q s T C F (location x.1 (t x)) = placeBit s T C x.1 (t x) :=
  curveBit_location h.right_reduced h.right_placing hT hC hx.1 hFT hx.2.2 (P.card_fst hx.2.1)
    ⟨h.left_placing.pos x hx.2.1, h.left_placing.lt_one x hx.2.1⟩
    fun c hc e e' => h.noCommon x hx.2.1 c (hC.mem_pts c hc) e.symm e'.symm

/-- **The colour along an arc** of the other pattern changes at the crossings with the curve. -/
theorem Setting.curveBit_onArc (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : Q.IsClosedIn T C)
    (hx : P.IsIncidence F x) (hFT : F ⊆ T) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hne : ∀ z ∈ arcEnds Q C F, a ≠ meetParam P t Q s (F, x, z)) :
    curveBit Q s T C F (onArc P t F x a) = placeBit s T C x.1 (t x) +
      ∑ z ∈ arcEnds Q C F, if Separates Q s P t (F, z, x) then
        (if meetParam P t Q s (F, x, z) < a then 1 else 0) else 0 := by
  rw [← h.curveBit_end hT hC hx hFT]
  have hFne : F.Nonempty := Finset.card_pos.1 (by rw [card_of_mem_triangles hx.1]; omega)
  simp only [curveBit, dif_pos hFne]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun z hz => ?_)
  rw [h.sideBit_onArc hx (isIncidence_of_mem_arcs (mem_arcEnds.1 hz).2) ha (hne z hz)]
  ring

/-- The colours at the two ends of an arc differ by its crossings with the curve. -/
theorem Setting.placeBit_partner (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : Q.IsClosedIn T C)
    (hx : P.IsIncidence F x) (hFT : F ⊆ T) :
    placeBit s T C x.1 (t x) + placeBit s T C (P.partner F x).1 (t (P.partner F x)) =
      ∑ z ∈ arcEnds Q C F, if Separates Q s P t (F, z, x) then 1 else 0 := by
  have lt_one : ∀ z ∈ arcEnds Q C F, Separates Q s P t (F, z, x) →
      meetParam P t Q s (F, x, z) < 1 := by
    intro z hz hs
    obtain ⟨b, hb, a, ha, e⟩ :=
      (h.symm.separates_iff (isIncidence_of_mem_arcs (mem_arcEnds.1 hz).2) hx).1 hs
    rw [← h.eq_meetParam hx (isIncidence_of_mem_arcs (mem_arcEnds.1 hz).2)
      fun v hv => (e v hv).symm]
    exact ha.2
  have ne_one : ∀ z ∈ arcEnds Q C F, (1 : ℝ) ≠ meetParam P t Q s (F, x, z) := by
    intro z hz e
    have hi := isIncidence_of_mem_arcs (mem_arcEnds.1 hz).2
    have hA := h.arcSide_end_ne hx hi
    have hB := h.arcSide_end_ne hx.partner hi
    simp only [meetParam] at e
    rcases eq_or_ne (arcSide Q s F z (location x.1 (t x)) -
        arcSide Q s F z (location (P.partner F x).1 (t (P.partner F x)))) 0 with h0 | h0
    · rw [h0, div_zero] at e
      exact one_ne_zero e
    · exact hB (by linarith [(eq_div_iff h0).1 e])
  have hkey := h.curveBit_onArc hT hC hx hFT (a := 1) ⟨zero_le_one, le_rfl⟩ ne_one
  rw [curveBit_congr (q' := location (P.partner F x).1 (t (P.partner F x)))
      (fun v _ => by simp [onArc]),
    h.curveBit_end hT hC hx.partner hFT] at hkey
  have hs : ∑ z ∈ arcEnds Q C F, (if Separates Q s P t (F, z, x) then
      (if meetParam P t Q s (F, x, z) < 1 then (1 : ZMod 2) else 0) else 0) =
      ∑ z ∈ arcEnds Q C F, if Separates Q s P t (F, z, x) then 1 else 0 :=
    Finset.sum_congr rfl fun z hz => by
      split_ifs with h₁ h₂
      exacts [rfl, absurd (lt_one z hz h₁) h₂, rfl]
  rw [hs] at hkey
  rw [hkey]
  have solve : ∀ a b : ZMod 2, a + (a + b) = b := by decide
  exact solve _ _

/-- The colour of a curve is constant along the other curves of its pattern. -/
theorem placeBit_curve_const (hR : Q.IsReduced) (hs : IsPlacing Q s) (hT : T ∈ K.tets)
    (hC : C ∈ Q.curvesIn T) (hC' : C' ∈ Q.curvesIn T) (hne : C' ≠ C) (hx : x ∈ C') (hz : z ∈ C') :
    placeBit s T C x.1 (s x) = placeBit s T C z.1 (s z) := by
  have hcl := isClosedIn_of_mem hT hC
  have hcl' := isClosedIn_of_mem hT hC'
  refine curve_const hT hC' (fun w => placeBit s T C w.1 (s w)) (fun F w hi hFT hw => ?_) hx hz
  have hnot : ∀ {y}, y ∈ C' → y ∉ C := fun hy hy' => hne (curves_eq_of_mem hT hC' hC hy hy')
  have off : ∀ {y}, y ∈ C' → ∀ c ∈ C, c.1 = y.1 → s c ≠ s y := fun {y} hy c hc e e' =>
    hnot hy (hs.eq_of_eq (hcl.mem_pts c hc) (hcl'.mem_pts y hy) e e' ▸ hc)
  have hwp : Q.partner F w ∈ C' :=
    hcl'.partner_mem w hw F (Finset.mem_filter.2 ⟨hi.1, hi.2.2⟩) hFT
  show placeBit s T C (Q.partner F w).1 (s (Q.partner F w)) = placeBit s T C w.1 (s w)
  rw [← curveBit_location hR hs hT hcl hi.1 hFT hi.2.2 (Q.card_fst hi.2.1)
      ⟨hs.pos w hi.2.1, hs.lt_one w hi.2.1⟩ (off hw),
    ← curveBit_location hR hs hT hcl hi.1 hFT hi.partner.2.2 (Q.card_fst hi.partner.2.1)
      ⟨hs.pos _ hi.partner.2.1, hs.lt_one _ hi.partner.2.1⟩ (off hwp)]
  simp only [curveBit]
  split_ifs
  · refine congrArg (_ + ·) (Finset.sum_congr rfl fun c hc => congrArg (· + _) ?_)
    obtain ⟨hc, hca⟩ := mem_arcEnds.1 hc
    have hic := isIncidence_of_mem_arcs hca
    have n₁ : w ≠ c := fun e => hnot hw (e ▸ hc)
    have n₂ : w ≠ Q.partner F c := fun e => hnot hw
      (e ▸ hcl.partner_mem c hc F (Finset.mem_filter.2 ⟨hic.1, hic.2.2⟩) hFT)
    have := sideBit_onArc_self hR hs hic hi n₁ n₂ (a := 1) ⟨zero_le_one, le_rfl⟩
    rwa [sideBit, arcSide_congr hic (q' := location (Q.partner F w).1 (s (Q.partner F w)))
      fun v _ => by simp [onArc]] at this
  · rfl

/-- The crossings of two curves of a tetrahedron. -/
def crossingsOn (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (T : Finset V) (C C' : Finset (Finset V × ℤ)) : Finset (ArcPair V) :=
  {c ∈ crossings P t Q s | c.1 ⊆ T ∧ c.2.1 ∈ C ∧ c.2.2 ∈ C'}

/-- Two curves cross at most once in a triangle. -/
theorem Setting.crossingsOn_inj (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hC' : C' ∈ Q.curvesIn T) {c c' : ArcPair V} (hc : c ∈ crossingsOn P t Q s T C C')
    (hc' : c' ∈ crossingsOn P t Q s T C C') (hF : c.1 = c'.1) : c = c' := by
  obtain ⟨hc, hs, h₁, h₂⟩ := Finset.mem_filter.1 hc
  obtain ⟨hc', -, h₁', h₂'⟩ := Finset.mem_filter.1 hc'
  obtain ⟨F, x, z⟩ := c
  obtain ⟨F', x', z'⟩ := c'
  obtain rfl : F = F' := hF
  obtain ⟨-, -, a₁, a₂, -⟩ := mem_crossings.1 hc
  obtain ⟨-, -, a₁', a₂', -⟩ := mem_crossings.1 hc'
  obtain rfl : x = x' := eq_of_mem_arcEnds h.left_reduced hT hC hs (mem_arcEnds.2 ⟨h₁, a₁⟩)
    (mem_arcEnds.2 ⟨h₁', a₁'⟩)
  obtain rfl : z = z' := eq_of_mem_arcEnds h.right_reduced hT hC' hs (mem_arcEnds.2 ⟨h₂, a₂⟩)
    (mem_arcEnds.2 ⟨h₂', a₂'⟩)
  rfl

/-- The crossings of two curves in one triangle are the pairs of their arcs there that cross. -/
theorem Setting.card_crossingsOn_in (h : Setting P t Q s) (hFT : F ⊆ T) :
    {c ∈ crossingsOn P t Q s T C C' | c.1 = F}.card =
      {p ∈ arcEnds P C F ×ˢ arcEnds Q C' F | Separates Q s P t (F, p.2, p.1)}.card := by
  classical
  have hinj : Function.Injective fun p : (Finset V × ℤ) × (Finset V × ℤ) => (F, p.1, p.2) :=
    fun p p' e => Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).1
      (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2
  refine Eq.trans (congrArg Finset.card ?_) (Finset.card_image_of_injective _ hinj)
  ext c
  simp only [crossingsOn, Finset.mem_filter, Finset.mem_image, Finset.mem_product, mem_arcEnds]
  constructor
  · rintro ⟨⟨hc, -, h₁, h₂⟩, rfl⟩
    obtain ⟨i₁, i₂, a₁, a₂, hs⟩ := mem_crossings.1 hc
    exact ⟨(c.2.1, c.2.2), ⟨⟨⟨h₁, a₁⟩, h₂, a₂⟩, (h.separates_flip i₁ i₂).2 hs⟩, rfl⟩
  · rintro ⟨p, ⟨⟨⟨h₁, a₁⟩, h₂, a₂⟩, hs⟩, rfl⟩
    have i₁ := isIncidence_of_mem_arcs a₁
    have i₂ := isIncidence_of_mem_arcs a₂
    exact ⟨⟨mem_crossings.2 ⟨i₁, i₂, a₁, a₂, (h.separates_flip i₁ i₂).1 hs⟩, hFT, h₁, h₂⟩, rfl⟩

/-- **Two curves cross an even number of times.** -/
theorem Setting.even_crossingsOn (h : Setting P t Q s) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hC' : C' ∈ Q.curvesIn T) :
    ((crossingsOn P t Q s T C C').card : ZMod 2) = 0 := by
  classical
  have hcl := isClosedIn_of_mem hT hC
  have hcl' := isClosedIn_of_mem hT hC'
  let g := fun x : Finset V × ℤ => placeBit s T C' x.1 (t x)
  have step : ∀ F ∈ {F ∈ K.triangles | F ⊆ T},
      (({c ∈ crossingsOn P t Q s T C C' | c.1 = F}.card : ℕ) : ZMod 2) =
        ∑ x ∈ C with x.1 ⊆ F, g x := by
    intro F hF
    obtain ⟨hF, hFT⟩ := Finset.mem_filter.1 hF
    rw [sum_rim hcl hF hFT]
    rw [Finset.sum_congr rfl fun x hx =>
      h.placeBit_partner hT hcl' (isIncidence_of_mem_arcs (mem_arcEnds.1 hx).2) hFT]
    rw [← Finset.sum_product' (f := fun x z => if Separates Q s P t (F, z, x) then (1 : ZMod 2)
      else 0), Finset.sum_boole, h.card_crossingsOn_in hFT]
  rw [Finset.card_eq_sum_card_fiberwise (s := crossingsOn P t Q s T C C') (f := Prod.fst)
    (t := {F ∈ K.triangles | F ⊆ T})
    fun c hc => Finset.mem_filter.2 ⟨(mem_crossings.1 (Finset.mem_filter.1 hc).1).1.1,
      (Finset.mem_filter.1 hc).2.1⟩, Nat.cast_sum, Finset.sum_congr rfl step]
  simp only [Finset.sum_filter (s := C)]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x hx => ?_
  have heq : {F ∈ K.triangles | F ⊆ T ∧ x.1 ⊆ F} = {F ∈ K.trianglesAt x.1 | F ⊆ T} := by
    ext F
    simp only [Finset.mem_filter, TetraComplex.trianglesAt]
    tauto
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.sum_const, heq,
    sum_trianglesAt_in (Finset.mem_filter.2 ⟨hT, hcl.subset x hx⟩) (P.card_fst (hcl.mem_pts x hx)),
    two_nsmul]
  exact CharTwo.add_self_eq_zero _

end SmithConjecture.Exchange
