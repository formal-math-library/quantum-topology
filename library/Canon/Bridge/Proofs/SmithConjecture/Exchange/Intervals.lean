/-
Intervals between mates.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Mates

/-!
# Intervals between mates

The mates on one curve of a tetrahedron are laminar: a step function that jumps only at a crossing
and its mate takes the same value at every other crossing and at its mate. For two crossings of
two curves it is the colour of the second curve. For four, a crossing between a shared edge and a
crossing of the two curves belongs to an arc that starts between their points on the edge, and so
crosses between them in the other triangle too.

## Main definitions

* `SmithConjecture.Exchange.pairJump`: the jumps at two crossings.

## Main results

* `SmithConjecture.Exchange.Setting.exists_interval`: mates are laminar.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P Q : K.Pattern}
  {t s : Finset V × ℤ → ℝ} {T F : Finset V} {C C' : Finset (Finset V × ℤ)} {x z : Finset V × ℤ}
  {c d : ArcPair V}

/-- The curve through a point is the curve through its partner. -/
theorem curveAt_partner (hT : T ∈ K.tets) (hx : P.IsIncidence F x) (hFT : F ⊆ T) :
    curveAt P T (P.partner F x) = curveAt P T x :=
  have h := curveAt_spec hT hx.2.1 (hx.2.2.trans hFT)
  curveAt_eq hT h.1 ((isClosedIn_of_mem hT h.1).partner_mem x h.2 F
    (Finset.mem_filter.2 ⟨hx.1, hx.2.2⟩) hFT)

/-- A point of a curve in a triangle is an end of its arc there. -/
theorem eq_or_eq_partner (hR : P.IsReduced) (hT : T ∈ K.tets) (hC : C ∈ P.curvesIn T)
    (hFT : F ⊆ T) (hx : x ∈ arcEnds P C F) (hz : z ∈ C) (hzF : z.1 ⊆ F) :
    z = x ∨ z = P.partner F x := by
  have hcl := isClosedIn_of_mem hT hC
  have hF := (isIncidence_of_mem_arcs (mem_arcEnds.1 hx).2).1
  have hi : P.IsIncidence F z := ⟨hF, hcl.mem_pts z hz, hzF⟩
  obtain ⟨y, hy, e⟩ := exists_rep hi
  have iy := isIncidence_of_mem_arcs hy
  have hyC : y ∈ C := by
    rcases e with e | e
    · exact e ▸ hz
    · rw [e] at hz
      simpa [iy.partner_partner] using
        hcl.partner_mem _ hz F (Finset.mem_filter.2 ⟨hF, iy.partner.2.2⟩) hFT
  rwa [eq_of_mem_arcEnds hR hT hC hFT hx (mem_arcEnds.2 ⟨hyC, hy⟩)]

/-- Arcs separate one another alike from all their ends. -/
theorem Setting.separates_ends (h : Setting P t Q s) {p p' : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hz : Q.IsIncidence F z) (hp : p = x ∨ p = P.partner F x)
    (hp' : p' = z ∨ p' = Q.partner F z) :
    Separates P t Q s (F, p, p') ↔ Separates P t Q s (F, x, z) := by
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
  · rfl
  · exact h.separates_partner_right hx hz
  · exact h.separates_partner_left hx hz
  · exact (h.separates_partner_right hx.partner hz).trans (h.separates_partner_left hx hz)

/-- The parameter of a crossing seen from an end of its first arc. -/
theorem Setting.meetParam_ends (h : Setting P t Q s) {p p' : Finset V × ℤ}
    (hx : P.IsIncidence F x) (hz : Q.IsIncidence F z) (hs : Separates P t Q s (F, x, z))
    (hp : p = x ∨ p = P.partner F x) (hp' : p' = z ∨ p' = Q.partner F z) :
    meetParam P t Q s (F, p, p') =
      if p = x then meetParam P t Q s (F, x, z) else 1 - meetParam P t Q s (F, x, z) := by
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
  · rw [if_pos rfl]
  · rw [if_pos rfl, h.meetParam_partner_right hx hz hs]
  · rw [if_neg hx.partner_ne, h.meetParam_partner_left hx hz hs]
  · rw [if_neg hx.partner_ne, h.meetParam_partner_right hx.partner hz
      ((h.separates_partner_left hx hz).2 hs), h.meetParam_partner_left hx hz hs]

/-- An arc that crosses between a point of two curves and their crossing on one of its triangles
crosses so in the other triangle too. -/
theorem Setting.exists_opposite (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hC : C ∈ P.curvesIn T) (hC' : C' ∈ Q.curvesIn T) {p p' : Finset V × ℤ} (hp : p ∈ C)
    (hp' : p' ∈ C') (he : p.1 = p'.1) {k k' : ArcPair V} (hk : k ∈ crossingsOn P t Q s T C C')
    (hk' : k' ∈ crossingsOn P t Q s T C C') (hpk : p.1 ⊆ k.1) (hpk' : p.1 ⊆ k'.1)
    (hd : d ∈ crossings P t Q s) (hdF : d.1 = k.1) (hdx : d.2.1 = k.2.1) (hne : d ≠ k)
    (hlt : meetParam P t Q s (k.1, p, d.2.2) < meetParam P t Q s (k.1, p, k.2.2)) :
    ∃ d' ∈ crossings P t Q s, d'.1 = k'.1 ∧ d'.2.1 = k'.2.1 ∧ d' ≠ k' ∧
      curveAt Q T d'.2.2 = curveAt Q T d.2.2 ∧
        meetParam P t Q s (k'.1, p, d'.2.2) < meetParam P t Q s (k'.1, p, k'.2.2) := by
  obtain ⟨F, x, z⟩ := k
  obtain ⟨G, x', z'⟩ := k'
  obtain ⟨F', x'', y⟩ := d
  obtain rfl : F' = F := hdF
  obtain rfl : x'' = x := hdx
  obtain ⟨hk, hFT, hxC, hzC⟩ := Finset.mem_filter.1 hk
  obtain ⟨hk', hGT, hxC', hzC'⟩ := Finset.mem_filter.1 hk'
  obtain ⟨ix, iz, ax, az, hs⟩ := mem_crossings.1 hk
  obtain ⟨ix', iz', ax', az', hs'⟩ := mem_crossings.1 hk'
  obtain ⟨-, iy, -, ay, hsy⟩ := mem_crossings.1 hd
  dsimp only at *
  have pe := eq_or_eq_partner h.left_reduced hT hC hFT (mem_arcEnds.2 ⟨hxC, ax⟩) hp hpk
  have pe' := eq_or_eq_partner h.right_reduced hT hC' hFT (mem_arcEnds.2 ⟨hzC, az⟩) hp'
    (he ▸ hpk)
  have qe := eq_or_eq_partner h.left_reduced hT hC hGT (mem_arcEnds.2 ⟨hxC', ax'⟩) hp hpk'
  have qe' := eq_or_eq_partner h.right_reduced hT hC' hGT (mem_arcEnds.2 ⟨hzC', az'⟩) hp'
    (he ▸ hpk')
  have hpF : P.IsIncidence F' p := ⟨ix.1, (isClosedIn_of_mem hT hC).mem_pts p hp, hpk⟩
  have hpG : P.IsIncidence G p := ⟨ix'.1, (isClosedIn_of_mem hT hC).mem_pts p hp, hpk'⟩
  have hqF : Q.IsIncidence F' p' :=
    ⟨ix.1, (isClosedIn_of_mem hT hC').mem_pts p' hp', he ▸ hpk⟩
  have hqG : Q.IsIncidence G p' :=
    ⟨ix'.1, (isClosedIn_of_mem hT hC').mem_pts p' hp', he ▸ hpk'⟩
  have hyz : y ≠ z := fun e => hne (by rw [e])
  have hyz' : y ≠ Q.partner F' z := fun e => (Pattern.mem_arcs_partner_iff iz).1 (e ▸ ay) az
  have n₁ : y ≠ p' := fun e => pe'.elim (fun e' => hyz (e.trans e')) fun e' => hyz' (e.trans e')
  have n₂ : y ≠ Q.partner F' p' := fun e => pe'.elim (fun e' => hyz' (e' ▸ e))
    fun e' => hyz (by rw [e, e', iz.partner_partner])
  rw [← (h.meetParam_ends ix iz hs pe pe').trans (h.meetParam_ends ix iz hs pe (Or.inl rfl)).symm]
    at hlt
  obtain ⟨Z, hZ, hZC, hZe, hbet⟩ : ∃ Z, Q.IsIncidence F' Z ∧
      curveAt Q T Z = curveAt Q T y ∧ Z.1 = p.1 ∧
        s Z ∈ Set.Ioo (min (t p) (s p')) (max (t p) (s p')) := by
    rcases h.exists_between_of_crossing hpF hqF he ((h.separates_ends ix iz pe pe').2 hs) iy n₁ n₂
      ((h.separates_ends ix iy pe (Or.inl rfl)).2 hsy) hlt with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact ⟨y, iy, rfl, e₁, e₂⟩
    · exact ⟨_, iy.partner, curveAt_partner hT iy hFT, e₁, e₂⟩
  have hZG : Q.IsIncidence G Z := ⟨ix'.1, hZ.2.1, hZe ▸ hpk'⟩
  have hsq := (h.separates_ends ix' iz' qe qe').2 hs'
  obtain ⟨hsZ, hltZ⟩ := h.crossing_of_between hpG hqG he hsq hZG hZe hbet
  obtain ⟨w, hw, hwZ⟩ := exists_rep hZG
  have iw := isIncidence_of_mem_arcs hw
  have hsw : Separates P t Q s (G, x', w) := (h.separates_ends ix' iw qe hwZ).1 hsZ
  have e₁ : meetParam P t Q s (G, p, w) < meetParam P t Q s (G, p, z') := by
    rw [h.meetParam_ends ix' iw hsw qe (Or.inl rfl),
      h.meetParam_ends ix' iz' hs' qe (Or.inl rfl), ← h.meetParam_ends ix' iw hsw qe hwZ,
      ← h.meetParam_ends ix' iz' hs' qe qe']
    exact hltZ
  refine ⟨(G, x', w), mem_crossings.2 ⟨ix', iw, ax', hw, hsw⟩, rfl, rfl,
    fun e => e₁.ne (by rw [show w = z' from congrArg (fun a : ArcPair V => a.2.2) e]), ?_, e₁⟩
  rw [← hZC]
  rcases hwZ with e | e
  · rw [e]
  · rw [e, curveAt_partner hT iw hGT]

/-- The jumps at two crossings. -/
def pairJump (c d : ArcPair V) (a : ArcPair V) : ZMod 2 := if a = c ∨ a = d then 1 else 0

/-- The jumps at two crossings on an arc through one of them. -/
theorem sum_pairJump {S : Finset (ArcPair V)} (h : d ∉ S) :
    ∑ a ∈ S, pairJump c d a = if c ∈ S then 1 else 0 := by
  rw [← Finset.sum_ite_eq' S c fun _ => (1 : ZMod 2)]
  exact Finset.sum_congr rfl fun a ha =>
    if_congr (or_iff_left fun (e : a = d) => h (e ▸ ha)) rfl rfl

/-- The jumps at two crossings do not depend on their order. -/
theorem pairJump_comm : pairJump c d = pairJump d c :=
  funext fun _ => if_congr or_comm rfl rfl

/-- Two crossings of a family are in two triangles. -/
theorem Setting.fst_ne_of_mem (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) (hd : d ∈ mateFamily P t Q s T c) (hne : d ≠ c) :
    d.1 ≠ c.1 := fun e =>
  hne (h.crossingsOn_inj hT (curves_at hT hc hcT).1.1 (curves_at hT hc hcT).2.1 hd
    (mem_mateFamily_self hT hc hcT) e)

/-- A step function that is one between a crossing of four and its mate. -/
theorem Setting.exists_interval_four (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) (h4 : (mateFamily P t Q s T c).card = 4) :
    ∃ g, IsStep P t Q s T (curveAt P T c.2.1) g (pairJump c (mate P t Q s T c)) ∧
      ∀ d ∈ crossingsIn P t Q s T (curveAt P T c.2.1), d ≠ c → d ≠ mate P t Q s T c →
        before P t Q s g (pairJump c (mate P t Q s T c)) d =
          before P t Q s g (pairJump c (mate P t Q s T c)) (mate P t Q s T d) := by
  classical
  obtain ⟨hm, hmne, hedge⟩ := h.mate_spec hT hc hcT
  obtain ⟨e, he, hec, hem⟩ := hedge h4
  set m := mate P t Q s T c with hmdef
  set C := curveAt P T c.2.1 with hCdef
  set C' := curveAt Q T c.2.2 with hC'def
  set J := pairJump c m with hJ
  obtain ⟨⟨hC, -⟩, hC', -⟩ := curves_at hT hc hcT
  obtain ⟨k₁, k₂, -⟩ := (h.card_mateFamily hT hc hcT).2 h4
  obtain ⟨-, -, hspec⟩ := sharedEdge_spec h.left_reduced h.right_reduced hT hC hC' k₁ k₂
  obtain ⟨heT, he2, heC, heC'⟩ := hspec e he
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.1 heC
  obtain ⟨p', hp', hpe'⟩ := Finset.mem_image.1 heC'
  have hself : c ∈ crossingsOn P t Q s T C C' := mem_mateFamily_self hT hc hcT
  have hFG : m.1 ≠ c.1 := h.fst_ne_of_mem hT hc hcT hm hmne
  have hmT : m.1 ⊆ T := (Finset.mem_filter.1 hm).2.1
  -- only the two triangles contain the edge
  have faces : ∀ {G}, G ∈ K.triangles → G ⊆ T → e ⊆ G → G = c.1 ∨ G = m.1 := by
    intro G hG hGT heG
    by_contra hG'
    rw [not_or] at hG'
    have sub : ({c.1, m.1, G} : Finset (Finset V)) ⊆ {F ∈ K.trianglesAt e | F ⊆ T} := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter,
        TetraComplex.trianglesAt]
      exact ⟨⟨⟨(mem_crossings.1 hc).1.1, hec⟩, hcT⟩,
        ⟨⟨(mem_crossings.1 (Finset.mem_filter.1 hm).1).1.1, hem⟩, hmT⟩, ⟨hG, heG⟩, hGT⟩
    have := Finset.card_le_card sub
    rw [sum_trianglesAt_in (Finset.mem_filter.2 ⟨hT, heT⟩) he2,
      Finset.card_insert_of_notMem (by simp [hFG.symm, Ne.symm hG'.1]),
      Finset.card_pair (Ne.symm hG'.2)] at this
    omega
  have jump : ∀ {F x} {k k' : ArcPair V}, k ∈ crossingsOn P t Q s T C C' →
      J = pairJump k k' → k'.1 ≠ k.1 → k.1 = F → x ∈ arcEnds P C F →
      x = k.2.1 ∧ ∀ (R : ArcPair V → Prop) [DecidablePred R],
        ∑ a ∈ onChord P t Q s F x with R a, J a = if R k then 1 else 0 := by
    intro F x k k' hk eJ hkk hkF hx
    obtain ⟨hk, hkT, hkC, -⟩ := Finset.mem_filter.1 hk
    subst hkF
    obtain rfl : x = k.2.1 := eq_of_mem_arcEnds h.left_reduced hT hC hkT hx
      (mem_arcEnds.2 ⟨hkC, (mem_crossings.1 hk).2.2.1⟩)
    refine ⟨rfl, fun R _ => ?_⟩
    rw [eJ, sum_pairJump fun hk' => hkk (mem_onChord.1 (Finset.mem_filter.1 hk').1).2.1]
    simp [mem_onChord_self hk]
  have none_ : ∀ {F} {S : Finset (ArcPair V)}, (∀ a ∈ S, a.1 = F) → F ≠ c.1 → F ≠ m.1 →
      ∑ a ∈ S, J a = 0 := fun hS n₁ n₂ => Finset.sum_eq_zero fun a ha => if_neg (by
        rintro (rfl | rfl)
        exacts [n₁ (hS a ha).symm, n₂ (hS _ ha).symm])
  let g : Finset V × ℤ → ZMod 2 := fun x => if x = p then 1 else 0
  have off : ∀ {F x}, P.IsIncidence F x → F ⊆ T → F ≠ c.1 → F ≠ m.1 → g x = 0 :=
    fun hi hFT n₁ n₂ => if_neg fun e' => by
      rcases faces hi.1 hFT (hpe ▸ e' ▸ hi.2.2) with e'' | e''
      exacts [n₁ e'', n₂ e'']
  have val : ∀ {k k' d : ArcPair V}, k ∈ crossingsOn P t Q s T C C' → J = pairJump k k' →
      k'.1 ≠ k.1 → e ⊆ k.1 → d ∈ crossings P t Q s → d.1 = k.1 → d.2.1 = k.2.1 → d ≠ k →
      before P t Q s g J d =
        if meetParam P t Q s (k.1, p, d.2.2) < meetParam P t Q s (k.1, p, k.2.2) then 1 else 0 := by
    intro k k' d hk eJ hkk hek hd hdF hdx hne
    obtain ⟨hkc, hkT, hkC, -⟩ := Finset.mem_filter.1 hk
    obtain ⟨ix, iz, ax, -, hs⟩ := mem_crossings.1 hkc
    obtain ⟨-, iy, -, -, hsy⟩ := mem_crossings.1 hd
    have pe := eq_or_eq_partner h.left_reduced hT hC hkT (mem_arcEnds.2 ⟨hkC, ax⟩) hp (hpe ▸ hek)
    have hpar : meetParam P t Q s d ≠ meetParam P t Q s k := fun e' =>
      hne (h.meetParam_inj hd hkc hdF hdx e')
    obtain ⟨F, x, y⟩ := d
    obtain ⟨F', x', z⟩ := k
    dsimp only at *
    subst hdF hdx
    rw [before, (jump hk eJ hkk rfl (mem_arcEnds.2 ⟨hkC, ax⟩)).2,
      h.meetParam_ends ix iy hsy pe (Or.inl rfl), h.meetParam_ends ix iz hs pe (Or.inl rfl)]
    by_cases hxp : x = p
    · simp only [g, hxp, if_true]
      rcases hpar.lt_or_gt with hl | hl
      · rw [hxp] at hl
        simp [hl, hl.not_gt]
      · rw [hxp] at hl
        simp [hl, hl.not_gt, CharTwo.add_self_eq_zero]
    · simp only [g, if_neg hxp, if_neg (Ne.symm hxp), zero_add, sub_lt_sub_iff_left]
  refine ⟨g, fun F hF hFT x hx => ?_, fun d hd hdc hdm => ?_⟩
  · obtain ⟨hxC, hxa⟩ := mem_arcEnds.1 hx
    have hi := isIncidence_of_mem_arcs hxa
    have hends : ∀ {k k'}, k ∈ crossingsOn P t Q s T C C' → J = pairJump k k' → k'.1 ≠ k.1 →
        e ⊆ k.1 → k.1 = F → g (P.partner F x) = g x + ∑ a ∈ onChord P t Q s F x, J a := by
      intro k k' hk eJ hkk hek hkF
      have hsum := (jump hk eJ hkk hkF hx).2 fun _ => True
      simp only [Finset.filter_true, if_true] at hsum
      rw [hsum]
      rcases eq_or_eq_partner h.left_reduced hT hC hFT hx hp (hpe ▸ hkF ▸ hek) with e' | e'
      · simp [g, e', hi.partner_ne, CharTwo.add_self_eq_zero]
      · simp [g, e', hi.partner_ne.symm]
    by_cases hFc : F = c.1
    · exact hends hself hJ hFG hec hFc.symm
    by_cases hFm : F = m.1
    · exact hends hm (hJ.trans pairJump_comm) hFG.symm hem hFm.symm
    rw [off hi hFT hFc hFm, off hi.partner hFT hFc hFm,
      none_ (fun a ha => (mem_onChord.1 ha).2.1) hFc hFm, add_zero]
  have imp : ∀ d ∈ crossingsIn P t Q s T C, d ≠ c → d ≠ m → before P t Q s g J d = 1 →
      before P t Q s g J (mate P t Q s T d) = 1 := by
    intro d hd hdc hdm h1
    obtain ⟨hd, hdT, hdC⟩ := Finset.mem_filter.1 hd
    obtain ⟨idx, -, adx, -⟩ := mem_crossings.1 hd
    have step : ∀ {k k'}, k ∈ crossingsOn P t Q s T C C' → k' ∈ crossingsOn P t Q s T C C' →
        J = pairJump k k' → k'.1 ≠ k.1 → e ⊆ k.1 → e ⊆ k'.1 → d ≠ k → d.1 = k.1 →
        before P t Q s g J (mate P t Q s T d) = 1 := by
      intro k k' hk hk' eJ hkk hek hek' hne hdF
      have hdx : d.2.1 = k.2.1 := (jump hk eJ hkk hdF.symm (mem_arcEnds.2 ⟨hdC, adx⟩)).1
      rw [val hk eJ hkk hek hd hdF hdx hne] at h1
      obtain ⟨d', hd', hF', hx', hne', hQ, hlt⟩ := h.exists_opposite hT hC hC' hp hp'
        (hpe.trans hpe'.symm) hk hk' (hpe ▸ hek) (hpe ▸ hek') hd hdF hdx hne
        (by by_contra hn; simp [hn] at h1)
      obtain ⟨-, hkT, hkC, -⟩ := Finset.mem_filter.1 hk'
      have hP : curveAt P T d.2.1 = C := curveAt_eq hT hC hdC
      have hfam : d' ∈ mateFamily P t Q s T d := Finset.mem_filter.2 ⟨hd', hF'.trans_le hkT,
        hP.symm ▸ hx'.symm ▸ hkC,
        hQ ▸ (curves_at hT hd' (hF'.trans_le hkT)).2.2⟩
      rw [← h.eq_mate hT hd hdT ⟨hfam, fun e' => hkk (by rw [← hF', e', hdF]), fun g4 => ?_⟩,
        val hk' (eJ.trans pairJump_comm) hkk.symm hek' hd' hF' hx' hne', if_pos hlt]
      obtain ⟨g₁, g₂, -⟩ := (h.card_mateFamily hT hd hdT).2 g4
      have hcomm : commonEdges T (curveAt P T d.2.1) (curveAt Q T d.2.2) = commonEdges T C C' := by
        refine Finset.filter_congr fun f hf => ?_
        rw [hP, meets_eq_of_card_four h.right_reduced hT (curves_at hT hd hdT).2.1 hC' g₂ k₂ f hf]
      exact ⟨e, hcomm.symm ▸ he, hdF.symm ▸ hek, hF'.symm ▸ hek'⟩
    by_cases hFc : d.1 = c.1
    · exact step hself hm hJ hFG hec hem hdc hFc
    by_cases hFm : d.1 = m.1
    · exact step hm hself (hJ.trans pairJump_comm) hFG.symm hem hec hdm hFm
    rw [before, off idx hdT hFc hFm, none_
      (fun a ha => (mem_onChord.1 (Finset.mem_filter.1 ha).1).2.1) hFc hFm] at h1
    simp at h1
  have bool : ∀ a b : ZMod 2, (a = 1 → b = 1) → (b = 1 → a = 1) → a = b := by decide
  refine bool _ _ (imp d hd hdc hdm) fun h1 => ?_
  obtain ⟨hd, hdT, hdC⟩ := Finset.mem_filter.1 hd
  obtain ⟨hd', hd'T, -, hcurve⟩ := h.mate_mem hT hd hdT
  rw [← h.mate_mate hT hd hdT]
  refine imp _ (Finset.mem_filter.2 ⟨hd', hd'T, ?_⟩) (fun e' => hdm ?_) (fun e' => hdc ?_) h1
  · rw [show C = _ from (curveAt_eq hT hC hdC).symm.trans hcurve.symm]
    exact (curves_at hT hd' hd'T).1.2
  · rw [← h.mate_mate hT hd hdT, e']
  · rw [← h.mate_mate hT hd hdT, e', hmdef, h.mate_mate hT hc hcT]

/-- A step function that is one between a crossing of two and its mate. -/
theorem Setting.exists_interval_two (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) (h2 : (mateFamily P t Q s T c).card = 2) :
    ∃ g, IsStep P t Q s T (curveAt P T c.2.1) g (pairJump c (mate P t Q s T c)) ∧
      ∀ d ∈ crossingsIn P t Q s T (curveAt P T c.2.1), d ≠ c → d ≠ mate P t Q s T c →
        before P t Q s g (pairJump c (mate P t Q s T c)) d =
          before P t Q s g (pairJump c (mate P t Q s T c)) (mate P t Q s T d) := by
  classical
  obtain ⟨hm, hmne, -⟩ := h.mate_spec hT hc hcT
  set m := mate P t Q s T c
  set C := curveAt P T c.2.1 with hCdef
  set C' := curveAt Q T c.2.2 with hC'def
  obtain ⟨⟨hC, -⟩, hC', -⟩ := curves_at hT hc hcT
  have hcl := isClosedIn_of_mem hT hC'
  have fam : ∀ a, a ∈ crossingsOn P t Q s T C C' ↔ a = c ∨ a = m := by
    intro a
    have hsub : ({c, m} : Finset (ArcPair V)) ⊆ mateFamily P t Q s T c :=
      Finset.insert_subset (mem_mateFamily_self hT hc hcT) (Finset.singleton_subset_iff.2 hm)
    have := Finset.eq_of_subset_of_card_le hsub (by rw [h2, Finset.card_pair hmne.symm])
    rw [show crossingsOn P t Q s T C C' = mateFamily P t Q s T c from rfl, ← this]
    simp
  -- the jumps on an arc are its crossings with the second curve
  have count : ∀ {F x}, F ⊆ T → x ∈ arcEnds P C F → ∀ (R : ℝ → Prop) [DecidablePred R],
      ∑ a ∈ onChord P t Q s F x with R (meetParam P t Q s a), pairJump c m a =
        ∑ z ∈ arcEnds Q C' F, if Separates Q s P t (F, z, x) then
          (if R (meetParam P t Q s (F, x, z)) then 1 else 0) else 0 := by
    intro F x hFT hx R _
    obtain ⟨hxC, hxa⟩ := mem_arcEnds.1 hx
    have ix := isIncidence_of_mem_arcs hxa
    unfold pairJump
    rw [Finset.sum_boole, ← Finset.sum_filter, Finset.sum_boole, Finset.filter_filter]
    congr 1
    refine Finset.card_nbij' (fun a => a.2.2) (fun z => (F, x, z)) ?_ ?_ ?_ fun _ _ => rfl
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_filter, mem_onChord, Set.mem_ofPred_eq] at ha ⊢
      obtain ⟨⟨hac, hF, hx'⟩, hR, hcm⟩ := ha
      obtain ⟨-, -, -, hz⟩ := Finset.mem_filter.1 ((fam a).2 hcm)
      obtain ⟨i₁, i₂, -, a₂, hs⟩ := mem_crossings.1 hac
      subst hF hx'
      exact ⟨⟨mem_arcEnds.2 ⟨hz, a₂⟩, (h.separates_flip i₁ i₂).2 hs⟩, hR⟩
    · intro z hz
      simp only [Finset.coe_filter, Finset.mem_filter, mem_onChord, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨hz, hs⟩, hR⟩ := hz
      obtain ⟨hzC, hza⟩ := mem_arcEnds.1 hz
      have iz := isIncidence_of_mem_arcs hza
      have hmem : (F, x, z) ∈ crossings P t Q s :=
        mem_crossings.2 ⟨ix, iz, hxa, hza, (h.separates_flip ix iz).1 hs⟩
      exact ⟨⟨hmem, trivial, trivial⟩, hR,
        (fam _).1 (Finset.mem_filter.2 ⟨hmem, hFT, hxC, hzC⟩)⟩
    · intro a ha
      simp only [Finset.coe_filter, mem_onChord, Set.mem_ofPred_eq] at ha
      obtain ⟨⟨-, hF, hx'⟩, -, -⟩ := ha
      rw [← hF, ← hx']
  refine ⟨fun x => placeBit s T C' x.1 (t x), fun F hF hFT x hx => ?_, fun d hd hdc hdm => ?_⟩
  · have hsum := count hFT hx fun _ => True
    simp only [Finset.filter_true, if_true] at hsum
    rw [hsum, ← h.placeBit_partner hT hcl (isIncidence_of_mem_arcs (mem_arcEnds.1 hx).2) hFT]
    have solve : ∀ a b : ZMod 2, b = a + (a + b) := by decide
    exact solve _ _
  obtain ⟨hd, hdT, hdC⟩ := Finset.mem_filter.1 hd
  have hother : curveAt Q T d.2.2 ≠ C' := fun e => not_or.2 ⟨hdc, hdm⟩
    ((fam d).1 (Finset.mem_filter.2 ⟨hd, hdT, hdC, e ▸ (curves_at hT hd hdT).2.2⟩))
  have value : ∀ {a : ArcPair V}, a ∈ crossings P t Q s → a.1 ⊆ T → a.2.1 ∈ C →
      curveAt Q T a.2.2 = curveAt Q T d.2.2 →
      before P t Q s (fun x => placeBit s T C' x.1 (t x)) (pairJump c m) a =
        placeBit s T C' d.2.2.1 (s d.2.2) := by
    rintro ⟨F, x, y⟩ ha haT haC haQ
    dsimp only at haT haC haQ
    obtain ⟨ix, iy, ax, -, -⟩ := mem_crossings.1 ha
    have hyC := haQ ▸ (curves_at hT ha haT).2.2
    have hnot : ∀ {w}, w ∈ curveAt Q T d.2.2 → w ∉ C' := fun hw hw' =>
      hother (curves_eq_of_mem hT (curves_at hT hd hdT).2.1 hC' hw hw')
    obtain ⟨hpar, hflip, hpt⟩ := h.meet_spec ha
    simp only [meetPoint, flipPair] at ix iy ax hyC hpar hflip hpt
    have hne : ∀ z ∈ arcEnds Q C' F,
        meetParam P t Q s (F, x, y) ≠ meetParam P t Q s (F, x, z) := by
      intro z hz e'
      obtain ⟨hzC, hza⟩ := mem_arcEnds.1 hz
      have iz := isIncidence_of_mem_arcs hza
      by_cases hs : Separates P t Q s (F, x, z)
      · obtain ⟨-, -, -, hz', -⟩ := mem_crossings.1 ha
        have := h.meetParam_inj ha (mem_crossings.2 ⟨ix, iz, ax, hza, hs⟩) rfl rfl e'
        exact hnot hyC (show y ∈ C' by
          rw [show y = z from congrArg (fun a : ArcPair V => a.2.2) this]; exact hzC)
      · refine hs ((h.separates_flip ix iz).1 ((h.symm.separates_iff iz ix).2 ?_))
        have h0 : arcSide Q s F z (onArc P t F x (meetParam P t Q s (F, x, z))) = 0 := by
          rw [arcSide_onArc_eq iz, meetParam]
          have hne0 : arcSide Q s F z (location x.1 (t x)) -
              arcSide Q s F z (location (P.partner F x).1 (t (P.partner F x))) ≠ 0 := by
            intro h0
            have := hpar.1
            rw [e', meetParam, h0, div_zero] at this
            exact this.false
          field_simp
          ring
        rw [← e'] at h0
        obtain ⟨b, hb, hb'⟩ := exists_onArc_of_arcSide_eq_zero h.right_reduced h.right_placing iz
          (fun v hv => onArc_pos h.left_reduced h.left_placing ix hpar hv) (sum_onArc ix _) h0
        exact ⟨b, hb, _, hpar, fun v hv => (hb' v hv).symm⟩
    show placeBit s T C' x.1 (t x) + _ = _
    rw [count haT (mem_arcEnds.2 ⟨haC, ax⟩) fun r => r < meetParam P t Q s (F, x, y),
      ← h.curveBit_onArc hT hcl ix haT (Set.Ioo_subset_Icc_self hpar) hne,
      curveBit_congr (q' := onArc Q s F y (meetParam Q s P t (F, y, x))) hpt]
    refine Eq.trans ?_ (placeBit_curve_const h.right_reduced h.right_placing hT hC'
      (curves_at hT hd hdT).2.1 hother hyC (curves_at hT hd hdT).2.2)
    rw [← curveBit_location h.right_reduced h.right_placing hT hcl ix.1 haT iy.2.2
      (Q.card_fst iy.2.1) ⟨h.right_placing.pos y iy.2.1, h.right_placing.lt_one y iy.2.1⟩
      fun w hw e₁ e₂ => hnot hyC (h.right_placing.eq_of_eq (hcl.mem_pts w hw) iy.2.1 e₁ e₂ ▸ hw)]
    simp only [curveBit]
    split_ifs
    · refine congrArg (_ + ·) (Finset.sum_congr rfl fun w hw => congrArg (· + _) ?_)
      obtain ⟨hw, hwa⟩ := mem_arcEnds.1 hw
      have iw := isIncidence_of_mem_arcs hwa
      exact sideBit_onArc_self h.right_reduced h.right_placing iw iy
        (fun e => hnot hyC (e ▸ hw))
        (fun e => hnot hyC (e ▸ hcl.partner_mem w hw F (Finset.mem_filter.2 ⟨iw.1, iw.2.2⟩) haT))
        (Set.Ioo_subset_Icc_self hflip)
    · rfl
  obtain ⟨hd', hd'T, -, hcurve⟩ := h.mate_mem hT hd hdT
  rw [value hd hdT hdC rfl, value hd' hd'T
    (by rw [show C = _ from (curveAt_eq hT hC hdC).symm.trans hcurve.symm]
        exact (curves_at hT hd' hd'T).1.2)
    (curveAt_of_mem_mateFamily hT hd hdT (h.mate_spec hT hd hdT).1).2]

/-- **Mates are laminar**: the interval between two mates on their curve contains each further
crossing together with its mate. -/
theorem Setting.exists_interval (h : Setting P t Q s) (hT : T ∈ K.tets)
    (hc : c ∈ crossings P t Q s) (hcT : c.1 ⊆ T) :
    ∃ g, IsStep P t Q s T (curveAt P T c.2.1) g (pairJump c (mate P t Q s T c)) ∧
      ∀ d ∈ crossingsIn P t Q s T (curveAt P T c.2.1), d ≠ c → d ≠ mate P t Q s T c →
        before P t Q s g (pairJump c (mate P t Q s T c)) d =
          before P t Q s g (pairJump c (mate P t Q s T c)) (mate P t Q s T d) :=
  (h.card_mateFamily hT hc hcT).1.elim (h.exists_interval_two hT hc hcT)
    (h.exists_interval_four hT hc hcT)

end SmithConjecture.Exchange
