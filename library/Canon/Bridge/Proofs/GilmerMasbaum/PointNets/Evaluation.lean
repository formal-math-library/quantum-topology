/-
The value of a picture with legs and meridians over the holes.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Nets
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Pieces
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LegLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalProbes

/-!
# The value of a picture with legs

Meridians over the holes do not meet a picture with legs.  Weighted by the coefficients of a
polynomial that the root polynomials divide, the unions of a picture with them evaluate to the
value of the polynomial for every hole times the closure of the two matchings round the band of
the petals beside straight legs.

## Main results

* `Canon.BHMVPlanar.exists_meridianLink`
* `Canon.BHMVPlanar.proj_framedPiece_notMem`
* `Canon.BHMVPlanar.sum_spaceBracket_picture`
-/

noncomputable section

open Set Function Polynomial CategoryTheory Bundle
open Canon.PlanarMatching (petalSize petalMatching petalNest bundleSize rowMap loopCount leftPlace)
open Canon.Skein (IsPositiveEmbedding modelBox)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift meridianAt inBox loopedRow SplitTangle HoldsInBoxes)
open Canon.Skein.GraphModel (bandLevels bandLevels_spec)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g n : ℕ}

/-! ### Meridians -/

/-- Meridians of the charts over the holes at given levels. -/
def meridianSet (G : Fin g → ℝ × ℝ → ℝ × ℝ) (τ : Fin g → Finset ℝ) :
    Set (TangentBundle (𝓡 3) Space) :=
  ⋃ j, ⋃ t ∈ τ j, framed (𝓡 3) (slabMap (G j)) '' meridianAt t

/-- The meridians form a link outside the handlebody. -/
theorem exists_meridianLink {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j m m', ∃ B : PetalBox (netHeight g) (petalCentre j) m m', B.chart = G j)
    (τ : Fin g → Finset ℝ) (hτ : ∀ j, ∀ t ∈ τ j, |t| < 3 / 4) :
    ∃ M : FramedLink (𝓡 3) Space,
      Disjoint M.image (standardHandlebodyUnion [g] : Set Space) ∧
        M.support = meridianSet G τ := by
  have h0 : IsEmpty (Fin (petalSize fun _ : Fin g => 0)) := by
    rw [PlanarMatching.petalSize_eq_sum]
    simpa using Fin.isEmpty'
  choose B hB using fun j => hG j 0 0
  obtain ⟨M, hd, hM⟩ := exists_link_outerNet (b := fun _ => 0) B (petalNest _) τ hτ
  refine ⟨M, hd, hM.trans ?_⟩
  simp [petalNet, Skein.Encircling.capSet, iUnion_of_empty, planarLift, meridianSet, hB]

variable {a b : Fin g → ℕ} {c : Fin n → ℕ} (D : PlanarMatching 0 (petalSize a + bundleSize c))
  (E : PlanarMatching 0 (petalSize b + bundleSize c))
  (B : ∀ j, PetalBox (netHeight g) (petalCentre j) (a j) (b j))

/-- The strands of two rows of petals, one upside down, are the pieces beside the boxes and the
straight rows in the boxes. -/
theorem iUnion_petalStrand_union_eq :
    (⋃ j, ⋃ i, petalStrand a j i) ∪ mirror (netHeight g) '' ⋃ j, ⋃ i, petalStrand b j i =
      petalMiddle B fun j => {p | (∃ r, p.1 = (B j).row r) ∧ |p.2| < 1} := by
  have harc : ∀ (c : Fin g → ℕ) (j : Fin g),
      (⋃ i : Fin (c j), petalArc c j (B j).scale i.rev) = ⋃ i, petalArc c j (B j).scale i :=
    fun c j => Fin.rev_surjective.iUnion_comp fun i => petalArc c j (B j).scale i
  have hj : ∀ j, (⋃ s, ⋃ w, sidePiece B j s w) ∪
      (B j).chart '' {p | (∃ r, p.1 = (B j).row r) ∧ |p.2| < 1} =
      (⋃ i, petalStrand a j i) ∪ mirror (netHeight g) '' ⋃ i, petalStrand b j i := fun j => by
    have hbool : ∀ S : Bool → Set (ℝ × ℝ), (⋃ s, S s) = S true ∪ S false := fun S =>
      iSup_bool_eq
    simp only [image_chart_row, hbool, sidePiece, iUnion_sumElim, petalSide, ← image_iUnion,
      harc, petalStrand_eq (B j).scale_pos (B j).scale_le, iUnion_union_distrib, image_union]
    ac_rfl
  simp only [petalMiddle, hj, iUnion_union_distrib, ← image_iUnion]

/-- The part of a picture outside the boxes. -/
def pictureOuter : Set (ℝ × ℝ) :=
  pictureBottom a c D ∪ mirror (netHeight g) '' pictureBottom b c E ∪ legsSet g c ∪
    ⋃ j, ⋃ s, ⋃ w, sidePiece B j s w

/-- The middle between the rows lies left of the legs. -/
theorem fst_lt_of_mem_petalMiddle {S : Fin g → Set (ℝ × ℝ)} (hS : ∀ j, ∀ p ∈ S j, |p.1| ≤ 1)
    {q : ℝ × ℝ} (hq : q ∈ petalMiddle B S) : q.1 < 3 * g + 6 / 5 := by
  have hcentre : ∀ j : Fin g, petalCentre j ≤ 3 * g := fun j => by
    have : (j : ℝ) + 1 ≤ g := by exact_mod_cast (show (j : ℕ) + 1 ≤ g from j.2)
    rw [petalCentre]; linarith
  obtain ⟨j, hq⟩ := mem_iUnion.1 hq
  rcases hq with hq | ⟨p, hp, rfl⟩
  · simp only [mem_iUnion] at hq
    obtain ⟨s, w, hq⟩ := hq
    rcases w with i | i
    · linarith [(abs_lt.1 (petalSide_bounds (B j).abs_scale_le hq).1).2, hcentre j]
    · obtain ⟨p, hp, rfl⟩ := hq
      show p.1 < _
      linarith [(abs_lt.1 (petalSide_bounds (B j).abs_scale_le hp).1).2, hcentre j]
  · linarith [((B j).chart_mem p (hS j p hp)).1.2, hcentre j]

/-- The legs lie right of everything else between the rows. -/
theorem lt_fst_of_mem_legsSet {q : ℝ × ℝ} (hq : q ∈ legsSet g c) : 3 * g + 6 / 5 < q.1 := by
  obtain ⟨r, hr⟩ := mem_iUnion.1 hq
  obtain ⟨-, e⟩ := Skein.mem_graphPiece.1 hr
  obtain ⟨h1, h2⟩ := legSlope_mem (g := g) c r
  rw [e]
  exact (leg_mem ⟨h1.le, h2.le⟩ _).1

/-- A point of a closed box outside the boxes of a picture is an end of its row. -/
theorem eq_end_of_chart_mem_pictureOuter {j : Fin g} {p : ℝ × ℝ} (hp : |p.1| ≤ 1)
    (hp' : p.2 ∈ Icc (-1) 1) (h : (B j).chart p ∈ pictureOuter D E B) :
    ∃ s w, p = boxEnd B j s w := by
  have hY := four_le_netHeight g
  obtain ⟨hb, hb'⟩ := chart_bounds (B := B) (j := j) hp
  rcases h with ((h | ⟨q, hq, hq'⟩) | h) | h
  · linarith [((isPlanarTangle_pictureBottom D).level_mem h).2, hb'.1]
  · have := ((isPlanarTangle_pictureBottom E).level_mem hq).2
    rw [← hq'] at hb'
    simp only [mirror, mem_Ioo] at hb'
    linarith
  · linarith [lt_fst_of_mem_legsSet h, fst_lt_of_mem_petalMiddle B (S := fun k => {q | |q.1| ≤ 1})
      (fun _ _ h => h) (mem_iUnion.2 ⟨j, .inr (mem_image_of_mem _ hp)⟩)]
  · simp only [mem_iUnion] at h
    obtain ⟨k, s, w, h⟩ := h
    obtain rfl : j = k := eq_of_abs_sub_petalCentre_lt hb (sidePiece_bounds hY h).1
    exact ⟨s, w, eq_boxEnd_of_chart_mem hY hp hp' h⟩

/-- A picture with given sets in the boxes is the outer part and the sets. -/
theorem framed_image_pictureMiddle (S : Fin g → Set (ℝ × ℝ)) :
    framed (𝓡 3) (slabMap id) '' planarLift
        (pictureBottom a c D ∪ mirror (netHeight g) '' pictureBottom b c E ∪
          (petalMiddle B S ∪ legsSet g c)) =
      framed (𝓡 3) (slabMap id) '' planarLift (pictureOuter D E B) ∪
        ⋃ j, framed (𝓡 3) (slabMap (B j).chart) '' planarLift (S j) := by
  simp only [framed_image_planarLift (B _).contDiff, ← image_iUnion, ← image_union,
    ← planarLift_iUnion, ← planarLift_union, pictureOuter, petalMiddle, iUnion_union_distrib]
  congr 2
  ac_rfl

/-- The meridians do not meet a picture. -/
theorem proj_framedPiece_notMem {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j m m', ∃ B : PetalBox (netHeight g) (petalCentre j) m m', B.chart = G j)
    {τ : Fin g → Finset ℝ} (hτ : ∀ j, ∀ t ∈ τ j, |t| < 3 / 4) {M : FramedLink (𝓡 3) Space}
    (hM : M.support = meridianSet G τ) (p : Place a b c) (s : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : (framedPiece D E p (s, u)).proj ∉ M.image := by
  choose B hB using fun j => hG j (a j) (b j)
  rw [FramedLink.image, hM, proj_framedPiece]
  rintro ⟨_, hv, e⟩
  simp only [meridianSet, mem_iUnion] at hv
  obtain ⟨j, t, ht, q, hq, rfl⟩ := hv
  rw [← hB j] at e
  obtain ⟨hr, hl, -⟩ := Skein.Encircling.axisRadiusSq_of_mem_meridianAt hq
  simp only [Skein.Encircling.axisRadiusSq] at hr
  have e0 : ((B j).chart (q.1 0, q.1 1)).1 = (track D E p u).1 := by
    simpa using congrArg (fun v : Space => v 0) e
  have e1 : ((B j).chart (q.1 0, q.1 1)).2 = (track D E p u).2 := by
    simpa using congrArg (fun v : Space => v 1) e
  have e2 : q.1 2 = 0 := by
    have h := congrArg (fun v : Space => v 2) e
    simp at h
    linarith
  have h0 : |q.1 0| ≤ 1 := by nlinarith [sq_abs (q.1 0), abs_nonneg (q.1 0)]
  have hmem : (B j).chart (q.1 0, q.1 1) ∈ pictureOuter D E B ∪
      ⋃ k, (B k).chart '' {p | (∃ r, p.1 = (B k).row r) ∧ |p.2| < 1} := by
    rw [Prod.ext e0 e1]
    have hin := mem_iUnion_of_mem (s := fun p => track D E p '' Icc 0 1) p (mem_image_of_mem _ hu)
    rw [iUnion_track, pictureSet, iUnion_petalStrand_union_eq B, petalMiddle,
      iUnion_union_distrib] at hin
    simp only [pictureOuter, mem_union] at hin ⊢
    tauto
  have ht' := abs_lt.1 (hτ j t ht)
  rcases hmem with hmem | hmem
  · obtain ⟨s', w, e'⟩ := eq_end_of_chart_mem_pictureOuter D E B h0
      ⟨by linarith, by linarith⟩ hmem
    have : t = (boxEnd B j s' w).2 := hl.symm.trans (congrArg Prod.snd e')
    cases s' <;> simp only [boxEnd] at this <;> linarith
  · simp only [mem_iUnion] at hmem
    obtain ⟨k, p', ⟨⟨r, hr'⟩, -⟩, e'⟩ := hmem
    have hp1 : |p'.1| ≤ 1 := by rw [hr']; linarith [(B k).abs_row_lt r]
    obtain rfl : j = k := eq_of_abs_sub_petalCentre_lt (chart_bounds (B := B) h0).1
      (e' ▸ (chart_bounds (B := B) hp1).1)
    obtain rfl := (B j).injective e'
    nlinarith [abs_lt.1 ((B j).abs_row_lt r), show q.1 0 = (B j).row r from hr']

variable {δ : ℂ}

open Classical in
/-- The split tangles of reductions in the boxes sum to the band of the row, as morphisms. -/
theorem sum_prod_smul_diagram {q : ℂ[X]} {ι : Fin g → Type} [∀ j, Fintype (ι j)]
    (coef : ∀ j, ι j → ℂ) (T : ∀ j, ι j → SplitTangle (B j).row)
    (hw : ∀ j (m m' : PlanarMatching 0 (a j + b j)),
      ∑ i ∈ Finset.univ.filter (fun i => (T j i).lowerMatching = m ∧ (T j i).upperMatching = m'),
        coef j i * δ ^ (T j i).circles =
      q.eval δ * (TL.gramMatrix δ (a j + b j))⁻¹ m m') :
    ∑ i : ∀ j, ι j, (∏ j, coef j (i j) * δ ^ (T j (i j)).circles) •
        TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))) =
      q.eval δ ^ g • TL.petalBand δ a b := by
  rw [TL.petalBand, Finset.smul_sum,
    ← Finset.sum_fiberwise Finset.univ (fun i j => boxDiagram (T j (i j)))]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [show q.eval δ ^ g = ∏ _j : Fin g, q.eval δ by simp, smul_smul, ← Finset.prod_mul_distrib,
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], ← Finset.sum_smul]
  congr 1
  rw [show (Finset.univ.filter fun i : ∀ j, ι j => (fun j => boxDiagram (T j (i j))) = X) =
      Fintype.piFinset fun j => Finset.univ.filter fun i => boxDiagram (T j i) = X j by
    ext i; simp [funext_iff],
    ← Finset.prod_univ_sum (fun j => Finset.univ.filter fun i => boxDiagram (T j i) = X j)
      fun j i => coef j i * δ ^ (T j i).circles]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← hw]
  refine Finset.sum_congr (Finset.filter_congr fun i _ => ?_) fun _ _ => rfl
  simp only [boxDiagram, Prod.ext_iff, Equiv.symm_apply_eq]
  exact and_comm

variable {A : ℂˣ}

/-- **The value of a picture.**  Weighted by the coefficients of the polynomial, the unions of a
picture with the meridians evaluate to the value of the polynomial for every hole times the closure
of the matchings round the band and the straight legs. -/
theorem sum_spaceBracket_picture {G : Fin g → ℝ × ℝ → ℝ × ℝ}
    (hG : ∀ j m m', ∃ B : PetalBox (netHeight g) (petalCentre j) m m', B.chart = G j)
    {q : ℂ[X]} {N : ℕ} (hq : ∀ k ≤ N, Skein.Encircling.rootPoly A k ∣ q)
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hdet : ∀ k ≤ N, IsUnit (TL.gramMatrix δ k).det)
    (hab : ∀ j, a j + b j ≤ N) (L : (Fin g → Fin (q.natDegree + 1)) → FramedLink (𝓡 3) Space)
    (hL : ∀ jv, (L jv).support = (⋃ p, (fun t => framedPiece D E p (1, t)) '' Icc 0 1) ∪
      meridianSet G fun j => bandLevels (jv j : ℕ)) :
    ∑ jv, (∏ j, q.coeff (jv j)) *
        Skein.SpaceBracket.spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A (L jv)) =
      q.eval δ ^ g * TL.closureTrace (TL.diagram δ D ≫
        TL.tensorHom δ (TL.petalBand δ a b) (𝟙 (TLCat.of δ (bundleSize c))) ≫
          TL.diagram δ E.reflect) := by
  classical
  choose B hB using fun j => hG j (a j) (b j)
  have hY := four_le_netHeight g
  have hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (slabMap (B j).chart) := fun j =>
    isPositiveEmbedding_slabMap (B j).contDiff (B j).injective (B j).det_pos
  set C := framed (𝓡 3) (slabMap id) '' planarLift (pictureOuter D E B) with hC
  have hdisj : ∀ j, Disjoint (TotalSpace.proj '' C) (slabMap (B j).chart '' modelBox) := by
    intro j
    rw [hC, proj_image_framed_planarLift, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have e0 : ((B j).chart (q 0, q 1)).1 = p.1 := by simpa using congrArg (fun v : Space => v 0) e
    have e1 : ((B j).chart (q 0, q 1)).2 = p.2 := by simpa using congrArg (fun v : Space => v 1) e
    rw [← Prod.ext e0 e1] at hp
    obtain ⟨h1, h2⟩ := abs_lt.1 (hq 1)
    obtain ⟨s, w, e'⟩ := eq_end_of_chart_mem_pictureOuter D E B (p := (q 0, q 1)) (hq 0).le
      ⟨h1.le, h2.le⟩ hp
    have : q 1 = (boxEnd B j s w).2 := congrArg Prod.snd e'
    cases s <;> simp only [boxEnd] at this <;> linarith
  have hbox : ∀ jv, HoldsInBoxes (fun j => slabMap (B j).chart) C
      (fun j => loopedRow (B j).row (bandLevels (jv j : ℕ))) (L jv) := fun jv => ⟨hdisj, by
    rw [hL]
    simp only [image_framedPiece_one]
    rw [← image_iUnion, ← planarLift_iUnion, iUnion_track, pictureSet,
      iUnion_petalStrand_union_eq B, framed_image_pictureMiddle, ← hC, union_assoc, meridianSet,
      ← iUnion_union_distrib]
    simp only [inBox_loopedRow (fun i => ((B _).abs_row_lt i).trans (by norm_num))
      (fun t ht => ((bandLevels_spec _).2 t ht).trans (by norm_num)), image_union, image_iUnion,
      hB]⟩
  have hred := fun j => Skein.Encircling.exists_reduces_of_dvd (o := standardOrientation 3)
    (A := A) _ (B j).row (B j).strictMono_row (B j).abs_row_lt q (hq _ (hab j))
  choose ι _ coef T hT using hred
  obtain ⟨L', hL', hsum⟩ := Skein.Encircling.exists_sum_reduce q hφ (pairwise_disjoint_boxes B) hT
    (fun _ j _ => bandLevels_spec j) hbox
  have hV : ∀ i : ∀ j, ι j, ∀ j, ∀ p ∈ (T j (i j)).lower ∪ (T j (i j)).upper, |p.1| < 1 :=
    fun i j p hp => ((T j (i j)).abs_fst_le p hp).trans_lt (by norm_num)
  have hsupp : ∀ i, (L' i).support = framed (𝓡 3) (slabMap id) '' planarLift
      (pictureBottom a c D ∪ mirror (netHeight g) '' pictureBottom b c E ∪
        (petalMiddle B (fun j => (T j (i j)).lower ∪ (T j (i j)).upper) ∪ legsSet g c)) := by
    intro i
    have hin : petalMiddle B (fun j => (T j (i j)).lower ∪ (T j (i j)).upper) = petalMiddle B
        fun j => {p ∈ (T j (i j)).lower ∪ (T j (i j)).upper | |p.2| < 1} := by
      refine subset_antisymm (fun q hq => ?_) (fun q hq => ?_)
      · obtain ⟨j, hq | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
        · exact mem_iUnion.2 ⟨j, .inl hq⟩
        by_cases h : |p.2| < 1
        · exact mem_iUnion.2 ⟨j, .inr ⟨p, ⟨hp, h⟩, rfl⟩⟩
        obtain ⟨r, hr⟩ := (T j (i j)).eq_end_of_le_abs hp (not_lt.1 h)
        obtain ⟨w, rfl⟩ := (leftPlace (a j) (b j)).surjective r
        rw [(B j).row_leftPlace] at hr
        refine mem_iUnion.2 ⟨j, .inl ?_⟩
        rcases hr with rfl | rfl
        · refine mem_iUnion₂.2 ⟨true, w.map Fin.rev Fin.rev, ?_⟩
          have := (sidePiece_spec (B := B) true (w.map Fin.rev Fin.rev)).2.2.1
          rwa [boxEnd, show (w.map Fin.rev Fin.rev).map Fin.rev Fin.rev = w from by
            rcases w with k | k <;> simp] at this
        · exact mem_iUnion₂.2 ⟨false, w, (sidePiece_spec (B := B) false w).2.2.1⟩
      · obtain ⟨j, hq | ⟨p, hp, rfl⟩⟩ := mem_iUnion.1 hq
        exacts [mem_iUnion.2 ⟨j, .inl hq⟩, mem_iUnion.2 ⟨j, .inr ⟨p, hp.1, rfl⟩⟩]
    rw [hin, framed_image_pictureMiddle, ← hC, (hL' i).2]
    simp only [SplitTangle.framedPoints, inBox_planarLift (hV i _)]
  have hd : ∀ i : ∀ j, ι j, Disjoint (petalMiddle B fun j => (T j (i j)).lower ∪ (T j (i j)).upper)
      (legsSet g c) := fun i => Set.disjoint_left.2 fun x h h' =>
    absurd (lt_fst_of_mem_legsSet h')
      (not_lt.2 (fst_lt_of_mem_petalMiddle B (fun j p hp => (hV i j p hp).le) h).le)
  have hval : ∀ i, Skein.SpaceBracket.spaceBracket A
        (SkeinModule.mk (standardOrientation 3) ℂ A (L' i)) =
      (∏ j, δ ^ (T j (i j)).circles) * TL.closureTrace (TL.diagram δ D ≫
        TL.tensorHom δ (TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))))
          (𝟙 (TLCat.of δ (bundleSize c))) ≫ TL.diagram δ E.reflect) := fun i => by
    rw [Skein.Encircling.mk_eq_pow_smul_of_isPlanarTangle isPositiveEmbedding_slabMap_id
      (hsupp i) (isPlanarTangle_pictureSet D E
        (isPlanarTangle_petalMiddle hY fun j => T j (i j)) (hd i)), ← hδ, map_smul,
      Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one, ← TL.diagram_id,
      TL.tensorHom_diagram, closureTrace_diagram_comp_comp, Finset.prod_pow_eq_pow_sum, ← pow_add,
      add_assoc]
  have h := congrArg (Skein.SpaceBracket.spaceBracket A) hsum
  simp only [map_sum, map_smul, smul_eq_mul, hval, ← mul_assoc, ← Finset.prod_mul_distrib] at h
  rw [h]
  have hband := congrArg (fun f => TL.closureTrace (TL.diagram δ D ≫
    TL.tensorHomBilin f (𝟙 (TLCat.of δ (bundleSize c))) ≫ TL.diagram δ E.reflect))
    (sum_prod_smul_diagram B (q := q) coef T fun j m m' => by
      subst hδ
      exact Skein.Encircling.Reduces.sum_coef_eq isPositiveEmbedding_slabMap_id
        (Skein.SpaceBracket.mk_empty_ne_zero A) (hdet _ (hab j)) (B j).strictMono_row
        (B j).abs_row_lt (hT j) m m')
  simpa [Preadditive.sum_comp, Preadditive.comp_sum, TL.tensorHom_eq] using hband

end Canon.BHMVPlanar

end
