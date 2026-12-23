/-
Colourings of upright framed tangles.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Vertical

/-!
# Colourings of upright framed tangles

A colouring of an upright tangle is given by the colours at the bottom.

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_of_isUpright`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b : List Bool} {M : FramedCurves k a b} {S : Type*} [MulAction ℤˣ S]

/-- The signs of vertical lines are determined. -/
theorem signs_eq_of_isStandard {T : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (h : IsStandard T g univ a) (h' : IsStandard T g univ b) : a = b := by
  have key : ∀ {w : List Bool}, IsStandard T g univ w → ∃ l : List (ℝ × Bool), l.map Prod.snd = w ∧
      l.Pairwise (·.1 < ·.1) ∧ ∀ p, p ∈ l ↔ place p.1 0 ∈ T ∧ g (place p.1 0) = signFrame p.2 := by
    rintro w ⟨l, hw, hl, hx⟩
    refine ⟨l, hw, hl, fun p => ?_⟩
    have h1 := hx (place p.1 0) trivial
    rw [place_height] at h1
    refine ⟨fun hp => ⟨h1.1.2 ⟨p, hp, rfl⟩, h1.2 p hp rfl⟩, fun ⟨hp, hp'⟩ => ?_⟩
    obtain ⟨q, hq, e⟩ := h1.1.1 hp
    have h2 : p.1 = q.1 := by
      simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) e
    have h3 := congrArg (fun f => f (Fin.last k) row) (hp'.symm.trans (h1.2 q hq e))
    simp only [signFrame_row] at h3
    convert hq
    refine Prod.ext h2 ?_
    generalize p.2 = s at h3 ⊢
    generalize q.2 = s' at h3 ⊢
    cases s <;> cases s' <;> first | rfl | norm_num at h3
  obtain ⟨l, rfl, hl, hm⟩ := key h
  obtain ⟨l', rfl, hl', hm'⟩ := key h'
  have hn : ∀ {l : List (ℝ × Bool)}, l.Pairwise (·.1 < ·.1) → l.Nodup := fun h =>
    h.imp fun h e => h.ne (congrArg Prod.fst e)
  rw [List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h h'.asymm) hl hl'
    ((List.perm_ext_iff_of_nodup (hn hl) (hn hl')).2 fun p => (hm p).trans (hm' p).symm)]

theorem isStandard_of_isUpright (h : M.framing.IsUpright univ) :
    IsStandard M.carrier M.frameAt univ a :=
  NormalFraming.isStandard h (mem_univ 0) M.hasSigns_bottom fun _ hx => M.frameAt_eq hx

/-- An upright tangle is pressed to any height. -/
theorem presses_of_isUpright (h : M.framing.IsUpright univ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Presses (fun _ => t) univ M M where
  continuous := continuous_const
  mapsTo _ _ := ht
  ordConnected := ordConnected_univ
  isStandard := ⟨a, isStandard_of_isUpright h⟩
  eq_or_mem _ := .inr ⟨mem_univ _, mem_univ _⟩
  agree _ _ := ⟨Iff.rfl, fun _ => rfl⟩

/-- The colours do not change along the vertical lines. -/
theorem colour_map_of_isUpright (h : M.framing.IsUpright univ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (C : Colouring M S) (y : lifts M) :
    C.colour ((presses_of_isUpright h ht).keepsBases.map y) = C.colour y :=
  (presses_of_isUpright h ht).colour_eq C
    (Subtype.ext (Prod.ext (mapCoord_mapCoord (fun _ => t) (fun _ => t) y.1.1) rfl))

/-- A colouring is given by the colours at the bottom. -/
theorem existsUnique_colouring_of_isUpright (h : M.framing.IsUpright univ) {x : List S}
    (hx : x.length = a.length) : ∃! C : Colouring M S, (bottom M).map C.colour = x := by
  have hb := isRow_bottom M
  have hl : (bottom M).length = x.length := hb.length_eq.trans hx.symm
  let Φ : Fin (bottom M).length × unitInterval → lifts M := fun z =>
    (presses_of_isUpright h z.2.2).keepsBases.map ((bottom M).get z.1)
  have hΦ : Continuous Φ := continuous_prod_of_discrete_left.2 fun i => continuous_induced_rng.2
    (((continuous_line ((bottom M).get i).1.1).comp continuous_subtype_val).prodMk
      (continuous_const (y := ((bottom M).get i).1.2)))
  have key := existsUnique_colouring hΦ (fun z => ?_)
    ((IsLocallyConstant.of_discrete fun i : Fin (bottom M).length =>
      x.get (i.cast hl)).comp_continuous continuous_fst) fun z z' ε e => ?_
  · convert key using 2 with C
    rw [List.ext_get_iff]
    simp only [List.length_map, hl, true_and, List.get_eq_getElem, List.getElem_map]
    constructor
    · exact fun h1 z => (colour_map_of_isUpright h z.2.2 C _).trans (h1 _ (hl ▸ z.1.2) (hl ▸ z.1.2))
    · exact fun h1 i hi _ => (colour_map_of_isUpright h (0 : unitInterval).2 C _).symm.trans
        (h1 (⟨i, hl ▸ hi⟩, 0))
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    obtain ⟨y, hy, e⟩ : ∃ y ∈ bottom M, y.1.1 = mapCoord height (fun _ => 0) z.1.1 :=
      (hb.mem_iff _ ((presses_of_isUpright h h0).keepsBases.map z).2.1).1
        (mapCoord_self (φ := fun _ => 0) z.1.1)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hy
    obtain ⟨ε, hε⟩ := exists_smul_eq (y := Φ (i, ⟨_, z.2.2.1⟩)) (y' := z) (by
      show mapCoord height (fun _ => z.1.1 height) ((bottom M).get i).1.1 = z.1.1
      rw [e]
      exact SameRow.eq (fun i => (sameRow_mapCoord _ i).trans (sameRow_mapCoord _ i))
        (mapCoord_self _))
    exact ⟨ε, _, hε⟩
  · have h1 : StrictMono fun i => ((bottom M).get i).1.1 row := fun i j hij =>
      List.pairwise_iff_get.1 hb.pairwise i j hij
    have h2 : mapCoord height (fun _ => (z.2 : ℝ)) ((bottom M).get z.1).1.1 =
        mapCoord height (fun _ => (z'.2 : ℝ)) ((bottom M).get z'.1).1.1 :=
      congrArg (fun y : lifts M => y.1.1) e
    have h3 : z.1 = z'.1 := h1.injective (by
      simpa only [mapCoord_of_ne row_ne_height] using
        congrArg (fun x : EuclideanSpace ℝ (Fin (k + 2)) => x row) h2)
    have h4 : ((bottom M).get z.1).1.2 = spinSign (k + 2) ε * ((bottom M).get z'.1).1.2 :=
      congrArg (fun y : lifts M => y.1.2) e
    rw [h3, right_eq_mul, ← map_one (spinSign (k + 2))] at h4
    simp [h3, spinSign_injective _ h4]

open Classical in
/-- **Upright tangles.** -/
theorem numColourings_of_isUpright (h : M.framing.IsUpright univ) (x y : List S) :
    numColourings M x y = if x = y ∧ x.length = a.length then 1 else 0 := by
  obtain rfl : a = b := signs_eq_of_isStandard (isStandard_of_isUpright h)
    (NormalFraming.isStandard h (mem_univ 1) M.hasSigns_top fun _ hx => M.frameAt_eq hx)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h2 : ∀ C : Colouring M S, (top M).map C.colour = (bottom M).map C.colour := fun C => by
    rw [(isRow_top M).eq ((presses_of_isUpright h h1).isRow (isRow_bottom M)), List.map_map]
    exact List.map_congr_left fun z _ => colour_map_of_isUpright h h1 C z
  rw [numColourings]
  split_ifs with h3
  · obtain ⟨rfl, h3⟩ := h3
    simp only [h2, and_self]
    obtain ⟨C, hC, hu⟩ := existsUnique_colouring_of_isUpright h h3
    exact Nat.card_eq_one_iff_exists.2 ⟨⟨C, hC⟩, fun D => Subtype.ext (hu D.1 D.2)⟩
  · refine Nat.card_eq_zero.2 (.inl ⟨fun ⟨C, hx, hy⟩ =>
      h3 ⟨hx.symm.trans ((h2 C).symm.trans hy), ?_⟩⟩)
    rw [← hx, List.length_map, (isRow_bottom M).length_eq]

end FieldTheoryResults.FramedCurves
