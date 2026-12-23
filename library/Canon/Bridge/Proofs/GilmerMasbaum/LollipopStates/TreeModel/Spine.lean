/-
The planar spine of a plan of a lollipop tree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeModel.Bands

/-!
# The spine of a plan

The squares and bands of a plan are disjoint but at the windows, so they make a planar spine,
whose graph is a tree with loops.  Over the vertex of a loop lies a zone, the part of its column
above the lower part of its square, which holds its loop and meets no other piece.

## Main definitions

* `Canon.TreePlan.zone`, `Canon.TreePlan.spine`.

## Main results

* `Canon.TreePlan.isTree_spine`.
-/

noncomputable section

open Set Complex

namespace Canon

open BHMVPlanar Standardisation

namespace TreePlan

variable {nV nE g : ℕ} {ends : Fin nE → Bool → Fin nV} {loop : Fin g → Fin nE}
  {slot : Fin nE → Bool → Fin 3} {π : Fin g ≃ Fin g} {e₀ : Fin nE} {b₀ : Bool}
  (P : TreePlan ends loop slot π e₀ b₀)

/-- The zone over the vertex of a loop. -/
def zone (i : Fin g) : Set ℂ :=
  {z | z.re ∈ P.column (ends (loop i) false) ∧
    P.height (ends (loop i) false) - 4 / 5 * unit g ≤ z.im}

include P in
/-- Different loops are at different vertices. -/
theorem leaf_injective : Function.Injective fun i => ends (loop i) false := fun i j h => by
  refine π.symm.injective (Fin.ext ?_)
  rw [← (P.leaf i).1, ← (P.leaf j).1]
  exact congrArg P.col h

/-- Separate columns have no abscissa in common. -/
theorem column_disjoint {v w : Fin nV}
    (h : P.col v + P.len v ≤ P.col w ∨ P.col w + P.len w ≤ P.col v) {x : ℝ}
    (hv : x ∈ P.column v) (hw : x ∈ P.column w) : False := by
  obtain ⟨h1, h2⟩ := hv
  obtain ⟨h3, h4⟩ := hw
  rcases h with h | h
  · have : (P.col v : ℝ) + P.len v ≤ P.col w := by exact_mod_cast h
    linarith
  · have : (P.col w : ℝ) + P.len w ≤ P.col v := by exact_mod_cast h
    linarith

/-- The vertex of a loop has a separate column from any other that is not below it. -/
theorem leaf_cases {i : Fin g} {w : Fin nV} (h : w ≠ ends (loop i) false) :
    (P.col (ends (loop i) false) + P.len (ends (loop i) false) ≤ P.col w ∨
      P.col w + P.len w ≤ P.col (ends (loop i) false)) ∨
    P.depth w < P.depth (ends (loop i) false) := by
  rcases P.separated _ w h.symm with h' | h' | h' | h'
  · exact .inl (.inl h')
  · exact .inl (.inr h')
  · exact absurd rfl (h'.1 i)
  · exact .inr h'.2

/-- The band of an edge fills what its reading upwards fills. -/
theorem band_image (e : Fin nE) : P.band e '' bandRect = P.edgeMap e '' bandRect := by
  have hflip : ∀ z ∈ bandRect, 1 - z ∈ bandRect := fun z ⟨⟨h1, h2⟩, h3, h4⟩ =>
    ⟨⟨by simp only [sub_re, one_re]; linarith, by simp only [sub_re, one_re]; linarith⟩,
      by simp only [sub_im, one_im]; linarith, by simp only [sub_im, one_im]; linarith⟩
  ext x
  cases hr : P.edgeRev e <;> simp only [band, hr, Bool.false_eq_true, if_true, if_false, mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨1 - z, hflip z hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨1 - z, hflip z hz, by rw [sub_sub_cancel]⟩

variable (hg : 2 ≤ g)
include hg

omit hg in
/-- A deeper vertex is a step of `8 u` higher at least. -/
theorem height_le {v w : Fin nV} (h : P.depth v < P.depth w) :
    P.height v + 8 * unit g ≤ P.height w := by
  have : (P.depth v : ℝ) + 1 ≤ P.depth w := by exact_mod_cast h
  have hu : 0 ≤ unit g := by rw [unit]; positivity
  rw [height, height]
  nlinarith

/-- The band of a loop is in its zone. -/
theorem edgeMap_loop_mem (i : Fin g) {z : ℂ} (hz : z ∈ bandRect) :
    P.edgeMap (loop i) z ∈ P.zone i := by
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨h1, ⟨h2, -⟩, -⟩ := P.loop_mem hg i hz
  refine ⟨?_, by linarith⟩
  have := P.mid_room (ends (loop i) false) (x := (P.edgeMap (loop i) z).re -
    P.mid (ends (loop i) false)) (h1.trans (by linarith [hz.2.2]))
  rwa [add_sub_cancel] at this

/-- The zone of a loop meets no other square. -/
theorem zone_square {i : Fin g} {w : Fin nV} (h : w ≠ ends (loop i) false) {z : ℂ}
    (hz : z ∈ stdSquare) : P.square hg w z ∉ P.zone i := fun ⟨h1, h2⟩ => by
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨h3, -, h4⟩ := P.square_mem hg w hz
  rcases P.leaf_cases h with h' | h'
  · exact P.column_disjoint h' h1 h3
  · linarith [P.height_le h']

/-- The zone of a loop meets no other band. -/
theorem zone_edgeMap {i : Fin g} {e : Fin nE} (h : e ≠ loop i) {z : ℂ} (hz : z ∈ bandRect) :
    P.edgeMap e z ∉ P.zone i := fun hx => by
  obtain ⟨hu, -⟩ := unit_pos hg
  by_cases hl : e ∈ range loop
  · obtain ⟨j, rfl⟩ := hl
    obtain ⟨h1, -⟩ := P.edgeMap_loop_mem hg j hz
    have hne : ends (loop j) false ≠ ends (loop i) false := fun e' =>
      h (congrArg loop (P.leaf_injective e'))
    refine P.column_disjoint ?_ hx.1 h1
    have h2 := (P.leaf i).2.1
    have h3 := (P.leaf j).2.1
    have h4 : P.col (ends (loop i) false) ≠ P.col (ends (loop j) false) := by
      rw [(P.leaf i).1, (P.leaf j).1]
      exact fun e' => hne (by rw [π.symm.injective (Fin.ext e')])
    omega
  · obtain ⟨hx1, hx2⟩ := hx
    rcases eq_or_ne e e₀ with rfl | h0
    · obtain ⟨-, -, h3, -⟩ := P.root_mem hg hz
      have := (P.height_mem hg (ends (loop i) false)).1
      have h4 : P.height (ends e b₀) = -(8 / 5) := by simp [height, P.root.2.2.2.1]
      linarith
    · obtain ⟨h1, ⟨-, h2⟩, -⟩ := P.rising_mem hg hl h0 hz
      rcases eq_or_ne (ends e (!P.edgeRev e)) (ends (loop i) false) with hw | hw
      · rw [hw] at h2
        linarith
      rcases P.leaf_cases hw with h' | h'
      · exact P.column_disjoint h' hx1 h1
      · linarith [P.height_le h']

/-- The squares of different vertices are disjoint. -/
theorem disjoint_square {v w : Fin nV} (h : v ≠ w) :
    Disjoint (P.square hg v '' stdSquare) (P.square hg w '' stdSquare) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e⟩
  obtain ⟨h1, h2, h3⟩ := P.square_mem hg v hz
  obtain ⟨h4, h5, h6⟩ := P.square_mem hg w hz'
  rw [e] at h4 h5 h6
  rcases lt_trichotomy (P.depth v) (P.depth w) with hd | hd | hd
  · linarith [P.height_le hd]
  · exact P.column_disjoint (P.columns_of_depth_eq h hd) h1 h4
  · linarith [P.height_le hd]

variable (hI : LollipopIncidence ends loop slot)
include hI

/-- The bands of different edges are disjoint. -/
theorem disjoint_band {e e' : Fin nE} (h : e ≠ e') :
    Disjoint (P.band e '' bandRect) (P.band e' '' bandRect) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  rw [P.band_image, P.band_image, disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz⟩
  by_cases hl : e ∈ range loop
  · obtain ⟨i, rfl⟩ := hl
    exact P.zone_edgeMap hg h.symm hz' (hzz ▸ P.edgeMap_loop_mem hg i hz)
  by_cases hl' : e' ∈ range loop
  · obtain ⟨i, rfl⟩ := hl'
    exact P.zone_edgeMap hg h hz (hzz ▸ P.edgeMap_loop_mem hg i hz')
  have hroot : ∀ {f : Fin nE} {y : ℂ}, f ∉ range loop → f ≠ e₀ → y ∈ bandRect →
      -(8 / 5) + unit g ≤ (P.edgeMap f y).im := fun {f} {y} hf h0 hy => by
    obtain ⟨-, ⟨h2, -⟩, -⟩ := P.rising_mem hg hf h0 hy
    linarith [(P.height_mem hg (ends f (P.edgeRev f))).1]
  have h4 : P.height (ends e₀ b₀) = -(8 / 5) := by simp [height, P.root.2.2.2.1]
  rcases eq_or_ne e e₀ with rfl | h0
  · obtain ⟨-, -, h3, -⟩ := P.root_mem hg hz
    have := hroot hl' h.symm hz'
    rw [hzz] at this
    linarith
  rcases eq_or_ne e' e₀ with rfl | h0'
  · obtain ⟨-, -, h3, -⟩ := P.root_mem hg hz'
    have := hroot hl h0 hz
    rw [hzz] at h3
    linarith
  obtain ⟨a1, ⟨a2, a3⟩, -⟩ := P.rising_mem hg hl h0 hz
  obtain ⟨c1, ⟨c2, c3⟩, -⟩ := P.rising_mem hg hl' h0' hz'
  obtain ⟨-, s1, d1, -⟩ := (P.edgeRev_spec e).2.2 hl h0
  obtain ⟨-, s2, d2, -⟩ := (P.edgeRev_spec e').2.2 hl' h0'
  rw [hzz] at c1 c2 c3
  have hs : ∀ f : Fin nE, P.depth (ends f (!P.edgeRev f)) = P.depth (ends f (P.edgeRev f)) + 1 →
      P.height (ends f (!P.edgeRev f)) = P.height (ends f (P.edgeRev f)) + 8 * unit g :=
    fun f d => by
    rw [height, height, d]
    push_cast
    ring
  have e1 := hs e d1
  have e2 := hs e' d2
  rcases lt_trichotomy (P.depth (ends e (!P.edgeRev e))) (P.depth (ends e' (!P.edgeRev e')))
    with hd | hd | hd
  · linarith [P.height_le hd]
  · by_cases hw : ends e (!P.edgeRev e) = ends e' (!P.edgeRev e')
    · exact h (congrArg Prod.fst
        (hI.slot_injective (e, _) (e', _) hw (s1.trans s2.symm)))
    · exact P.column_disjoint (P.columns_of_depth_eq hw hd) a1 c1
  · linarith [P.height_le hd]

/-- An edge read upwards meets the squares only in the windows of its ends. -/
theorem edgeMap_inter_square {e : Fin nE} {v : Fin nV} {z : ℂ} (hz : z ∈ bandRect)
    (hv : P.edgeMap e z ∈ P.square hg v '' stdSquare) :
    (z.re = 0 ∧ ends e (P.edgeRev e) = v) ∨ (z.re = 1 ∧ ends e (!P.edgeRev e) = v) := by
  obtain ⟨hu, -⟩ := unit_pos hg
  obtain ⟨y, hy, hyz⟩ := hv
  obtain ⟨v1, v2, v3⟩ := P.square_mem hg v hy
  rw [hyz] at v1 v2 v3
  by_cases hl : e ∈ range loop
  · obtain ⟨i, rfl⟩ := hl
    have hw : v = ends (loop i) false := by
      by_contra hne
      exact P.zone_square hg hne hy (hyz ▸ P.edgeMap_loop_mem hg i hz)
    obtain ⟨-, ⟨h2, -⟩, h3, -⟩ := P.loop_mem hg i hz
    have hb : ∀ b, ends (loop i) b = v := fun b => (hI.ends_loop i b).trans hw.symm
    rcases h3 (by rw [hw] at v3; linarith) with h | h
    · exact .inl ⟨h, hb _⟩
    · exact .inr ⟨h, hb _⟩
  rcases eq_or_ne e e₀ with rfl | h0
  · obtain ⟨-, -, h3, h4⟩ := P.root_mem hg hz
    have hr := (P.edgeRev_spec e).1 rfl
    obtain ⟨-, -, -, r1, r2, -⟩ := P.root
    have hh : P.height (ends e b₀) = -(8 / 5) := by simp [height, r1]
    have hd : P.depth v = 0 := by
      by_contra hne
      linarith [P.height_le (v := ends e b₀) (w := v) (by omega)]
    have hv0 : P.height v = -(8 / 5) := by simp [height, hd]
    rcases h4 (by linarith) with ⟨h, hx⟩ | ⟨h, hx⟩
    · refine .inl ⟨h, ?_⟩
      rw [hr]
      by_contra hne
      exact P.column_disjoint (P.columns_of_depth_eq hne (r1.trans hd.symm)) hx v1
    · refine .inr ⟨h, ?_⟩
      rw [hr]
      by_contra hne
      exact P.column_disjoint (P.columns_of_depth_eq hne (r2.trans hd.symm)) hx v1
  · obtain ⟨a1, ⟨a2, a3⟩, a4, a5⟩ := P.rising_mem hg hl h0 hz
    obtain ⟨-, -, d1, ⟨c1, c2⟩, -⟩ := (P.edgeRev_spec e).2.2 hl h0
    set w := ends e (!P.edgeRev e)
    set u := ends e (P.edgeRev e)
    have hwu : P.height w = P.height u + 8 * unit g := by
      rw [height, height, d1]
      push_cast
      ring
    rcases eq_or_ne w v with hwv | hwv
    · refine .inr ⟨a5 ?_, hwv⟩
      rw [hwv] at a3 ⊢
      linarith
    have hd : P.depth v = P.depth u := by
      rcases lt_trichotomy (P.depth v) (P.depth u) with h | h | h
      · linarith [P.height_le h]
      · exact h
      · rcases lt_trichotomy (P.depth v) (P.depth w) with h' | h' | h'
        · omega
        · exact (P.column_disjoint (P.columns_of_depth_eq hwv h'.symm) a1 v1).elim
        · linarith [P.height_le h']
    have huv : u = v := by
      by_contra hne
      refine P.column_disjoint (P.columns_of_depth_eq hne hd.symm) (x := (P.edgeMap e z).re)
        ⟨?_, ?_⟩ v1
      · have : (P.col u : ℝ) ≤ P.col w := by exact_mod_cast c1
        linarith [a1.1]
      · have : ((P.col w : ℝ) + P.len w) ≤ P.col u + P.len u := by exact_mod_cast c2
        linarith [a1.2]
    refine .inl ⟨a4 ?_, huv⟩
    rw [huv] at a2 ⊢
    linarith

/-- A band meets the squares only in the windows of its ends. -/
theorem band_inter_square {e : Fin nE} {v : Fin nV} {z : ℂ} (hz : z ∈ bandRect)
    (hv : P.band e z ∈ P.square hg v '' stdSquare) :
    ∃ b : Bool, ends e b = v ∧ z.re = if b then 1 else 0 := by
  have hflip : 1 - z ∈ bandRect := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp; linarith, by simp; linarith⟩
  cases hr : P.edgeRev e
  · simp only [band, hr, Bool.false_eq_true, if_false] at hv
    rcases P.edgeMap_inter_square hg hI hz hv with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨false, hr ▸ h', by simpa using h⟩
    · exact ⟨true, by rw [hr] at h'; exact h', by simpa using h⟩
  · simp only [band, hr, if_true] at hv
    rcases P.edgeMap_inter_square hg hI hflip hv with ⟨h, h'⟩ | ⟨h, h'⟩
    · refine ⟨true, hr ▸ h', ?_⟩
      simp at h ⊢
      linarith
    · refine ⟨false, by rw [hr] at h'; exact h', ?_⟩
      simp at h ⊢
      linarith

/-- **The spine of a plan.** -/
def spine : PlanarSpine nV nE g where
  ends := ends
  loop := loop
  slot := slot
  chart := P.square hg
  band := P.band
  puncture i := petalCentre (π.symm i)
  det_chart := P.det_square hg
  band_embedded := P.band_embedded hg
  band_eq e b _ hz hb := P.band_eventually_eq hg
    (fun i c h => by simpa using congrArg Prod.snd (hI.slot_injective (loop i, c) (loop i, !c)
      ((hI.ends_loop i c).trans (hI.ends_loop i (!c)).symm) h))
    (fun i => hI.ends_loop i true) e b hz hb
  disjoint_band _ _ h := P.disjoint_band hg hI h
  disjoint_square _ _ h := P.disjoint_square hg h
  band_inter_square _ _ _ hz hv := P.band_inter_square hg hI hz hv
  loop_injective := hI.loop_injective
  ends_loop i := hI.ends_loop i true
  slot_loop := P.loop_slot

/-- **The graph of the spine is a tree with loops.** -/
theorem isTree_spine : (P.spine hg hI).IsTree := by
  refine ⟨fun v w => Relation.ReflTransGen.mono ?_ _ _ (hI.connected v w), ?_⟩
  · rintro a b ⟨e, he, c, h1, h2⟩
    refine ⟨e, he, ?_⟩
    cases c
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h2, h1⟩
  · have h := hI.card_edges
    rw [Nat.card_eq_fintype_card] at h
    exact h

end TreePlan

end Canon

end
