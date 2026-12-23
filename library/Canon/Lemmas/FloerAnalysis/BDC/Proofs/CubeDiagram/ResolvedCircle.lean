/-
The circle of a strip cut at the ends of a crosscut.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedCube

/-!
# The circle of a strip cut at the ends of a crosscut

The ends of a crosscut cut the circle of its strip in two open arcs, the parts left out by the
two choices.  So the component through a crossing that stays is the part left out by the other
choice, and the resolved lower circles are circle by circle the crosscut with this component.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Section 6.

## Main results

* `FloerAnalysis.BDC.IsResolution.connectedComponentIn_circle`: the two components.
* `FloerAnalysis.BDC.iUnion_eq_cubeLower`: the resolved circles one by one.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ}

/-- A closed lower arc lies on the circle of its end, when the lower circles are closed and
disjoint. -/
theorem CellModel.arc_subset_circle (C : CellModel S a b w edge circ P pt c arc)
    (hcl : ∀ i, IsClosed (range fun u => a (i, u)))
    (hdisj : Pairwise fun i j => Disjoint (range fun u => a (i, u)) (range fun u => a (j, u)))
    {d : Fin m × ZMod 4} (hd : endColour d = false) :
    arc d '' Icc 0 1 ⊆ range fun u => a (circ (d.1, false), u) := by
  set i₀ := circ (d.1, false)
  have hcov : arc d '' Icc 0 1 ⊆ (range fun u => a (i₀, u)) ∪
      ⋃ i : {i // i ≠ i₀}, range fun u => a (i.1, u) := by
    rintro _ ⟨t, ht, rfl⟩
    have := C.arc_mem d t ht
    rw [hd] at this
    obtain ⟨⟨i, u⟩, e⟩ := this
    by_cases hi : i = i₀
    exacts [Or.inl ⟨u, hi ▸ e⟩, Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, u, e⟩)]
  intro y hy
  by_contra hy'
  have h0 : pt d.1 ∈ range fun u => a (i₀, u) := (C.readOff.circles d.1).1
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_Icc.image _ (C.continuous_arc d)) _ _ (hcl i₀)
    (isClosed_iUnion_of_finite fun i : {i // i ≠ i₀} => hcl i.1) hcov
    ⟨pt d.1, ⟨0, left_mem_Icc.2 zero_le_one, C.arc_zero d⟩, h0⟩
    ⟨y, hy, (hcov hy).resolve_left hy'⟩
  obtain ⟨⟨i, hi⟩, hzi⟩ := mem_iUnion.1 hz'
  exact disjoint_left.1 (hdisj hi) hzi hz

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)

include R

/-- An arc of the circle of the strip ends where the next starts. -/
theorem arc_pos_one (n : ℕ) : arc (pos hc o n) 1 = arc (pos hc o (n + 1)) 0 := by
  rw [R.cells.arc_one, R.cells.arc_zero, edge_pos hc o]
  rfl

/-- The points of the circle of a strip are told apart by their arcs and times. -/
theorem place_inj {n n' : ℕ} (hn : n < L) (hn' : n' < L) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (e : arc (pos hc o n) t = arc (pos hc o n') t') :
    n = n' ∧ t = t' := by
  have C := R.cells
  have h := R.strip
  rcases ht.1.eq_or_lt with rfl | h0 <;> rcases ht'.1.eq_or_lt with rfl | h0'
  · rw [C.arc_zero, C.arc_zero] at e
    exact ⟨h.pt_inj _ _ hn hn' (C.readOff.crossings.1 e), rfl⟩
  · exact absurd ⟨_, (C.arc_zero _).symm.trans e⟩ (C.arc_notMem _ t' ⟨h0', ht'.2⟩)
  · exact absurd ⟨_, (C.arc_zero _).symm.trans e.symm⟩ (C.arc_notMem _ t ⟨h0, ht.2⟩)
  rcases C.eq_of_arc_eq ⟨h0, ht.2⟩ ⟨h0', ht'.2⟩ e with ⟨e', e''⟩ | ⟨e', -⟩
  · rw [← corner_zero hc o, ← corner_zero hc o n, h.corner_inj hn' hn] at e'
    exact ⟨e'.1.symm, e''.symm⟩
  · rw [edge_pos hc o, ← corner_zero hc o] at e'
    rcases (show n + 1 ≤ L from hn).eq_or_lt with hL | hL
    · rw [show n + 1 = 0 + L by omega, h.corner_add_period, h.corner_inj hn' h.pos_pos] at e'
      exact absurd e'.2 (by decide)
    · rw [h.corner_inj hn' hL] at e'
      exact absurd e'.2 (by decide)

/-- The part left out by the first choice, by arcs and times. -/
theorem mem_deletedPart_iff {y : Y} :
    y ∈ deletedPart hc o arc k t₀ t₁ ↔ ∃ n t, n < L ∧ t ∈ Ico (0 : ℝ) 1 ∧
      y = arc (pos hc o n) t ∧ (n = 0 ∧ t₀ < t ∨ 1 ≤ n ∧ n < k ∨ n = k ∧ t < t₁) := by
  have h2 := R.two_le
  have hL := R.strip.lt_right
  obtain ⟨h0, h0'⟩ := R.mem₀
  obtain ⟨h1, h1'⟩ := R.mem₁
  have z : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  constructor
  · rintro ((⟨t, ht, rfl⟩ | hy) | ⟨t, ht, rfl⟩)
    · rcases ht.2.eq_or_lt with rfl | hlt
      · exact ⟨1, 0, by omega, z, R.arc_pos_one 0, Or.inr (Or.inl ⟨le_rfl, by omega⟩)⟩
      · exact ⟨0, t, by omega, ⟨h0.le.trans ht.1.le, hlt⟩, rfl, Or.inl ⟨rfl, ht.1⟩⟩
    · simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨i, ⟨hi, hik⟩, t, ht, rfl⟩ := hy
      rcases ht.2.eq_or_lt with rfl | hlt
      · rcases (show i + 1 ≤ k from hik).eq_or_lt with e | e
        · exact ⟨k, 0, by omega, z, e ▸ R.arc_pos_one i, Or.inr (Or.inr ⟨rfl, h1⟩)⟩
        · exact ⟨i + 1, 0, by omega, z, R.arc_pos_one i, Or.inr (Or.inl ⟨by omega, e⟩)⟩
      · exact ⟨i, t, by omega, ⟨ht.1, hlt⟩, rfl, Or.inr (Or.inl ⟨hi, hik⟩)⟩
    · exact ⟨k, t, by omega, ⟨ht.1, ht.2.trans h1'⟩, rfl, Or.inr (Or.inr ⟨rfl, ht.2⟩)⟩
  · rintro ⟨n, t, -, ht, rfl, ⟨rfl, h'⟩ | ⟨hn, hn'⟩ | ⟨rfl, h'⟩⟩
    · exact Or.inl (Or.inl ⟨t, ⟨h', ht.2.le⟩, rfl⟩)
    · exact Or.inl (Or.inr (mem_biUnion (show n ∈ Ico 1 k from ⟨hn, hn'⟩)
        ⟨t, Ico_subset_Icc_self ht, rfl⟩))
    · exact Or.inr ⟨t, ⟨ht.1, h'⟩, rfl⟩

/-- The part left out by the second choice, by arcs and times. -/
theorem mem_secondPart_iff {y : Y} :
    y ∈ secondPart hc o arc L k t₀ t₁ ↔ ∃ n t, n < L ∧ t ∈ Ico (0 : ℝ) 1 ∧
      y = arc (pos hc o n) t ∧ (n = 0 ∧ t < t₀ ∨ k < n ∨ n = k ∧ t₁ < t) := by
  have h2 := R.two_le
  have hL := R.strip.lt_right
  have hN := R.strip.one_le
  obtain ⟨h0, h0'⟩ := R.mem₀
  obtain ⟨h1, h1'⟩ := R.mem₁
  have z : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  have hper : pos hc o L = pos hc o 0 := R.strip.period
  simp only [secondPart, deletedPart, pos_mirror, mirrorEnd_mirrorEnd, Nat.add_zero,
    show k + (L - k) = L by omega, hper]
  constructor
  · rintro ((⟨t, ht, rfl⟩ | hy) | ⟨t, ht, rfl⟩)
    · rcases ht.2.eq_or_lt with rfl | hlt
      · exact ⟨k + 1, 0, by omega, z, R.arc_pos_one k, Or.inr (Or.inl (by omega))⟩
      · exact ⟨k, t, by omega, ⟨h1.le.trans ht.1.le, hlt⟩, rfl, Or.inr (Or.inr ⟨rfl, ht.1⟩)⟩
    · simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨i, ⟨hi, hik⟩, t, ht, rfl⟩ := hy
      rcases ht.2.eq_or_lt with rfl | hlt
      · rcases (show k + i + 1 ≤ L by omega).eq_or_lt with e | e
        · exact ⟨0, 0, by omega, z, (R.arc_pos_one _).trans (by rw [e, hper]), Or.inl ⟨rfl, h0⟩⟩
        · exact ⟨k + i + 1, 0, e, z, R.arc_pos_one _, Or.inr (Or.inl (by omega))⟩
      · exact ⟨k + i, t, by omega, ⟨ht.1, hlt⟩, rfl, Or.inr (Or.inl (by omega))⟩
    · exact ⟨0, t, by omega, ⟨ht.1, ht.2.trans h0'⟩, rfl, Or.inl ⟨rfl, ht.2⟩⟩
  · rintro ⟨n, t, hn, ht, rfl, ⟨rfl, h'⟩ | hn' | ⟨rfl, h'⟩⟩
    · exact Or.inr ⟨t, ⟨ht.1, h'⟩, rfl⟩
    · refine Or.inl (Or.inr (mem_biUnion (show n - k ∈ Ico 1 (L - k) from
        ⟨by omega, by omega⟩) ⟨t, Ico_subset_Icc_self ht, ?_⟩))
      rw [Nat.add_sub_cancel' hn'.le]
    · exact Or.inl (Or.inl ⟨t, ⟨h', ht.2.le⟩, rfl⟩)

/-- The two parts are disjoint. -/
theorem disjoint_parts :
    Disjoint (deletedPart hc o arc k t₀ t₁) (secondPart hc o arc L k t₀ t₁) := by
  have h2 := R.two_le
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨n, t, hn, ht, rfl, hfst⟩ := R.mem_deletedPart_iff.1 hy
  obtain ⟨n', t', hn', ht', e, hsnd⟩ := R.mem_secondPart_iff.1 hy'
  obtain ⟨rfl, rfl⟩ := R.place_inj hn hn' ht ht' e
  rcases hfst with ⟨e₁, h₁⟩ | h₁ | ⟨e₁, h₁⟩ <;> rcases hsnd with ⟨e₂, h₂⟩ | h₂ | ⟨e₂, h₂⟩
  all_goals first | omega | exact absurd h₁ h₂.not_gt

/-- The parts avoid the ends of the crosscut. -/
theorem ends_notMem_parts {y : Y} (hy : y ∈ ({γ 0, γ 1} : Set Y)) :
    y ∉ deletedPart hc o arc k t₀ t₁ ∧ y ∉ secondPart hc o arc L k t₀ t₁ := by
  have h2 := R.two_le
  have hL := R.strip.lt_right
  have hI₀ : t₀ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self R.mem₀
  have hI₁ : t₁ ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self R.mem₁
  rw [mem_insert_iff, mem_singleton_iff, R.zero, R.one] at hy
  constructor <;> intro hm
  · obtain ⟨n, t, hn, ht, e, hcase⟩ := R.mem_deletedPart_iff.1 hm
    rcases hy with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := R.place_inj (show 0 < L by omega) hn hI₀ ht e
      rcases hcase with ⟨-, h'⟩ | h' | ⟨h', -⟩
      exacts [lt_irrefl _ h', by omega, by omega]
    · obtain ⟨rfl, rfl⟩ := R.place_inj (show k < L by omega) hn hI₁ ht e
      rcases hcase with ⟨h', -⟩ | h' | ⟨-, h'⟩
      exacts [by omega, by omega, lt_irrefl _ h']
  · obtain ⟨n, t, hn, ht, e, hcase⟩ := R.mem_secondPart_iff.1 hm
    rcases hy with rfl | rfl
    · obtain ⟨rfl, rfl⟩ := R.place_inj (show 0 < L by omega) hn hI₀ ht e
      rcases hcase with ⟨-, h'⟩ | h' | ⟨h', -⟩
      exacts [lt_irrefl _ h', by omega, by omega]
    · obtain ⟨rfl, rfl⟩ := R.place_inj (show k < L by omega) hn hI₁ ht e
      rcases hcase with ⟨h', -⟩ | h' | ⟨-, h'⟩
      exacts [by omega, by omega, lt_irrefl _ h']

/-- **The circle of a strip** is made of the two parts and the ends of the crosscut. -/
theorem circle_eq (hcl : ∀ i, IsClosed (range fun u => a (i, u)))
    (hdisj : Pairwise fun i j => Disjoint (range fun u => a (i, u)) (range fun u => a (j, u))) :
    (range fun u => a (circ (o.1, false), u)) =
      deletedPart hc o arc k t₀ t₁ ∪ secondPart hc o arc L k t₀ t₁ ∪ {γ 0, γ 1} := by
  have C := R.cells
  have h := R.strip
  have hL := h.lt_right
  have hpos : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
      arc (pos hc o n) t ∈ range fun u => a (circ (o.1, false), u) := fun n t ht => by
    have := C.arc_subset_circle hcl hdisj ((colour_pos hc o n).trans h.colour)
      (mem_image_of_mem _ ht)
    rwa [show circ ((pos hc o n).1, false) = circ (o.1, false) from h.circ_pt n] at this
  refine Subset.antisymm (fun y hy => ?_) ?_
  · -- a point of the circle has an arc and a time
    obtain ⟨n, t, hn, ht, rfl⟩ : ∃ n t, n < L ∧ t ∈ Ico (0 : ℝ) 1 ∧ y = arc (pos hc o n) t := by
      have hya : y ∈ range a := by
        obtain ⟨u, rfl⟩ := hy
        exact mem_range_self _
      rcases C.cover (Or.inl hya) with ⟨p, rfl⟩ | hd
      · have hp : circ (p, false) = circ (o.1, false) := by_contra fun hne =>
          disjoint_left.1 (hdisj hne) (C.readOff.circles p).1 hy
        obtain ⟨n, hn, rfl⟩ := h.exists_pt_eq hp
        exact ⟨n, 0, hn, left_mem_Ico.2 zero_lt_one, (C.arc_zero _).symm⟩
      obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 hd
      have hcol : endColour d = false := by
        by_contra hb
        rw [Bool.not_eq_false] at hb
        exact C.arc_notMem_other (d := d) ht (by rw [hb, cond_true]; exact hya)
      have hdc : circ (d.1, false) = circ (o.1, false) := by_contra fun hne =>
        disjoint_left.1 (hdisj hne)
          (C.arc_subset_circle hcl hdisj hcol (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) hy
      obtain ⟨n, hn, hp⟩ := h.exists_pt_eq hdc
      rcases h.lower_cases hcol hp with e | e
      · exact ⟨n, t, hn, Ioo_subset_Ico_self ht, by rw [e, corner_zero]⟩
      obtain ⟨i, hi, hd'⟩ : ∃ i < L, d = edge (pos hc o i) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · refine ⟨L - 1, by omega, ?_⟩
          rw [edge_pos hc o, show L - 1 + 1 = 0 + L by omega, h.corner_add_period]
          exact e
        · refine ⟨n - 1, by omega, ?_⟩
          rw [edge_pos hc o, Nat.sub_add_cancel hn0]
          exact e
      exact ⟨i, 1 - t, hi, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by rw [hd', C.arc_edge _ t (Ioo_subset_Icc_self ht)]⟩
    by_cases hm : arc (pos hc o n) t ∈ ({γ 0, γ 1} : Set Y)
    · exact Or.inr hm
    have hne₀ : ¬ (n = 0 ∧ t = t₀) := fun ⟨e₁, e₂⟩ => hm (by simp [R.zero, e₁, e₂])
    have hne₁ : ¬ (n = k ∧ t = t₁) := fun ⟨e₁, e₂⟩ => hm (by simp [R.one, e₁, e₂])
    have h2 := R.two_le
    rcases lt_trichotomy n k with hnk | rfl | hnk
    · rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rcases lt_trichotomy t t₀ with h' | h' | h'
        · exact Or.inl (Or.inr (R.mem_secondPart_iff.2 ⟨0, t, hn, ht, rfl, Or.inl ⟨rfl, h'⟩⟩))
        · exact absurd ⟨rfl, h'⟩ hne₀
        · exact Or.inl (Or.inl (R.mem_deletedPart_iff.2 ⟨0, t, hn, ht, rfl, Or.inl ⟨rfl, h'⟩⟩))
      · exact Or.inl (Or.inl (R.mem_deletedPart_iff.2
          ⟨n, t, hn, ht, rfl, Or.inr (Or.inl ⟨hn0, hnk⟩)⟩))
    · rcases lt_trichotomy t t₁ with h' | h' | h'
      · exact Or.inl (Or.inl (R.mem_deletedPart_iff.2
          ⟨n, t, hn, ht, rfl, Or.inr (Or.inr ⟨rfl, h'⟩)⟩))
      · exact absurd ⟨rfl, h'⟩ hne₁
      · exact Or.inl (Or.inr (R.mem_secondPart_iff.2
          ⟨n, t, hn, ht, rfl, Or.inr (Or.inr ⟨rfl, h'⟩)⟩))
    · exact Or.inl (Or.inr (R.mem_secondPart_iff.2 ⟨n, t, hn, ht, rfl, Or.inr (Or.inl hnk)⟩))
  · rintro y ((hy | hy) | hy)
    · obtain ⟨n, t, -, ht, rfl, -⟩ := R.mem_deletedPart_iff.1 hy
      exact hpos n t (Ico_subset_Icc_self ht)
    · obtain ⟨n, t, -, ht, rfl, -⟩ := R.mem_secondPart_iff.1 hy
      exact hpos n t (Ico_subset_Icc_self ht)
    · rw [mem_insert_iff, mem_singleton_iff, R.zero, R.one] at hy
      rcases hy with rfl | rfl
      exacts [hpos 0 _ (Ioo_subset_Icc_self R.mem₀), hpos k _ (Ioo_subset_Icc_self R.mem₁)]

/-- The part left out by the first choice is connected. -/
theorem isPreconnected_deletedPart : IsPreconnected (deletedPart hc o arc k t₀ t₁) := by
  have h2 := R.two_le
  have hL := R.strip.lt_right
  have hIc : ∀ n {s : Set ℝ}, s.OrdConnected → s ⊆ Icc 0 1 →
      IsPreconnected (arc (pos hc o n) '' s) := fun n {s} hs hsub =>
    (isPreconnected_iff_ordConnected.2 hs).image _ ((R.cells.continuous_arc _).mono hsub)
  have hmid : IsPreconnected (⋃ i ∈ Ico 1 k, arc (pos hc o i) '' Icc 0 1) :=
    IsPreconnected.biUnion_of_chain ordConnected_Ico
      (fun n _ => hIc n ordConnected_Icc subset_rfl) fun n _ _ =>
      ⟨arc (pos hc o n) 1, ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩,
        ⟨0, left_mem_Icc.2 zero_le_one, (R.arc_pos_one n).symm⟩⟩
  refine IsPreconnected.union (arc (pos hc o (k - 1)) 1) ?_ ?_
    (IsPreconnected.union (arc (pos hc o 0) 1) ⟨1, right_mem_Ioc.2 R.mem₀.2, rfl⟩ ?_
      (hIc 0 ordConnected_Ioc fun t ht => ⟨(R.mem₀.1.trans ht.1).le, ht.2⟩) hmid)
    (hIc k ordConnected_Ico fun t ht => ⟨ht.1, (ht.2.trans R.mem₁.2).le⟩)
  · exact Or.inr (mem_biUnion (show k - 1 ∈ Ico 1 k from ⟨by omega, by omega⟩)
      ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)
  · refine ⟨0, left_mem_Ico.2 R.mem₁.1, ?_⟩
    rw [R.arc_pos_one, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  · exact mem_biUnion (show 1 ∈ Ico 1 k from ⟨le_rfl, by omega⟩)
      ⟨0, left_mem_Icc.2 zero_le_one, (R.arc_pos_one 0).symm⟩

/-- The closure of the part left out by the first choice adds only the ends of the crosscut. -/
theorem closure_deletedPart [T2Space Y] :
    closure (deletedPart hc o arc k t₀ t₁) ⊆ deletedPart hc o arc k t₀ t₁ ∪ {γ 0, γ 1} := by
  have h0 := R.mem₀
  have h1 := R.mem₁
  have hcl : ∀ n {u v : ℝ}, 0 ≤ u → v ≤ 1 → IsClosed (arc (pos hc o n) '' Icc u v) :=
    fun n {u v} hu hv => (isCompact_Icc.image_of_continuousOn
      ((R.cells.continuous_arc _).mono (Icc_subset_Icc hu hv))).isClosed
  refine (closure_minimal (t := arc (pos hc o 0) '' Icc t₀ 1 ∪
    (⋃ i ∈ Ico 1 k, arc (pos hc o i) '' Icc 0 1) ∪ arc (pos hc o k) '' Icc 0 t₁) ?_ ?_).trans ?_
  · exact union_subset_union (union_subset_union (image_mono Ioc_subset_Icc_self) subset_rfl)
      (image_mono Ico_subset_Icc_self)
  · exact ((hcl 0 h0.1.le le_rfl).union ((finite_Ico 1 k).isClosed_biUnion
      fun i _ => hcl i le_rfl le_rfl)).union (hcl k le_rfl h1.2.le)
  · rintro y ((⟨t, ht, rfl⟩ | hy) | ⟨t, ht, rfl⟩)
    · rcases ht.1.eq_or_lt with rfl | hlt
      · exact Or.inr (by simp [R.zero])
      · exact Or.inl (Or.inl (Or.inl ⟨t, ⟨hlt, ht.2⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr hy))
    · rcases ht.2.eq_or_lt with rfl | hlt
      · exact Or.inr (by simp [R.one])
      · exact Or.inl (Or.inr ⟨t, ⟨ht.1, hlt⟩, rfl⟩)

/-- The crossings `1, …, k` are in the first part, the others on the circle in the second. -/
theorem pt_mem_choicePart {n : ℕ} (hn : n < L) :
    pt (Gadget.pt hc o n) ∈
      choicePart hc o arc L k t₀ t₁ (decide (n = 0 ∨ k < n)) := by
  have z : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := left_mem_Ico.2 zero_lt_one
  by_cases hn' : n = 0 ∨ k < n
  · rw [decide_eq_true hn']
    refine R.mem_secondPart_iff.2 ⟨n, 0, hn, z, (R.cells.arc_zero _).symm, ?_⟩
    rcases hn' with rfl | h'
    exacts [Or.inl ⟨rfl, R.mem₀.1⟩, Or.inr (Or.inl h')]
  · rw [decide_eq_false hn']
    push Not at hn'
    refine R.mem_deletedPart_iff.2 ⟨n, 0, hn, z, (R.cells.arc_zero _).symm, ?_⟩
    rcases hn'.2.eq_or_lt with rfl | h'
    exacts [Or.inr (Or.inr ⟨rfl, R.mem₁.1⟩), Or.inr (Or.inl ⟨by omega, h'⟩)]

/-- **The two components**: a point of a part has that part as its component in the circle
without the ends of the crosscut. -/
theorem connectedComponentIn_circle [T2Space Y] (hcl : ∀ i, IsClosed (range fun u => a (i, u)))
    (hdisj : Pairwise fun i j => Disjoint (range fun u => a (i, u)) (range fun u => a (j, u)))
    {s : Bool} {y : Y} (hy : y ∈ choicePart hc o arc L k t₀ t₁ s) :
    connectedComponentIn ((range fun u => a (circ (o.1, false), u)) \ {γ 0, γ 1}) y =
      choicePart hc o arc L k t₀ t₁ s := by
  set F := (range fun u => a (circ (o.1, false), u)) \ {γ 0, γ 1}
  have hF : F = deletedPart hc o arc k t₀ t₁ ∪ secondPart hc o arc L k t₀ t₁ := by
    show _ \ _ = _
    rw [R.circle_eq hcl hdisj, union_sdiff_right]
    refine Disjoint.sdiff_eq_left (disjoint_left.2 fun x hx hx' => ?_)
    rcases hx with hx | hx
    exacts [(R.ends_notMem_parts hx').1 hx, (R.ends_notMem_parts hx').2 hx]
  have hpair : ({γ (1 - 0), γ (1 - 1)} : Set Y) = {γ 0, γ 1} := by
    rw [sub_zero, sub_self, pair_comm]
  have hsep : ∀ {D E : Set Y}, F = D ∪ E → Disjoint D E → IsPreconnected D →
      closure D ⊆ D ∪ {γ 0, γ 1} → closure E ⊆ E ∪ {γ 0, γ 1} → ∀ x ∈ D,
      connectedComponentIn F x = D := fun {D E} hDE hd hc hD hE x hx => by
    refine Subset.antisymm (fun z hz => ?_)
      (hc.subset_connectedComponentIn hx (hDE ▸ subset_union_left))
    by_contra hzD
    have hzE : z ∈ E := (hDE ▸ connectedComponentIn_subset _ _ hz).resolve_left hzD
    obtain ⟨v, hv, hvD, hvE⟩ := isPreconnected_closed_iff.1
      isPreconnected_connectedComponentIn _ _ isClosed_closure isClosed_closure
      ((connectedComponentIn_subset F x).trans
        (hDE ▸ union_subset_union subset_closure subset_closure))
      ⟨x, mem_connectedComponentIn (hDE ▸ Or.inl hx), subset_closure hx⟩
      ⟨z, hz, subset_closure hzE⟩
    have hvF := connectedComponentIn_subset _ _ hv
    exact disjoint_left.1 hd ((hD hvD).resolve_right hvF.2) ((hE hvE).resolve_right hvF.2)
  have hsnd : closure (secondPart hc o arc L k t₀ t₁) ⊆
      secondPart hc o arc L k t₀ t₁ ∪ {γ 0, γ 1} := hpair ▸ R.mirror.closure_deletedPart
  cases s
  · exact hsep hF R.disjoint_parts R.isPreconnected_deletedPart R.closure_deletedPart hsnd y hy
  · exact hsep (hF.trans (union_comm _ _)) R.disjoint_parts.symm
      R.mirror.isPreconnected_deletedPart hsnd R.closure_deletedPart y hy

end IsResolution

variable {ι : Type*} {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ} {γ : ι → ℝ → Y} {t₀ t₁ : ι → ℝ}
  (hR : ∀ j, IsResolution S a b w P pt c arc hc (o j) (L j) (k j) (N j) (γ j) (t₀ j) (t₁ j))
  (hdist : Injective fun j => circ ((o j).1, false))
  (hcl : ∀ i, IsClosed (range fun u => a (i, u)))
  (hdisj : Pairwise fun i j => Disjoint (range fun u => a (i, u)) (range fun u => a (j, u)))
  {T : Finset ι} {s : ι → Bool} {C : Fin g → Set Y}
  (hkeep : ∀ i, (∀ j ∈ T, circ ((o j).1, false) ≠ i) → C i = range fun u => a (i, u))
  (hcut : ∀ j ∈ T, C (circ ((o j).1, false)) =
    γ j '' Icc 0 1 ∪ choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) (!s j))

include hR hdist hcl hdisj hkeep hcut

/-- **The resolved circles one by one**: on the circle of a resolved strip the crosscut and the
component that stays. -/
theorem iUnion_eq_cubeLower : ⋃ i, C i = cubeLower hc o a arc L k γ t₀ t₁ T s := by
  have hpart : ∀ j b, choicePart hc (o j) arc (L j) (k j) (t₀ j) (t₁ j) b ⊆
      range fun u => a (circ ((o j).1, false), u) := fun j b => by
    rw [(hR j).circle_eq hcl hdisj]
    cases b
    exacts [subset_union_left.trans subset_union_left, subset_union_right.trans subset_union_left]
  have hends : ∀ j, ({γ j 0, γ j 1} : Set Y) ⊆ γ j '' Icc 0 1 := fun j =>
    insert_subset (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
      (singleton_subset_iff.2 (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one)))
  ext y
  simp only [cubeLower, mem_iUnion, mem_union, Set.mem_sdiff, exists_prop, not_exists, not_and]
  constructor
  · rintro ⟨i, hy⟩
    by_cases hi : ∃ j ∈ T, circ ((o j).1, false) = i
    · obtain ⟨j, hj, rfl⟩ := hi
      rw [hcut j hj] at hy
      rcases hy with hy | hy
      · exact Or.inr ⟨j, hj, hy⟩
      have hA := hpart j _ hy
      refine Or.inl ⟨hA.imp' (fun u => (_, u)) fun _ e => e, fun l hl hyl => ?_⟩
      rcases eq_or_ne l j with rfl | hne
      · cases hs : s l <;> rw [hs] at hy hyl
        · exact disjoint_left.1 (hR l).disjoint_parts hyl hy
        · exact disjoint_left.1 (hR l).disjoint_parts hy hyl
      · exact disjoint_left.1 (hdisj (hdist.ne hne)) (hpart l _ hyl) hA
    · push Not at hi
      rw [hkeep i hi] at hy
      exact Or.inl ⟨hy.imp' (fun u => (i, u)) fun _ e => e,
        fun l hl hyl => disjoint_left.1 (hdisj (hi l hl)) (hpart l _ hyl) hy⟩
  · rintro (⟨⟨⟨i, u⟩, rfl⟩, hy⟩ | ⟨j, hj, hy⟩)
    · by_cases hi : ∃ j ∈ T, circ ((o j).1, false) = i
      · obtain ⟨j, hj, rfl⟩ := hi
        have hA : a (circ ((o j).1, false), u) ∈
            range fun u => a (circ ((o j).1, false), u) := ⟨u, rfl⟩
        refine ⟨circ ((o j).1, false), ?_⟩
        rw [hcut j hj]
        rw [(hR j).circle_eq hcl hdisj] at hA
        have hyj := hy j hj
        cases hs : s j <;> rw [hs] at hyj <;> rcases hA with (hA | hA) | hA
        exacts [absurd hA hyj, Or.inr hA, Or.inl (hends j hA), Or.inr hA, absurd hA hyj,
          Or.inl (hends j hA)]
      · push Not at hi
        exact ⟨i, by rw [hkeep i hi]; exact ⟨u, rfl⟩⟩
    · exact ⟨_, by rw [hcut j hj]; exact Or.inl hy⟩

omit hdist hcl hdisj in
/-- The kept crossings stay on their circles. -/
theorem pt_mem_of_mem_keptSet (hC : CellModel S a b w edge circ P pt c arc) {p : Fin m}
    (hp : p ∈ keptSet hc o L k T s) :
    pt p ∈ C (circ (p, false)) := by
  by_cases hi : ∃ j ∈ T, circ ((o j).1, false) = circ (p, false)
  · obtain ⟨j, hj, e⟩ := hi
    obtain ⟨n, hn, rfl⟩ := (hR j).strip.exists_pt_eq e.symm
    rw [← e, hcut j hj]
    refine Or.inr ?_
    have hmem := (hR j).pt_mem_choicePart hn
    have hL := (hR j).strip.lt_right
    rw [show decide (n = 0 ∨ k j < n) = !s j from ?_] at hmem
    · exact hmem
    obtain ⟨hfst, hsnd⟩ := hp j hj
    cases hs : s j
    · have := ((hR j).strip.mem_outsideArc hn).1 (hfst hs)
      simpa using this
    · rw [Bool.not_true, decide_eq_false_iff_not]
      rintro (rfl | h')
      · refine hsnd hs (L j) (by omega) le_rfl ?_
        rw [Gadget.pt, (hR j).strip.period]
        rfl
      · exact hsnd hs n h' hn.le rfl
  · push Not at hi
    rw [hkeep _ hi]
    exact (hC.readOff.circles p).1

end FloerAnalysis.BDC

end
