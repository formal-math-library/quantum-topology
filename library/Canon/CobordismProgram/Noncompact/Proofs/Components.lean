import Canon.CobordismProgram.Noncompact.Proofs.CellPaths
import Canon.CobordismProgram.Noncompact.Proofs.Classes
import Canon.CobordismProgram.Noncompact.Proofs.Pushing

/-!
# The components of a cell near its cuts

In the closed interval at an end of a cell in the first direction the two times are coordinates
on the members, so each component meeting it climbs as high as wanted.  In an interval of the last
direction each point can be pushed up inside the cell, and two joined points above a level of this
interval are joined above it.

## Main results

* `CobordismProgram.Noncompact.exists_above_of_collar`: climbing along the side of a cell.
* `CobordismProgram.Noncompact.exists_raise`: pushing up in an interval of the last direction.
* `CobordismProgram.Noncompact.joinedIn_above`: joining above a level of the lower interval.
-/

open Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {m l : ℕ} {k : Fin 2 → ℕ} {σ : BordismFamily 2 m k l} {β : Fin m}
  {s : TopologicalSimplex l} {lo hi : ∀ i, Fin (k i + 1)}

/-- The open boxes between the cuts, over all parameters. -/
def slabBox (σ : BordismFamily 2 m k l) (lo hi : ∀ i, Fin (k i + 1)) : Set (Point 2 l) :=
  {p | ∀ i, p.1.2 i ∈ Ioo ((σ.intervals i).lo (lo i) p.2) ((σ.intervals i).hi (hi i) p.2)}

/-- The boxes between cuts are open. -/
theorem isOpen_slabBox (σ : BordismFamily 2 m k l) (lo hi : ∀ i, Fin (k i + 1)) :
    IsOpen (slabBox σ lo hi) := by
  simp only [slabBox, ofPred_forall, mem_Ioo, ofPred_and]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt (((σ.intervals i).continuous_lo _).comp continuous_snd) (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (((σ.intervals i).continuous_hi _).comp continuous_snd))

/-- Points of a component of a cell are joined in it. -/
theorem joinedIn_cell {x y : Ambient 2} (hx : x ∈ cell σ β s lo hi)
    (hy : y ∈ connectedComponentIn (cell σ β s lo hi) x) : JoinedIn (cell σ β s lo hi) x y :=
  joinedIn_of_mem_connectedComponentIn (σ.isBordismFamily β) (isOpen_slabBox σ lo hi) hx hy

/-- Joined points of a cell lie in one component. -/
theorem mem_component_of_joinedIn {x y : Ambient 2} (h : JoinedIn (cell σ β s lo hi) x y) :
    y ∈ connectedComponentIn (cell σ β s lo hi) x :=
  (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
    ⟨0, h.somePath.source⟩ (range_subset_iff.2 h.somePath_mem) ⟨1, h.somePath.target⟩

/-- The part of a cell over a closed rectangle of times inside it is compact. -/
theorem isCompact_cell_inter {p q a b : ℝ} (hp : (σ.intervals 0).lo (lo 0) s < p)
    (hq : q < (σ.intervals 0).hi (hi 0) s) (ha : (σ.intervals 1).lo (lo 1) s < a)
    (hb : b < (σ.intervals 1).hi (hi 1) s) :
    IsCompact (cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ x.2 1 ∈ Icc a b}) := by
  let R : Set ((Fin 2 → ℝ) × TopologicalSimplex l) :=
    (univ.pi ![Icc p q, Icc a b]) ×ˢ {s}
  have hR : IsCompact R := (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).prod
    isCompact_singleton
  have hbox : ∀ t ∈ R, ∀ i, t.1 i ∈ Ioo ((σ.intervals i).lo (lo i) t.2)
      ((σ.intervals i).hi (hi i) t.2) := by
    rintro ⟨t, s'⟩ ⟨ht, rfl : s' = s⟩ i
    have h₀ : t 0 ∈ Icc p q := ht 0 trivial
    have h₁ : t 1 ∈ Icc a b := ht 1 trivial
    fin_cases i
    · exact ⟨hp.trans_le h₀.1, h₀.2.trans_lt hq⟩
    · exact ⟨ha.trans_le h₁.1, h₁.2.trans_lt hb⟩
  have hRI : R ⊆ σ.intervals.box := fun t ht i ↦
    ⟨((σ.intervals i).monotone_lo _ (Fin.zero_le _)).trans_lt (hbox t ht i).1,
      (hbox t ht i).2.trans_le ((σ.intervals i).monotone_hi _ (Fin.le_last _))⟩
  convert ((σ.isBordismFamily β).proper R hR hRI).image continuous_fst using 1
  ext x
  constructor
  · rintro ⟨⟨hx, -⟩, h₀, h₁⟩
    exact ⟨(x, s), ⟨hx, fun i _ ↦ by fin_cases i <;> [exact h₀; exact h₁], rfl⟩, rfl⟩
  · rintro ⟨⟨y, s'⟩, ⟨hy, ht, rfl : s' = s⟩, rfl⟩
    exact ⟨⟨hy, hbox (timeParam (y, s')) ⟨ht, rfl⟩⟩, ht 0 trivial, ht 1 trivial⟩

/-- **Pushing above a level.** On a part of a cell where pushing is possible and which it does
not leave through the sides, a continuous map raises the points above the level without moving
those already there, each inside its component. -/
theorem exists_pushAbove {p q b a ε : ℝ} {B : Set ℝ} (hB : IsClosed B)
    (hp : (σ.intervals 0).lo (lo 0) s < p) (hq : q < (σ.intervals 0).hi (hi 0) s)
    (hb : (σ.intervals 1).lo (lo 1) s < b) (ha : a < (σ.intervals 1).hi (hi 1) s)
    (hτ : ∀ x ∈ cell σ β s lo hi, x.2 0 ∈ Icc p q → x.2 1 ∈ Icc b a → ∀ w : Fin 2 → ℝ,
      ∃ v ∈ verticalTangent (σ.part β) (x, s), (x.2 0 ∈ B → v.2 0 = w 0) ∧ v.2 1 = w 1)
    (hε : 0 < ε)
    (hside : ∀ u ∈ Icc p q, u ∉ B → ∀ u', |u' - u| < ε → u' ∈ Icc p q) :
    ∃ G : Ambient 2 → Ambient 2,
      ContinuousOn G (cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1}) ∧
      ∀ x ∈ cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1},
        G x ∈ cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1} ∧ a ≤ (G x).2 1 ∧
        JoinedIn (cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1}) x (G x) ∧
        (a ≤ x.2 1 → G x = x) := by
  set C := cell σ β s lo hi
  set Z := C ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1}
  set K := C ∩ {x | x.2 0 ∈ Icc p q ∧ x.2 1 ∈ Icc b a}
  have hK : IsCompact K := isCompact_cell_inter hp hq hb ha
  obtain ⟨δ, hδ, g, hgc, hg⟩ := exists_push (σ.isBordismFamily β) hK
    (fun x hx ↦ hx.1.1) hB (fun x hx ↦ hτ x hx.1 hx.2.1 hx.2.2) hε
  have hstep : ∀ x ∈ K, ∀ u ∈ Icc 0 δ, x.2 1 + u ≤ a →
      g (x, u) ∈ Z ∧ (g (x, u)).2 1 = x.2 1 + u := by
    intro x hx u hu hua
    obtain ⟨hmem, h₁, hB', habs⟩ := (hg x hx).2 u hu
    have h₀ : (g (x, u)).2 0 ∈ Icc p q := by
      by_cases h : x.2 0 ∈ B
      · rw [hB' h]
        exact hx.2.1
      · exact hside _ hx.2.1 h _ habs
    have hb' : b ≤ (g (x, u)).2 1 := by linarith [hx.2.2.1, hu.1]
    refine ⟨⟨⟨hmem, fun i ↦ ?_⟩, h₀, hb'⟩, h₁⟩
    fin_cases i
    · exact ⟨hp.trans_le h₀.1, h₀.2.trans_lt hq⟩
    · exact ⟨hb.trans_le hb', (h₁.trans_le hua).trans_lt ha⟩
  let amount : Ambient 2 → ℝ := fun x ↦ max 0 (min δ (a - x.2 1))
  have hamount : Continuous amount := by fun_prop
  have hamountδ : ∀ x, amount x ∈ Icc 0 δ := fun x ↦
    ⟨le_max_left _ _, max_le hδ.le (min_le_left _ _)⟩
  let h : Ambient 2 → Ambient 2 := fun x ↦
    letI := Classical.dec
    if a ≤ x.2 1 then x else g (x, amount x)
  have hhK : ∀ x ∈ K, h x = g (x, amount x) := fun x hx ↦ by
    by_cases hxa : a ≤ x.2 1
    · have : amount x = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hxa))
      rw [this, (hg x hx).1]
      exact if_pos hxa
    · exact if_neg hxa
  have hsplit : ∀ x ∈ Z, x ∈ K ∨ a < x.2 1 := fun x hx ↦
    (le_or_gt (x.2 1) a).imp (fun hxa ↦ ⟨hx.1, hx.2.1, hx.2.2, hxa⟩) id
  have hhZ : ∀ x ∈ Z, h x ∈ Z ∧ JoinedIn Z x (h x) ∧ min a (x.2 1 + δ) ≤ (h x).2 1 ∧
      (a ≤ x.2 1 → h x = x) := by
    intro x hx
    by_cases hxa : a ≤ x.2 1
    · rw [show h x = x from if_pos hxa]
      exact ⟨hx, JoinedIn.refl hx, (min_le_left _ _).trans hxa, fun _ ↦ rfl⟩
    have hxK : x ∈ K := ⟨hx.1, hx.2.1, hx.2.2, (not_le.1 hxa).le⟩
    have hle : x.2 1 + amount x ≤ a := by
      have : amount x ≤ a - x.2 1 :=
        max_le (sub_nonneg.2 (not_le.1 hxa).le) (min_le_right _ _)
      linarith
    rw [hhK x hxK]
    obtain ⟨hmem, ht⟩ := hstep x hxK _ (hamountδ x) hle
    refine ⟨hmem, ?_, ?_, fun h' ↦ absurd h' hxa⟩
    · refine JoinedIn.ofLine (f := fun r ↦ g (x, r * amount x)) ?_
        (by simp [(hg x hxK).1]) (by simp) ?_
      · exact hgc.comp (by fun_prop) fun r hr ↦ ⟨hxK, mul_nonneg hr.1 (hamountδ x).1,
          (mul_le_of_le_one_left (hamountδ x).1 hr.2).trans (hamountδ x).2⟩
      · rintro _ ⟨r, hr, rfl⟩
        exact (hstep x hxK _ ⟨mul_nonneg hr.1 (hamountδ x).1,
          (mul_le_of_le_one_left (hamountδ x).1 hr.2).trans (hamountδ x).2⟩
          (by linarith [mul_le_of_le_one_left (hamountδ x).1 hr.2])).1
    · rw [ht]
      have : min δ (a - x.2 1) ≤ amount x := le_max_right _ _
      rcases le_total δ (a - x.2 1) with hd | hd
      · rw [min_eq_left hd] at this
        exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right hd] at this
        exact (min_le_left _ _).trans (by linarith)
  have hhc : ContinuousOn h Z := by
    have h₁ : ContinuousOn h {x | a ≤ x.2 1} := continuousOn_id.congr fun x hx ↦ if_pos hx
    have h₂ : ContinuousOn h K :=
      (hgc.comp (continuous_id.prodMk hamount).continuousOn
        fun x hx ↦ ⟨hx, hamountδ x⟩).congr fun x hx ↦ hhK x hx
    exact (h₁.union_of_isClosed h₂ (isClosed_le continuous_const (by fun_prop)) hK.isClosed).mono
      fun x hx ↦ (hsplit x hx).symm.imp le_of_lt id
  have hiter : ∀ n : ℕ, ContinuousOn h^[n] Z ∧ ∀ x ∈ Z, h^[n] x ∈ Z ∧
      JoinedIn Z x (h^[n] x) ∧ min a (x.2 1 + n * δ) ≤ (h^[n] x).2 1 ∧
      (a ≤ x.2 1 → h^[n] x = x) := by
    intro n
    induction n with
    | zero => exact ⟨continuousOn_id, fun x hx ↦ ⟨hx, JoinedIn.refl hx, by simp, fun _ ↦ rfl⟩⟩
    | succ n ih =>
      simp only [Function.iterate_succ']
      refine ⟨hhc.comp ih.1 fun x hx ↦ (ih.2 x hx).1, fun x hx ↦ ?_⟩
      obtain ⟨hy, hjy, hty, hfy⟩ := ih.2 x hx
      obtain ⟨hz, hjz, htz, hfz⟩ := hhZ _ hy
      refine ⟨hz, hjy.trans hjz, le_trans ?_ htz, fun hxa ↦ ?_⟩
      · push_cast
        rcases min_choice a (x.2 1 + n * δ) with hc | hc
        · rw [hc] at hty
          exact (min_le_left _ _).trans (le_min le_rfl (by linarith))
        · rw [hc] at hty
          exact min_le_min le_rfl (by linarith)
      · simp only [Function.comp_apply]
        rw [hfy hxa]
        exact (hhZ x hx).2.2.2 hxa
  obtain ⟨n, hn⟩ := exists_nat_ge ((a - b) / δ)
  refine ⟨h^[n], (hiter n).1, fun x hx ↦ ?_⟩
  obtain ⟨hy, hj, ht, hf⟩ := (hiter n).2 x hx
  refine ⟨hy, le_trans (le_min le_rfl ?_) ht, hj, hf⟩
  have := (div_le_iff₀ hδ).1 hn
  linarith [hx.2.2]

/-- Along the sides of a cell in the first direction its components climb as high as wanted. -/
theorem exists_above_of_collar {x : Ambient 2} (hx : x ∈ cell σ β s lo hi)
    (hside : x.2 0 ≤ (σ.intervals 0).hi (lo 0) s ∨ (σ.intervals 0).lo (hi 0) s ≤ x.2 0) {c : ℝ}
    (hc : c < (σ.intervals 1).hi (hi 1) s) :
    ∃ y ∈ connectedComponentIn (cell σ β s lo hi) x, c ≤ y.2 1 := by
  obtain ⟨r, hr⟩ : ∃ r, x.2 0 ∈ Icc ((σ.intervals 0).lo r s) ((σ.intervals 0).hi r s) :=
    hside.elim (fun h ↦ ⟨lo 0, (hx.2 0).1.le, h⟩) fun h ↦ ⟨hi 0, h, (hx.2 0).2.le⟩
  obtain ⟨G, -, hG⟩ := exists_pushAbove (β := β) (p := x.2 0) (q := x.2 0) (b := x.2 1) (a := c)
    isClosed_univ (hx.2 0).1 (hx.2 0).2 (hx.2 1).1 hc (fun y hy hy0 _ w ↦ by
      have hy' : y.2 0 = x.2 0 := le_antisymm hy0.2 hy0.1
      obtain ⟨v, hv, hvw⟩ := (σ.isBordismFamily β).submersive (y, s) hy.1 0 r
        (show y.2 0 ∈ _ by rw [hy']; exact hr) w
      exact ⟨v, hv, fun _ ↦ hvw 0 le_rfl, hvw 1 (by decide)⟩)
    one_pos fun _ _ h ↦ absurd trivial h
  obtain ⟨-, hy, hj, -⟩ := hG x ⟨hx, ⟨le_rfl, le_rfl⟩, le_rfl⟩
  exact ⟨G x, mem_component_of_joinedIn (hj.mono inter_subset_left), hy⟩

/-- In an interval of the last direction the points are pushed above a level of it continuously,
inside their components, keeping the first time in a range as wide as wanted. -/
theorem exists_pushAbove_interval {p₀ q₀ b a : ℝ}
    (hp : (σ.intervals 0).lo (lo 0) s < p₀) (hq : q₀ < (σ.intervals 0).hi (hi 0) s)
    (hb : (σ.intervals 1).lo (lo 1) s < b) (ha : a < (σ.intervals 1).hi (hi 1) s)
    {r : Fin (k 1 + 1)} (hr : Icc b a ⊆ Icc ((σ.intervals 1).lo r s) ((σ.intervals 1).hi r s)) :
    ∃ p q : ℝ, p ≤ p₀ ∧ q₀ ≤ q ∧ ∃ G : Ambient 2 → Ambient 2,
      ContinuousOn G (cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1}) ∧
      ∀ x ∈ cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1},
        G x ∈ cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1} ∧ a ≤ (G x).2 1 ∧
        JoinedIn (cell σ β s lo hi ∩ {x | x.2 0 ∈ Icc p q ∧ b ≤ x.2 1}) x (G x) ∧
        (a ≤ x.2 1 → G x = x) := by
  set A₀ := (σ.intervals 0).lo (lo 0) s
  set H₀ := (σ.intervals 0).hi (lo 0) s
  set L₀ := (σ.intervals 0).lo (hi 0) s
  set B₀ := (σ.intervals 0).hi (hi 0) s
  have hH : A₀ < H₀ := (σ.intervals 0).lo_lt_hi _ _
  have hL : L₀ < B₀ := (σ.intervals 0).lo_lt_hi _ _
  set ε := min ((H₀ - A₀) / 2) ((B₀ - L₀) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεA : ε ≤ (H₀ - A₀) / 2 := min_le_left _ _
  have hεB : ε ≤ (B₀ - L₀) / 2 := min_le_right _ _
  refine ⟨min p₀ (H₀ - ε), max q₀ (L₀ + ε), min_le_left _ _, le_max_left _ _,
    exists_pushAbove (B := Iic H₀ ∪ Ici L₀) (ε := ε) (isClosed_Iic.union isClosed_Ici)
      (lt_min hp (by linarith)) (max_lt hq (by linarith)) hb ha (fun x hx _ hx1 w ↦ ?_) hε
      fun u hu huB u' hu' ↦ ?_⟩
  · by_cases h : x.2 0 ∈ Iic H₀ ∪ Ici L₀
    · obtain ⟨j, hj⟩ : ∃ j, x.2 0 ∈ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) :=
        h.elim (fun h ↦ ⟨lo 0, (hx.2 0).1.le, h⟩) fun h ↦ ⟨hi 0, h, (hx.2 0).2.le⟩
      obtain ⟨v, hv, hvw⟩ := (σ.isBordismFamily β).submersive (x, s) hx.1 0 j hj w
      exact ⟨v, hv, fun _ ↦ hvw 0 le_rfl, hvw 1 (by decide)⟩
    · obtain ⟨v, hv, hvw⟩ := (σ.isBordismFamily β).submersive (x, s) hx.1 1 r (hr hx1) w
      exact ⟨v, hv, fun h' ↦ absurd h' h, hvw 1 le_rfl⟩
  · simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at huB
    rw [abs_lt] at hu'
    exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

/-- A point in an interval of the last direction reaches every level of it in its component. -/
theorem exists_raise {x : Ambient 2} (hx : x ∈ cell σ β s lo hi) {r : Fin (k 1 + 1)} {c : ℝ}
    (hr : (σ.intervals 1).lo r s ≤ x.2 1) (hc : c ≤ (σ.intervals 1).hi r s)
    (hc' : c < (σ.intervals 1).hi (hi 1) s) :
    ∃ y ∈ connectedComponentIn (cell σ β s lo hi) x, c ≤ y.2 1 := by
  obtain ⟨p, q, hp, hq, G, -, hG⟩ := exists_pushAbove_interval (β := β) (p₀ := x.2 0)
    (q₀ := x.2 0) (hx.2 0).1 (hx.2 0).2 (hx.2 1).1 hc' (Icc_subset_Icc hr hc)
  obtain ⟨-, hy, hj, -⟩ := hG x ⟨hx, ⟨hp, hq⟩, le_rfl⟩
  exact ⟨G x, mem_component_of_joinedIn (hj.mono inter_subset_left), hy⟩

/-- **Joining above a level of the lower interval.** Two joined points above such a level are
joined above it. -/
theorem joinedIn_above {x y : Ambient 2}
    (h : JoinedIn (cell σ β s lo hi) x y) {a : ℝ}
    (hA : (σ.intervals 1).lo (lo 1) s < a) (ha : a ≤ (σ.intervals 1).hi (lo 1) s)
    (hx : a ≤ x.2 1) (hy : a ≤ y.2 1) :
    JoinedIn (cell σ β s lo hi ∩ {z | a ≤ z.2 1}) x y := by
  set C := cell σ β s lo hi
  let γ := h.somePath
  have hc : ∀ i : Fin 2, Continuous fun θ ↦ (γ θ).2 i := fun i ↦
    (continuous_apply i).comp (continuous_snd.comp γ.continuous)
  obtain ⟨θp, -, hθp⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hc 0).continuousOn
  obtain ⟨θq, -, hθq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hc 0).continuousOn
  obtain ⟨θb, -, hθb⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hc 1).continuousOn
  set b := min a ((γ θb).2 1)
  obtain ⟨p, q, hp, hq, G, hGc, hG⟩ := exists_pushAbove_interval (β := β) (b := b) (a := a)
    (r := lo 1) ((h.somePath_mem θp).2 0).1 ((h.somePath_mem θq).2 0).2
    (lt_min hA ((h.somePath_mem θb).2 1).1)
    (hx.trans_lt (h.source_mem.2 1).2)
    (Icc_subset_Icc (le_min hA.le ((h.somePath_mem θb).2 1).1.le) ha)
  have hZ : ∀ θ, γ θ ∈ C ∩ {z | z.2 0 ∈ Icc p q ∧ b ≤ z.2 1} := fun θ ↦
    ⟨h.somePath_mem θ, ⟨hp.trans (hθp (mem_univ θ)), (hθq (mem_univ θ)).trans hq⟩,
      (min_le_right _ _).trans (hθb (mem_univ θ))⟩
  have hx' : G x = x := by
    have := (hG _ (hZ 0)).2.2.2
    rw [γ.source] at this
    exact this hx
  have hy' : G y = y := by
    have := (hG _ (hZ 1)).2.2.2
    rw [γ.target] at this
    exact this hy
  have hj : JoinedIn (C ∩ {z | z.2 0 ∈ Icc p q ∧ b ≤ z.2 1}) x y := ⟨γ, hZ⟩
  refine hx' ▸ hy' ▸ (hj.map_continuousOn hGc).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨(hG z hz).1.1, (hG z hz).2.1⟩

end CobordismProgram.Noncompact
