/-
Potentials on a surface cut along its arcs.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ArcCut
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CocyclePairing
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Components
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.StarConnected

/-!
# Potentials on the cut surface

Suppose that mod 2 every cocycle of a marked surface has a potential on the edges without letter.
Then every closed curve of the letters bounds, weighted by the values across it, and every cocycle
has a potential on the surface cut along the arcs.  So a component of the cut with one boundary
circle is a disc.

## Main definitions

* `LowDimensionalTopology.Tower.HasFlatPotentials`: the hypothesis.

## Main results

* `LowDimensionalTopology.Tower.exists_potential_cutSurface`: the potential, fixed on the boundary.
* `LowDimensionalTopology.Tower.exists_potential_cutSurface_of_cocycle`: the potential of any cocycle.
* `LowDimensionalTopology.Tower.isDisc_component_cutSurface`: **discs**.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α κ : Type*} [DecidableEq α] {S : Finset (Finset α)} {W : Finset α}
  {ψ : α → α → FreeGroup κ} {lab : α → κ}

/-- Mod 2, every cocycle has a potential on the edges without letter. -/
def HasFlatPotentials (S : Finset (Finset α)) (ψ : α → α → FreeGroup κ) : Prop :=
  ∀ c : Finset α → ZMod 2, (∀ t ∈ S, ∑ e ∈ t.powersetCard 2, c e = 0) →
    ∃ P : α → ZMod 2, ∀ e ∈ edges S, (∀ x ∈ e, ∀ y ∈ e, ψ x y = 1) → c e = ∑ x ∈ e, P x

/-- The total over the sides of a triangle. -/
theorem sum_powersetCard_two {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Finset α → ZMod 2) :
    ∑ e ∈ ({a, b, c} : Finset α).powersetCard 2, f e = f {a, b} + (f {a, c} + f {b, c}) := by
  have hn₁ : ({a, b} : Finset α) ≠ {a, c} := fun h => by
    have : b ∈ ({a, c} : Finset α) := h ▸ by simp
    simp [hab.symm, hbc] at this
  have hn₂ : ({a, b} : Finset α) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset α) := h ▸ by simp
    simp [hab, hac] at this
  have hn₃ : ({a, c} : Finset α) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Finset α) := h ▸ by simp
    simp [hab, hac] at this
  have h : ({a, b, c} : Finset α).powersetCard 2 = {{a, b}, {a, c}, {b, c}} := by
    refine (Finset.eq_of_subset_of_card_le (fun e he => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [Finset.mem_powersetCard] <;>
        simp [Finset.insert_subset_iff, hab, hac, hbc]
    · rw [Finset.card_powersetCard, Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩,
        Finset.card_eq_three.2 ⟨_, _, _, hn₁, hn₂, hn₃, rfl⟩]
      rfl
  rw [h, Finset.sum_insert (by simp [hn₁, hn₂]), Finset.sum_pair hn₃]

/-- A coboundary has even total on every triangle. -/
theorem sum_powersetCard_two_sum (P : α → ZMod 2) {t : Finset α} (ht : t.card = 3) :
    ∑ e ∈ t.powersetCard 2, ∑ x ∈ e, P x = 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht
  rw [sum_powersetCard_two hab hac hbc, Finset.sum_pair hab, Finset.sum_pair hac,
    Finset.sum_pair hbc]
  generalize P a = p, P b = q, P c = r
  revert p q r
  decide

variable [DecidableEq κ] (hS : IsSurface S) (hψ : IsCocycle S ψ) (hM : IsMarked S ψ W lab)
  (hzero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ W → y ∉ W → ψ x y = 1)

include hS hψ hM hzero in
/-- **The potential on the cut.**  A cocycle that is zero on the edges without letter has a
potential on the cut that is zero over the boundary, but at a head copy the value across. -/
theorem exists_potential_cutSurface (hflat : HasFlatPotentials S ψ) {c : Finset α → ZMod 2}
    (hc : ∀ t ∈ S, ∑ e ∈ t.powersetCard 2, c e = 0)
    (hc₀ : ∀ e ∈ edges S, (∀ x ∈ e, ∀ y ∈ e, ψ x y = 1) → c e = 0) :
    ∃ Φ : α × Option Bool → ZMod 2,
      (∀ f ∈ edges (cutSurface S W ψ), c (f.image Prod.fst) = ∑ z ∈ f, Φ z) ∧
      ∀ v ∈ vertices (boundary S), ∀ o : Option Bool, (o ≠ some true → Φ (v, o) = 0) ∧
        (o = some true → ∀ t ∈ S, v ∈ t → v ∈ W → ∀ x ∈ t, x ∉ W → ψ v x ≠ 1 →
          Φ (v, o) = c {v, x}) := by
  classical
  -- one value across at every midpoint
  have hpairE : ∀ {t x y}, t ∈ S → x ∈ t → y ∈ t → x ≠ y → ({x, y} : Finset α) ∈ edges S :=
    fun {t x y} ht hx hy hne => TriangleSurface.mem_edges.2
      ⟨Finset.card_pair hne, t, ht, by simp [Finset.insert_subset_iff, hx, hy]⟩
  have hflat₀ : ∀ {x y}, ({x, y} : Finset α) ∈ edges S → ψ x y = 1 → c {x, y} = 0 := by
    intro x y he h1
    refine hc₀ _ he fun p hp q hq => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [hψ.self _, h1, by rw [hψ.inv, h1, inv_one], hψ.self _]
  have hthree : ∀ {t w x y}, t ∈ S → w ∈ t → x ∈ t → y ∈ t → w ≠ x → w ≠ y → x ≠ y →
      ψ x y = 1 → c {w, x} = c {w, y} := by
    intro t w x y ht hw hx hy hwx hwy hxy h1
    have htc : ({w, x, y} : Finset α) = t := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hw, hx, hy])
      (by rw [hS.card_eq t ht, Finset.card_eq_three.2 ⟨w, x, y, hwx, hwy, hxy, rfl⟩])
    have h := hc t ht
    rw [← htc, sum_powersetCard_two hwx hwy hxy, hflat₀ (hpairE ht hx hy hxy) h1, add_zero,
      CharTwo.add_eq_zero] at h
    exact h
  have hsame : ∀ w ∈ W, ∀ s ∈ S, ∀ t ∈ S, w ∈ s → w ∈ t →
      cutSide W ψ s w = cutSide W ψ t w → ∀ x ∈ s, x ∉ W → ∀ y ∈ t, y ∉ W →
      c {w, x} = c {w, y} := by
    intro w hw s hs t ht hws hwt hside x hx hxW y hy hyW
    have hj := joined_of_cutSide_eq hS hψ hM hzero hw hs ht hws hwt hside
    clear hside
    induction hj generalizing y with
    | refl =>
      rcases eq_or_ne x y with rfl | hxy
      · rfl
      · exact hthree hs hws hx hy (fun e => hxW (e ▸ hw)) (fun e => hyW (e ▸ hw)) hxy
          (hzero _ (hpairE hs hx hy hxy) x (by simp) y (by simp) hxW hyW)
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, e, he, ⟨hwe, heW⟩, hea, heb⟩ := hab
      obtain ⟨z, hz, hzW⟩ := Finset.not_subset.1 heW
      have h₁ := ih ha (hea hwe) z (hea hz) hzW
      rcases eq_or_ne z y with rfl | hzy
      · exact h₁
      · exact h₁.trans (hthree hb (heb hwe) (heb hz) hy (fun e => hzW (e ▸ hw))
          (fun e => hyW (e ▸ hw)) hzy
          (hzero _ (hpairE hb (heb hz) hy hzy) z (by simp) y (by simp) hzW hyW))
  have hJex : ∀ w, ∃ j, w ∈ W → ∀ t ∈ S, w ∈ t → ∀ x ∈ t, x ∉ W → ψ w x ≠ 1 →
      c {w, x} = j := by
    intro w
    by_cases h : ∃ t ∈ S, w ∈ t ∧ ∃ x ∈ t, x ∉ W ∧ ψ w x ≠ 1
    · obtain ⟨t₀, ht₀, hwt₀, x₀, hx₀, hx₀W, hne₀⟩ := h
      refine ⟨c {w, x₀}, fun hw t ht hwt x hx hxW hne => hsame w hw t ht t₀ ht₀ hwt hwt₀ ?_ x hx
        hxW x₀ hx₀ hx₀W⟩
      rw [(cutSide_eq hψ hzero ht hwt hx hxW).2 hne,
        (cutSide_eq hψ hzero ht₀ hwt₀ hx₀ hx₀W).2 hne₀]
    · exact ⟨0, fun _ t ht hwt x hx hxW hne => absurd ⟨t, ht, hwt, x, hx, hxW, hne⟩ h⟩
  choose J hJ using hJex
  have hcW : ∀ {t w x}, t ∈ S → w ∈ t → w ∈ W → x ∈ t → x ∉ W →
      c {w, x} = if cutSide W ψ t w = true then J w else 0 := by
    intro t w x ht hwt hw hx hxW
    split_ifs with hs
    · exact hJ w hw t ht hwt x hx hxW ((cutSide_eq hψ hzero ht hwt hx hxW).1 hs)
    · refine hflat₀ (hpairE ht hwt hx fun e => hxW (e ▸ hw)) ?_
      by_contra hne
      exact hs ((cutSide_eq hψ hzero ht hwt hx hxW).2 hne)
  have hJeq : ∀ {t w w'}, t ∈ S → w ∈ t → w' ∈ t → w ∈ W → w' ∈ W →
      cutSide W ψ t w = true → J w = J w' := by
    intro t w w' ht hwt hwt' hw hw' hs
    rcases eq_or_ne w w' with rfl | hne
    · rfl
    obtain ⟨x, hx, hxW⟩ := hM.exists_old t ht
    have h₁ := hcW ht hwt hw hx hxW
    have h₂ := hcW ht hwt' hw' hx hxW
    rw [if_pos hs] at h₁
    rw [if_pos ((cutSide_eq_cutSide hψ hM hzero ht hwt hwt' hw hw').symm.trans hs)] at h₂
    rw [← h₁, ← h₂, Finset.pair_comm w, Finset.pair_comm w']
    exact hthree ht hx hwt hwt' (fun e => hxW (e ▸ hw)) (fun e => hxW (e ▸ hw')) hne
      ((hM.value t ht w hwt hw w' hwt').2 hw').1
  -- the closed curves, weighted, bound
  set A := arcVertices S W
  have hclosed : ∀ w ∈ W \ A, w ∉ vertices (boundary S) := fun w hw hb =>
    (Finset.mem_sdiff.1 hw).2
      (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hw).1, w, (Finset.mem_sdiff.1 hw).1, hb, .refl⟩)
  set C := (edges S).filter fun e => e ⊆ W \ A with hC
  set z : Finset α → ZMod 2 := fun e =>
    if h : e ∈ C ∧ e.Nonempty then J h.2.choose else 0 with hzdef
  have hcurve : ∀ e ∈ edges S, e ⊆ W → ∃ p ∈ S, ∃ q ∈ S, e ⊆ p ∧ e ⊆ q ∧
      S.filter (e ⊆ ·) = {p, q} ∧ p ≠ q ∧
      ∀ w ∈ e, cutSide W ψ p w = true ∧ cutSide W ψ q w = false :=
    fun e => exists_sides_of_subset hS hψ hM hzero
  have hzC : ∀ e ∈ C, ∀ w ∈ e, z e = J w := by
    intro e he w hw
    obtain ⟨he', heW⟩ := Finset.mem_filter.1 he
    have heW' : e ⊆ W := fun x hx => (Finset.mem_sdiff.1 (heW hx)).1
    obtain ⟨p, hp, q, -, hep, -, -, -, hside⟩ := hcurve e he' heW'
    have h : e ∈ C ∧ e.Nonempty := ⟨he, w, hw⟩
    simp only [hzdef, dif_pos h]
    exact hJeq hp (hep h.2.choose_spec) (hep hw) (heW' h.2.choose_spec) (heW' hw)
      (hside _ h.2.choose_spec).1
  have hz0 : ∀ e, e ∉ C → z e = 0 := fun e he => dif_neg fun h => he h.1
  have hCat : ∀ w ∈ W \ A, (C.filter (w ∈ ·)).card = 2 := by
    intro w hw
    have h := hM.card_curve_at hS hzero (Finset.mem_sdiff.1 hw).1
    rw [if_neg (hclosed w hw)] at h
    rw [← h, hC, Finset.filter_filter]
    refine congrArg Finset.card (Finset.filter_congr fun e he => ⟨fun h =>
      ⟨h.2, h.1.trans Finset.sdiff_subset⟩, fun h => ⟨fun x hx => ?_, h.1⟩⟩)
    exact Finset.mem_sdiff.2 ⟨h.2 hx, fun hxA => (Finset.mem_sdiff.1 hw).2
      (subset_arcVertices (Finset.mem_filter.2 ⟨he, h.2⟩) hx hxA h.1)⟩
  obtain ⟨R, hR⟩ : ∃ R : Finset α → ZMod 2, ∀ e ∈ edges S, coboundary S R e = z e := by
    refine exists_coboundary_of_pairing fun c₂ hc₂ => ?_
    obtain ⟨P, hP⟩ := hflat c₂ hc₂
    calc ∑ e ∈ edges S, z e * c₂ e = ∑ e ∈ C, z e * c₂ e :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => by
            rw [hz0 e he, zero_mul]).symm
      _ = ∑ e ∈ C, ∑ w ∈ e, J w * P w := Finset.sum_congr rfl fun e he => by
          obtain ⟨he', heW⟩ := Finset.mem_filter.1 he
          obtain ⟨p, hp, -, -, hep, -⟩ := hcurve e he' (heW.trans Finset.sdiff_subset)
          rw [hP e he' fun x hx y hy => ((hM.value p hp x (hep hx)
            (Finset.mem_sdiff.1 (heW hx)).1 y (hep hy)).2 (Finset.mem_sdiff.1 (heW hy)).1).1,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun w hw => by rw [hzC e he w hw]
      _ = ∑ w ∈ W \ A, ∑ e ∈ C.filter (w ∈ ·), J w * P w := Finset.sum_comm' fun e w => by
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨⟨h.1, h.2⟩, (Finset.mem_filter.1 h.1).2 h.2⟩,
            fun h => h.1⟩
      _ = 0 := Finset.sum_eq_zero fun w hw => by
          rw [Finset.sum_const, hCat w hw, two_nsmul, CharTwo.add_self_eq_zero]
  -- the potential, corrected on the closed curves
  set side : Finset α → α → ZMod 2 := fun t v =>
    if v ∈ W \ A ∧ cutSide W ψ t v = true then J v else 0 with hside
  have hstep : ∀ {e a b}, e ∈ edges S → a ∈ S → b ∈ S → e ⊆ a → e ⊆ b → a ≠ b →
      R a + R b = z e := by
    intro e a b he ha hb hea heb hab
    rw [← hR e he, coboundary, show S.filter (e ⊆ ·) = {a, b} from
      (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb, hea, heb])
        (by rw [Finset.card_pair hab]; exact hS.degree_le e he)).symm, Finset.sum_pair hab]
  have hconst : ∀ v, ∀ s ∈ S, ∀ t ∈ S, v ∈ s → v ∈ t → R s + side s v = R t + side t v := by
    intro v s hs t ht hvs hvt
    by_cases hv : v ∈ W \ A
    · have hvW := (Finset.mem_sdiff.1 hv).1
      have move : ∀ a ∈ S, ∀ b ∈ S, v ∈ a → v ∈ b → cutSide W ψ a v = cutSide W ψ b v →
          R a = R b := by
        intro a ha b hb hva hvb hab
        have hj := joined_of_cutSide_eq hS hψ hM hzero hvW ha hb hva hvb hab
        clear hab hvb hb
        induction hj with
        | refl => rfl
        | @tail p q _ hpq ih =>
          obtain ⟨hp, hq, e, he, ⟨-, heW⟩, hep, heq⟩ := hpq
          rcases eq_or_ne p q with rfl | hne
          · exact ih
          have h := hstep he hp hq hep heq hne
          rw [hz0 e fun hC => heW ((Finset.mem_filter.1 hC).2.trans Finset.sdiff_subset)] at h
          exact ih.trans (CharTwo.add_eq_zero.1 h)
      obtain ⟨e, he⟩ : (C.filter (v ∈ ·)).Nonempty :=
        Finset.card_pos.1 (by rw [hCat v hv]; omega)
      obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
      obtain ⟨he', heW⟩ := Finset.mem_filter.1 he
      obtain ⟨p, hp, q, hq, hep, heq, -, hpq, hsd⟩ :=
        hcurve e he' (heW.trans Finset.sdiff_subset)
      have hjump : R p + R q = J v := (hstep he' hp hq hep heq hpq).trans (hzC e he v hve)
      have key : ∀ a ∈ S, v ∈ a → R a + side a v = R q := by
        intro a ha hva
        cases hsa : cutSide W ψ a v
        · rw [hside]
          simp only [hsa, Bool.false_eq_true, and_false, if_false, add_zero]
          exact move a ha q hq hva (heq hve) (hsa.trans (hsd v hve).2.symm)
        · rw [hside]
          simp only [hsa, hv, and_self, if_true]
          rw [move a ha p hp hva (hep hve) (hsa.trans (hsd v hve).1.symm), ← hjump,
            ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [key s hs hvs, key t ht hvt]
    · have h0 : ∀ a, side a v = 0 := fun a => if_neg fun h => hv h.1
      rw [h0, h0, add_zero, add_zero]
      have hj := hS.star_connected v s hs hvs t ht hvt
      clear ht hvt
      induction hj with
      | refl => rfl
      | @tail p q _ hpq ih =>
        obtain ⟨hp, hq, e, he, hve, hep, heq⟩ := hpq
        rcases eq_or_ne p q with rfl | hne
        · exact ih
        have h := hstep he hp hq hep heq hne
        rw [hz0 e fun hC => hv ((Finset.mem_filter.1 hC).2 hve)] at h
        exact ih.trans (CharTwo.add_eq_zero.1 h)
  set η : α → ZMod 2 := fun v =>
    if h : ∃ t ∈ S, v ∈ t then R h.choose + side h.choose v else 0 with hη
  have hηt : ∀ t ∈ S, ∀ v ∈ t, η v = R t + side t v := fun t ht v hv => by
    have h : ∃ t ∈ S, v ∈ t := ⟨t, ht, hv⟩
    simp only [hη, dif_pos h]
    exact hconst v _ h.choose_spec.1 t ht h.choose_spec.2 hv
  refine ⟨fun q => η q.1 + if q.2 = some true then J q.1 else 0, fun f hf => ?_, ?_⟩
  · obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface hf
    rw [image_fst_cutLift, Finset.sum_image fun a _ b _ h => cutLift_injective h]
    have hlift : ∀ x ∈ t, η (cutLift S W ψ t x).1 +
        (if (cutLift S W ψ t x).2 = some true then J (cutLift S W ψ t x).1 else 0) =
        R t + if x ∈ W ∧ cutSide W ψ t x = true then J x else 0 := by
      intro x hx
      rw [cutLift_fst, hηt t ht x hx, add_assoc]
      congr 1
      by_cases hxA : x ∈ arcVertices S W
      · have hxW := arcVertices_subset hxA
        simp [cutLift, hside, A, hxA, hxW]
      · by_cases hxW : x ∈ W <;> simp [cutLift, hside, A, hxA, hxW]
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
    have hx : x ∈ t := het (by simp)
    have hy : y ∈ t := het (by simp)
    rw [Finset.sum_pair hxy, hlift x hx, hlift y hy, add_add_add_comm, CharTwo.add_self_eq_zero,
      zero_add]
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · have hψ1 : ψ x y = 1 := ((hM.value t ht x hx hxW y hy).2 hyW).1
      rw [hflat₀ he hψ1, ← cutSide_eq_cutSide hψ hM hzero ht hx hy hxW hyW]
      by_cases hs : cutSide W ψ t x = true
      · simp [hxW, hyW, hs, ← hJeq ht hx hy hxW hyW hs, CharTwo.add_self_eq_zero]
      · simp [hs]
    · rw [hcW ht hx hxW hy hyW]
      simp [hxW, hyW]
    · rw [Finset.pair_comm, hcW ht hy hyW hx hxW]
      simp [hxW, hyW]
    · rw [hflat₀ he (hzero _ he x (by simp) y (by simp) hxW hyW)]
      simp [hxW, hyW]
  · intro v hv o
    have hvA : v ∉ W \ A := fun h => hclosed v h hv
    have hη0 : η v = 0 := by
      obtain ⟨e, heb, hve⟩ := TriangleSurface.mem_vertices.1 hv
      obtain ⟨he, hd⟩ := TriangleSurface.mem_boundary.1 heb
      obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (hd : (S.filter (e ⊆ ·)).card = 1)
      obtain ⟨htS, het⟩ := Finset.mem_filter.1 (ht ▸ Finset.mem_singleton_self t :
        t ∈ S.filter (e ⊆ ·))
      have hRt : R t = 0 := by
        have h := hR e he
        rw [coboundary, ht, Finset.sum_singleton, hz0 e fun hC => ?_] at h
        · exact h
        obtain ⟨x, hx, hxW⟩ := hM.boundary_old e heb
        exact hxW (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hC).2 hx)).1
      rw [hηt t htS v (het hve), hRt, zero_add, hside]
      exact if_neg fun h => hvA h.1
    refine ⟨fun ho => by simp [hη0, ho], fun ho t ht hvt hvW x hx hxW hne => ?_⟩
    simp only [hη0, ho, if_true, zero_add]
    exact (hJ v hvW t ht hvt x hx hxW hne).symm

include hS hψ hM hzero in
/-- **The potential of a cocycle on the cut.** -/
theorem exists_potential_cutSurface_of_cocycle (hflat : HasFlatPotentials S ψ)
    {c : Finset α → ZMod 2} (hc : ∀ t ∈ S, ∑ e ∈ t.powersetCard 2, c e = 0) :
    ∃ Φ : α × Option Bool → ZMod 2,
      ∀ f ∈ edges (cutSurface S W ψ), c (f.image Prod.fst) = ∑ z ∈ f, Φ z := by
  obtain ⟨P, hP⟩ := hflat c hc
  obtain ⟨Φ, hΦ, -⟩ := exists_potential_cutSurface hS hψ hM hzero hflat
    (c := fun e => c e + ∑ x ∈ e, P x)
    (fun t ht => by
      rw [Finset.sum_add_distrib, hc t ht, sum_powersetCard_two_sum P (hS.card_eq t ht), add_zero])
    (fun e he h => by rw [hP e he h, CharTwo.add_self_eq_zero])
  refine ⟨fun q => Φ q + P q.1, fun f hf => ?_⟩
  obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface hf
  have h := hΦ _ hf
  rw [image_fst_cutLift] at h ⊢
  rw [Finset.sum_add_distrib, ← h,
    show ∑ z ∈ e.image (cutLift S W ψ t), P z.1 = ∑ x ∈ e, P x by
      rw [Finset.sum_image fun a _ b _ h => cutLift_injective h]
      exact Finset.sum_congr rfl fun x _ => by rw [cutLift_fst],
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

include hS hψ hM hzero in
/-- **Discs.**  A component of the cut with one boundary circle is a disc. -/
theorem isDisc_component_cutSurface (hflat : HasFlatPotentials S ψ)
    {u : Finset (α × Option Bool)} (hu : u ∈ cutSurface S W ψ)
    (hne : (boundary (component (cutSurface S W ψ) u)).Nonempty)
    (hlink : ∀ x ∈ vertices (boundary (component (cutSurface S W ψ) u)),
      ∀ y ∈ vertices (boundary (component (cutSurface S W ψ) u)),
        Relation.ReflTransGen (EdgeLinked (boundary (component (cutSurface S W ψ) u))) x y) :
    IsDisc (component (cutSurface S W ψ) u) := by
  classical
  set K := component (cutSurface S W ψ) u
  have hcut := isSurface_cutSurface hS hψ hM hzero
  have hsat := hcut.isSaturated_component u
  have hK : IsSurface K := hsat.isSurface hcut
  have hKc : IsConnected K := isConnected_component hu
  refine isDisc_of_eulerChar_eq_one hK.card_eq hK.degree_le hKc hne
    ((isAcyclic_iff_eulerChar_eq_one hK.card_eq hK.degree_le hKc hne).1 fun z hz => ?_)
  have hKsub : edges K ⊆ edges (cutSurface S W ψ) := edges_mono hsat.1
  have hfst : ∀ f ∈ edges K, f.image Prod.fst ∈ edges S := fun f hf => by
    obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface (hKsub hf)
    rwa [image_fst_cutLift]
  -- the push forward bounds
  set z' : Finset α → ZMod 2 := fun e =>
    ∑ f ∈ (edges K).filter (fun f => f.image Prod.fst = e), z f with hz'
  obtain ⟨R, hR⟩ : ∃ R : Finset α → ZMod 2, ∀ e ∈ edges S, coboundary S R e = z' e := by
    refine exists_coboundary_of_pairing fun c hc => ?_
    obtain ⟨Φ, hΦ⟩ := exists_potential_cutSurface_of_cocycle hS hψ hM hzero hflat hc
    calc ∑ e ∈ edges S, z' e * c e
        = ∑ e ∈ edges S, ∑ f ∈ (edges K).filter (fun f => f.image Prod.fst = e),
            z f * c (f.image Prod.fst) := Finset.sum_congr rfl fun e _ => by
          rw [hz', Finset.sum_mul]
          exact Finset.sum_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2]
      _ = ∑ f ∈ edges K, z f * c (f.image Prod.fst) := Finset.sum_fiberwise_of_maps_to hfst _
      _ = ∑ f ∈ edges K, ∑ x ∈ f, z f * Φ x := Finset.sum_congr rfl fun f hf => by
          rw [hΦ f (hKsub hf), Finset.mul_sum]
      _ = ∑ x ∈ vertices K, ∑ f ∈ (edges K).filter (x ∈ ·), z f * Φ x :=
          Finset.sum_comm' fun f x => by
            simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨⟨h.1, h.2⟩, vertices_edges_subset
              (TriangleSurface.mem_vertices.2 ⟨f, h.1, h.2⟩)⟩, fun h => h.1⟩
      _ = 0 := Finset.sum_eq_zero fun x _ => by
          rw [← Finset.sum_mul, show ∑ f ∈ (edges K).filter (x ∈ ·), z f = 0 from hz x, zero_mul]
  -- the difference lives on the boundary
  set R' : Finset (α × Option Bool) → ZMod 2 := fun s => R (s.image Prod.fst)
  have hint : ∀ f ∈ edges K, f ∉ boundary K → coboundary K R' f = z f := by
    intro f hf hfb
    obtain ⟨t, ht, e, he, het, rfl⟩ := exists_of_mem_edges_cutSurface (hKsub hf)
    have hdeg : degree (cutSurface S W ψ) (e.image (cutLift S W ψ t)) = 2 :=
      (hsat.degree_eq hf).symm.trans (degree_eq_two hK.degree_le (Finset.mem_sdiff.2 ⟨hf, hfb⟩))
    rw [degree_cutSurface hψ hM hzero ht he het] at hdeg
    have harc : ¬ e ⊆ arcVertices S W := fun h => by simp [h] at hdeg
    rw [if_neg harc] at hdeg
    have hone : (edges K).filter (fun f' => f'.image Prod.fst = e) =
        {e.image (cutLift S W ψ t)} := by
      refine Finset.eq_singleton_iff_unique_mem.2
        ⟨Finset.mem_filter.2 ⟨hf, image_fst_cutLift e⟩, fun f' hf' => ?_⟩
      obtain ⟨hf', hfe⟩ := Finset.mem_filter.1 hf'
      obtain ⟨t', ht', e', he', het', rfl⟩ := exists_of_mem_edges_cutSurface (hKsub hf')
      obtain rfl : e' = e := (image_fst_cutLift e').symm.trans hfe
      exact Finset.image_congr fun x hx =>
        cutLift_eq_of_notMem hψ hzero ht' ht he het' het harc hx
    have hze : z' e = z (e.image (cutLift S W ψ t)) := by
      simp only [hz', hone, Finset.sum_singleton]
    rw [← hze, ← hR e he, coboundary, coboundary]
    have hinj : Set.InjOn (fun s : Finset (α × Option Bool) => s.image Prod.fst)
        (K : Set (Finset (α × Option Bool))) := fun a ha b hb h => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hsat.1 ha)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (hsat.1 hb)
      simp only [image_fst_cutLift] at h
      rw [h]
    have himg : (K.filter (e.image (cutLift S W ψ t) ⊆ ·)).image
        (fun s => s.image Prod.fst) = S.filter (e ⊆ ·) := by
      refine Finset.eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨hs, hfs⟩ := Finset.mem_filter.1 hs
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hsat.1 hs)
        rw [image_fst_cutLift]
        exact Finset.mem_filter.2
          ⟨hp, ((image_subset_image_iff het).1 hfs).1⟩
      · rw [Finset.card_image_of_injOn (hinj.mono fun x hx => (Finset.mem_filter.1 hx).1)]
        exact le_of_eq ((hdeg : (S.filter (e ⊆ ·)).card = 2).trans
          (degree_eq_two hK.degree_le (Finset.mem_sdiff.2 ⟨hf, hfb⟩)).symm)
    rw [← himg, Finset.sum_image (hinj.mono fun x hx => (Finset.mem_filter.1 hx).1)]
  set w : Finset (α × Option Bool) → ZMod 2 := fun f => z f + coboundary K R' f with hw
  have hw0 : ∀ f ∈ edges K, f ∉ boundary K → w f = 0 := fun f hf hfb => by
    simp only [hw, hint f hf hfb, CharTwo.add_self_eq_zero]
  have hwcyc : ∀ v, edgeSum (edges K) w v = 0 := fun v => by
    have h₁ := hz v
    have h₂ := edgeSum_coboundary hK.card_eq R' v
    simp only [edgeSum, hw, Finset.sum_add_distrib] at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]
  have hpair : ∀ v ∈ vertices (boundary K), ∀ f ∈ boundary K, v ∈ f → ∀ g ∈ boundary K, v ∈ g →
      w f = w g := by
    intro v hv f hf hvf g hg hvg
    rcases eq_or_ne f g with rfl | hfg
    · rfl
    have h2 : (boundary K).filter (v ∈ ·) = {f, g} :=
      (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, hf, hg, hvf, hvg])
        (by rw [Finset.card_pair hfg, hK.card_boundary_eq_two hv])).symm
    have h := hwcyc v
    rw [edgeSum, ← Finset.sum_subset (Finset.filter_subset_filter _ boundary_subset_edges)
      (fun x hx hxb => hw0 x (Finset.mem_filter.1 hx).1 fun hb =>
        hxb (Finset.mem_filter.2 ⟨hb, (Finset.mem_filter.1 hx).2⟩)), h2,
      Finset.sum_pair hfg, CharTwo.add_eq_zero] at h
    exact h
  have hwconst : ∀ f ∈ boundary K, ∀ g ∈ boundary K, w f = w g := by
    intro f hf g hg
    obtain ⟨a, ha⟩ := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges hf)).1]; omega : 0 < f.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges hg)).1]; omega : 0 < g.card)
    have hl := hlink a (TriangleSurface.mem_vertices.2 ⟨f, hf, ha⟩) b
      (TriangleSurface.mem_vertices.2 ⟨g, hg, hb⟩)
    clear hlink
    induction hl generalizing g with
    | refl => exact hpair a (TriangleSurface.mem_vertices.2 ⟨f, hf, ha⟩) f hf ha g hg hb
    | @tail p q _ hpq ih =>
      obtain ⟨e, he, hpe, hqe⟩ := hpq
      exact (ih e he hpe).trans
        (hpair q (TriangleSurface.mem_vertices.2 ⟨g, hg, hb⟩) e he hqe g hg hb)
  obtain ⟨f₀, hf₀⟩ := hne
  refine ⟨fun s => R' s + w f₀, fun f hf => ?_⟩
  have hsum : coboundary K (fun s => R' s + w f₀) f =
      coboundary K R' f + ((degree K f : ℕ) : ZMod 2) * w f₀ := by
    simp only [coboundary, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  by_cases hfb : f ∈ boundary K
  · rw [(TriangleSurface.mem_boundary.1 hfb).2, Nat.cast_one, one_mul, hwconst f₀ hf₀ f hfb, hw]
    dsimp only
    rw [add_comm (z f), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · rw [degree_eq_two hK.degree_le (Finset.mem_sdiff.2 ⟨hf, hfb⟩), hint f hf hfb]
    rw [show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, add_zero]

end LowDimensionalTopology.Tower
