/-
The box of a vertex: pieces of a strip as a planar tangle, and the joining without turnbacks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeState
import Canon.Lemmas.Skein.StripGraph.Chords
import Canon.Lemmas.Skein.StripGraph.Matching
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTurns
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.PlanarTangle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The box of a vertex

Disjoint path connected pieces of a slab, one for each pair of marked points of its sides, join
the pairs without crossings, so they form a planar tangle.  In the box of a trivalent vertex a
diagram without turnbacks is determined by the sizes of the three bundles: it is the fork.

## Main results

* `Canon.Skein.exists_isPlanarTangle_of_pieces`;
* `Canon.PlanarMatching.eq_of_three_bundles`;
* `Canon.EdgeTree.stableOf_diagram_eq_forkState`.
-/

noncomputable section

open Set Function Sum Real
open Canon.PlanarMatching (boundaryPosition boundaryPosition_injective)

namespace Canon

namespace Skein

variable {m n : ℕ}

/-- The slab between two levels squeezed into the closed unit disc, the levels to the lower and
the upper half circle. -/
def slabDisc (a b : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨p.1 / √(1 + p.1 ^ 2), (2 * (p.2 - a) / (b - a) - 1) / √(1 + p.1 ^ 2)⟩

/-- The squeezed slab lies in the closed disc. -/
theorem norm_slabDisc_le {a b : ℝ} (hab : a < b) {p : ℝ × ℝ} (hp : p.2 ∈ Icc a b) :
    ‖slabDisc a b p‖ ≤ 1 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  set v := 2 * (p.2 - a) / (b - a) - 1 with hv
  have hl : -1 ≤ v := by
    have : 0 ≤ 2 * (p.2 - a) / (b - a) := div_nonneg (by linarith [hp.1]) h0.le
    linarith
  have hu : v ≤ 1 := by
    have : 2 * (p.2 - a) / (b - a) ≤ 2 := by
      rw [div_le_iff₀ h0]
      linarith [hp.2]
    linarith
  have hs : 0 < √(1 + p.1 ^ 2) := sqrt_pos.2 (by positivity)
  rw [Complex.norm_eq_sqrt_sq_add_sq, sqrt_le_one]
  simp only [slabDisc, ← hv]
  rw [div_pow, div_pow, ← add_div, sq_sqrt (by positivity), div_le_one (by positivity)]
  nlinarith

/-- Squeezing a slab is injective. -/
theorem slabDisc_injective {a b : ℝ} (hab : a < b) : Injective (slabDisc a b) := by
  intro p q h
  have h1 : sin (arctan p.1) = sin (arctan q.1) := by
    rw [sin_arctan, sin_arctan]
    exact congrArg Complex.re h
  have h2 : p.1 = q.1 :=
    arctan_injective (injOn_sin ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩
      ⟨(neg_pi_div_two_lt_arctan _).le, (arctan_lt_pi_div_two _).le⟩ h1)
  have h3 := congrArg Complex.im h
  simp only [slabDisc, h2] at h3
  have hs : √(1 + q.1 ^ 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h4 : (b - a) ≠ 0 := (sub_pos.2 hab).ne'
  field_simp at h3
  exact Prod.ext h2 (by linarith)

/-- Squeezing a slab is continuous. -/
theorem continuous_slabDisc (a b : ℝ) : Continuous (slabDisc a b) := by
  have hs : Continuous fun p : ℝ × ℝ => √(1 + p.1 ^ 2) := by fun_prop
  have hne : ∀ p : ℝ × ℝ, √(1 + p.1 ^ 2) ≠ 0 := fun p => (sqrt_pos.2 (by positivity)).ne'
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.div hs hne).prodMk
      ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * (p.2 - a) / (b - a) - 1).div hs hne))

/-- **Pieces of a slab form a planar tangle.**  Path connected compact pieces of a slab, one for
each pair of an involution of the marked points of its sides, that contain their two points, meet
the sides there only and are disjoint for different pairs, form a tangle of a planar matching with
these pairs. -/
theorem exists_isPlanarTangle_of_pieces {a b : ℝ} (hab : a < b) {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : Involutive f) (hne : ∀ z, f z ≠ z) {K : Fin m ⊕ Fin n → Set (ℝ × ℝ)}
    (hcpt : ∀ z, IsCompact (K z)) (hpath : ∀ z, IsPathConnected (K z))
    (hmem : ∀ z, stripEnd x y a b z ∈ K z) (hpair : ∀ z, K (f z) = K z)
    (hslab : ∀ z, ∀ p ∈ K z, p.2 ∈ Icc a b)
    (hside : ∀ z, ∀ p ∈ K z, p.2 = a ∨ p.2 = b →
      p = stripEnd x y a b z ∨ p = stripEnd x y a b (f z))
    (hdis : ∀ z w, w ≠ z → w ≠ f z → Disjoint (K z) (K w)) :
    ∃ D : PlanarMatching m n, D.partner = f ∧ IsPlanarTangle x y a b (⋃ z, K z) D 0 := by
  let θ : Fin m ⊕ Fin n → ℝ :=
    Sum.elim (fun i => arctan (x i) - π / 2) fun j => π / 2 - arctan (y j)
  have hθ : ∀ z, Complex.exp (θ z * Complex.I) = slabDisc a b (stripEnd x y a b z) := by
    have h4 : 2 * (b - a) / (b - a) - 1 = (1 : ℝ) := by
      rw [mul_div_assoc, div_self (sub_pos.2 hab).ne']
      norm_num
    rintro (i | j)
    · apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        simp [θ, slabDisc, stripEnd, cos_sub_pi_div_two, sin_arctan]
      · rw [Complex.exp_ofReal_mul_I_im]
        simp [θ, slabDisc, stripEnd, sin_sub_pi_div_two, cos_arctan, neg_div]
    · apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
        simp [θ, slabDisc, stripEnd, cos_pi_div_two_sub, sin_arctan]
      · rw [Complex.exp_ofReal_mul_I_im]
        simp [θ, slabDisc, stripEnd, h4, sin_pi_div_two_sub, cos_arctan]
  have hbd : ∀ z, -π < θ z ∧ θ z < π := by
    rintro (i | j) <;> simp only [θ, Sum.elim_inl, Sum.elim_inr]
    · constructor <;>
        linarith [pi_pos, neg_pi_div_two_lt_arctan (x i), arctan_lt_pi_div_two (x i)]
    · constructor <;>
        linarith [pi_pos, neg_pi_div_two_lt_arctan (y j), arctan_lt_pi_div_two (y j)]
  have hmono : ∀ z w, boundaryPosition z < boundaryPosition w → θ z < θ w := by
    rintro (i | j) (i' | j') h <;>
      simp only [θ, Sum.elim_inl, Sum.elim_inr, PlanarMatching.boundaryPosition_inl,
        PlanarMatching.boundaryPosition_inr] at h ⊢
    · linarith [arctan_strictMono (hx (Fin.lt_def.2 h))]
    · linarith [arctan_lt_pi_div_two (x i), arctan_lt_pi_div_two (y j')]
    · omega
    · linarith [arctan_strictMono (hy (Fin.lt_def.2 (show (j' : ℕ) < j by omega)))]
  have hnc : PlanarMatching.Noncrossing f := fun z w ⟨h1, h2, h3⟩ => by
    have hd := hdis z w (fun e => by rw [e] at h1; exact lt_irrefl _ h1)
      (fun e => by rw [e] at h2; exact lt_irrefl _ h2)
    have hend : ∀ u, Complex.exp (θ u * Complex.I) ∈ slabDisc a b '' K u ∧
        Complex.exp (θ (f u) * Complex.I) ∈ slabDisc a b '' K u := fun u =>
      ⟨hθ u ▸ mem_image_of_mem _ (hmem u), hθ (f u) ▸ mem_image_of_mem _ (hpair u ▸ hmem (f u))⟩
    have hball : ∀ u, slabDisc a b '' K u ⊆ Metric.closedBall 0 1 := fun u => by
      rintro _ ⟨p, hp, rfl⟩
      exact mem_closedBall_zero_iff.2 (norm_slabDisc_le hab (hslab u p hp))
    have hne' : (slabDisc a b '' K z ∩ slabDisc a b '' K w).Nonempty :=
      _root_.Skein.inter_nonempty_of_interlaced (hmono _ _ h1) (hmono _ _ h2) (hmono _ _ h3)
        (by linarith [(hbd z).1, (hbd (f w)).2])
        ((hpath z).image (continuous_slabDisc a b)) ((hpath w).image (continuous_slabDisc a b))
        (hball z) (hball w) (hend z).1 (hend z).2 (hend w).1 (hend w).2
    rw [← Set.image_inter (slabDisc_injective hab), hd.inter_eq, image_empty] at hne'
    exact Set.not_nonempty_empty hne'
  exact ⟨⟨f, hf, hne, hnc⟩, rfl, ⟨⟨K, fun i => i.elim0, by simp, fun z => ⟨hcpt z,
    (hpath z).isConnected, hmem z, hpair z, fun p hp => ⟨hslab z p hp, hside z p hp⟩⟩,
    fun i => i.elim0, hdis, fun _ i => i.elim0, fun i => i.elim0⟩⟩⟩

end Skein

namespace PlanarMatching

variable {a b c : ℕ}

/-- Two diagrams at a vertex with bundles of `a` and `b` above and `c` below, neither with an arc
inside a bundle, are equal. -/
theorem eq_of_three_bundles {D D' : PlanarMatching c (a + b)}
    (hlow : ∀ i i', D.partner (inl i) ≠ inl i')
    (htop : ∀ t t', D.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a))
    (hlow' : ∀ i i', D'.partner (inl i) ≠ inl i')
    (htop' : ∀ t t', D'.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)) : D = D' := by
  classical
  let grp : Fin c ⊕ Fin (a + b) → Fin 3 :=
    Sum.elim (fun _ => 0) fun t => if (t : ℕ) < a then 1 else 2
  have hthree : ∀ p q r s : Fin 3,
      p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s := by decide
  have hgrp : ∀ E : PlanarMatching c (a + b), (∀ i i', E.partner (inl i) ≠ inl i') →
      (∀ t t', E.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)) →
      ∀ u, grp (E.partner u) ≠ grp u := by
    intro E h1 h2 u
    rcases u with i | t <;> rcases h : E.partner _ with i' | t' <;> simp only [grp, Sum.elim_inl,
      Sum.elim_inr]
    · exact absurd h (h1 i i')
    · split_ifs <;> decide
    · split_ifs <;> decide
    · have := h2 t t' h
      split_ifs <;> first | decide | tauto
  have hnc : ∀ E : PlanarMatching c (a + b), ∀ u w, w ≠ u → w ≠ E.partner u →
      0 < ((boundaryPosition w : ℝ) - boundaryPosition u) *
          (boundaryPosition w - boundaryPosition (E.partner u)) *
        ((boundaryPosition (E.partner w) - boundaryPosition u) *
          (boundaryPosition (E.partner w) - boundaryPosition (E.partner u))) := by
    intro E u w h1 h2
    have e1 := boundaryPosition_injective.ne h1
    have e2 := boundaryPosition_injective.ne h2
    have e3 : boundaryPosition (E.partner w) ≠ boundaryPosition u :=
      boundaryPosition_injective.ne fun h => h2 (by rw [← h, partner_partner])
    have e4 : boundaryPosition (E.partner w) ≠ boundaryPosition (E.partner u) :=
      boundaryPosition_injective.ne fun h => h1 (E.partner_involutive.injective h)
    have := E.noncrossing u w; have := E.noncrossing w u
    have := E.noncrossing (E.partner u) w; have := E.noncrossing w (E.partner u)
    have := E.noncrossing u (E.partner w); have := E.noncrossing (E.partner w) u
    have := E.noncrossing (E.partner u) (E.partner w)
    have := E.noncrossing (E.partner w) (E.partner u)
    simp only [partner_partner] at *
    generalize boundaryPosition u = p, boundaryPosition (E.partner u) = q,
      boundaryPosition w = r, boundaryPosition (E.partner w) = s at *
    rcases lt_or_gt_of_ne e1 with l1 | l1 <;> rcases lt_or_gt_of_ne e2 with l2 | l2 <;>
      rcases lt_or_gt_of_ne e3 with l3 | l3 <;> rcases lt_or_gt_of_ne e4 with l4 | l4 <;>
      first
      | omega
      | (rify at l1 l2 l3 l4
         first
         | exact mul_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
         | exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
             (mul_pos (by linarith) (by linarith))
         | exact mul_pos (mul_pos (by linarith) (by linarith))
             (mul_pos_of_neg_of_neg (by linarith) (by linarith))
         | exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
             (mul_pos_of_neg_of_neg (by linarith) (by linarith))
         | exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
             (mul_neg_of_pos_of_neg (by linarith) (by linarith))
         | exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
             (mul_neg_of_neg_of_pos (by linarith) (by linarith)))
  refine PlanarMatching.ext (_root_.Skein.noncrossing_matching_unique
    (key := fun u => (boundaryPosition u : ℝ)) (grp := grp)
    (fun u w h => boundaryPosition_injective (Nat.cast_injective h)) ?_
    (fun _ _ _ _ => hthree _ _ _ _) D.partner_involutive (hgrp D hlow htop) (hnc D)
    D'.partner_involutive (hgrp D' hlow' htop') (hnc D'))
  intro u v w h1 h2 h3
  replace h1 : boundaryPosition u < boundaryPosition v := by simpa using h1
  replace h2 : boundaryPosition v < boundaryPosition w := by simpa using h2
  rcases u with i | t <;> rcases v with i' | t' <;> rcases w with i'' | t'' <;>
    simp only [grp, Sum.elim_inl, Sum.elim_inr, boundaryPosition_inl,
      boundaryPosition_inr] at h1 h2 h3 ⊢ <;>
    split_ifs at h3 ⊢ <;> first | rfl | omega

end PlanarMatching

namespace TL

open CategoryTheory PlanarMatching

variable {R : Type*} [CommRing R] {δ : R}

/-- Nested cups of stable tangles are the stable tangle of the nested cups. -/
theorem arcCup_stableStrands (x : ℕ) :
    (stableStrands δ).arcCup x = stableOf (diagram δ (nestedCup x)) := by
  induction x with
  | zero =>
    rw [StrandShift.arcCup_zero, show nestedCup 0 = PlanarMatching.id 0 from
      PlanarMatching.ext (funext fun z => z.elim Fin.elim0 Fin.elim0), diagram_id, stableOf_id]
  | succ x ih =>
    let i : Fin (x + x + 1) := ⟨x, by omega⟩
    have hcomp : (nestedCup x).comp (cupAt i) = (nestedCup (x + 1)).cast rfl (by omega) ∧
        loopCount (nestedCup x) (cupAt i) = 0 := by
      obtain ⟨h1, h2⟩ := capAt_comp i (nestedCap x)
      have h3 : insertCap i (nestedCap x) =
          ((nestedCup (x + 1)).cast rfl (show x + 1 + (x + 1) = x + x + 2 by omega)).reflect := by
        refine PlanarMatching.ext (funext fun z => ?_)
        obtain ⟨v, rfl⟩ := (insertCapEquiv i).surjective z
        have hN : ∀ t : Fin (x + x + 2), ((nestedCup (x + 1)).cast rfl
            (show x + 1 + (x + 1) = x + x + 2 by omega)).reflect.partner (inl t) = inl t.rev := by
          intro t
          have h := cast_partner (rfl : 0 = 0) (show x + 1 + (x + 1) = x + x + 2 by omega)
            (nestedCup (x + 1)) (inr (t.cast (by omega)))
          rw [nestedCup_partner] at h
          simp only [Sum.map_inr, Fin.cast_cast, Fin.cast_eq_self] at h
          simp only [reflect_partner, Sum.swap_inl, h, Sum.swap_inr]
          exact congrArg inl (Fin.ext (by simp; omega))
        rw [insertCap_partner]
        rcases v with s | (j | j)
        · change inl (skipEquiv i (inl s.rev)) = _
          refine Eq.trans (congrArg inl (Fin.ext ?_)) (hN (skipEquiv i (inl s))).symm
          simp [i, Fin.val_rev]
          omega
        · change inl (skipEquiv i (inr j.rev)) = _
          refine Eq.trans (congrArg inl (Fin.ext ?_)) (hN (skipEquiv i (inr j))).symm
          simp only [skipEquiv_inr, Fin.val_rev, i]
          split_ifs <;> omega
        · exact j.elim0
      have h4 : (cupAt i).reflect = capAt i := by simp [cupAt]
      refine ⟨?_, ?_⟩
      · have h5 : ((capAt i).comp (nestedCap x)).reflect = (nestedCup x).comp (cupAt i) := by
          rw [reflect_comp, nestedCap, reflect_reflect]
          rfl
        rw [← h5, h1, h3, reflect_reflect]
      · refine Eq.trans ?_ h2
        rw [← loopCount_reflect (nestedCup x), h4]
        rfl
    rw [StrandShift.arcCup_succ, ih, sh_cup_stableStrands (n := x + x) (k := x) (by omega),
      stableOf_mul, show (⟨x, _⟩ : Fin (x + x + 1)) = i from rfl]
    rw [show diagram δ (nestedCup x) ≫ diagram δ (cupAt i) =
      diagram δ ((nestedCup (x + 1)).cast rfl (by omega)) by
        rw [diagram_comp, hcomp.1, hcomp.2, pow_zero, one_smul], ← castHom_diagram,
      stableOf_castHom]

end TL

namespace EdgeTree

open CategoryTheory PlanarMatching

variable {K : Type*} [Field K] {δ : K} {a b c : ℕ}

/-- **The vertex without turnbacks.**  A diagram from `c` points to bundles of `a` and `b` with
no arc inside one of the three bundles is the fork as a stable tangle. -/
theorem stableOf_diagram_eq_forkState (D : PlanarMatching c (a + b))
    (hlow : ∀ i i', D.partner (inl i) ≠ inl i')
    (htop : ∀ t t', D.partner (inr t) = inr t' → ¬((t : ℕ) < a ↔ (t' : ℕ) < a)) :
    TL.stableOf (TL.diagram δ D) = forkState δ a b c := by
  classical
  -- the three numbers of arcs between two bundles
  obtain ⟨i, j, k, hij, hjk, hik⟩ : ∃ i j k, i + j = a ∧ j + k = b ∧ i + k = c := by
    let g : Fin c ⊕ Fin (a + b) → Fin 3 :=
      Sum.elim (fun _ => 0) fun t => if (t : ℕ) < a then 1 else 2
    let G : Fin 3 → Finset (Fin c ⊕ Fin (a + b)) := fun r => Finset.univ.filter fun u => g u = r
    let M : Fin 3 → Fin 3 → ℕ := fun r s => ((G r).filter fun u => D.partner u ∈ G s).card
    have hsymm : ∀ r s, M r s = M s r := fun r s =>
      Finset.card_bij' (fun u _ => D.partner u) (fun u _ => D.partner u)
        (by simp +contextual) (by simp +contextual) (by simp) (by simp)
    have hdiag : ∀ r, M r r = 0 := by
      intro r
      simp only [M, Finset.card_eq_zero, Finset.filter_eq_empty_iff, G, Finset.mem_filter,
        Finset.mem_univ, true_and, g]
      rintro (i | t) h h' <;> rcases hu : D.partner _ with i' | t' <;> rw [hu] at h'
      · exact hlow _ _ hu
      all_goals simp only [Sum.elim_inl, Sum.elim_inr] at h h'
      all_goals subst h
      · split_ifs at h' <;> simp at h'
      · split_ifs at h' <;> simp at h'
      · have := htop _ _ hu
        split_ifs at h' <;> tauto
    have hsum : ∀ r, (G r).card = M r 0 + M r 1 + M r 2 := by
      intro r
      rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := fun u => g (D.partner u))
        (fun u _ => Finset.mem_univ _), Fin.sum_univ_three]
      simp [M, G]
    have hG : (G 0).card = c ∧ (G 1).card = a ∧ (G 2).card = b := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show G 0 = Finset.univ.map ⟨inl, inl_injective⟩ from Finset.ext fun u => by
          rcases u with i | t <;> simp [G, g]; split_ifs <;> decide]
        simp
      · rw [show G 1 = Finset.univ.map
            ⟨fun t : Fin a => inr (Fin.castAdd b t), inr_injective.comp (Fin.castAdd_injective a b)⟩
          from Finset.ext fun u => by
            rcases u with i | t
            · simp [G, g]
            · refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
                simp [G, g, Fin.ext_iff]; omega]
        simp
      · rw [show G 2 = Finset.univ.map
            ⟨fun t : Fin b => inr (Fin.natAdd a t), inr_injective.comp (Fin.natAdd_injective b a)⟩
          from Finset.ext fun u => by
            rcases u with i | t
            · simp [G, g]
            · refine Fin.addCases (fun t => ?_) (fun t => ?_) t <;>
                simp [G, g, Fin.ext_iff]; omega]
        simp
    refine ⟨M 0 1, M 1 2, M 0 2, ?_, ?_, ?_⟩
    · rw [← hG.2.1, hsum, hdiag, hsymm 1 0]
      rfl
    · rw [← hG.2.2, hsum, hdiag, hsymm 2 0, hsymm 2 1]
      omega
    · rw [← hG.1, hsum, hdiag]
      omega
  subst hij hjk hik
  -- the fork as a diagram
  have hc : i + 0 + k = i + k := by omega
  have hm : i + (j + j) + k = i + j + (j + k) := by omega
  let T := ((PlanarMatching.id i).tensor (nestedCup j)).tensor (PlanarMatching.id k)
  let C := T.cast hc hm
  have hkind : ∀ u : Fin (i + 0 + k) ⊕ Fin (i + (j + j) + k),
      let v := T.partner u
      (∀ p q, u = inl p → v ≠ inl q) ∧
        ∀ p q, u = inr p → v = inr q → ¬((p : ℕ) < i + j ↔ (q : ℕ) < i + j) := by
    intro u
    obtain ⟨z, rfl⟩ := (tensorEquiv _ _ k k).surjective u
    rcases z with z | (p | p)
    · obtain ⟨z, rfl⟩ := (tensorEquiv i i 0 (j + j)).surjective z
      rcases z with (p | p) | (p | p)
      rotate_left 2
      · exact p.elim0
      all_goals
        simp only [T, tensor_partner, Sum.map_inl, Sum.map_inr, id_partner, Sum.swap_inl,
          Sum.swap_inr, nestedCup_partner]
        simp [tensorEquiv, Fin.ext_iff]
      all_goals omega
    all_goals
      simp only [T, tensor_partner, Sum.map_inr, id_partner, Sum.swap_inl, Sum.swap_inr]
      simp [tensorEquiv]
  have hC : ∀ u, C.partner (Sum.map (Fin.cast hc) (Fin.cast hm) u) =
      Sum.map (Fin.cast hc) (Fin.cast hm) (T.partner u) := cast_partner hc hm T
  have hD : D = C := by
    refine eq_of_three_bundles hlow htop (fun p q h => ?_) fun p q h => ?_
    · rw [show (inl p : Fin (i + k) ⊕ Fin (i + j + (j + k))) = Sum.map (Fin.cast hc) (Fin.cast hm)
        (inl (p.cast hc.symm)) from congrArg inl (Fin.ext rfl), hC] at h
      rcases hv : T.partner (inl (p.cast hc.symm)) with r | r <;> rw [hv] at h
      · exact (hkind _).1 _ r rfl hv
      · simp at h
    · rw [show (inr p : Fin (i + k) ⊕ Fin (i + j + (j + k))) = Sum.map (Fin.cast hc) (Fin.cast hm)
        (inr (p.cast hm.symm)) from congrArg inr (Fin.ext rfl), hC] at h
      rcases hv : T.partner (inr (p.cast hm.symm)) with r | r <;> rw [hv] at h
      · simp at h
      · simp only [Sum.map_inr, inr.injEq] at h
        subst h
        simpa using (hkind _).2 _ r rfl hv
  rw [hD, forkState, show (i + j + (i + k) - (j + k)) / 2 = i by omega,
    show (i + j + (j + k) - (i + k)) / 2 = j by omega, TL.arcCup_stableStrands, TL.sh_stableOf,
    ← TL.castHom_diagram, TL.stableOf_castHom, TL.tensorHom_id_diagram]
  conv_rhs => rw [← TL.stableOf_padRight (k := k) rfl rfl, TL.padRight_apply, TL.castHom_rfl,
    TL.tensorHom_diagram_id]

end EdgeTree

end Canon

end
