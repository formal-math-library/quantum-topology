/-
Angles of the generators across a finger, alike in the windows at both ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Generators
import Canon.Lemmas.FloerApplications.Signs.Slide.SmallGraphs
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns

/-!
# Angles across a finger

Let each crossing and its translate lie in one window and the two new points in a window of their
own, apart from the others.  Then the generators of the two diagrams have angles on the lower
circles such that each generator and its translate, and the two ends of each new pair, sit alike in
all the windows, and the positions in the windows tell the generators and the pairs apart.  These
are the hypotheses of the potential of a finger, for a birth and for a death.

## Main results

* `FarFloer.Signs.IsBirthWindows`: the hypotheses on the windows.
* `FarFloer.Signs.IsTranslateBy`: one generator the translate of another.
* `FarFloer.Signs.exists_birthAngles`: the generators and their angles.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.HS
open scoped Manifold

noncomputable section

namespace FarFloer.Signs

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Each translate lies in the window of its crossing and the two new points in the window
`[lo₀, hi₀]` of the circle `k₀`, which is apart from the windows of the crossings. -/
structure IsBirthWindows (a b : Fin d → Circle → S) (circ : S → Fin d) (lo hi : S → ℝ)
    (T : S → S) (p p' : S) (k₀ : Fin d) (lo₀ hi₀ : ℝ) : Prop where
  /-- The translates lie in the windows. -/
  translate : ∀ q ∈ circleSet a ∩ circleSet b,
    ∃ θ ∈ Ioo (lo q) (hi q), a (circ q) (Circle.exp θ) = T q
  /-- The window of the finger is shorter than a turn. -/
  short : hi₀ < lo₀ + 2 * Real.pi
  /-- The first new point lies in it. -/
  left : ∃ θ ∈ Ioo lo₀ hi₀, a k₀ (Circle.exp θ) = p
  /-- The second new point lies in it. -/
  right : ∃ θ ∈ Ioo lo₀ hi₀, a k₀ (Circle.exp θ) = p'
  /-- It is apart from the other windows. -/
  apart : ∀ q ∈ circleSet a ∩ circleSet b, circ q = k₀ →
    ∀ s ∈ Icc (lo q) (hi q), ∀ t ∈ Icc lo₀ hi₀, Circle.exp s ≠ Circle.exp t

/-- The second generator is the tuple of the first moved by `T`, on the circles `a`. -/
def IsTranslateBy (a : Fin d → Circle → S) (T : S → S) (x v : SymmetricProductSpace S d) : Prop :=
  ∃ r : Fin d → S, (∀ k, r k ∈ range (a k)) ∧ SymmetricProductSpace.mk r = x ∧
    SymmetricProductSpace.mk (T ∘ r) = v

variable {a b c : Fin d → Circle → S} {Q K : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qq : S → ZMod 4 → S} {T : S → S} {p p' : S}
  {k₀ i₀ : Fin d} {lo₀ hi₀ : ℝ}

/-- **Angles across a finger.**  The generators after the birth are the old ones and pairs; an old
one and its translate, and the two ends of a pair, have angles that count alike in all windows,
and the counts tell them apart. -/
theorem exists_birthAngles
    (h : IsBirthCrossing (range ∘ a) (range ∘ b) (range ∘ c) k₀ i₀ T p p')
    (hfar : IsWindowData a b Q K circ lo hi ch qq)
    (hW : IsBirthWindows a b circ lo hi T p p' k₀ lo₀ hi₀) :
    ∃ (E : Type u) (par par' : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ E → Fin d → ℝ)
      (e : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ (E ⊕ E) ≃
        ↥(torus (range ∘ a) ∩ torus (range ∘ c))),
      (∀ x, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par (.inl x) k))) = x.1) ∧
      (∀ x, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' (.inl x) k))) =
        (e (.inl x)).1) ∧
      (∀ x, SymmetricProductSpace.mk (fun k => T (a k (Circle.exp (par (.inl x) k)))) =
        (e (.inl x)).1) ∧
      (∀ m, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par (.inr m) k))) =
        (e (.inr (.inl m))).1) ∧
      (∀ m, SymmetricProductSpace.mk (fun k => a k (Circle.exp (par' (.inr m) k))) =
        (e (.inr (.inr m))).1) ∧
      (∀ m, ∃ R : Multiset S, SymmetricProductSpace.points (e (.inr (.inl m))).1 = p ::ₘ R ∧
        SymmetricProductSpace.points (e (.inr (.inr m))).1 = p' ::ₘ R) ∧
      (∀ i, ∀ q ∈ circleSet a ∩ circleSet b,
        windowCount (lo q) (hi q) (par' i (circ q)) = windowCount (lo q) (hi q) (par i (circ q))) ∧
      (∀ i, windowCount lo₀ hi₀ (par' i k₀) = windowCount lo₀ hi₀ (par i k₀)) ∧
      ∀ i j, (∀ q ∈ circleSet a ∩ circleSet b,
        windowCount (lo q) (hi q) (par i (circ q)) = windowCount (lo q) (hi q) (par j (circ q))) →
          i = j := by
  classical
  obtain ⟨E, rest, e, hold, hrest, hleft, hright, hrinj⟩ := h.exists_birthGeneratorEquiv
  set X := circleSet a ∩ circleSet b
  have hcirc : ∀ {q : S}, q ∈ X → ∀ {k : Fin d}, q ∈ range (a k) → circ q = k := by
    intro q hq k hk
    obtain ⟨-, θ, -, e'⟩ := hfar.window q hq
    by_contra hne
    exact disjoint_left.1 (h.disjoint_lower hne) ⟨_, e'⟩ hk
  -- the angles
  choose! angT hangT hangT' using hW.translate
  choose! ang hang hang' using fun q (hq : q ∈ X) => (hfar.window q hq).2
  obtain ⟨sl, hsl, hslp⟩ := hW.left
  obtain ⟨sr, hsr, hsrp⟩ := hW.right
  -- the crossing of a position
  have htuple : ∀ x : ↥(torus (range ∘ a) ∩ torus (range ∘ b)),
      ∃ r : Fin d → S, (∀ k, r k ∈ range (a k)) ∧ SymmetricProductSpace.mk r = x.1 ∧
        ∀ k, r k ∈ X := by
    rintro ⟨x, ⟨r, hr, rfl⟩, hb⟩
    exact ⟨r, hr, rfl, fun k => ⟨mem_iUnion.2 ⟨k, hr k⟩, mem_iUnion_of_mk_mem hb k⟩⟩
  choose rX hrA hrx hrX using htuple
  have hpre : ∀ m k, ∃ q, k ≠ k₀ → q ∈ X ∧ q ∈ range (a k) ∧ T q = rest m k := by
    intro m k
    by_cases hk : k = k₀
    · exact ⟨p, fun h' => absurd hk h'⟩
    obtain ⟨q, hq, hqT⟩ := (hrest m).2.2 k hk
    obtain ⟨l, hl⟩ := mem_iUnion.1 hq.1
    obtain rfl : l = k := by
      by_contra hne
      exact disjoint_left.1 (h.disjoint_lower hne) (hqT ▸ (h.index q hq l).1 hl) ((hrest m).1 k)
    exact ⟨q, fun _ => ⟨hq, hl, hqT⟩⟩
  choose old hold3 using hpre
  have holdX := fun m k hk => (hold3 m k hk).1
  have holdA := fun m k hk => (hold3 m k hk).2.1
  have holdT := fun m k hk => (hold3 m k hk).2.2
  let par : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ E → Fin d → ℝ :=
    Sum.elim (fun x k => ang (rX x k)) fun m k => if k = k₀ then sl else angT (old m k)
  let par' : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) ⊕ E → Fin d → ℝ :=
    Sum.elim (fun x k => angT (rX x k)) fun m k => if k = k₀ then sr else angT (old m k)
  have hpt : ∀ x k, a k (Circle.exp (ang (rX x k))) = rX x k ∧
      a k (Circle.exp (angT (rX x k))) = T (rX x k) := fun x k => by
    have hk := hcirc (hrX x k) (hrA x k)
    exact ⟨by simpa only [hk] using hang' _ (hrX x k), by simpa only [hk] using hangT' _ (hrX x k)⟩
  have hptm : ∀ m k, k ≠ k₀ → a k (Circle.exp (angT (old m k))) = rest m k := fun m k hk => by
    have hk' := hcirc (holdX m k hk) (holdA m k hk)
    rw [← holdT m k hk]
    simpa only [hk'] using hangT' _ (holdX m k hk)
  have hparm : ∀ m, (fun k => a k (Circle.exp (par (.inr m) k))) = rest m ∧
      (fun k => a k (Circle.exp (par' (.inr m) k))) = update (rest m) k₀ p' := fun m => by
    constructor <;> funext k <;> rcases eq_or_ne k k₀ with rfl | hk
    · simp [par, hslp, (hrest m).2.1]
    · simp [par, hk, hptm m k hk]
    · simp [par', hsrp]
    · simp [par', hk, hptm m k hk]
  -- the counts
  have hsame : ∀ {q}, q ∈ X → ∀ {q'}, q' ∈ X → circ q' = circ q → ∀ {s}, s ∈ Ioo (lo q) (hi q) →
      windowCount (lo q') (hi q') s = if q' = q then 1 else 0 := by
    intro q hq q' hq' hc s hs
    rw [hfar.windowCount_eq hq hq' hc hs (hang q hq)]
    obtain ⟨hlen, θ, hθ, -⟩ := hfar.window q' hq'
    split_ifs with e'
    · subst e'
      exact windowCount_eq_one hlen (Ioo_subset_Ico_self (hang _ hq))
    · exact (windowCount_eq_zero_of_forall (hθ.1.trans hθ.2).le fun t ht he =>
        e' (hfar.separated q' hq' q hq hc t ht _ (Ioo_subset_Icc_self (hang q hq)) he)).1
  have hfinger : ∀ {q}, q ∈ X → circ q = k₀ → ∀ {s}, s ∈ Ioo lo₀ hi₀ →
      windowCount (lo q) (hi q) s = 0 := fun {q} hq hc {s} hs => by
    obtain ⟨-, θ, hθ, -⟩ := hfar.window q hq
    exact (windowCount_eq_zero_of_forall (hθ.1.trans hθ.2).le fun t ht he =>
      hW.apart q hq hc t ht s (Ioo_subset_Icc_self hs) he).1
  have hcode : ∀ i k q, q ∈ X → circ q = k →
      windowCount (lo q) (hi q) (par' i k) = windowCount (lo q) (hi q) (par i k) ∧
      windowCount (lo q) (hi q) (par i k) = Sum.elim (fun x => if q = rX x k then 1 else 0)
        (fun m => if k ≠ k₀ ∧ q = old m k then 1 else 0) i := by
    rintro (x | m) k q hq rfl
    · have hc : circ q = circ (rX x (circ q)) := (hcirc (hrX x _) (hrA x _)).symm
      simp only [par, par', Sum.elim_inl]
      rw [hsame (hrX x _) hq hc (hangT _ (hrX x _)), hsame (hrX x _) hq hc (hang _ (hrX x _))]
      exact ⟨rfl, rfl⟩
    · simp only [par, par', Sum.elim_inr]
      rcases eq_or_ne (circ q) k₀ with hk | hk
      · rw [if_pos hk, if_pos hk, hfinger hq hk hsl, hfinger hq hk hsr]
        simp [hk]
      · have hc : circ q = circ (old m (circ q)) := (hcirc (holdX m _ hk) (holdA m _ hk)).symm
        rw [if_neg hk, if_neg hk, hsame (holdX m _ hk) hq hc (hangT _ (holdX m _ hk))]
        simp [hk]
  refine ⟨E, par, par', e, fun x => ?_, fun x => ?_, fun x => ?_, fun m => ?_, fun m => ?_,
    fun m => ?_,
    fun i q hq => (hcode i _ q hq rfl).1, fun i => ?_, fun i j hij => ?_⟩
  · exact (congrArg _ (funext fun k => (hpt x k).1)).trans (hrx x)
  · exact (congrArg _ (funext fun k => (hpt x k).2)).trans (hold x _ (hrA x) (hrx x)).symm
  · exact (congrArg _ (funext fun k => congrArg T (hpt x k).1)).trans
      (hold x _ (hrA x) (hrx x)).symm
  · rw [(hparm m).1, hleft]
  · rw [(hparm m).2, hright]
  · refine ⟨(Finset.univ.erase k₀).val.map (rest m), ?_, ?_⟩
    · rw [hleft, SymmetricProductSpace.points_mk,
        ← Fin.univ_val_map, ← Multiset.cons_erase (Finset.mem_univ_val k₀), Multiset.map_cons,
        (hrest m).2.1]
      rfl
    · rw [hright, SymmetricProductSpace.points_mk,
        ← Fin.univ_val_map, ← Multiset.cons_erase (Finset.mem_univ_val k₀), Multiset.map_cons,
        update_self]
      refine congrArg _ (Multiset.map_congr rfl fun k hk => ?_)
      rw [update_of_ne ((Finset.mem_erase (s := Finset.univ)).1 hk).1]
  · rcases i with x | m
    · have hq := hrX x k₀
      have hc := hcirc hq (hrA x k₀)
      simp only [par, par', Sum.elim_inl]
      have key : ∀ {s}, s ∈ Ioo (lo (rX x k₀)) (hi (rX x k₀)) → windowCount lo₀ hi₀ s = 0 :=
        fun {s} hs => (windowCount_eq_zero_of_forall (hsl.1.trans hsl.2).le fun t ht he =>
          hW.apart _ hq hc s (Ioo_subset_Icc_self hs) t ht he.symm).1
      rw [key (hangT _ hq), key (hang _ hq)]
    · simp only [par, par', Sum.elim_inr, if_pos]
      rw [windowCount_eq_one hW.short (Ioo_subset_Ico_self hsl),
        windowCount_eq_one hW.short (Ioo_subset_Ico_self hsr)]
  · have hw := fun q (hq : q ∈ X) => (hcode i _ q hq rfl).2.symm.trans
      ((hij q hq).trans (hcode j _ q hq rfl).2)
    rcases i with x | m <;> rcases j with x' | m'
    · refine congrArg _ (Subtype.ext ?_)
      rw [← hrx x, ← hrx x']
      refine congrArg _ (funext fun k => ?_)
      have h' := hw _ (hrX x k)
      simp only [Sum.elim_inl, hcirc (hrX x k) (hrA x k)] at h'
      by_contra hne
      simp [hne] at h'
    · have h' := hw _ (hrX x k₀)
      simp [hcirc (hrX x k₀) (hrA x k₀)] at h'
    · have h' := hw _ (hrX x' k₀)
      simp [hcirc (hrX x' k₀) (hrA x' k₀)] at h'
    · refine congrArg _ (hrinj (funext fun k => ?_))
      rcases eq_or_ne k k₀ with rfl | hk
      · rw [(hrest m).2.1, (hrest m').2.1]
      · have h' := hw _ (holdX m k hk)
        simp only [Sum.elim_inr, hcirc (holdX m k hk) (holdA m k hk), ne_eq, hk,
          not_false_eq_true, true_and] at h'
        rw [← holdT m k hk, ← holdT m' k hk]
        by_contra hne
        simp at h'
        exact hne (congrArg T h')

end FarFloer.Signs

end
