import Canon.Bridge.Proofs.Waldhausen.Absorb
import Canon.Bridge.Proofs.Waldhausen.Replace
import Canon.Bridge.Proofs.Waldhausen.ReturnComplete
import Canon.Bridge.Proofs.Waldhausen.PushOff

/-!
# Lifting null bands of a surgered surface

Let `k = 0` be the surface surgered along the discs of the other side and `D` a system of this
side.  Disjoint bands of `k = 0` null in it with the discs of `D` are moved along it onto rims of
a system that is no heavier: while one crosses a rim it returns to that rim, and replacing the
rim by the two closed curves of the return removes two crossings.  A further band is moved off
the rims as well, if a curve off the given bands dies with them as soon as it dies with `D`.

* `WaldhausenSphere.exists_lift_bands`.
* `WaldhausenSphere.exists_lift_complete`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h₂ g₂ k : N → ℝ} {D₂ : DiscSystem h₂}

/-- The surgered surface is regular. -/
theorem mfderiv_surgered_ne_zero (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) (x : N)
    (hx : k x = 0) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 := by
  obtain rfl : k = fun x => -g₂ x := funext hk
  exact fun hd => hg₂.regular x (neg_eq_zero.1 hx)
    (neg_eq_zero.1 ((mfderiv_neg (f := g₂) (x := x)).symm.trans hd))

/-- The surgered surface is compact. -/
theorem isCompact_surgered [CompactSpace N] (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x) :
    IsCompact {x | k x = 0} := by
  obtain rfl : k = fun x => -g₂ x := funext hk
  exact (isClosed_eq hg₂.contMDiff.continuous.neg continuous_const).isCompact

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
  {f₀ h : N → ℝ}
  (o : Manifold.Orientation (𝓡 3) N)
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
  (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
  (hneg : ∀ x, h₂ x = -h x) (hg₂ : D₂.IsCut g₂) (hk : ∀ x, k x = -g₂ x)
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀)
  (hfreg : ∀ x, f₀ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ x ≠ 0)
  (hpos : ∀ x, 0 ≤ f₀ x → 0 < h x)
include o hh hreg hneg hg₂ hk hf hfreg hpos

/-- Null bands among disjoint transverse ones are freed of their crossings with the rims. -/
theorem exists_cleared {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {m : ℕ} (B : Fin m → Band k)
    (hB : Pairwise (Disjoint on fun i => (B i).core)) (ht : ∀ i, D.IsTransverse (B i))
    (s : Set (Fin m)) (hn : ∀ i ∈ s, (B i).IsNullIn ({x | k x = 0} ∪ D.discs)) :
    ∃ D' Φ, ∃ hR : Reaches f₀ D₂ k D D' Φ,
      (∀ i, D'.IsTransverse ((B i).move hR.isLevelMove)) ∧
      ∀ i ∈ s, Disjoint ((B i).move hR.isLevelMove).core D'.rims := by
  induction hT : ∑ i, ((B i).core ∩ D.rims).ncard using Nat.strong_induction_on
    generalizing D B with
  | _ T ih =>
    subst hT
    by_cases hall : ∀ i ∈ s, Disjoint (B i).core D.rims
    · have hR₀ : Reaches f₀ D₂ k D D _ := Reaches.refl hD hDE
      exact ⟨D, _, hR₀, ht, fun i hi => by
        rw [Band.core_move]
        simpa using hall i hi⟩
    push Not at hall
    obtain ⟨i, his, hi⟩ := hall
    obtain ⟨R, hR⟩ := D.exists_return (signsAgree_of_isCut hneg hg₂ hk).pos_of_pos
      (eventually_signs_of_disjoint hneg hg₂ hk hDE) (B i) (ht i) (hn i his) hi
    obtain ⟨D₁, Φ₁, hR₁, ht₁, hlt, -, -⟩ :=
      exists_replace o hh hreg hneg hg₂ hk hf hfreg hpos hD hDE B hB ht i R hR
    obtain ⟨D', Φ₂, hR₂, ht₂, hoff⟩ := ih _ hlt hR₁.slabs_subset hR₁.rims_disjoint
      (fun i => (B i).move hR₁.isLevelMove) (fun a b hab => by
        simp only [Function.onFun, Band.core_move]
        exact (disjoint_image_iff Φ₁.injective).2 (hB hab)) ht₁
      (fun a ha => ((B a).isNullIn_map_iff hR₁.isLevelMove subset_union_left).2
        ((hR₁.isNullIn_iff hh hneg hg₂ hk hDE _).2 (hn a ha))) rfl
    exact ⟨D', _, hR₁.trans hh hneg hg₂ hk hDE hR₂, ht₂, hoff⟩

/-- A transverse band off given rims is freed of its crossings, the given rims staying, when the
bands off them that die in the surface with all discs die with theirs. -/
theorem exists_cleared_complete {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {n : ℕ} (b : Fin n → Band k)
    (hrim : ∀ i, ∃ j, D.rim j = (b i).core) (c : Band k) (ht : D.IsTransverse c)
    (hcb : ∀ i, Disjoint c.core (b i).core)
    (hcompl : ∀ a : Band k, (∀ i, Disjoint a.core (b i).core) →
      a.IsNullIn ({x | k x = 0} ∪ D.discs) →
      ∀ A, {x | k x = 0} ⊆ A → (∀ i, (b i).IsNullIn A) → a.IsNullIn A) :
    ∃ D' Φ, ∃ hR : Reaches f₀ D₂ k D D' Φ,
      Disjoint (c.move hR.isLevelMove).core D'.rims ∧
      ∀ i, ∃ j, D'.rim j = Φ '' (b i).core := by
  induction hT : (c.core ∩ D.rims).ncard using Nat.strong_induction_on generalizing D c with
  | _ T ih =>
    subst hT
    by_cases hmeet : Disjoint c.core D.rims
    · refine ⟨D, _, Reaches.refl hD hDE, ?_, fun i => ?_⟩
      · rw [Band.core_move]
        simpa using hmeet
      · simpa using hrim i
    set J : Set (Fin D.card) := {j | ∃ i, D.rim j = (b i).core}
    have hsgn := eventually_signs_of_disjoint hneg hg₂ hk hDE
    have hrd : ∀ {i j : Fin D.card}, i ≠ j → Disjoint (D.rim i) (D.rim j) := fun {i j} hij =>
      (D.pairwise_disjoint hij).mono ((D.rim_subset_disc i).trans (D.disc_subset_slab i))
        ((D.rim_subset_disc j).trans (D.disc_subset_slab j))
    have hnull : ∀ j ∉ J, ∃ G : ℂ → N, ContinuousOn G (closedBall 0 1) ∧
        MapsTo G (closedBall 0 1) ({x | k x = 0} ∪ ⋃ i ∈ J, D.disc i) ∧
        ∀ z ∈ sphere (0 : ℂ) 1, G z = D.chart j (z, 0) := fun j hj => by
      obtain ⟨r, hr, hrc⟩ := exists_rimBand_surgered hneg hg₂ hk hDE j
      have hoff : ∀ i, Disjoint r.core (b i).core := fun i => by
        obtain ⟨l, hl⟩ := hrim i
        rw [hrc, ← hl]
        exact hrd fun e => hj ⟨i, e ▸ hl⟩
      have hrn : r.IsNullIn ({x | k x = 0} ∪ D.discs) := by
        obtain ⟨G, hG, hGA, hG1⟩ := D.rimsNullIn_discs j
        exact ⟨G, hG, hGA.mono_right subset_union_right, fun z hz =>
          (hG1 z hz).trans (hr z hz).symm⟩
      obtain ⟨G, hG, hGA, hG1⟩ := hcompl r hoff hrn _
        (subset_union_left (t := ⋃ i ∈ J, D.disc i)) fun i => by
        obtain ⟨l, hl⟩ := hrim i
        obtain ⟨r', hr', hrc'⟩ := exists_rimBand_surgered hneg hg₂ hk hDE l
        refine Band.IsNullIn.of_core_eq (a := r') ?_ (hl.symm.trans hrc'.symm)
        exact ⟨fun z => D.chart l (z, 0), (D.chart l).continuousOn.comp (by fun_prop)
          fun _ hz => D.disc_subset_source (mem_closedBall_zero_iff.1 hz),
          fun z hz => Or.inr (mem_biUnion (show l ∈ J from ⟨i, hl⟩) (mem_image_of_mem _ hz)),
          fun z hz => (hr' z hz).symm⟩
      exact ⟨G, hG, hGA, fun z hz => (hG1 hz).trans (hr z hz)⟩
    obtain ⟨R, hR⟩ := D.exists_return_complete
      ((funext hk : k = fun x => -g₂ x) ▸ hg₂.contMDiff.neg) (mfderiv_surgered_ne_zero hg₂ hk)
      (isCompact_surgered hg₂ hk) (signsAgree_of_isCut hneg hg₂ hk).pos_of_pos hsgn c ht
      (J := J) (fun j ⟨i, hi⟩ => hi ▸ hcb i) hmeet hnull
    obtain ⟨D₁, Φ₁, hR₁, ht₁, hlt, hkeep, hfix⟩ := exists_replace o hh hreg hneg hg₂ hk hf hfreg
      hpos hD hDE (fun _ : Fin 1 => c) (Subsingleton.pairwise) (fun _ => ht) 0 R hR
    have hbfix : ∀ i, Φ₁ '' (b i).core = (b i).core := fun i => by
      obtain ⟨l, hl⟩ := hrim i
      exact (EqOn.image_eq fun x hx => hfix x (mem_iUnion.2 ⟨l, hl ▸ hx⟩)).trans (image_id _)
    have hne : ∀ i l, D.rim l = (b i).core → l ≠ R.index := fun i l hl he =>
      disjoint_left.1 (hcb i) (c.curve_mem_core R.first) (hl ▸ he ▸ R.first_mem)
    obtain ⟨D', Φ₂, hR₂, hoff, hmem⟩ := ih _ (by simpa using hlt) hR₁.slabs_subset
      hR₁.rims_disjoint
      (fun i => by
        obtain ⟨l, hl⟩ := hrim i
        obtain ⟨j, hj⟩ := hkeep l (hne i l hl)
        exact ⟨j, hj.trans hl⟩)
      (c.move hR₁.isLevelMove) (ht₁ 0)
      (fun i => by
        rw [Band.core_move, ← hbfix i]
        exact (disjoint_image_iff Φ₁.injective).2 (hcb i))
      (fun a ha han => hcompl a ha ((hR₁.isNullIn_iff hh hneg hg₂ hk hDE a).1 han)) rfl
    refine ⟨D', _, hR₁.trans hh hneg hg₂ hk hDE hR₂, hoff, fun i => ?_⟩
    obtain ⟨j, hj⟩ := hmem i
    exact ⟨j, hj.trans (by rw [show ⇑(Φ₁.trans Φ₂) = Φ₂ ∘ Φ₁ from rfl, image_comp, hbfix i])⟩

/-- Disjoint null bands of the surgered surface are moved to rims of a system no heavier. -/
theorem exists_lift_bands {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {n : ℕ} (b : Fin n → Band k)
    (hb : Pairwise (Disjoint on fun i => (b i).core))
    (hn : ∀ i, (b i).IsNullIn ({x | k x = 0} ∪ D.discs)) :
    ∃ D' Φ, Reaches f₀ D₂ k D D' Φ ∧ ∀ i, ∃ j, D'.rim j = Φ '' (b i).core := by
  have hkd := (funext hk : k = fun x => -g₂ x)
  obtain ⟨Φ₀, hΦ₀, ht⟩ := DiscSystem.exists_transverse_family (k := k)
    (hkd ▸ hg₂.contMDiff.neg) (mfderiv_surgered_ne_zero hg₂ hk) (isCompact_surgered hg₂ hk) D
    (eventually_zero_iff_of_disjoint hneg hg₂ hk hDE) b hb isOpen_univ fun _ => subset_univ _
  have hR₀ := Reaches.of_move (f₀ := f₀) (D₂ := D₂) hD hDE hΦ₀
  obtain ⟨D₁, Φ₁, hR₁, -, hoff⟩ := exists_cleared o hh hreg hneg hg₂ hk hf hfreg hpos hD hDE
    (fun i => (b i).move hΦ₀) (fun i j hij => by
      simp only [Function.onFun, Band.core_move]
      exact (disjoint_image_iff Φ₀.injective).2 (hb hij)) ht univ
    fun i _ => ((b i).isNullIn_map_iff hΦ₀ subset_union_left).2 (hn i)
  have hR₀₁ := hR₀.trans hh hneg hg₂ hk hDE hR₁
  obtain ⟨D', Φ₂, hR₂, hmem, -⟩ := exists_absorbed hh hreg hneg hg₂ hk hf hfreg hpos
    hR₁.slabs_subset hR₁.rims_disjoint (fun i => (b i).move hR₀₁.isLevelMove) (fun i j hij => by
      simp only [Function.onFun, Band.core_move]
      exact (disjoint_image_iff (Φ₀.trans Φ₁).injective).2 (hb hij))
    Finset.univ (fun i _ => hoff i (mem_univ i))
    fun i _ => ((b i).isNullIn_map_iff hR₀₁.isLevelMove subset_union_left).2
      ((hR₀₁.isNullIn_iff hh hneg hg₂ hk hDE _).2 (hn i))
  refine ⟨D', _, hR₀₁.trans hh hneg hg₂ hk hDE hR₂, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hmem i (Finset.mem_univ i)
  exact ⟨j, hj.trans (by rw [Band.core_move, ← image_comp]; rfl)⟩

/-- Null bands are moved to rims and a further band off them off all rims and the other slabs,
when the bands off the given ones that die with the discs die with the given ones. -/
theorem exists_lift_complete {D : DiscSystem h} (hD : D.slabs ⊆ {x | f₀ x < 0})
    (hDE : Disjoint D.rims D₂.slabs) {n : ℕ} (b : Fin n → Band k)
    (hb : Pairwise (Disjoint on fun i => (b i).core))
    (hn : ∀ i, (b i).IsNullIn ({x | k x = 0} ∪ D.discs)) (c : Band k)
    (hcb : ∀ i, Disjoint c.core (b i).core)
    (hcompl : ∀ a : Band k, (∀ i, Disjoint a.core (b i).core) →
      a.IsNullIn ({x | k x = 0} ∪ D.discs) →
      ∀ A, {x | k x = 0} ⊆ A → (∀ i, (b i).IsNullIn A) → a.IsNullIn A) :
    ∃ D' Φ, Reaches f₀ D₂ k D D' Φ ∧ (∀ i, ∃ j, D'.rim j = Φ '' (b i).core) ∧
      Disjoint (Φ '' c.core) (D'.rims ∪ D₂.slabs) := by
  classical
  let B : Fin (n + 1) → Band k := Fin.cons c b
  have hB : Pairwise (Disjoint on fun i => (B i).core) := fun i j hij => by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hcb j
    | succ i => induction j using Fin.cases with
      | zero => exact (hcb i).symm
      | succ j => exact hb fun e => hij (congrArg Fin.succ e)
  have hkd := (funext hk : k = fun x => -g₂ x)
  obtain ⟨Φ₀, hΦ₀, ht⟩ := DiscSystem.exists_transverse_family (k := k)
    (hkd ▸ hg₂.contMDiff.neg) (mfderiv_surgered_ne_zero hg₂ hk) (isCompact_surgered hg₂ hk) D
    (eventually_zero_iff_of_disjoint hneg hg₂ hk hDE) B hB isOpen_univ fun _ => subset_univ _
  have hR₀ := Reaches.of_move (f₀ := f₀) (D₂ := D₂) hD hDE hΦ₀
  obtain ⟨D₁, Φ₁, hR₁, ht₁, hoff⟩ := exists_cleared o hh hreg hneg hg₂ hk hf hfreg hpos hD hDE
    (fun i => (B i).move hΦ₀) (fun i j hij => by
      simp only [Function.onFun, Band.core_move]
      exact (disjoint_image_iff Φ₀.injective).2 (hB hij)) ht (range Fin.succ)
    (by
      rintro _ ⟨i, rfl⟩
      exact ((b i).isNullIn_map_iff hΦ₀ subset_union_left).2 (hn i))
  have hR₀₁ := hR₀.trans hh hneg hg₂ hk hDE hR₁
  obtain ⟨D₂', Φ₂, hR₂, hmem, -, -, -, htc⟩ := exists_absorbed hh hreg hneg hg₂ hk hf hfreg hpos
    hR₁.slabs_subset hR₁.rims_disjoint (fun i => (b i).move hR₀₁.isLevelMove) (fun i j hij => by
      simp only [Function.onFun, Band.core_move]
      exact (disjoint_image_iff (Φ₀.trans Φ₁).injective).2 (hb hij))
    Finset.univ (fun i _ => hoff i.succ ⟨i, rfl⟩)
    fun i _ => ((b i).isNullIn_map_iff hR₀₁.isLevelMove subset_union_left).2
      ((hR₀₁.isNullIn_iff hh hneg hg₂ hk hDE _).2 (hn i))
  have hR := hR₀₁.trans hh hneg hg₂ hk hDE hR₂
  obtain ⟨D₃, Φ₃, hR₃, hoff₃, hmem₃⟩ := exists_cleared_complete o hh hreg hneg hg₂ hk hf hfreg hpos
    hR₂.slabs_subset hR₂.rims_disjoint (fun i => (b i).move hR.isLevelMove)
    (fun i => by
      obtain ⟨j, hj⟩ := hmem i (Finset.mem_univ i)
      exact ⟨j, hj.trans (by rw [Band.core_move, Band.core_move, ← image_comp]; rfl)⟩)
    (c.move hR.isLevelMove)
    (htc (c.move hR₀₁.isLevelMove) (ht₁ 0) fun i _ => by
      simp only [Band.core_move]
      exact (disjoint_image_iff (Φ₀.trans Φ₁).injective).2 (hcb i))
    (fun i => by
      simp only [Band.core_move]
      exact (disjoint_image_iff ((Φ₀.trans Φ₁).trans Φ₂).injective).2 (hcb i))
    fun a ha han A hA hbA => by
      set Φ := (Φ₀.trans Φ₁).trans Φ₂
      have hinv := hR.isLevelMove.symm
      have h1 : (a.move hinv).IsNullIn A := hcompl (a.move hinv)
        (fun i => by
          rw [Band.core_move]
          refine disjoint_left.2 fun _ ⟨x, hx, he⟩ hy => disjoint_left.1 (ha i) hx ?_
          rw [Band.core_move]
          exact ⟨_, hy, by rw [← he]; exact Φ.apply_symm_apply x⟩)
        ((a.isNullIn_map_iff hinv subset_union_left).2
          ((hR.isNullIn_iff hh hneg hg₂ hk hDE a).1 han))
        A hA fun i => ((b i).isNullIn_map_iff hR.isLevelMove hA).1 (hbA i)
      exact (a.isNullIn_map_iff hinv hA).1 h1
  obtain ⟨Φ₄, hΦ₄, hoff₄⟩ := exists_pushOff hneg hg₂ hk D₃ hR₃.rims_disjoint
    ((c.move hR.isLevelMove).move hR₃.isLevelMove) hoff₃
  have hfix : ∀ x ∈ D₃.rims, Φ₄ x = x := fun x hx => hΦ₄.eq_self fun hn' => hn' (by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, D₃.rim_subset_disc i hi⟩)
  have hR₄ := Reaches.of_move (f₀ := f₀) hR₃.slabs_subset hR₃.rims_disjoint hΦ₄
  refine ⟨D₃, _, (hR.trans hh hneg hg₂ hk hDE hR₃).trans hh hneg hg₂ hk hDE hR₄, fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hmem₃ i
    refine ⟨j, ?_⟩
    rw [← (EqOn.image_eq fun x hx => hfix x (mem_iUnion.2 ⟨j, hx⟩)).trans (image_id (D₃.rim j)),
      hj, Band.core_move, ← image_comp, ← image_comp]
    rfl
  · have hc : Φ₄ '' ((c.move hR.isLevelMove).move hR₃.isLevelMove).core =
        (((Φ₀.trans Φ₁).trans Φ₂).trans Φ₃).trans Φ₄ '' c.core := by
      rw [Band.core_move, Band.core_move, ← image_comp, ← image_comp]
      rfl
    rw [disjoint_union_right, ← hc]
    refine ⟨?_, hoff₄⟩
    refine disjoint_left.2 fun _ ⟨x, hx, he⟩ hr => disjoint_left.1 hoff₃ hx ?_
    have h2 := hfix _ hr
    rw [← he] at h2
    rwa [← Φ₄.injective h2, he]

end WaldhausenSphere
