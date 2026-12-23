/-
A loop which is null-homotopic in a handle returns to the middle disc on one lift.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.BeltUnique.Wall

/-!
# Returns to the middle disc

A loop of a handle of index one which is null-homotopic, meets the middle disc in finitely many
parameters of a period and changes the side at each of them returns at some of them to the same
lift of the disc without meeting the disc in between: the arc between these two visits is
homotopic relative to its ends to a path in the disc.

## Main definitions

* `BordismPresentation.Handle.middleDisc h`: the middle disc.
* `BordismPresentation.Handle.arcPath A s t`: the arc of a loop between two parameters.

## Main results

* `BordismPresentation.Handle.IsHandlePieces.exists_return`: the return.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology Metric Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Handle

variable {X : Type*} [TopologicalSpace X]

/-- The middle of the interval. -/
def middle : I :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- The middle disc of a solid cylinder. -/
def middleDisc (h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X) : Set X :=
  range fun z => h (middle, z)

/-- The arc of a map of the line between two parameters, as a path. -/
def arcPath (A : C(ℝ, X)) (s t : ℝ) : Path (A s) (A t) where
  toFun u := A (s + u * (t - s))
  source' := by simp
  target' := by simp

/-- The function `g` has different signs just before and just after `s`. -/
def ChangesSign (g : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ᶠ u in 𝓝[>] (0 : ℝ), (g (s - u) < 0 ∧ 0 < g (s + u)) ∨ (0 < g (s - u) ∧ g (s + u) < 0)

/-- A continuous function which vanishes only at one point of an interval changes its sign there
only if it has different signs at the ends. -/
theorem ChangesSign.mul_neg {g : ℝ → ℝ} (hg : Continuous g)
    {s a b : ℝ} (hab : a < s ∧ s < b) (h : ChangesSign g s)
    (ha : ∀ u ∈ Ico a s, g u ≠ 0) (hb : ∀ u ∈ Ioc s b, g u ≠ 0) : g a * g b < 0 := by
  have key : ∀ {S : Set ℝ}, _root_.IsPreconnected S → (∀ u ∈ S, g u ≠ 0) → ∀ {x y}, x ∈ S → y ∈ S →
      0 < g x * g y := fun {S} hS h0 {x y} hx hy => by
    rcases lt_trichotomy (g x * g y) 0 with hlt | heq | hgt
    · obtain ⟨u, hu, hu0⟩ : (0 : ℝ) ∈ g '' S := by
        refine (hS.image g hg.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem g hx)
          (mem_image_of_mem g hy) ?_
        rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (.inr ⟨h2.le, h1.le⟩)
        · exact mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩)
      exact absurd hu0 (h0 u hu)
    · exact absurd (mul_eq_zero.1 heq) (not_or.2 ⟨h0 x hx, h0 y hy⟩)
    · exact hgt
  obtain ⟨u, hu, hu1, hu0⟩ := (h.and ((eventually_lt_nhds (show (0 : ℝ) < min (s - a) (b - s)
    from lt_min (by linarith) (by linarith))).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_nhdsWithin_of_forall fun u (hu : u ∈ Ioi (0 : ℝ)) =>
        show 0 < u from hu))).exists
  have hu' := lt_min_iff.1 hu1
  have h1 := key isPreconnected_Ico ha (left_mem_Ico.2 hab.1)
    (show s - u ∈ Ico a s from ⟨by linarith, by linarith⟩)
  have h2 := key isPreconnected_Ioc hb (right_mem_Ioc.2 hab.2)
    (show s + u ∈ Ioc s b from ⟨by linarith, by linarith⟩)
  rcases hu with ⟨n1, n2⟩ | ⟨n1, n2⟩
  · nlinarith [mul_pos h1 h2, mul_neg_of_neg_of_pos n1 n2]
  · nlinarith [mul_pos h1 h2, mul_neg_of_pos_of_neg n1 n2]

namespace IsHandlePieces

variable {L M : ClosedOrientedManifold 2} {W : BordismB L M}
  {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier} {e : L.carrier × I → W.carrier}
  {h : I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → W.carrier}
  (H : IsHandlePieces W d e h) {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → W.carrier} (hp : IsCoveringMap p)
include H hp

/-- **The return.** -/
theorem exists_return {A : C(ℝ, W.carrier)} (hps : connectedComponent (A 0) ⊆ range p)
    {a : C(Circle, W.carrier)} (hAa : ∀ t, A t = a (Circle.exp (2 * Real.pi * t)))
    (hn : a.Nullhomotopic) (hfin : ∀ x y : ℝ, (Icc x y ∩ A ⁻¹' middleDisc h).Finite)
    (hsome : ∃ s, A s ∈ middleDisc h)
    (hflip : ∀ (Ã : C(ℝ, E)) (φ : C(E, ℝ))
      (κ : C(I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, E)) (s : ℝ), (∀ t, p (Ã t) = A t) →
      (∀ q, p (κ q) = h q) → (∀ q, φ (κ q) = q.1) → (∀ y, φ y ∈ Ioo 0 1 → y ∈ range κ) →
      Ã s ∈ range (fun z => κ (middle, z)) →
      ChangesSign (fun t => φ (Ã t) - 1 / 2) s) :
    ∃ (s t : ℝ) (γ : Path (A s) (A t)), s < t ∧ t < s + 1 ∧ A s ∈ middleDisc h ∧
      A t ∈ middleDisc h ∧ (∀ u ∈ Ioo s t, A u ∉ middleDisc h) ∧
      range γ ⊆ middleDisc h ∧ (arcPath A s t).Homotopic γ := by
  -- the periodic lift
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  obtain ⟨c, hc⟩ := hn
  obtain ⟨F⟩ := hc.symm
  obtain ⟨e₀, he₀⟩ := hps ((isPreconnected_range (f := fun u : I => F (u, 1))
    (F.continuous.comp (Continuous.prodMk_left 1))).subset_connectedComponent (x := A 0)
      ⟨1, by simp [hAa]⟩ ⟨0, F.apply_zero 1⟩)
  have hG0 : ∀ z, F.toContinuousMap ((0 : I), z) = p (ContinuousMap.const Circle e₀ z) := fun z =>
    (F.apply_zero z).trans he₀.symm
  let G := hp.liftHomotopy F.toContinuousMap (ContinuousMap.const Circle e₀) hG0
  let Ã : C(ℝ, E) := ⟨fun t => G ((1 : I), Circle.exp (2 * Real.pi * t)), by fun_prop⟩
  have hÃ : ∀ t, p (Ã t) = A t := fun t => by
    rw [hAa]
    exact (congrFun (hp.liftHomotopy_lifts F.toContinuousMap _ hG0) _).trans (F.apply_one _)
  have hper : ∀ t, Ã (t + 1) = Ã t := fun t => by
    refine congrArg (fun z => G (1, z)) ?_
    rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
  set V := A ⁻¹' middleDisc h with hV
  -- the lift of the disc at each visit
  have hwall : ∀ s ∈ V, ∃ (κ : C(I × closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, E))
      (φ : C(E, ℝ)), (∀ q, p (κ q) = h q) ∧ (∀ q, φ (κ q) = q.1) ∧
        (∀ y, φ y ∈ Ioo 0 1 → y ∈ range κ) ∧ Ã s ∈ range (fun z => κ (middle, z)) :=
    fun s hs => by
      obtain ⟨z, hz⟩ := hs
      obtain ⟨κ, φ, h1, h2, h3, h4⟩ :=
        H.exists_wall hp (y₀ := Ã s) (q₀ := (middle, z)) ((hÃ s).trans hz.symm)
      exact ⟨κ, φ, h2, h3, h4, z, h1⟩
  choose κ φ hκ hφ hφr hmem using hwall
  have hlevel : ∀ {s} (hs : s ∈ V) {y}, φ s hs y = 1 / 2 →
      y ∈ range (fun z => κ s hs (middle, z)) := fun {s} hs {y} hy => by
    obtain ⟨⟨v, z⟩, rfl⟩ := hφr s hs y (by rw [hy]; norm_num)
    rw [hφ] at hy
    exact ⟨z, by rw [show v = middle from Subtype.ext hy]⟩
  have hvisit : ∀ {s} (hs : s ∈ V) {u}, φ s hs (Ã u) = 1 / 2 → u ∈ V := fun {s} hs {u} hu => by
    obtain ⟨z, hz⟩ := hlevel hs hu
    exact ⟨z, by rw [← hÃ, ← hz, hκ]⟩
  let Same : ℝ → ℝ → Prop := fun s t => ∃ hs : s ∈ V, φ s hs (Ã t) = 1 / 2
  have hself : ∀ {s} (hs : s ∈ V), φ s hs (Ã s) = 1 / 2 := fun {s} hs => by
    obtain ⟨z, hz⟩ := hmem s hs
    rw [← hz, hφ]
    rfl
  -- two lifts which meet are one
  have hone : ∀ {s r} (hs : s ∈ V) (hr : r ∈ V) (z : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
      φ r hr (κ s hs (middle, z)) = 1 / 2 → φ r hr (Ã s) = 1 / 2 := fun {s r} hs hr z hz => by
    obtain ⟨z', hz'⟩ := hlevel hr hz
    obtain ⟨z₀, hz₀⟩ := hmem s hs
    have e' : h (middle, z') = h (middle, z) := by rw [← hκ r hr, ← hκ s hs]; exact congrArg p hz'
    have hzz : z' = z := congrArg Prod.snd (H.injective e')
    rw [hzz] at hz'
    have := hp.eq_of_comp_eq (κ r hr).continuous (κ s hs).continuous
      (funext fun q => (hκ r hr q).trans (hκ s hs q).symm) (middle, z) hz'
    simp only [← hz₀, ← congrFun this (middle, z₀), hφ]
    rfl
  -- pairs on one lift exist
  have hex : ∃ q : ℝ × ℝ, q.1 < q.2 ∧ q.2 < q.1 + 1 ∧ Same q.1 q.2 := by
    obtain ⟨s, hs⟩ := hsome
    by_contra hno
    push Not at hno
    have hne : ∀ u ∈ Ioo s (s + 1), φ s hs (Ã u) - 1 / 2 ≠ 0 := fun u hu e' =>
      hno (s, u) hu.1 hu.2 ⟨hs, sub_eq_zero.1 e'⟩
    have hc1 : Continuous fun t => φ s hs (Ã t) - 1 / 2 := by fun_prop
    have hch := hflip Ã (φ s hs) (κ s hs) s hÃ (hκ s hs) (hφ s hs) (hφr s hs) (hmem s hs)
    have := hch.mul_neg hc1 (a := s - 1 / 4) (b := s + 3 / 4) ⟨by linarith, by linarith⟩
      (fun u hu => by
        have h' := hne (u + 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rwa [hper] at h')
      (fun u hu => hne u ⟨hu.1, by linarith [hu.2]⟩)
    rw [show s + 3 / 4 = s - 1 / 4 + 1 by ring, hper] at this
    exact absurd this (not_lt.2 (mul_self_nonneg _))
  obtain ⟨q₀, hq₀⟩ := hex
  -- one with fewest visits between
  suffices ∀ (n : ℕ) (s t : ℝ), s < t → t < s + 1 → Same s t → (Ioo s t ∩ V).ncard = n →
      ∃ (s t : ℝ) (γ : Path (A s) (A t)), s < t ∧ t < s + 1 ∧ A s ∈ middleDisc h ∧
        A t ∈ middleDisc h ∧ (∀ u ∈ Ioo s t, A u ∉ middleDisc h) ∧
        range γ ⊆ middleDisc h ∧ (arcPath A s t).Homotopic γ from
    this _ q₀.1 q₀.2 hq₀.1 hq₀.2.1 hq₀.2.2 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hst hts ⟨hs, hst'⟩ hcard
    have hfst : (Ioo s t ∩ V).Finite :=
      (hfin s t).subset (inter_subset_inter_left _ Ioo_subset_Icc_self)
    by_cases hex' : ∃ r, r ∈ Ioo s t ∩ V
    · obtain ⟨r, hrI, hr⟩ := hex'
      by_cases hsr : φ s hs (Ã r) = 1 / 2
      · refine ih _ ?_ s r hrI.1 (by linarith [hrI.2]) ⟨hs, hsr⟩ rfl
        rw [← hcard]
        refine ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo_right hrI.2.le), fun h' =>
          ?_⟩ hfst
        exact lt_irrefl r (h' ⟨hrI, hr⟩).1.2
      -- the lift at `r` is met there alone
      have hsmaller : ∀ {x y}, s ≤ x → y ≤ t → x < y → Same x y → (s < x ∨ y < t) →
          ∃ (s t : ℝ) (γ : Path (A s) (A t)), s < t ∧ t < s + 1 ∧ A s ∈ middleDisc h ∧
            A t ∈ middleDisc h ∧ (∀ u ∈ Ioo s t, A u ∉ middleDisc h) ∧
            range γ ⊆ middleDisc h ∧ (arcPath A s t).Homotopic γ := by
        intro x y hx hy hxy hS hor
        refine ih _ ?_ x y hxy (by linarith) hS rfl
        rw [← hcard]
        refine ncard_lt_ncard ⟨inter_subset_inter_left _ (Ioo_subset_Ioo hx hy), fun h' => ?_⟩ hfst
        rcases hor with h1 | h1
        · obtain ⟨hxV, -⟩ := hS
          exact lt_irrefl x (h' ⟨⟨h1, hxy.trans_le hy⟩, hxV⟩).1.1
        · obtain ⟨hxV, hyx⟩ := hS
          exact lt_irrefl y (h' ⟨⟨hx.trans_lt hxy, h1⟩, hvisit hxV hyx⟩).1.2
      by_contra hnone
      have hne : ∀ u ∈ Icc s t, u ≠ r → φ r hr (Ã u) - 1 / 2 ≠ 0 := by
        intro u hu hur e'
        have hu' := sub_eq_zero.1 e'
        rcases lt_or_gt_of_ne hur with hlt | hgt
        · refine hnone (hsmaller hu.1 hrI.2.le hlt ?_ (.inr hrI.2))
          obtain ⟨z, hz⟩ := hlevel hr hu'
          have huV := hvisit hr hu'
          obtain ⟨z', hz'⟩ := hmem r hr
          refine ⟨huV, ?_⟩
          rw [← hz']
          obtain ⟨z₁, hz₁⟩ := hmem u huV
          have heq := hp.eq_of_comp_eq (κ u huV).continuous (κ r hr).continuous
            (funext fun q => (hκ u huV q).trans (hκ r hr q).symm) (middle, z₁) (by
              have : h (middle, z₁) = h (middle, z) := by
                rw [← hκ u huV, ← hκ r hr]
                exact congrArg p (hz₁.trans hz.symm)
              have hzz : z₁ = z := congrArg Prod.snd (H.injective this)
              exact hz₁.trans (hz.symm.trans (by rw [hzz])))
          show φ u huV (κ r hr (middle, z')) = 1 / 2
          rw [← congrFun heq, hφ]
          rfl
        · exact hnone (hsmaller hrI.1.le hu.2 hgt ⟨hr, hu'⟩ (.inl hrI.1))
      have hch := (hflip Ã (φ r hr) (κ r hr) r hÃ (hκ r hr) (hφ r hr) (hφr r hr)
        (hmem r hr)).mul_neg (by fun_prop) (a := s) (b := t) hrI
        (fun u hu => hne u ⟨hu.1, hu.2.le.trans hrI.2.le⟩ hu.2.ne)
        (fun u hu => hne u ⟨hrI.1.le.trans hu.1.le, hu.2⟩ hu.1.ne')
      -- but the lift at the ends joins them off this one
      obtain ⟨z₀, hz₀⟩ := hmem s hs
      obtain ⟨z₁, hz₁⟩ := hlevel hs hst'
      have hcont : Continuous fun z => φ r hr (κ s hs (middle, z)) - 1 / 2 := by fun_prop
      have hnz : ∀ z, φ r hr (κ s hs (middle, z)) - 1 / 2 ≠ 0 := fun z e' =>
        hne s ⟨le_rfl, hst.le⟩ hrI.1.ne (by rw [hone hs hr z (sub_eq_zero.1 e'), sub_self])
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      rw [← hz₀, ← hz₁] at hch
      obtain ⟨z, -, hz⟩ : (0 : ℝ) ∈ (fun z => φ r hr (κ s hs (middle, z)) - 1 / 2) '' univ := by
        refine (isPreconnected_univ.image _ hcont.continuousOn).ordConnected.uIcc_subset
          (mem_image_of_mem _ (mem_univ z₀)) (mem_image_of_mem _ (mem_univ z₁)) ?_
        rcases mul_neg_iff.1 hch with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mem_uIcc.2 (.inr ⟨h2.le, h1.le⟩)
        · exact mem_uIcc.2 (.inl ⟨h1.le, h2.le⟩)
      exact hnz z hz
    -- no visit between: the arc is homotopic into the disc
    push Not at hex'
    obtain ⟨z₀, hz₀⟩ := hmem s hs
    obtain ⟨z₁, hz₁⟩ := hlevel hs hst'
    have hball : IsPathConnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).isPathConnected ⟨0, by simp⟩
    have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 hball
    let δ := PathConnectedSpace.somePath z₀ z₁
    let γE : Path (Ã s) (Ã t) :=
      (δ.map ((κ s hs).continuous.comp (Continuous.prodMk_right middle))).cast hz₀.symm hz₁.symm
    refine ⟨s, t, (γE.map hp.continuous).cast (hÃ s).symm (hÃ t).symm, hst, hts, hs, hvisit hs hst',
      fun u hu hu' => hex' u ⟨hu, hu'⟩, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨δ u, (hκ s hs _).symm⟩
    · have := ((SimplyConnectedSpace.paths_homotopic (arcPath Ã s t) γE).map
        ⟨p, hp.continuous⟩).pathCast (hÃ s).symm (hÃ t).symm
      convert this using 1
      exact Path.ext (funext fun u => (hÃ _).symm)

end IsHandlePieces

end BordismPresentation.Handle
