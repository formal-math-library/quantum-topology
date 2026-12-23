/-
Periodic domains as functions that split locally along the two families of circles.
-/
import Canon.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Periodic domains split locally

On a surface `X` with closed sets `A`, `B` that cross transversally, a function `φ` is a periodic
domain exactly when, near every point, it is the sum of a function continuous off `A` and a
function continuous off `B` (`IsSplit`).  This form has no charts in it, so it pulls back along
continuous maps.

## Main results

* `FloerAnalysis.isSplit_of_isPeriodicDomain`: a periodic domain splits locally.
* `FloerAnalysis.sum_cornerSet_eq_zero_of_isSplit`: a split function satisfies the corner
  condition.
* `FloerAnalysis.IsSplit.comp`: split functions pull back along continuous maps.
-/

open Set Topology Metric Filter

namespace FloerAnalysis

open Manifold3 HeegaardFloer

variable {X : Type*} [TopologicalSpace X]

/-- Near every point, `φ` is the sum of a function continuous off `A` and a function continuous
off `B`. -/
def IsSplit (A B : Set X) (φ : X → ℤ) : Prop :=
  ∀ p, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ f g : X → ℤ, ContinuousOn f (U \ A) ∧ ContinuousOn g (U \ B) ∧
    ∀ x ∈ U \ (A ∪ B), φ x = f x + g x

/-- A crossing chart on the whole surface as a chart of the surface. -/
theorem exists_chart_of_isCrossingChart_univ {A B : Set X} {p : X}
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c) :
    ∃ e : OpenPartialHomeomorph X ℂ, e.target = ball 0 1 ∧ e.symm 0 = p ∧
      (∀ z ∈ ball (0 : ℂ) 1, (e.symm z ∈ A ↔ z.im = 0) ∧ (e.symm z ∈ B ↔ z.re = 0)) ∧
      ∀ j, cornerSet c j = e.symm '' sector j := by
  refine ⟨(Homeomorph.Set.univ X).symm.toOpenPartialHomeomorph.trans c, ?_, hc.2.1, hc.2.2,
    fun j => rfl⟩
  simp [hc.1]

/-- The alternating sum over the four quarters, written out. -/
theorem sum_neg_one_pow_val_mul (g : ZMod 4 → ℤ) :
    ∑ j : ZMod 4, (-1) ^ j.val * g j = g 0 - g 1 + g 2 - g 3 := by
  rw [show (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
    show (3 : ZMod 4).val = 3 from rfl, ZMod.val_zero]
  ring

/-- A continuous integer valued function takes one value on a preconnected set. -/
theorem eq_of_continuousOn_of_isPreconnected {f : X → ℤ} {s t : Set X} (hf : ContinuousOn f s)
    (ht : IsPreconnected t) (hts : t ⊆ s) {x y : X} (hx : x ∈ t) (hy : y ∈ t) : f x = f y :=
  ht.constant (hf.mono hts) hx hy

/-- A choice between two constants by the sign of a continuous function is continuous where the
function is nonzero. -/
theorem continuousOn_ite_pos {h : X → ℝ} {s : Set X} (hh : ContinuousOn h s)
    (hne : ∀ x ∈ s, h x ≠ 0) (u v : ℤ) :
    ContinuousOn (fun x => if 0 < h x then u else v) s := by
  intro x hx
  rcases (hne x hx).lt_or_gt with hlt | hgt
  · refine (continuousWithinAt_const (b := v)).congr_of_eventuallyEq ?_ (if_neg hlt.asymm)
    filter_upwards [(hh x hx).eventually (eventually_lt_nhds hlt)] with y hy
    exact if_neg hy.asymm
  · refine (continuousWithinAt_const (b := u)).congr_of_eventuallyEq ?_ (if_pos hgt)
    filter_upwards [(hh x hx).eventually (eventually_gt_nhds hgt)] with y hy
    exact if_pos hy

/-- A function constant on the components of an open set of a locally connected space is
continuous there. -/
theorem continuousOn_of_forall_connectedComponentIn [LocallyConnectedSpace X] {φ : X → ℤ}
    {O : Set X} (hO : IsOpen O)
    (h : ∀ x ∈ O, ∀ y ∈ connectedComponentIn O x, φ y = φ x) : ContinuousOn φ O := by
  intro x hx
  refine (continuousWithinAt_const (b := φ x)).congr_of_eventuallyEq ?_ rfl
  exact eventuallyEq_of_mem
    (mem_nhdsWithin_of_mem_nhds
      (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx))) (h x hx)

/-- A function constant on the regions of two closed sets splits locally as soon as, at every
crossing, its alternating sum over the quarters of one crossing chart vanishes. -/
theorem isSplit_of_forall_exists [LocallyConnectedSpace X] {A B : Set X} {φ : X → ℤ}
    (hA : IsClosed A) (hB : IsClosed B)
    (hconst : ∀ x ∈ univ \ (A ∪ B), ∀ y ∈ connectedComponentIn (univ \ (A ∪ B)) x, φ y = φ x)
    (hcorner : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c ∧ ∀ q : ZMod 4 → X,
      (∀ j, q j ∈ cornerSet c j) → ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0) :
    IsSplit A B φ := by
  have hO : IsOpen (A ∪ B)ᶜ := (hA.union hB).isOpen_compl
  have hcont : ContinuousOn φ (A ∪ B)ᶜ := by
    refine continuousOn_of_forall_connectedComponentIn hO fun x hx y hy => ?_
    exact hconst x ⟨mem_univ x, hx⟩ y (by rwa [← compl_eq_univ_sdiff])
  intro p
  by_cases hpA : p ∈ A
  · by_cases hpB : p ∈ B
    · obtain ⟨c, hc, hsum⟩ := hcorner p ⟨hpA, hpB⟩
      obtain ⟨e, het, he0, heAB, hcs⟩ := exists_chart_of_isCrossingChart_univ hc
      choose z hz using sector_nonempty
      have hsum := hsum (fun j => e.symm (z j)) fun j => hcs j ▸ mem_image_of_mem _ (hz j)
      have hval : ∀ j, ∀ x ∈ sector j, φ (e.symm x) = φ (e.symm (z j)) := by
        intro j x hx
        have hpre := hc.isPreconnected_cornerSet j
        have hsub : cornerSet c j ⊆ (A ∪ B)ᶜ := fun y hy => (hc.cornerSet_subset j hy).2
        rw [hcs] at hpre hsub
        exact eq_of_continuousOn_of_isPreconnected hcont hpre hsub (mem_image_of_mem _ hx)
          (mem_image_of_mem _ (hz j))
      set v : ZMod 4 → ℤ := fun j => φ (e.symm (z j)) with hv
      have hsum' : v 0 - v 1 + v 2 - v 3 = 0 := (sum_neg_one_pow_val_mul v).symm.trans hsum
      refine ⟨e.source, e.open_source, ?_,
        fun x => if 0 < (e x).im then v 1 else v 2,
        fun x => if 0 < (e x).re then v 0 - v 1 else 0, ?_, ?_, ?_⟩
      · exact he0 ▸ e.map_target (by simp [het])
      · refine continuousOn_ite_pos
          (Complex.continuous_im.comp_continuousOn (e.continuousOn.mono sdiff_subset)) ?_ _ _
        intro x hx h0
        have := ((heAB (e x) (het ▸ e.map_source hx.1)).1).2 h0
        rw [e.left_inv hx.1] at this
        exact hx.2 this
      · refine continuousOn_ite_pos
          (Complex.continuous_re.comp_continuousOn (e.continuousOn.mono sdiff_subset)) ?_ _ _
        intro x hx h0
        have := ((heAB (e x) (het ▸ e.map_source hx.1)).2).2 h0
        rw [e.left_inv hx.1] at this
        exact hx.2 this
      · rintro x ⟨hxU, hxAB⟩
        have hb : e x ∈ ball (0 : ℂ) 1 := het ▸ e.map_source hxU
        have hAB := heAB (e x) hb
        rw [e.left_inv hxU] at hAB
        obtain ⟨j, hj⟩ := exists_mem_sector (by simpa using hb)
          (fun h0 => hxAB (Or.inr (hAB.2.2 h0))) (fun h0 => hxAB (Or.inl (hAB.1.2 h0)))
        have hφx := hval j (e x) hj
        rw [e.left_inv hxU] at hφx
        rw [hφx]
        change v j = _
        rcases quarter_cases j with rfl | rfl | rfl | rfl
        · obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff 0 _).1 hj
          simp at h1 h2
          simp [h1, h2]
        · obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff 1 _).1 hj
          rw [show (1 : ZMod 4).val = 1 from rfl] at h1 h2
          simp at h1 h2
          simp [h2, h1.asymm]
        · obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff 2 _).1 hj
          rw [show (2 : ZMod 4).val = 2 from rfl] at h1 h2
          simp at h1 h2
          simp [h2.asymm, h1.asymm]
        · obtain ⟨-, h1, h2⟩ := (Manifold3.mem_sector_iff 3 _).1 hj
          rw [show (3 : ZMod 4).val = 3 from rfl] at h1 h2
          norm_num at h1 h2
          simp [h2.asymm, h1]
          linarith
    · exact ⟨Bᶜ, hB.isOpen_compl, hpB, φ, 0, hcont.mono fun x hx => by
        simp only [mem_compl_iff, mem_union, not_or]; exact ⟨hx.2, hx.1⟩,
        continuousOn_const, fun x _ => by simp⟩
  · exact ⟨Aᶜ, hA.isOpen_compl, hpA, 0, φ, continuousOn_const, hcont.mono fun x hx => by
        simp only [mem_compl_iff, mem_union, not_or]; exact ⟨hx.1, hx.2⟩, fun x _ => by simp⟩

/-- A periodic domain of two closed sets crossing transversally splits locally. -/
theorem isSplit_of_isPeriodicDomain [LocallyConnectedSpace X] {A B b : Set X} {φ : X → ℤ}
    (hA : IsClosed A) (hB : IsClosed B)
    (hcross : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c)
    (hφ : IsPeriodicDomain univ A B b φ) : IsSplit A B φ :=
  isSplit_of_forall_exists hA hB hφ.1 fun p hp =>
    (hcross p hp).imp fun c hc => ⟨hc, hφ.2.2 p hp c hc⟩

/-- A split function is constant near each point off both sets. -/
theorem IsSplit.continuousOn {A B : Set X} {φ : X → ℤ} (h : IsSplit A B φ) :
    ContinuousOn φ (A ∪ B)ᶜ := by
  intro x hx
  obtain ⟨U, hU, hxU, f, g, hf, hg, hfg⟩ := h x
  have hxA : x ∉ A := fun h => hx (Or.inl h)
  have hxB : x ∉ B := fun h => hx (Or.inr h)
  have h1 : ContinuousWithinAt f (U \ (A ∪ B)) x :=
    (hf x ⟨hxU, hxA⟩).mono fun y hy => ⟨hy.1, fun h => hy.2 (Or.inl h)⟩
  have h2 : ContinuousWithinAt g (U \ (A ∪ B)) x :=
    (hg x ⟨hxU, hxB⟩).mono fun y hy => ⟨hy.1, fun h => hy.2 (Or.inr h)⟩
  refine ((h1.add h2).congr hfg (hfg x ⟨hxU, hx⟩)).mono_of_mem_nhdsWithin ?_
  rw [sdiff_eq, inter_comm]
  exact inter_mem_nhdsWithin _ (hU.mem_nhds hxU)

/-- A split function satisfies the corner condition at every crossing. -/
theorem sum_cornerSet_eq_zero_of_isSplit {A B : Set X} {p : X} {φ : X → ℤ} (h : IsSplit A B φ)
    {c : OpenPartialHomeomorph (univ : Set X) ℂ} (hc : IsCrossingChart univ A B p c)
    {q : ZMod 4 → X} (hq : ∀ j, q j ∈ cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = 0 := by
  obtain ⟨e, het, he0, heAB, hcs⟩ := exists_chart_of_isCrossingChart_univ hc
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := h p
  have h0 : (0 : ℂ) ∈ e.target := by simp [het]
  have hV : e.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    (e.continuousAt_symm h0).preimage_mem_nhds (hU.mem_nhds (he0 ▸ hpU))
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (ball_mem_nhds (0 : ℂ) one_pos))
  choose z hz hzr using fun j => exists_mem_sector_inter_ball j hr
  have hqz : ∀ j, φ (q j) = f (e.symm (z j)) + g (e.symm (z j)) := by
    intro j
    have hsub : cornerSet c j ⊆ (A ∪ B)ᶜ := fun y hy => (hc.cornerSet_subset j hy).2
    have hzc : e.symm (z j) ∈ cornerSet c j := hcs j ▸ mem_image_of_mem _ (hz j)
    rw [eq_of_continuousOn_of_isPreconnected h.continuousOn (hc.isPreconnected_cornerSet j) hsub
      (hq j) hzc]
    exact hfg _ ⟨(hrV (hzr j)).1, hsub hzc⟩
  have key : ∀ (S : Set X) (k : X → ℤ) (π : ℂ →L[ℝ] ℝ), ContinuousOn k (U \ S) →
      (∀ w ∈ ball (0 : ℂ) 1, e.symm w ∈ S → π w = 0) →
      ∀ i j, 0 < π (z i) * π (z j) → k (e.symm (z i)) = k (e.symm (z j)) := by
    intro S k π hk hS i j hij
    set D := ball (0 : ℂ) r ∩ {w | 0 < π w * π (z i)} with hD
    have hconv : Convex ℝ D := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun w => π w * π (z i))
        ⟨fun a b => by simp [add_mul], fun a b => by rw [π.map_smul, smul_mul_assoc, smul_eq_mul]⟩ 0)
    have hi0 : π (z i) ≠ 0 := fun h0 => by simp [h0] at hij
    refine eq_of_continuousOn_of_isPreconnected hk
      (hconv.isPreconnected.image e.symm (e.symm.continuousOn.mono ?_)) ?_
      (mem_image_of_mem _ ⟨hzr i, mul_self_pos.2 hi0⟩)
      (mem_image_of_mem _ ⟨hzr j, by simpa [mul_comm] using hij⟩)
    · intro w hw
      rw [e.symm_source, het]
      exact (hrV hw.1).2
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨(hrV hw.1).1, fun hwS => ?_⟩
      have := hw.2
      simp [hS w (hrV hw.1).2 hwS] at this
  have s := fun j => (Manifold3.mem_sector_iff j (z j)).1 (hz j)
  obtain ⟨-, a0, b0⟩ := s 0
  obtain ⟨-, a1, b1⟩ := s 1
  obtain ⟨-, a2, b2⟩ := s 2
  obtain ⟨-, a3, b3⟩ := s 3
  rw [show (0 : ZMod 4).val = 0 from rfl] at a0 b0
  rw [show (1 : ZMod 4).val = 1 from rfl] at a1 b1
  rw [show (2 : ZMod 4).val = 2 from rfl] at a2 b2
  rw [show (3 : ZMod 4).val = 3 from rfl] at a3 b3
  norm_num at a0 b0 a1 b1 a2 b2 a3 b3
  have hre := key B g Complex.reCLM hg fun w hw hwB => (heAB w hw).2.1 hwB
  have him := key A f Complex.imCLM hf fun w hw hwA => (heAB w hw).1.1 hwA
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  have e1 := him 0 1 (mul_pos b0 b1)
  have e2 := him 2 3 (by nlinarith)
  have e3 := hre 1 2 (by nlinarith)
  have e4 := hre 0 3 (mul_pos a0 a3)
  rw [sum_neg_one_pow_val_mul, hqz 0, hqz 1, hqz 2, hqz 3]
  linarith

/-- A split function that vanishes at the points of `b` is a periodic domain. -/
theorem isPeriodicDomain_of_isSplit {A B b : Set X} {φ : X → ℤ} (h : IsSplit A B φ)
    (hb : ∀ y ∈ b, φ y = 0) : IsPeriodicDomain univ A B b φ := by
  refine ⟨fun x hx y hy => ?_, hb, fun p _ c hc q hq => sum_cornerSet_eq_zero_of_isSplit h hc hq⟩
  exact eq_of_continuousOn_of_isPreconnected h.continuousOn isPreconnected_connectedComponentIn
    (fun z hz => (connectedComponentIn_subset _ _ hz).2) hy (mem_connectedComponentIn hx)

/-- Split functions pull back along continuous maps. -/
theorem IsSplit.comp {Y : Type*} [TopologicalSpace Y] {A B : Set X} {φ : X → ℤ}
    (h : IsSplit A B φ) {π : Y → X} (hπ : Continuous π) :
    IsSplit (π ⁻¹' A) (π ⁻¹' B) (φ ∘ π) := fun p => by
  obtain ⟨U, hU, hpU, f, g, hf, hg, hfg⟩ := h (π p)
  exact ⟨π ⁻¹' U, hU.preimage hπ, hpU, f ∘ π, g ∘ π, hf.comp hπ.continuousOn fun x hx => hx,
    hg.comp hπ.continuousOn fun x hx => hx, fun x hx => hfg (π x) hx⟩

end FloerAnalysis
