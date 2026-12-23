/-
The dual complex of a two-sided surface.
-/
import Canon.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.BicollarNhd
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Regular

/-!
# The dual complex of a two-sided surface

Hara and Kitayama (p. 10) cut a compact 3-manifold `M` along a surface by means of bicollar
neighbourhoods `h (S × [-1, 1])` of its components `S`.  The levels `h (S × {t})` with
`-1 < t < 1` and the components of the rest of `M` form a partition of `M`, and collapsing each of
its members to a point gives a complex with one edge for every `S` and one vertex for every
component of the rest.

`Manifold3.IsTwoSided S` asks for such a bicollar neighbourhood.  For a connected `S` it is shown
here to do its work: the collapsed space is a circle, one edge with both ends at one vertex, if
`S` does not separate `M`, and a segment, one edge with two ends, if it does.

## Main results

* `Checks.TwoSidedDual.exists_homeomorph`
-/

open Set Topology

namespace Checks.TwoSidedDual

open Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- The open bicollar neighbourhood `h (S × (-1, 1))`. -/
def openPart (h : S × Icc (-1 : ℝ) 1 → M) : Set M :=
  h '' {p | (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1}

/-- The points `x` and `y` lie in the same member of the partition: in one level `h (S × {t})`
with `-1 < t < 1`, or in one component of the complement of the open bicollar neighbourhood. -/
def SamePart (h : S × Icc (-1 : ℝ) 1 → M) (x y : M) : Prop :=
  (∃ t : Icc (-1 : ℝ) 1, (t : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ x ∈ h '' {p | p.2 = t} ∧
      y ∈ h '' {p | p.2 = t}) ∨
    ∃ z, x ∈ connectedComponentIn (openPart h)ᶜ z ∧ y ∈ connectedComponentIn (openPart h)ᶜ z

/-- The upper end of `[-1, 1]`. -/
def upper : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩

/-- The lower end of `[-1, 1]`. -/
def lower : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩

/-- A point of `[-1, 1]` that is not in `(-1, 1)` is one of the two ends. -/
theorem eq_upper_or_eq_lower {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ∉ Ioo (-1 : ℝ) 1) :
    t = upper ∨ t = lower := by
  by_cases h : (t : ℝ) < 1
  · exact Or.inr (Subtype.ext (le_antisymm (not_lt.1 fun h' => ht ⟨h', h⟩) t.2.1))
  · exact Or.inl (Subtype.ext (le_antisymm t.2.2 (not_lt.1 h)))

/-- A map of `M` to a Hausdorff space with the members of the partition as fibres identifies the
collapsed space with its image. -/
theorem exists_homeomorph_of_map [CompactSpace M] {h : S × Icc (-1 : ℝ) 1 → M} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (f : C(M, Y)) (hf : Function.Surjective f)
    (hs : ∀ x y, f x = f y ↔ SamePart h x y) :
    ∃ φ : Quot (SamePart h) ≃ₜ Y, ∀ x, φ (Quot.mk _ x) = f x := by
  let F : Quot (SamePart h) → Y := Quot.lift f fun x y hxy => (hs x y).2 hxy
  have hF : Function.Bijective F :=
    ⟨fun a b => Quot.induction_on₂ a b fun x y hxy => Quot.sound ((hs x y).1 hxy),
      fun y => (hf y).elim fun x hx => ⟨Quot.mk _ x, hx⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
    (continuous_quot_lift _ f.continuous), fun x => rfl⟩

section Bicollar

variable {h : S × Icc (-1 : ℝ) 1 → M} (hh : IsClosedEmbedding h) (hU : IsOpen (openPart h))

include hh

/-- A point of the bicollar lies in the open part exactly when its level does. -/
theorem mem_openPart_iff (p : S × Icc (-1 : ℝ) 1) :
    h p ∈ openPart h ↔ (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
  hh.injective.mem_set_image

/-- Off the middle level a bicollar of `S` misses `S`. -/
theorem notMem_of_ne_zero (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x)
    (x : S) {t : Icc (-1 : ℝ) 1} (ht : (t : ℝ) ≠ 0) : h (x, t) ∉ S := fun hx => ht <|
  (congrArg (fun p => (p.2 : ℝ)) (hh.injective (h0 ⟨_, hx⟩ ⟨0, by norm_num⟩ rfl))).symm

include hU

/-- Maps of the closed bicollar neighbourhood and of the complement of the open one that agree on
the two end levels fit together to a map of `M`. -/
theorem exists_glue {Y : Type*} [TopologicalSpace Y] {a : S × Icc (-1 : ℝ) 1 → Y}
    (ha : Continuous a) {b : M → Y} (hb : ContinuousOn b (openPart h)ᶜ)
    (hab : ∀ p : S × Icc (-1 : ℝ) 1, (p.2 : ℝ) ∉ Ioo (-1 : ℝ) 1 → a p = b (h p)) :
    ∃ f : C(M, Y), (∀ p, f (h p) = a p) ∧ ∀ y ∉ openPart h, f y = b y := by
  have hfa : ∀ p, Function.extend h a b (h p) = a p := hh.injective.extend_apply a b
  have hfb : ∀ y ∉ openPart h, Function.extend h a b y = b y := by
    intro y hy
    by_cases hyr : ∃ p, h p = y
    · obtain ⟨p, rfl⟩ := hyr
      rw [hfa]
      exact hab p fun hp => hy ((mem_openPart_iff hh p).2 hp)
    · exact Function.extend_apply' a b y hyr
  refine ⟨⟨Function.extend h a b, continuous_iff_isClosed.2 fun C hC => ?_⟩, hfa, hfb⟩
  have : Function.extend h a b ⁻¹' C = h '' (a ⁻¹' C) ∪ (openPart h)ᶜ ∩ b ⁻¹' C := by
    ext y
    constructor
    · intro hy
      by_cases hyU : y ∈ openPart h
      · obtain ⟨p, -, rfl⟩ := hyU
        exact Or.inl ⟨p, by rwa [mem_preimage, hfa] at hy, rfl⟩
      · exact Or.inr ⟨hyU, by rwa [mem_preimage, hfb y hyU] at hy⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨hyU, hy⟩)
      · rwa [mem_preimage, hfa]
      · rwa [mem_preimage, hfb y hyU]
  rw [this]
  exact (hh.isClosedMap _ (hC.preimage ha)).union
    (hb.preimage_isClosed_of_isClosed hU.isClosed_compl hC)

/-- Off the open bicollar neighbourhood every point of a compact connected space lies in the
component of one of the two end levels. -/
theorem mem_component [T2Space M] [CompactSpace M] [PreconnectedSpace M] (hS : IsConnected S)
    (s : S) {x : M} (hx : x ∉ openPart h) :
    x ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper)) ∨
      x ∈ connectedComponentIn (openPart h)ᶜ (h (s, lower)) := by
  have hN : IsClosed (openPart h)ᶜ := hU.isClosed_compl
  have : CompactSpace ↥(openPart h)ᶜ := isCompact_iff_compactSpace.1 hN.isCompact
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  -- an end level misses a clopen subset of the complement
  have key : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ∉ Ioo (-1 : ℝ) 1 →
      x ∉ connectedComponentIn (openPart h)ᶜ (h (s, t)) →
      ∃ W : Set ↥(openPart h)ᶜ, IsClopen W ∧ (⟨x, hx⟩ : ↥(openPart h)ᶜ) ∉ W ∧
        ∀ (r : S) (hr : h (r, t) ∉ openPart h), (⟨h (r, t), hr⟩ : ↥(openPart h)ᶜ) ∈ W := by
    intro t ht hxt
    have hmem : ∀ r : S, h (r, t) ∉ openPart h := fun r hr => ht ((mem_openPart_iff hh _).1 hr)
    rw [connectedComponentIn_eq_image (hmem s)] at hxt
    have hxt' : (⟨x, hx⟩ : ↥(openPart h)ᶜ) ∉
        connectedComponent (⟨h (s, t), hmem s⟩ : ↥(openPart h)ᶜ) :=
      fun hc => hxt ⟨_, hc, rfl⟩
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hxt'
    push Not at hxt'
    obtain ⟨⟨W, hW, hsW⟩, hxW⟩ := hxt'
    refine ⟨W, hW, hxW, fun r hr => ?_⟩
    have hc : Continuous fun r : S => (⟨h (r, t), hmem r⟩ : ↥(openPart h)ᶜ) :=
      (hh.continuous.comp (Continuous.prodMk_left t)).subtype_mk _
    have := (hW.preimage hc).eq_univ ⟨s, hsW⟩
    exact this.symm.subset (mem_univ r)
  by_contra hcon
  push Not at hcon
  obtain ⟨W₁, hW₁, hx₁, h₁⟩ := key upper (by simp [upper]) hcon.1
  obtain ⟨W₂, hW₂, hx₂, h₂⟩ := key lower (by simp [lower]) hcon.2
  have hZ : IsClopen (W₁ ∪ W₂)ᶜ := (hW₁.union hW₂).compl
  obtain ⟨O, hO, hOZ⟩ := isOpen_induced_iff.1 hZ.isOpen
  have hmem : ∀ y (hy : y ∉ openPart h), (⟨y, hy⟩ : ↥(openPart h)ᶜ) ∈ (W₁ ∪ W₂)ᶜ ↔ y ∈ O :=
    fun y hy => by rw [← hOZ]; rfl
  have heq : Subtype.val '' (W₁ ∪ W₂)ᶜ = O ∩ (range h)ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, hyZ, rfl⟩
      refine ⟨(hmem y hy).1 hyZ, ?_⟩
      rintro ⟨p, rfl⟩
      rcases eq_upper_or_eq_lower fun hp => hy ((mem_openPart_iff hh p).2 hp) with hp | hp
      · obtain ⟨r, t⟩ := p
        obtain rfl : t = upper := hp
        exact hyZ (Or.inl (h₁ r hy))
      · obtain ⟨r, t⟩ := p
        obtain rfl : t = lower := hp
        exact hyZ (Or.inr (h₂ r hy))
    · rintro ⟨hyO, hyr⟩
      have hy : y ∉ openPart h := fun hy => hyr (image_subset_range _ _ hy)
      exact ⟨⟨y, hy⟩, (hmem y hy).2 hyO, rfl⟩
  have hclopen : IsClopen (Subtype.val '' (W₁ ∪ W₂)ᶜ : Set M) :=
    ⟨hN.isClosedEmbedding_subtypeVal.isClosedMap _ hZ.isClosed,
      heq ▸ hO.inter hh.isClosed_range.isOpen_compl⟩
  have huniv := hclopen.eq_univ ⟨x, ⟨x, hx⟩, fun hc => hc.elim hx₁ hx₂, rfl⟩
  have : h (s, upper) ∈ O ∩ (range h)ᶜ := heq ▸ huniv ▸ mem_univ _
  exact this.2 (mem_range_self _)

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] (hS : IsConnected S) (s : S)

include hS

/-- If the two end levels lie in one component of the complement of the open bicollar
neighbourhood, the levels wrap once around a circle. -/
theorem exists_homeomorph_circle
    (hc : h (s, lower) ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper))) :
    ∃ φ : Quot (SamePart h) ≃ₜ Circle,
      ∀ p : S × Icc (-1 : ℝ) 1, φ (Quot.mk _ (h p)) = Circle.exp (Real.pi * p.2) := by
  have hpi := Real.pi_pos
  have hN : ∀ x ∉ openPart h, x ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper)) := by
    intro x hx
    rcases mem_component hh hU hS s hx with h' | h'
    · exact h'
    · rwa [connectedComponentIn_eq hc]
  have hexp : Circle.exp (-Real.pi) = Circle.exp Real.pi := by
    rw [Circle.exp_eq_exp]
    exact ⟨-1, by push_cast; ring⟩
  obtain ⟨f, hfa, hfb⟩ := exists_glue hh hU
    (a := fun p => Circle.exp (Real.pi * p.2)) (by fun_prop)
    (b := fun _ => Circle.exp Real.pi) continuousOn_const fun p hp => by
      rcases eq_upper_or_eq_lower hp with h' | h' <;> rw [h']
      · simp [upper]
      · simp [lower, hexp]
  have harg : ∀ {t : Icc (-1 : ℝ) 1}, (t : ℝ) ∈ Ioo (-1 : ℝ) 1 →
      Complex.arg (Circle.exp (Real.pi * t)) = Real.pi * t := fun ht =>
    Circle.arg_exp (by nlinarith [ht.1]) (by nlinarith [ht.2])
  have hne : ∀ {t : Icc (-1 : ℝ) 1}, (t : ℝ) ∈ Ioo (-1 : ℝ) 1 →
      Circle.exp (Real.pi * t) ≠ Circle.exp Real.pi := by
    intro t ht he
    have h1 := harg ht
    rw [he, Circle.arg_exp (by linarith) le_rfl] at h1
    nlinarith [ht.2]
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_map (h := h) f (fun u => by
    have h1 := Complex.neg_pi_lt_arg (u : ℂ)
    have h2 := Complex.arg_le_pi (u : ℂ)
    refine ⟨h (s, ⟨Complex.arg u / Real.pi, ?_, ?_⟩), ?_⟩
    · rw [le_div_iff₀ hpi]
      linarith
    · rwa [div_le_one hpi]
    · rw [hfa]
      simp only
      rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]) fun x y => by
    constructor
    · intro hxy
      by_cases hx : x ∈ openPart h <;> by_cases hy : y ∈ openPart h
      · obtain ⟨p, hp, rfl⟩ := hx
        obtain ⟨q, hq, rfl⟩ := hy
        rw [hfa, hfa] at hxy
        have : p.2 = q.2 := by
          have h1 := harg hp
          rw [hxy, harg hq] at h1
          exact Subtype.ext (mul_left_cancel₀ hpi.ne' h1.symm)
        exact Or.inl ⟨p.2, hp, ⟨p, rfl, rfl⟩, q, this.symm, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := hx
        rw [hfa, hfb y hy] at hxy
        exact absurd hxy (hne hp)
      · obtain ⟨q, hq, rfl⟩ := hy
        rw [hfa, hfb x hx] at hxy
        exact absurd hxy.symm (hne hq)
      · exact Or.inr ⟨_, hN x hx, hN y hy⟩
    · rintro (⟨t, -, ⟨p, hp, rfl⟩, q, hq, rfl⟩ | ⟨z, hx, hy⟩)
      · rw [hfa, hfa, show p.2 = t from hp, show q.2 = t from hq]
      · rw [hfb x (connectedComponentIn_subset _ _ hx), hfb y (connectedComponentIn_subset _ _ hy)]
  exact ⟨φ, fun p => (hφ _).trans (hfa p)⟩

/-- If the two end levels lie in different components of the complement of the open bicollar
neighbourhood, the level extends to a function on `M` that is constant on these components. -/
theorem exists_height
    (hc : h (s, lower) ∉ connectedComponentIn (openPart h)ᶜ (h (s, upper))) :
    ∃ f : C(M, Icc (-1 : ℝ) 1), (∀ p, f (h p) = p.2) ∧ ∀ x y, f x = f y ↔ SamePart h x y := by
  classical
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  have hmem : ∀ (r : S) {t : Icc (-1 : ℝ) 1}, (t : ℝ) ∉ Ioo (-1 : ℝ) 1 → h (r, t) ∉ openPart h :=
    fun r t ht hr => ht ((mem_openPart_iff hh _).1 hr)
  have hu : (upper : ℝ) ∉ Ioo (-1 : ℝ) 1 := by simp [upper]
  have hl : (lower : ℝ) ∉ Ioo (-1 : ℝ) 1 := by simp [lower]
  have hlevel : ∀ {t : Icc (-1 : ℝ) 1}, (t : ℝ) ∉ Ioo (-1 : ℝ) 1 → ∀ r : S,
      h (r, t) ∈ connectedComponentIn (openPart h)ᶜ (h (s, t)) := by
    intro t ht r
    have hp : IsPreconnected (range fun r : S => h (r, t)) :=
      isPreconnected_range (hh.continuous.comp (Continuous.prodMk_left t))
    exact hp.subset_connectedComponentIn ⟨s, rfl⟩ (by rintro _ ⟨r, rfl⟩; exact hmem r ht) ⟨r, rfl⟩
  have hclosed : ∀ {x}, x ∉ openPart h → IsClosed (connectedComponentIn (openPart h)ᶜ x) :=
    fun {x} hx => isClosed_of_closure_subset
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (closure_minimal (connectedComponentIn_subset _ _) hU.isClosed_compl))
  have hdisj : ∀ y ∈ connectedComponentIn (openPart h)ᶜ (h (s, lower)),
      y ∉ connectedComponentIn (openPart h)ᶜ (h (s, upper)) := fun y hy hy' => hc <| by
    rw [connectedComponentIn_eq hy', ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn (hmem s hl)
  let b : M → Icc (-1 : ℝ) 1 := fun y =>
    if y ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper)) then upper else lower
  have hb : ContinuousOn b (openPart h)ᶜ := by
    refine ContinuousOn.mono (ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := upper)).congr fun y hy => if_pos hy)
      ((continuousOn_const (c := lower)).congr fun y hy => if_neg (hdisj y hy))
      (hclosed (hmem s hu)) (hclosed (hmem s hl))) fun x hx => mem_component hh hU hS s hx
  obtain ⟨f, hfa, hfb⟩ := exists_glue hh hU continuous_snd hb fun p hp => by
    obtain ⟨r, t⟩ := p
    rcases eq_upper_or_eq_lower hp with h' | h' <;> obtain rfl : t = _ := h'
    · exact (if_pos (hlevel hu r)).symm
    · exact (if_neg (hdisj _ (hlevel hl r))).symm
  have hbm : ∀ y, (b y : ℝ) ∉ Ioo (-1 : ℝ) 1 := fun y => by
    rcases em (y ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper))) with hy | hy
    · rwa [show b y = upper from if_pos hy]
    · rwa [show b y = lower from if_neg hy]
  refine ⟨f, hfa, fun x y => ⟨fun hxy => ?_, ?_⟩⟩
  · by_cases hx : x ∈ openPart h <;> by_cases hy : y ∈ openPart h
    · obtain ⟨p, hp, rfl⟩ := hx
      obtain ⟨q, hq, rfl⟩ := hy
      rw [hfa, hfa] at hxy
      exact Or.inl ⟨p.2, hp, ⟨p, rfl, rfl⟩, q, hxy.symm, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [hfa, hfb y hy] at hxy
      exact absurd (hxy ▸ hp) (hbm y)
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [hfa, hfb x hx] at hxy
      exact absurd (hxy.symm ▸ hq) (hbm x)
    · rw [hfb x hx, hfb y hy] at hxy
      have hne : upper ≠ lower := fun he => by
        have := congrArg Subtype.val he
        norm_num [upper, lower] at this
      rcases mem_component hh hU hS s hx with hx' | hx' <;>
        rcases mem_component hh hU hS s hy with hy' | hy'
      · exact Or.inr ⟨_, hx', hy'⟩
      · exact absurd (((if_pos hx').symm.trans hxy).trans (if_neg (hdisj y hy'))) hne
      · exact absurd (((if_pos hy').symm.trans hxy.symm).trans (if_neg (hdisj x hx'))) hne
      · exact Or.inr ⟨_, hx', hy'⟩
  · rintro (⟨t, -, ⟨p, hp, rfl⟩, q, hq, rfl⟩ | ⟨z, hx, hy⟩)
    · rw [hfa, hfa, show p.2 = t from hp, show q.2 = t from hq]
    · rw [hfb x (connectedComponentIn_subset _ _ hx), hfb y (connectedComponentIn_subset _ _ hy)]
      have hiff : x ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper)) ↔
          y ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper)) := by
        constructor <;> intro hm <;> rw [connectedComponentIn_eq hm]
        · rwa [← connectedComponentIn_eq hx]
        · rwa [← connectedComponentIn_eq hy]
      exact if_congr hiff rfl rfl

/-- The complement of `S` is connected as soon as the two end levels of the bicollar lie in one
component of the complement of the open bicollar neighbourhood. -/
theorem isPreconnected_compl (h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x)
    (hc : h (s, lower) ∈ connectedComponentIn (openPart h)ᶜ (h (s, upper))) :
    IsPreconnected Sᶜ := by
  have hSU : S ⊆ openPart h := fun x hx =>
    ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩), by norm_num, h0 ⟨x, hx⟩ _ rfl⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioc
  have : PreconnectedSpace (Ico (-1 : ℝ) 0) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
  -- the two halves of the bicollar off `S`
  let a : S × Ioc (0 : ℝ) 1 → M := fun q => h (q.1, ⟨q.2, by linarith [q.2.2.1], q.2.2.2⟩)
  let b : S × Ico (-1 : ℝ) 0 → M := fun q => h (q.1, ⟨q.2, q.2.2.1, by linarith [q.2.2.2]⟩)
  have ha : IsPreconnected (range a) := isPreconnected_range (hh.continuous.comp (by fun_prop))
  have hb : IsPreconnected (range b) := isPreconnected_range (hh.continuous.comp (by fun_prop))
  have hu : h (s, upper) ∉ openPart h := fun hu => by
    simpa [upper] using (mem_openPart_iff hh _).1 hu
  have hua : h (s, upper) ∈ range a := ⟨(s, ⟨1, by norm_num⟩), rfl⟩
  have hlb : h (s, lower) ∈ range b := ⟨(s, ⟨-1, by norm_num⟩), rfl⟩
  have hua' : IsPreconnected (connectedComponentIn (openPart h)ᶜ (h (s, upper)) ∪ range a) :=
    isPreconnected_connectedComponentIn.union' ⟨_, mem_connectedComponentIn hu, hua⟩ ha
  have hunion := hua'.union' ⟨_, mem_union_left _ hc, hlb⟩ hb
  convert hunion using 1
  ext y
  constructor
  · intro hy
    by_cases hyU : y ∈ openPart h
    · obtain ⟨⟨r, t⟩, ht, rfl⟩ := hyU
      rcases lt_trichotomy (t : ℝ) 0 with h' | h' | h'
      · exact Or.inr ⟨(r, ⟨t, t.2.1, h'⟩), rfl⟩
      · exact absurd (h0 r t h' ▸ r.2) hy
      · exact Or.inl (Or.inr ⟨(r, ⟨t, h', t.2.2⟩), rfl⟩)
    · refine Or.inl (Or.inl ?_)
      rcases mem_component hh hU hS s hyU with h' | h'
      · exact h'
      · rwa [connectedComponentIn_eq hc]
  · rintro ((hy | ⟨q, rfl⟩) | ⟨q, rfl⟩)
    · exact fun hyS => connectedComponentIn_subset _ _ hy (hSU hyS)
    · exact notMem_of_ne_zero hh h0 _ q.2.2.1.ne'
    · exact notMem_of_ne_zero hh h0 _ q.2.2.2.ne

end Bicollar

/-- **The dual complex of a connected two-sided surface.**  A connected two-sided closed subset
`S` of a compact connected space `M` has a bicollar `h`, compatible with the boundary, with open
`h (S × (-1, 1))` and closed `h (S × [-1, 1])`, for which the space obtained from `M` by
collapsing the levels `h (S × {t})` with `-1 < t < 1` and the components of the rest is

* a circle, once around which the levels run, if `M` without `S` is connected;
* the segment `[-1, 1]` of the levels if `S` separates `M`. -/
theorem exists_homeomorph [T2Space M] [CompactSpace M] [PreconnectedSpace M] (hS : IsConnected S)
    (hSc : IsClosed S) (h2 : IsTwoSided S) :
    ∃ h : S × Icc (-1 : ℝ) 1 → M, IsEmbedding h ∧
      (∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      h '' {p | (p.1 : M) ∈ TopManifold.boundary 3 M} = range h ∩ TopManifold.boundary 3 M ∧
      IsOpen (openPart h) ∧ IsClosed (range h) ∧
      (IsPreconnected Sᶜ → ∃ φ : Quot (SamePart h) ≃ₜ Circle,
        ∀ p : S × Icc (-1 : ℝ) 1, φ (Quot.mk _ (h p)) = Circle.exp (Real.pi * p.2)) ∧
      (¬ IsPreconnected Sᶜ → ∃ φ : Quot (SamePart h) ≃ₜ Icc (-1 : ℝ) 1,
        ∀ p : S × Icc (-1 : ℝ) 1, φ (Quot.mk _ (h p)) = p.2) := by
  obtain ⟨k, hk, hk0, hkn, -⟩ := h2
  obtain ⟨c, hc, hc0⟩ := exists_isOpenEmbedding_real_of_bicollarNhd hSc.isCompact hk hk0 hkn
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc.isCompact
  let h : S × Icc (-1 : ℝ) 1 → M := fun p => c (p.1, p.2)
  have hcont : Continuous h := hc.continuous.comp (by fun_prop)
  have hinj : Function.Injective h := fun p q hpq => by
    have := Prod.ext_iff.1 (hc.injective hpq)
    exact Prod.ext this.1 (Subtype.ext this.2)
  have hh : IsClosedEmbedding h := hcont.isClosedEmbedding hinj
  have h0 : ∀ (x : S) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x := fun x t ht => by
    show c (x, (t : ℝ)) = x
    rw [ht, hc0]
  have hU : IsOpen (openPart h) := by
    have : openPart h = c '' (univ ×ˢ Ioo (-1 : ℝ) 1) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, p.2), ⟨mem_univ _, hp⟩, rfl⟩
      · rintro ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩
        exact ⟨(x, ⟨t, ht.1.le, ht.2.le⟩), ht, rfl⟩
    rw [this]
    exact hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  refine ⟨h, hh.isEmbedding, h0, ?_, hU, hh.isClosed_range, fun hp => ?_, fun hp => ?_⟩
  · rw [image_fst_mem_eq_range_inter_iff hinj]
    intro x t
    have h2 : ((x, 0 + (t : ℝ)) : S × ℝ) ∈ TopManifold.boundary 3 (S × ℝ) ↔
        ((x, 0) : S × ℝ) ∈ TopManifold.boundary 3 (S × ℝ) :=
      TopManifold.mem_boundary_iff_of_isOpenEmbedding
        ((Homeomorph.refl S).prodCongr (Homeomorph.addRight (t : ℝ))).isOpenEmbedding (x, 0)
    rw [zero_add] at h2
    rw [← hc0 x, TopManifold.mem_boundary_iff_of_isOpenEmbedding hc,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding hc]
    exact h2
  · refine exists_homeomorph_circle hh hU hS ⟨x₀, hx₀⟩ (by_contra fun hn => ?_)
    obtain ⟨f, hf, hfs⟩ := exists_height hh hU hS ⟨x₀, hx₀⟩ hn
    have hl : (lower : ℝ) ≠ 0 := by norm_num [lower]
    have hu : (upper : ℝ) ≠ 0 := by norm_num [upper]
    have himg := (hp.image (fun y => (f y : ℝ)) (by fun_prop)).Icc_subset
      ⟨_, notMem_of_ne_zero hh h0 ⟨x₀, hx₀⟩ hl, congrArg Subtype.val (hf _)⟩
      ⟨_, notMem_of_ne_zero hh h0 ⟨x₀, hx₀⟩ hu, congrArg Subtype.val (hf _)⟩
    obtain ⟨y, hyS, hy⟩ := himg (show (0 : ℝ) ∈ Icc _ _ by norm_num [lower, upper])
    have hy0 : f y = f (h (⟨x₀, hx₀⟩, ⟨0, by norm_num⟩)) := by
      rw [hf]
      exact Subtype.ext hy
    rcases (hfs _ _).1 hy0 with ⟨t, -, ⟨q, hq, rfl⟩, q', hq', hqq⟩ | ⟨z, -, hz⟩
    · have ht : (q.2 : ℝ) = 0 := by
        rw [show q.2 = t from hq, ← show q'.2 = t from hq', hinj hqq]
      exact hyS (h0 q.1 q.2 ht ▸ q.1.2)
    · exact connectedComponentIn_subset _ _ hz ⟨_, by norm_num, rfl⟩
  · have hn : h (⟨x₀, hx₀⟩, lower) ∉
        connectedComponentIn (openPart h)ᶜ (h (⟨x₀, hx₀⟩, upper)) := fun hn =>
      hp (isPreconnected_compl hh hU hS ⟨x₀, hx₀⟩ h0 hn)
    obtain ⟨f, hf, hfs⟩ := exists_height hh hU hS ⟨x₀, hx₀⟩ hn
    obtain ⟨φ, hφ⟩ := exists_homeomorph_of_map f (fun t => ⟨_, hf (⟨x₀, hx₀⟩, t)⟩) hfs
    exact ⟨φ, fun p => (hφ _).trans (hf p)⟩

end Checks.TwoSidedDual
