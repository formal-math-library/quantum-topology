/-
The components at the two ends of a split.
-/
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.SplitDot
import Canon.Lemmas.Lasagna.Twist.Winding.Agree

/-!
# The components of a split

The link after a split has a component for every component of the link before, and the oval,
which has no crossing.  The surface of the split joins every component to its successor by a
vertical segment, and the component of the stretch also to the oval, along the zeros of the
level over the middle of the bump.

## Main results

* `Lasagna.Saddle.exists_split_components`: the components and the connected sets joining them.
* `Knot.Frame.strand_ne_of_forall_sameParam`: a component without crossings is no strand of the
  drawing.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Real
open Lasagna.LevelSheet (Slice)
open Lasagna.TwistModel (rise)

noncomputable section

namespace Lasagna.Saddle

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The point over the coordinates `w` at the height `h`. -/
private def flatLift (P : ℂ → ℝ × ℝ) (h : ℝ) (w : ℂ) : E3 := !₂[(P w).1, (P w).2, h]

private theorem flatChart_eq (P : ℂ → ℝ × ℝ) (h : ℝ) (w : ℂ) :
    flatChart P h (w, 0) = Knot.stereoInv (Knot.mirrorMap (flatLift P h w)) := by
  simp [flatChart, flatLift]

/-- A point of the chart at height `0` is the point over its coordinates. -/
private theorem eq_flatLift {P : ℂ → ℝ × ℝ} {h : ℝ} {w : ℂ} {x : E3}
    (hx : Knot.stereoInv (Knot.mirrorMap x) = flatChart P h (w, 0)) : x = flatLift P h w := by
  rw [flatChart_eq] at hx
  exact Knot.mirrorMap.injective (Knot.stereoInv_injective hx)

/-! ### Components -/

/-- A connected set in two disjoint closed sets that meets the first lies in it. -/
private theorem subset_of_closed_pair {α : Type*} [TopologicalSpace α] {c u v : Set α}
    (hc : IsPreconnected c) (hu : IsClosed u) (hv : IsClosed v) (hcuv : c ⊆ u ∪ v)
    (hd : Disjoint u v) {z : α} (hz : z ∈ c) (hzu : z ∈ u) : c ⊆ u :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hc u v hu hv hcuv
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h =>
      Set.disjoint_left.1 hd hzu (h hz)

section Components

variable {n : ℕ} (L : Knot.Link (𝓡 3) E3 n)

private theorem isClosed_range_component (i : Fin n) : IsClosed (range (L i)) := by
  rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
  exact (isCompact_Icc.image (L.contMDiff i).continuous).isClosed

/-- The other components. -/
private theorem disjoint_range_component (i : Fin n) :
    Disjoint (range (L i)) (⋃ j : {j // j ≠ i}, range (L j)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ hj
  obtain ⟨⟨j, hji⟩, t, ht⟩ := mem_iUnion.1 hj
  exact hji (L.injective ht).1

/-- A connected set of points of a link that meets a component lies in it. -/
private theorem subset_range_component {c : Set E3} (hc : IsPreconnected c)
    (hsub : c ⊆ L.carrier) {i : Fin n} {z : E3} (hz : z ∈ c) (hzi : z ∈ range (L i)) :
    c ⊆ range (L i) := by
  refine subset_of_closed_pair hc (isClosed_range_component L i)
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => isClosed_range_component L j) ?_
    (disjoint_range_component L i) hz hzi
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
  by_cases hji : j = i
  · exact Or.inl (hji ▸ hj)
  · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)

end Components

/-- The points of a vertical mirror. -/
private theorem mem_carrier_mirror {n : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) E3 n}
    (hK : IsVerticalMirror K L) {x : E3} :
    Knot.stereoInv (Knot.mirrorMap x) ∈ K.carrier ↔ x ∈ L.carrier := by
  constructor
  · rintro ⟨v, hv, e⟩
    rw [hK.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    exact mem_iUnion.2 ⟨i, t, Knot.mirrorMap.injective (Knot.stereoInv_injective e)⟩
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, hK.1.ge ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

/-! ### The zeros over the middle of the bump -/

/-- A compact set of the plane with one point over each point of its shadow is connected with
it. -/
private theorem isPreconnected_of_injOn_fst {Z : Set (ℝ × ℝ)} (hZ : IsCompact Z)
    (hinj : InjOn Prod.fst Z) (hfst : IsPreconnected (Prod.fst '' Z)) : IsPreconnected Z := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hcuv hd
  have hcu : IsClosed (Prod.fst '' (Z ∩ u)) :=
    ((hZ.inter_right hu).image continuous_fst).isClosed
  have hcv : IsClosed (Prod.fst '' (Z ∩ v)) :=
    ((hZ.inter_right hv).image continuous_fst).isClosed
  have hdis : Prod.fst '' Z ∩ (Prod.fst '' (Z ∩ u) ∩ Prod.fst '' (Z ∩ v)) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨-, ⟨a, ⟨haZ, hau⟩, rfl⟩, b, ⟨hbZ, hbv⟩, hab⟩
    obtain rfl := hinj hbZ haZ hab
    exact (eq_empty_iff_forall_notMem.1 hd b) ⟨hbZ, hau, hbv⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hfst _ _ hcu hcv
    (by rw [← image_union, ← inter_union_distrib_left]
        exact image_mono fun a ha => ⟨ha, hcuv ha⟩) hdis with h | h
  · exact Or.inl fun a ha => by
      obtain ⟨b, ⟨hb, hbu⟩, e⟩ := h (mem_image_of_mem _ ha)
      rwa [← hinj hb ha e]
  · exact Or.inr fun a ha => by
      obtain ⟨b, ⟨hb, hbv⟩, e⟩ := h (mem_image_of_mem _ ha)
      rwa [← hinj hb ha e]

/-- The zero of the level over the middle at a given time that is not below twice the first
rise is unique. -/
private theorem depth_root_unique {s p q : ℝ} (hp : 2 * rise 0 (1 / 2) s ≤ p)
    (hq : 2 * rise 0 (1 / 2) s ≤ q) (hp0 : p + depth s p = 0) (hq0 : q + depth s q = 0) :
    p = q := by
  have hτ : rise 0 (1 / 2) s ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have hdp : (0 : ℝ) < 1 + p ^ 2 := by positivity
  have hdq : (0 : ℝ) < 1 + q ^ 2 := by positivity
  rcases lt_or_ge (rise 0 (1 / 2) s) 1 with hlt | hge
  · -- before the middle time
    have hs : s ≤ 1 / 2 := le_of_not_gt fun h => hlt.ne (rise_late h.le)
    simp only [depth, hump, rise_early hs] at hp0 hq0
    set τ := rise 0 (1 / 2) s
    have e1 : p * (1 + p ^ 2) = τ * (5 + 9 * p ^ 2) := by
      field_simp at hp0
      linear_combination hp0
    have e2 : q * (1 + q ^ 2) = τ * (5 + 9 * q ^ 2) := by
      field_simp at hq0
      linear_combination hq0
    have e : (p - q) * (5 + 5 * (p ^ 2 + p * q + q ^ 2) - 9 * p * q + 9 * p ^ 2 * q ^ 2) = 0 := by
      linear_combination (5 + 9 * q ^ 2) * e1 - (5 + 9 * p ^ 2) * e2
    refine sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_right ?_)
    nlinarith [sq_nonneg (p - q), sq_nonneg (p + q), sq_nonneg (p * q)]
  · -- after it
    have h1 : rise 0 (1 / 2) s = 1 := le_antisymm hτ.2 hge
    rw [h1] at hp hq
    have e : p - 4 * hump p = q - 4 * hump q := by
      simp only [depth, h1] at hp0 hq0
      linarith
    rw [hump, hump] at e
    field_simp at e
    have e' : (p - q) * ((1 + p ^ 2) * (1 + q ^ 2) - 4 * (p + q)) = 0 := by
      linear_combination e
    refine sub_eq_zero.1 ((mul_eq_zero.1 e').resolve_right ?_)
    nlinarith [mul_le_mul (show (4 : ℝ) ≤ p ^ 2 by nlinarith) (show (4 : ℝ) ≤ q ^ 2 by nlinarith)
      (by norm_num) (sq_nonneg p), sq_nonneg (p - 2), sq_nonneg (q - 2)]

/-- At every time of `[0, 1]` the level over the middle has a zero not below twice the first
rise. -/
private theorem exists_depth_root (s : ℝ) :
    ∃ p ∈ Icc (2 * rise 0 (1 / 2) s) 10, p + depth s p = 0 := by
  have hτ : rise 0 (1 / 2) s ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  have hυ : rise (1 / 2) (1 / 2) s ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc
  refine intermediate_value_Icc (f := fun p => p + depth s p) (by linarith [hτ.2]) ?_ ⟨?_, ?_⟩
  · have := contDiff_hump.continuous
    unfold depth
    exact (by fun_prop : Continuous _).continuousOn
  · have hh := hump_mem (2 * rise 0 (1 / 2) s)
    rcases lt_or_ge (rise 0 (1 / 2) s) 1 with hlt | hge
    · have hs : s ≤ 1 / 2 := le_of_not_gt fun h => hlt.ne (rise_late h.le)
      simp only [depth, rise_early hs]
      nlinarith [mul_nonneg hτ.1 hh.1, hτ.1]
    · have h1 : rise 0 (1 / 2) s = 1 := le_antisymm hτ.2 hge
      simp only [depth, h1, hump]
      norm_num
      linarith [hυ.2]
  · linarith [(abs_le.1 (abs_depth_le s 10)).1]

/-- The time of the first half of the split at the height `t` of the cobordism. -/
private def halfWay (t : ℝ) : ℝ := splitTime ((1 + t) / 4)

private theorem continuous_halfWay : Continuous halfWay := by
  have := TwistModel.contDiff_rise (a := 7 / 16) (w := 1 / 32) |>.continuous
  have := TwistModel.contDiff_rise (a := 7 / 8) (w := 1 / 16) |>.continuous
  unfold halfWay splitTime
  fun_prop

private theorem halfWay_zero : halfWay 0 = 0 := splitTime_eq_zero (.inl (by norm_num))

private theorem halfWay_one : halfWay 1 = 1 := splitTime_eq_one (by norm_num) (by norm_num)

/-- The zeros of the level over the middle along the height. -/
private def middleZeros : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 ∈ Icc (2 * rise 0 (1 / 2) (halfWay z.1)) 10 ∧
    z.2 + depth (halfWay z.1) z.2 = 0}

private theorem isPreconnected_middleZeros : IsPreconnected middleZeros := by
  have hr : ∀ a, Continuous fun z : ℝ × ℝ => rise a (1 / 2) (halfWay z.1) := fun a =>
    TwistModel.contDiff_rise.continuous.comp (continuous_halfWay.comp continuous_fst)
  have hd : Continuous fun z : ℝ × ℝ => z.2 + depth (halfWay z.1) z.2 := by
    have := contDiff_hump.continuous
    have := hr 0
    have := hr (1 / 2)
    unfold depth
    fun_prop
  have hcl : IsClosed middleZeros := by
    simp only [middleZeros, mem_Icc]
    exact ((isClosed_le continuous_const continuous_fst).inter
        (isClosed_le continuous_fst continuous_const)).inter
      (((isClosed_le (continuous_const.mul (hr 0)) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)).inter (isClosed_eq hd continuous_const))
  refine isPreconnected_of_injOn_fst
    (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 10))).of_isClosed_subset hcl ?_) ?_ ?_
  · exact fun z hz => ⟨hz.1,
      le_trans (mul_nonneg zero_le_two TwistModel.rise_mem_Icc.1) hz.2.1.1, hz.2.1.2⟩
  · intro y hy z hz e
    refine Prod.ext e (depth_root_unique (s := halfWay y.1) hy.2.1.1 ?_ hy.2.2 ?_)
    · exact e ▸ hz.2.1.1
    · exact e ▸ hz.2.2
  · have himg : Prod.fst '' middleZeros = Icc (0 : ℝ) 1 := by
      refine Subset.antisymm (image_subset_iff.2 fun z hz => hz.1) fun t ht => ?_
      obtain ⟨p, hp, hp0⟩ := exists_depth_root (halfWay t)
      exact ⟨(t, p), ⟨ht, hp, hp0⟩, rfl⟩
    rw [himg]
    exact isPreconnected_Icc

private theorem middle_zero : ((0 : ℝ), (0 : ℝ)) ∈ middleZeros := by
  refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩ <;>
    simp [halfWay_zero, depth, TwistModel.rise_eq_zero]

/-- The zero at the top lies on the oval. -/
private theorem exists_middle_one :
    ∃ p, ((1 : ℝ), p) ∈ middleZeros ∧ (⟨0, p⟩ : ℂ) ∈ range splitOval := by
  obtain ⟨p, hp, hp0⟩ := exists_depth_root 1
  refine ⟨p, ⟨⟨zero_le_one, le_rfl⟩, by rwa [halfWay_one], by rwa [halfWay_one]⟩, ?_⟩
  refine (splitFn_one_eq_zero_iff.1 ?_).resolve_left ?_
  · simpa [splitFn, Lasagna.Winding.heightBump_zero] using hp0
  · have := hp.1
    rw [rise_late (by norm_num : (1 / 2 : ℝ) ≤ 1)] at this
    show p ≠ 0
    linarith

/-! ### The split -/

/-- **The components of a split.**  The link after the split has for every component a
successor, all different, and a further component without crossings, and the surface of the
split joins each component to its successor and the component of the stretch to the further
one. -/
theorem exists_split_components {X Y : DrawnRecord} {K L M : SphereLink}
    (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    (ht : L.tangents = K.tangents ∪ M.tangents) {P : ℂ → ℝ × ℝ} {U : Set ℂ} {h : ℝ}
    (hsq : Icc (-2 : ℝ) 2 ×ℂ Icc (-20 : ℝ) 20 ⊆ U) (hP : ContDiffOn ℝ ∞ P U) (hinj : InjOn P U)
    (hax : ∀ y ∈ X.link.carrier, ∀ w ∈ U, (y 0, y 1) = P w → w.im = 0 ∧ y 2 = h)
    (hlev : K.IsPlanarLevel (flatChart P h) {p | p.1 ∈ U} fun w => w.im)
    (hMt : ∀ v, v ∈ M.tangents ↔ ∃ t, ∃ a : ℝ, 0 < a ∧
      v = tangentMap 𝓘(ℝ, Slice) (𝓡 3) (flatChart P h)
        (⟨(splitOval t, (0 : ℝ)), (a • deriv splitOval t, (0 : ℝ))⟩ :
          TangentBundle 𝓘(ℝ, Slice) Slice))
    {E : Diagram (fun _ : Unit => K) K} {D₁ : Diagram (fun _ : Unit => K) L}
    (hEc : E.surface.carrier = traceCarrier K (flatChart P h) {p | p.1 ∈ U} (1 / 4)
      (fun s => splitFn (splitTime s.2, s.1)))
    (hc₁ : (fun y : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • y) '' D₁.surface.carrier =
      {y | y ∈ E.surface.carrier ∧ ‖y‖ ≤ 1 / 2})
    {S : Knot.LinkCobordism X.link Y.link} (hS : D₁.IsShellOf S) {i : Fin X.frame.n}
    (hi : ∃ s, flatChart P h (0, 0) = X.link.mirror.toSphere i s) :
    ∃ (k : Fin X.frame.n → Fin Y.frame.n) (l : Fin Y.frame.n),
      Injective k ∧ (∀ m, k m ≠ l) ∧
      (∀ s j t, Diagram.vertProj (Y.link l s) = Diagram.vertProj (Y.link j t) →
        Diagram.SameParam l j s t) ∧
      (∀ m, ∃ C : Set (EuclideanSpace ℝ (Fin 3) × ℝ), C ⊆ S.surface ∧ IsPreconnected C ∧
        (∃ a, (X.link m a, (0 : ℝ)) ∈ C) ∧ ∃ b, (Y.link (k m) b, (1 : ℝ)) ∈ C) ∧
      ∃ C : Set (EuclideanSpace ℝ (Fin 3) × ℝ), C ⊆ S.surface ∧ IsPreconnected C ∧
        (∃ a, (X.link i a, (0 : ℝ)) ∈ C) ∧ ∃ b, (Y.link l b, (1 : ℝ)) ∈ C := by
  set q := flatChart P h with hq
  set f := flatLift P h with hf
  have hbox : ∀ w : ℂ, |w.re| ≤ 2 → |w.im| ≤ 20 → w ∈ U := fun w h1 h2 =>
    hsq ⟨abs_le.1 h1, abs_le.1 h2⟩
  have hPf : ContinuousOn f U := by
    have h1 : ContinuousOn (fun w => ![(P w).1, (P w).2, h]) U := by
      refine continuousOn_pi.2 fun j => ?_
      fin_cases j
      exacts [hP.continuousOn.fst, hP.continuousOn.snd, continuousOn_const]
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h1
  have hax' : ∀ x ∈ X.link.carrier, ∀ p : Slice, p.1 ∈ U →
      q p = Knot.stereoInv (Knot.mirrorMap x) → p.2 = 0 ∧ p.1.im = 0 ∧ x = f p.1 := by
    intro x hx p hp e
    obtain ⟨hz, him⟩ := (hlev.mem_carrier p hp).1 (e ▸ (mem_carrier_mirror hK).2 hx)
    exact ⟨hz, him, eq_flatLift (by rw [← e, ← hz])⟩
  -- membership in the surface
  have hmem : ∀ x : E3, ∀ t ∈ Icc (0 : ℝ) 1,
      ((1 + t) / 4) • (Knot.stereoInv (Knot.mirrorMap x) : E4) ∈ E.surface.carrier →
        (x, t) ∈ S.surface := by
    intro x t ht' hx
    have h2 : shellPoint (x, t) ∈ D₁.surface.carrier := by
      have hhalf : (1 / 2 : ℝ) • shellPoint (x, t) ∈
          (fun y : E4 => (1 / 2 : ℝ) • y) '' D₁.surface.carrier := by
        rw [hc₁, shellPoint, smul_smul, show (1 / 2 : ℝ) * ((1 + t) / 2) = (1 + t) / 4 by ring]
        refine ⟨hx, ?_⟩
        rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith [ht'.1])]
        linarith [ht'.2]
      obtain ⟨y, hy, e⟩ := hhalf
      exact (smul_right_injective E4 (by norm_num : (1 / 2 : ℝ) ≠ 0) e) ▸ hy
    rw [hS.2] at h2
    obtain ⟨⟨y, u⟩, hyu, e⟩ := h2
    have hu : (0 : ℝ) ≤ u ∧ u ≤ 1 := hyu.2
    obtain ⟨e1, e2⟩ := smul_coe_inj (by linarith [hu.1]) (by linarith [ht'.1]) e
    obtain rfl := Knot.mirrorMap.injective (Knot.stereoInv_injective e2)
    obtain rfl : u = t := by linarith
    exact hyu
  have hlevel : ∀ w ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, splitFn (halfWay t, w) = 0 →
      (f w, t) ∈ S.surface := fun w hw t ht' e => by
    refine hmem _ t ht' ?_
    rw [← flatChart_eq, hEc, ← coneChart_lift w ((1 + t) / 4)]
    exact Or.inr ⟨(w, (1 + t) / 4), ⟨hw, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, e⟩, rfl⟩
  -- vertical segments
  have hvert : ∀ x ∈ X.link.carrier, (∀ w ∈ U, x = f w → 1 ≤ |w.re|) →
      {x} ×ˢ Icc (0 : ℝ) 1 ⊆ S.surface := by
    rintro x hx hfar ⟨y, t⟩ ⟨hy, ht'⟩
    obtain rfl : y = x := hy
    by_cases hV : Knot.stereoInv (Knot.mirrorMap y) ∈ q '' {p | p.1 ∈ U}
    · obtain ⟨p, hp, e⟩ := hV
      obtain ⟨-, him, hyf⟩ := hax' y hx p hp e
      rw [hyf]
      refine hlevel p.1 hp t ht' ?_
      rw [splitFn, him, Lasagna.Winding.heightBump_eq_zero (hfar _ hp hyf)]
      simp
    · refine hmem y t ht' ?_
      rw [hEc]
      exact Or.inl ⟨_, (mem_carrier_mirror hK).2 hx, hV, _,
        ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, rfl⟩
  -- the stretch lies in the component `i`
  set T : Set ℂ := (fun r : ℝ => (r : ℂ)) '' Icc (-2 : ℝ) 2
  have hTU : T ⊆ U := by
    rintro _ ⟨r, hr, rfl⟩
    exact hbox _ (by simpa using abs_le.2 hr) (by simp)
  have hTX : f '' T ⊆ X.link.carrier := by
    rintro _ ⟨w, hw, rfl⟩
    refine (mem_carrier_mirror hK).1 ?_
    rw [← flatChart_eq]
    obtain ⟨r, hr, rfl⟩ := hw
    exact (hlev.mem_carrier _ (hTU ⟨r, hr, rfl⟩)).2 ⟨rfl, by simp⟩
  obtain ⟨a₀, ha₀⟩ := hi
  have hf0 : f 0 = X.link i a₀ := (eq_flatLift ha₀.symm).symm
  have hTi : f '' T ⊆ range (X.link i) := subset_range_component X.link
    ((isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).image f (hPf.mono hTU))
    hTX ⟨0, ⟨0, by norm_num, by simp⟩, rfl⟩ ⟨a₀, hf0.symm⟩
  -- a point of each component with a vertical segment
  have hpt : ∀ m, ∃ a, ∀ w ∈ U, X.link m a = f w → 1 ≤ |w.re| := by
    intro m
    by_cases hmi : m = i
    · obtain ⟨a, ha⟩ := hTi ⟨2, ⟨2, by norm_num, by simp⟩, rfl⟩
      subst hmi
      refine ⟨a, fun w hw e => ?_⟩
      have h2 : P w = P 2 := by
        have e' := ha.symm.trans e
        exact Prod.ext (by simpa [hf, flatLift] using (congrArg (fun x : E3 => x 0) e').symm)
          (by simpa [hf, flatLift] using (congrArg (fun x : E3 => x 1) e').symm)
      rw [hinj hw (hbox 2 (by norm_num) (by norm_num)) h2]
      norm_num
    · refine ⟨0, fun w hw e => le_of_not_gt fun hlt => hmi ?_⟩
      have hw0 : w.im = 0 := by
        refine (hax _ (Knot.Link.apply_mem_carrier _ m 0) w hw ?_).1
        rw [e]
        simp [hf, flatLift]
      obtain ⟨s, hs⟩ := hTi ⟨w, ⟨w.re, abs_le.1 (by linarith),
        Complex.ext (by simp) (by simp [hw0])⟩, rfl⟩
      exact (X.link.injective (e.trans hs.symm)).1
  choose a ha using hpt
  -- the points of the link after the split
  set O : Set E3 := range fun θ => f (splitOval θ)
  have hovalU : ∀ θ, splitOval θ ∈ U := fun θ =>
    hbox _ (by linarith [(splitOval_mem (θ := θ)).1]) (by linarith [(splitOval_mem (θ := θ)).2])
  have hcarM : M.carrier = range fun θ => q (splitOval θ, 0) := by
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨θ, b, -, rfl⟩ := (hMt v).1 hv
      exact ⟨θ, rfl⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨_, (hMt _).2 ⟨θ, 1, one_pos, rfl⟩, rfl⟩
  have hY : Y.link.carrier = X.link.carrier ∪ O := by
    ext y
    rw [← mem_carrier_mirror hL, SphereLink.carrier_eq_union ht, mem_union, mem_union,
      mem_carrier_mirror hK, hcarM]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨θ, e⟩
      exact ⟨θ, (eq_flatLift e.symm).symm⟩
    · rintro ⟨θ, rfl⟩
      exact ⟨θ, flatChart_eq P h _⟩
  have hOX : ∀ θ, ∀ y ∈ X.link.carrier, (f (splitOval θ) 0, f (splitOval θ) 1) ≠ (y 0, y 1) := by
    intro θ y hy e
    have := (hax y hy _ (hovalU θ) (by rw [← e]; simp [hf, flatLift])).1
    rw [im_splitOval] at this
    exact (ovalHeight_pos θ).ne' this
  have hOc : IsPreconnected O :=
    isPreconnected_range (hPf.comp_continuous contDiff_splitOval.continuous hovalU)
  have hOcl : IsClosed O := by
    show IsClosed (range fun θ => f (splitOval θ))
    have hp : Periodic (fun θ => f (splitOval θ)) (2 * π) := fun θ =>
      congrArg f (periodic_splitOval θ)
    rw [← hp.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image
      (hPf.comp_continuous contDiff_splitOval.continuous hovalU)).isClosed
  have hk : ∀ m, ∃ j, X.link m (a m) ∈ range (Y.link j) := fun m =>
    mem_iUnion.1 (hY.ge (Or.inl (Knot.Link.apply_mem_carrier _ m (a m))))
  choose k hk using hk
  obtain ⟨l, hl⟩ : ∃ l, f (splitOval 0) ∈ range (Y.link l) :=
    mem_iUnion.1 (hY.ge (Or.inr ⟨0, rfl⟩))
  have hkm : ∀ m, range (Y.link (k m)) ⊆ range (X.link m) := by
    intro m
    refine subset_of_closed_pair (isPreconnected_range (Y.link.contMDiff (k m)).continuous)
      (isClosed_range_component X.link m)
      ((isClosed_iUnion_of_finite fun j : {j // j ≠ m} => isClosed_range_component X.link j).union
        hOcl) ?_ ?_ (hk m) ⟨a m, rfl⟩
    · intro x hx
      rcases hY.le (mem_iUnion.2 ⟨_, hx⟩) with hx | hx
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        by_cases hjm : j = m
        · exact Or.inl (hjm ▸ hj)
        · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨j, hjm⟩, hj⟩))
      · exact Or.inr (Or.inr hx)
    · refine disjoint_union_right.2 ⟨disjoint_range_component X.link m, Set.disjoint_left.2 ?_⟩
      rintro x hx ⟨θ, rfl⟩
      exact hOX θ _ (mem_iUnion.2 ⟨m, hx⟩) rfl
  have hlO : range (Y.link l) ⊆ O := by
    refine subset_of_closed_pair (isPreconnected_range (Y.link.contMDiff l).continuous) hOcl
      X.link.isCompact_carrier.isClosed (fun x hx => (hY.le (mem_iUnion.2 ⟨_, hx⟩)).symm)
      (Set.disjoint_left.2 ?_) hl ⟨0, rfl⟩
    rintro x ⟨θ, rfl⟩ hx
    exact hOX θ _ hx rfl
  have hOl : O ⊆ range (Y.link l) := by
    refine subset_range_component Y.link hOc (hY ▸ subset_union_right) ⟨0, rfl⟩ hl
  refine ⟨k, l, fun m m' e => ?_, fun m e => ?_, fun s j t e => ?_, fun m => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := hkm m' (e ▸ hk m)
    exact (X.link.injective hs).1.symm
  · obtain ⟨θ, hθ⟩ := hlO (e ▸ hk m)
    exact hOX θ _ (Knot.Link.apply_mem_carrier _ m (a m))
      (by rw [show f (splitOval θ) = _ from hθ])
  · obtain ⟨θ, hθ⟩ := hlO ⟨s, rfl⟩
    have e0 : ∀ u : Fin 2, Diagram.vertProj (Y.link l s) u = Diagram.vertProj (Y.link j t) u :=
      fun u => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v u) e
    have e1 : (Y.link l s 0, Y.link l s 1) = (Y.link j t 0, Y.link j t 1) :=
      Prod.ext (by simpa [Diagram.vertProj] using e0 0) (by simpa [Diagram.vertProj] using e0 1)
    rw [← show f (splitOval θ) = Y.link l s from hθ] at e1
    rcases hY.le (Knot.Link.apply_mem_carrier _ j t) with hx | ⟨θ', hθ'⟩
    · exact absurd e1 (hOX θ _ hx)
    · rw [← show f (splitOval θ') = Y.link j t from hθ'] at e1
      have hw := hinj (hovalU θ) (hovalU θ') (by simpa [hf, flatLift] using e1)
      exact Y.link.injective (hθ.symm.trans ((congrArg f hw).trans hθ'))
  · refine ⟨_, hvert _ (Knot.Link.apply_mem_carrier _ m (a m)) (ha m),
      isPreconnected_singleton.prod isPreconnected_Icc, ⟨a m, rfl, by simp⟩, ?_⟩
    obtain ⟨b, hb⟩ := hk m
    exact ⟨b, hb, by simp⟩
  · have hmid : ∀ z ∈ middleZeros, (⟨0, z.2⟩ : ℂ) ∈ U := fun z hz => hbox _ (by simp)
      (abs_le.2 ⟨by linarith [mul_nonneg zero_le_two (TwistModel.rise_mem_Icc
        (a := 0) (w := 1 / 2) (u := halfWay z.1)).1, hz.2.1.1], by linarith [hz.2.1.2]⟩)
    refine ⟨(fun z : ℝ × ℝ => (f ⟨0, z.2⟩, z.1)) '' middleZeros, ?_,
      isPreconnected_middleZeros.image _ ?_, ⟨a₀, ⟨(0, 0), middle_zero, ?_⟩⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine hlevel _ (hmid z hz) z.1 hz.1 ?_
      simpa [splitFn, Lasagna.Winding.heightBump_zero] using hz.2.2
    · refine (hPf.comp ?_ hmid).prodMk continuousOn_fst
      exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_snd)).continuousOn
    · rw [← hf0]
      rfl
    · obtain ⟨p, hp, θ, hθ⟩ := exists_middle_one
      obtain ⟨b, hb⟩ := hOl ⟨θ, rfl⟩
      exact ⟨b, (1, p), hp, Prod.ext ((congrArg f hθ.symm).trans hb.symm) rfl⟩

end Lasagna.Saddle

namespace Knot.Frame

/-- A component without crossings is no strand at a crossing of the drawing. -/
theorem strand_ne_of_forall_sameParam {X : Σ P : Diagram.PD, P.Orientation} (F : Frame X)
    {l : Fin F.n} (h : ∀ s j t, Diagram.vertProj (F.link l s) = Diagram.vertProj (F.link j t) →
      Diagram.SameParam l j s t) (x) : (F.drawnDiagram.drawing.strand x).1 ≠ l := by
  intro e
  have hd : ∀ d, F.comp d ≠ l := by
    have h0 : ∀ c, F.comp (c, 0) ≠ l ∧ F.comp (c, 1) ≠ l := fun c => by
      obtain ⟨hD, hne⟩ := F.isMarking.2.1 c
      simp only [F.isProjectionOf.1] at hD
      constructor <;> intro e
      · exact hne (by rw [e] at hD ⊢; exact h _ _ _ hD)
      · rw [e] at hD hne
        obtain ⟨e', k, hk⟩ := h _ _ _ hD.symm
        exact hne ⟨e'.symm, -k, by push_cast; linarith⟩
    rintro ⟨c, r⟩
    have hopp := fun d => (F.isMarking.1 d).1
    fin_cases r
    · exact (h0 c).1
    · exact (h0 c).2
    · exact fun e => (h0 c).1 ((hopp (c, 0)).symm.trans e)
    · exact fun e => (h0 c).2 ((hopp (c, 1)).symm.trans e)
  exact hd _ e

end Knot.Frame

end
