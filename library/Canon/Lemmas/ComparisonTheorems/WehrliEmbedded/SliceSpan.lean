/-
A surface of a local theory is a combination of surfaces closed off at a slice.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Lid
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.PlanarCut
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# Closing surfaces off at a slice

Let a surface of a local theory be, in a window, the product of finitely many circles with an
interval near the slice at height `0`.  If all these circles are cut, innermost ones first, then
the part of the surface below the slice is closed off by one lid for each circle, and each lid
carries a dot or not.  The lids do not depend on the surface.

## Main definitions

* `LocalTheory.IsClosedOff e δ D P W W'`: the surface `W'` is `W`, closed off by `D` with dots `P`.

## Main results

* `LocalTheory.exists_lids`: the class of a surface is a combination of those of the surfaces
  that are closed off by the lids.
* `LocalTheory.exists_closedOff`: the same, with only spheres on the other side of the slice.
-/

open Set Function Manifold Jordan Topology
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism hiding IsProductNear AgreeBelow

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- The surfaces `W` and `W'` agree, except at the heights between `-δ` and `δ` in the window `e`.
Between `-δ` and `0` the surface `W'` is the set `D` with the dots `P`, and it does not come near
the slice at height `0`. -/
structure IsClosedOff (e : ℂ × ℝ → ℂ × ℝ) (δ : ℝ) (D P : Set (ℂ × ℝ)) (W W' : S) : Prop where
  agree : ∀ p ∉ e '' {q | |q.2| < δ},
    (p ∈ L.carrier W' ↔ p ∈ L.carrier W) ∧ (p ∈ L.dots W' ↔ p ∈ L.dots W)
  lids : ∀ q : ℂ × ℝ, -δ < q.2 → q.2 < 0 →
    (e q ∈ L.carrier W' ↔ q ∈ D) ∧ (e q ∈ L.dots W' ↔ q ∈ P)
  exists_gap : ∃ η, 0 < η ∧ L.IsProductNear e ∅ η W'

omit [AddCommGroup V] in
/-- The caps do not come near the middle level. -/
theorem eighth_lt_of_mem_caps {q : ℂ × ℝ} (hq : q ∈ caps) : 1 / 8 < |q.2| := by
  by_contra! h1
  have h2 : ‖q.1‖ ^ 2 = capProfile q.2 := hq
  have h3 : q.2 ^ 2 ≤ (1 / 8) ^ 2 := by rw [← sq_abs]; gcongr
  rw [capProfile_of_le (by linarith)] at h2
  nlinarith [sq_nonneg ‖q.1‖]

/-- In the window around a disc, the levels below `-1 / 8` lie below a certain height. -/
theorem mul_arctan_lt_neg {δ t : ℝ} (hδ : 0 < δ) (h : 1 / 8 < |t|) (ht : t < 0) :
    δ / 2 * Real.arctan t < -(δ / 2 * Real.arctan (1 / 8)) := by
  rw [abs_of_neg ht] at h
  have h1 := Real.arctan_strictMono h
  rw [Real.arctan_neg] at h1
  nlinarith

variable {L} {e : ℂ × ℝ → ℂ × ℝ} {φ : ℂ → ℂ} {Y K : Set ℂ} {δ : ℝ} {W W₁ W' : S}

/-- If a surface is cut at one circle, and the result closed off, then the surface is closed
off. -/
theorem IsClosedOff.of_cut (he : IsWindow Ω e) (hδ : 0 < δ) (hφ : Injective φ) (hKφ : K ⊆ range φ)
    (hφY : ∀ z, φ z ∉ Y) (hW : L.IsProductNear e (Y ∪ K) δ W) {p : ℂ × ℝ} (hp : 1 / 8 < |p.2|)
    (hW₁ : L.LooksLike (neckWindow e φ δ) caps {p} W₁)
    (hWW : L.AgreeOff (neckWindow e φ δ) W W₁) {D P : Set (ℂ × ℝ)}
    (hD : D ⊆ {q | -(δ / 2 * Real.arctan (1 / 8)) < q.2}) (hP : P ⊆ D)
    (h : L.IsClosedOff e (δ / 2 * Real.arctan (1 / 8)) D P W₁ W') :
    L.IsClosedOff e δ (K ×ˢ Ioc (-δ) (-(δ / 2 * (Real.pi / 2))) ∪
        (fun q : ℂ × ℝ => (φ q.1, δ / 2 * Real.arctan q.2)) '' (caps ∩ {q | q.2 < 0}) ∪
          (Y ×ˢ Ioc (-δ) (-(δ / 2 * Real.arctan (1 / 8))) ∪ D))
      (P ∪ (fun q : ℂ × ℝ => (φ q.1, δ / 2 * Real.arctan q.2)) '' ({p} ∩ {q | q.2 < 0})) W W' := by
  have hδ2 := half_pos hδ
  set η := δ / 2 * Real.arctan (1 / 8)
  set m : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, δ / 2 * Real.arctan q.2)
  have hm : Injective m := fun q q' hq => Prod.ext (hφ (Prod.mk.inj hq).1)
    (Real.arctan_injective (mul_left_cancel₀ hδ2.ne' (Prod.mk.inj hq).2))
  have hηδ : η < δ := (le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _)
  have hη2 : η < δ / 2 * (Real.pi / 2) :=
    mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (1 / 8)) hδ2
  have hrange : ∀ q : ℂ × ℝ, e q ∈ range (neckWindow e φ δ) ↔ q ∈ range m := fun q =>
    ⟨fun ⟨x, hx⟩ => ⟨x, he.injective hx⟩, fun ⟨x, hx⟩ => ⟨x, congrArg e hx⟩⟩
  refine ⟨fun x hx => ?_, fun q hq hq0 => ?_, h.exists_gap⟩
  · have h1 : x ∉ range (neckWindow e φ δ) := by
      rintro ⟨y, rfl⟩
      exact hx ⟨_, abs_mul_arctan_lt hδ y.2, rfl⟩
    have h2 := h.agree x fun ⟨y, hy, hyx⟩ => hx ⟨y, lt_trans hy hηδ, hyx⟩
    exact ⟨h2.1.trans (hWW.mem_iff h1).1.symm, h2.2.trans (hWW.mem_iff h1).2.symm⟩
  · rcases lt_or_ge (-η) q.2 with h1 | h1
    · -- above the lid over the circle
      have h2 : ∀ A : Set (ℂ × ℝ), (∀ x ∈ A, 1 / 8 < |x.2|) → q ∉ m '' (A ∩ {q | q.2 < 0}) := by
        rintro A hA ⟨x, ⟨hx, hx0⟩, rfl⟩
        exact lt_asymm h1 (mul_arctan_lt_neg hδ (hA x hx) hx0)
      have h3 := h2 caps fun x => eighth_lt_of_mem_caps
      have h4 := h2 {p} fun x hx => hx ▸ hp
      have h5 : q ∉ K ×ˢ Ioc (-δ) (-(δ / 2 * (Real.pi / 2))) := fun h' => by linarith [h'.2.2]
      have h6 : q ∉ Y ×ˢ Ioc (-δ) (-η) := fun h' => by linarith [h'.2.2]
      have h7 := h.lids q h1 hq0
      simp only [mem_union, h3, h4, h5, h6, or_false, false_or]
      exact h7
    · -- at the heights of the lid over the circle
      have h2 : q ∉ D := fun h' => (hD h').not_ge h1
      have h3 : q ∉ P := fun h' => h2 (hP h')
      have h4 := h.agree (e q) fun ⟨y, hy, hyq⟩ => by
        rw [he.injective hyq] at hy
        exact (abs_lt.1 hy).1.not_ge h1
      simp only [mem_union, h2, h3, or_false, false_or]
      rw [h4.1, h4.2]
      by_cases h5 : q ∈ range m
      · obtain ⟨x, rfl⟩ := h5
        have h6 : m x ∉ K ×ˢ Ioc (-δ) (-(δ / 2 * (Real.pi / 2))) := fun h' => by
          have h7 : δ / 2 * Real.arctan x.2 ≤ _ := h'.2.2
          have := Real.neg_pi_div_two_lt_arctan x.2
          nlinarith
        have h7 : m x ∉ Y ×ˢ Ioc (-δ) (-η) := fun h' => hφY _ h'.1
        have h8 : x.2 < 0 := Real.arctan_lt_zero.1 (neg_of_mul_neg_right hq0 hδ2.le)
        simp only [h6, h7, or_false, false_or, hm.mem_set_image, mem_inter_iff, mem_ofPred_eq, h8,
          and_true]
        exact ⟨Set.ext_iff.1 hW₁.1 x, Set.ext_iff.1 hW₁.2 x⟩
      · have h6 : e q ∉ range (neckWindow e φ δ) := fun h' => h5 ((hrange q).1 h')
        have h7 := hW q.1 q.2 (abs_lt.2 ⟨hq, hq0.trans hδ⟩)
        have h8 : ∀ A, q ∉ m '' A := fun A h' => h5 (image_subset_range _ _ h')
        rw [← (hWW.mem_iff h6).1, ← (hWW.mem_iff h6).2]
        simp only [h8, or_false, h7.2, and_true]
        have h9 : q.1 ∈ K → q.2 ≤ -(δ / 2 * (Real.pi / 2)) := fun hqK => by
          obtain ⟨z, hz⟩ := hKφ hqK
          by_contra! h10
          have h11 : |q.2 / (δ / 2)| < Real.pi / 2 := by
            rw [abs_div, abs_of_pos hδ2, div_lt_iff₀ hδ2, mul_comm]
            exact abs_lt.2 ⟨h10, by nlinarith [Real.pi_pos]⟩
          refine h5 ⟨(z, Real.tan (q.2 / (δ / 2))), Prod.ext hz ?_⟩
          show δ / 2 * Real.arctan (Real.tan (q.2 / (δ / 2))) = q.2
          rw [Real.arctan_tan (abs_lt.1 h11).1 (abs_lt.1 h11).2, mul_div_cancel₀ _ hδ2.ne']
        rw [h7.1, mem_union, or_comm]
        simp only [mem_prod, mem_Ioc, hq, h1, true_and, and_true]
        exact or_congr (iff_self_and.2 h9) Iff.rfl

variable (L)

/-- **Closing off all circles of a slice.**  There are disjoint lids over finitely many disjoint
smooth circles such that every surface that is near the slice the product with the circles can be
closed off by them, and its class is a combination of those of the closed off surfaces, where each
lid carries at most one dot. -/
theorem exists_lids (he : IsWindow Ω e) {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite)
    (hd : 𝒞.PairwiseDisjoint id) (h : ∀ K ∈ 𝒞, IsSmoothCircle K) (hδ : 0 < δ) :
    ∃ (D : Set ℂ → Set (ℂ × ℝ)) (x : Set ℂ → ℂ × ℝ), (∀ K ∈ 𝒞, IsLid K δ (D K) ∧ x K ∈ D K) ∧
      𝒞.PairwiseDisjoint D ∧ ∀ W, L.IsProductNear e (⋃₀ 𝒞) δ W →
        (∃ W', L.IsClosedOff e δ (⋃ K ∈ 𝒞, D K) ∅ W W') ∧
          ∀ A : AddSubgroup V, (∀ 𝒟 ⊆ 𝒞, ∀ W', L.IsClosedOff e δ (⋃ K ∈ 𝒞, D K) (x '' 𝒟) W W' →
            L.cls W' ∈ A) → L.cls W ∈ A := by
  classical
  induction hn : 𝒞.ncard generalizing 𝒞 δ with
  | zero =>
    obtain rfl := (ncard_eq_zero hf).1 hn
    have key : ∀ W, L.IsProductNear e (⋃₀ ∅) δ W → L.IsClosedOff e δ (⋃ K ∈ (∅ : Set (Set ℂ)), ∅) ∅
        W W := fun W hW => by
      rw [sUnion_empty] at hW
      refine ⟨fun p _ => ⟨Iff.rfl, Iff.rfl⟩, fun q hq hq0 => ?_, δ, hδ, hW⟩
      have h1 := hW q.1 q.2 (abs_lt.2 ⟨hq, hq0.trans hδ⟩)
      simpa using h1
    refine ⟨fun _ => ∅, fun _ => 0, by simp, by simp, fun W hW => ⟨⟨W, key W hW⟩, fun A hA =>
      hA ∅ le_rfl W (by rw [image_empty]; exact key W hW)⟩⟩
  | succ n ih =>
    obtain ⟨K, hK, hKd⟩ := exists_innermost hf (nonempty_of_ncard_ne_zero (by omega)) hd h
    have hcl : IsClosed (⋃₀ (𝒞 \ {K})) :=
      (isCurveAt_sUnion hf.sdiff (hd.subset sdiff_subset) fun L hL => h L hL.1).1.isClosed
    have hU : ⋃₀ 𝒞 = ⋃₀ (𝒞 \ {K}) ∪ K := by
      rw [union_comm _ K, ← sUnion_insert K, insert_sdiff_singleton, insert_eq_of_mem hK]
    obtain ⟨φ, hφ, hφi, hφd, hKφ, hφK, hφY⟩ := exists_discChart hcl (h K hK) hKd
    have hn' : (𝒞 \ {K}).ncard = n := by
      rw [ncard_sdiff_singleton_of_mem hK, hn, Nat.add_sub_cancel]
    obtain ⟨D, x, hDx, hDd, hDW⟩ := ih hf.sdiff (hd.subset sdiff_subset) (fun L hL => h L hL.1)
      (arctan_eighth_pos hδ) hn'
    have hδ2 := half_pos hδ
    set η := δ / 2 * Real.arctan (1 / 8) with hη
    have hη0 : 0 < η := arctan_eighth_pos hδ
    have hηδ : η < δ := (le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _)
    set m : ℂ × ℝ → ℂ × ℝ := fun q => (φ q.1, δ / 2 * Real.arctan q.2)
    have hwin : IsWindow Ω (neckWindow e φ δ) := isWindow_neckWindow he hφ hφi hφd hδ
    have hemb : IsEmbedding φ := by
      have h1 : Continuous fun z : ℂ => (z, (0 : ℝ)) := by fun_prop
      have h2 : neckWindow e φ δ ∘ (fun z : ℂ => (z, (0 : ℝ))) =
          (e ∘ fun z : ℂ => (z, (0 : ℝ))) ∘ φ := by
        ext1 z
        simp [neckWindow]
      exact .of_comp hφ.continuous (he.contDiff.continuous.comp h1)
        (h2 ▸ hwin.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    set T := K ×ˢ Ioc (-δ) (-(δ / 2 * (Real.pi / 2))) ∪ m '' (caps ∩ {q | q.2 < 0})
    have hT : IsLid K δ T := (isLid_lowerCap hemb hKφ hφK hδ).extend (h K hK).1.isCompact.isClosed
      (by positivity) (by nlinarith [Real.pi_lt_four])
    have hT1 : ∀ q ∈ T, q.1 ∉ ⋃₀ (𝒞 \ {K}) ∧ q.2 ≤ -η := by
      rintro q (hq | ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩)
      · exact ⟨fun hq' => disjoint_left.1 hKd (subset_cell K hq.1) hq', hq.2.2.trans
          (neg_le_neg (mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two _).le hδ2.le))⟩
      · exact ⟨hφY z, (mul_arctan_lt_neg hδ (eighth_lt_of_mem_caps hz) ht).le⟩
    have hTd : ∀ K' ∈ 𝒞 \ {K}, Disjoint T (K' ×ˢ Ioc (-δ) (-η) ∪ D K') := fun K' hK' =>
      disjoint_left.2 fun q hq hq' => hq'.elim
        (fun h' => (hT1 q hq).1 (mem_sUnion_of_mem h'.1 hK'))
        fun h' => ((hDx K' hK').1.subset h').1.not_ge (hT1 q hq).2
    refine ⟨fun K' => if K' = K then T else K' ×ˢ Ioc (-δ) (-η) ∪ D K',
      fun K' => if K' = K then m (0, -1 / 4) else x K', fun K' hK' => ?_,
      fun K' hK' K'' hK'' hne => ?_, fun W hW => ?_⟩
    · by_cases h1 : K' = K
      · simp only [h1, if_true]
        exact ⟨hT, Or.inr ⟨(0, -1 / 4), ⟨capCentre_mem.2, by norm_num⟩, rfl⟩⟩
      · simp only [h1, if_false]
        have h2 := hDx K' ⟨hK', h1⟩
        exact ⟨h2.1.extend (h K' hK').1.isCompact.isClosed hη0 hηδ, Or.inr h2.2⟩
    · show Disjoint (ite _ _ _) (ite _ _ _)
      by_cases h1 : K' = K
      · rw [if_pos h1, if_neg fun h2 => hne (h1.trans h2.symm)]
        exact hTd K'' ⟨hK'', fun h2 => hne (h1.trans h2.symm)⟩
      · by_cases h2 : K'' = K
        · rw [if_neg h1, if_pos h2]
          exact (hTd K' ⟨hK', h1⟩).symm
        · rw [if_neg h1, if_neg h2]
          have h3 := hDx K' ⟨hK', h1⟩
          have h4 := hDx K'' ⟨hK'', h2⟩
          refine disjoint_left.2 ?_
          rintro q (hq | hq) (hq' | hq')
          · exact disjoint_left.1 (hd hK' hK'' hne) hq.1 hq'.1
          · exact (h4.1.subset hq').1.not_ge hq.2.2
          · exact (h3.1.subset hq).1.not_ge hq'.2.2
          · exact disjoint_left.1 (hDd ⟨hK', h1⟩ ⟨hK'', h2⟩ hne) hq hq'
    · rw [hU] at hW
      obtain ⟨W₁, W₂, h₁, h₂, a₁, a₂, hsum⟩ := L.exists_neckCut W hwin
        (hW.looksLike_neck hδ hφK hφY) capCentre_mem.1 (by norm_num) capCentre_mem.2 (by norm_num)
      have hUD : (⋃ K' ∈ 𝒞, if K' = K then T else K' ×ˢ Ioc (-δ) (-η) ∪ D K') =
          T ∪ (⋃₀ (𝒞 \ {K}) ×ˢ Ioc (-δ) (-η) ∪ ⋃ K' ∈ 𝒞 \ {K}, D K') := by
        ext q
        simp only [mem_iUnion₂, mem_union, mem_prod, mem_sUnion, exists_prop]
        constructor
        · rintro ⟨K', hK', hq⟩
          by_cases h1 : K' = K
          · rw [if_pos h1] at hq
            exact Or.inl hq
          · rw [if_neg h1] at hq
            exact Or.inr (hq.imp (fun h' => ⟨⟨K', ⟨hK', h1⟩, h'.1⟩, h'.2⟩) fun h' =>
              ⟨K', ⟨hK', h1⟩, h'⟩)
        · rintro (hq | ⟨⟨K', hK', hq⟩, hq'⟩ | ⟨K', hK', hq⟩)
          · exact ⟨K, hK, by rwa [if_pos rfl]⟩
          · exact ⟨K', hK'.1, by rw [if_neg (show K' ≠ K from hK'.2)]; exact Or.inl ⟨hq, hq'⟩⟩
          · exact ⟨K', hK'.1, by rw [if_neg (show K' ≠ K from hK'.2)]; exact Or.inr hq⟩
      have key : ∀ {p : ℂ × ℝ} {W₁ W' : S} {P : Set (ℂ × ℝ)}, 1 / 8 < |p.2| →
          L.LooksLike (neckWindow e φ δ) caps {p} W₁ → L.AgreeOff (neckWindow e φ δ) W W₁ →
          P ⊆ ⋃ K' ∈ 𝒞 \ {K}, D K' → L.IsClosedOff e η (⋃ K' ∈ 𝒞 \ {K}, D K') P W₁ W' →
          L.IsClosedOff e δ (⋃ K' ∈ 𝒞, if K' = K then T else K' ×ˢ Ioc (-δ) (-η) ∪ D K')
            (P ∪ m '' ({p} ∩ {q | q.2 < 0})) W W' := fun {p W₁ W' P} hp h₁ a₁ hP hW' => by
        rw [hUD]
        exact hW'.of_cut he hδ hφi hKφ hφY hW hp h₁ a₁ (iUnion₂_subset fun K' hK' q hq =>
          ((hDx K' hK').1.subset hq).1) hP
      obtain ⟨⟨W', hW'⟩, hA₁⟩ := hDW W₁ (hW.of_caps he hδ hKφ hφY (by norm_num) h₁ a₁)
      obtain ⟨-, hA₂⟩ := hDW W₂ (hW.of_caps he hδ hKφ hφY (by norm_num) h₂ a₂)
      have hup : m '' ({((0 : ℂ), (1 / 4 : ℝ))} ∩ {q | q.2 < 0}) = ∅ := by
        rw [image_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_singleton_left]
        norm_num
      have hlow : m '' ({((0 : ℂ), (-1 / 4 : ℝ))} ∩ {q | q.2 < 0}) = {m (0, -1 / 4)} := by
        rw [inter_eq_left.2 (singleton_subset_iff.2 (by norm_num)), image_singleton]
      have hx : ∀ 𝒟 ⊆ 𝒞 \ {K}, x '' 𝒟 ⊆ ⋃ K' ∈ 𝒞 \ {K}, D K' := by
        rintro 𝒟 h𝒟 _ ⟨K', hK', rfl⟩
        exact mem_biUnion (h𝒟 hK') (hDx K' (h𝒟 hK')).2
      have hx' : ∀ 𝒟 ⊆ 𝒞 \ {K}, (fun K' => if K' = K then m (0, -1 / 4) else x K') '' 𝒟 = x '' 𝒟 :=
        fun 𝒟 h𝒟 => image_congr fun K' hK' => if_neg (h𝒟 hK').2
      refine ⟨⟨W', ?_⟩, fun A hA => ?_⟩
      · have h3 := key (by norm_num) h₁ a₁ (empty_subset _) hW'
        rwa [hup, union_empty] at h3
      · rw [hsum]
        refine A.add_mem (hA₁ A fun 𝒟 h𝒟 W' hW' => ?_) (hA₂ A fun 𝒟 h𝒟 W' hW' => ?_)
        · refine hA 𝒟 (h𝒟.trans sdiff_subset) W' ?_
          have h3 := key (by norm_num) h₁ a₁ (hx 𝒟 h𝒟) hW'
          rwa [hup, union_empty, ← hx' 𝒟 h𝒟] at h3
        · refine hA (insert K 𝒟) (insert_subset hK (h𝒟.trans sdiff_subset)) W' ?_
          have h3 := key (by norm_num) h₂ a₂ (hx 𝒟 h𝒟) hW'
          rw [hlow, union_singleton, ← hx' 𝒟 h𝒟] at h3
          rw [image_insert_eq, if_pos rfl]
          exact h3

/-- **Surfaces with a given part below a slice.**  Let the window `b` be the part of `Ω` above the
slice.  There are disjoint lids over the circles of the slice, and surfaces that are closed off by
these lids and carry dots on any of them, such that the class of every surface with the given part
below the slice is a combination of those of the closed off surfaces with spheres added. -/
theorem exists_closedOff (he : IsWindow Ω e) {b : ℂ × ℝ → ℂ × ℝ} (hb : IsWindow Ω b)
    (heb : ∀ q, e q ∈ range b ↔ 0 < q.2) {B : Set (ℂ × ℝ)} (hB : IsCompact B) (hbB : range b ⊆ B)
    (heB : ∀ q, e q ∈ B → 0 ≤ q.2)
    {τ : S → ℕ → S} (hτ : ∀ (E W : S) (b : ℂ × ℝ → ℂ × ℝ), IsWindow Ω b →
      IsCompact (b ⁻¹' L.carrier W) → L.LooksLike b ∅ ∅ E → L.AgreeOff b W E →
        L.cls W ∈ AddSubgroup.closure (range fun n => L.cls (τ E n)))
    {𝒞 : Set (Set ℂ)} (hf : 𝒞.Finite) (hd : 𝒞.PairwiseDisjoint id) (h : ∀ K ∈ 𝒞, IsSmoothCircle K)
    (hδ : 0 < δ) {W₀ : S} (hW₀ : L.IsProductNear e (⋃₀ 𝒞) δ W₀)
    (hBW : ∀ p ∈ B, p ∈ L.carrier W₀ → p ∈ range b ∨ p ∈ e '' {q | q.2 = 0}) :
    ∃ (D : Set ℂ → Set (ℂ × ℝ)) (x : Set ℂ → ℂ × ℝ) (E : Set (Set ℂ) → S),
      (∀ K ∈ 𝒞, IsLid K δ (D K) ∧ x K ∈ D K) ∧ 𝒞.PairwiseDisjoint D ∧
      (∀ 𝒟 ⊆ 𝒞, L.carrier (E 𝒟) = L.carrier W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪
          e '' ⋃ K ∈ 𝒞, D K ∧
        L.dots (E 𝒟) = L.dots W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪ e '' (x '' 𝒟)) ∧
      ∀ W, (∀ p, p ∉ range b ∨ p ∈ e '' {q | q.2 < δ} →
          (p ∈ L.carrier W ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W ↔ p ∈ L.dots W₀)) →
        L.cls W ∈ AddSubgroup.closure {v | ∃ 𝒟 ⊆ 𝒞, ∃ n, L.cls (τ (E 𝒟) n) = v} := by
  obtain ⟨D, x, hDx, hDd, hDW⟩ := L.exists_lids he hf hd h hδ
  have hD : ∀ q ∈ ⋃ K ∈ 𝒞, D K, -δ < q.2 ∧ q.2 < 0 := fun q hq => by
    obtain ⟨K, hK, hq⟩ := mem_iUnion₂.1 hq
    exact (hDx K hK).1.subset hq
  -- the surfaces outside the window `b`
  have hout : ∀ {W W' : S} {P : Set (ℂ × ℝ)}, (∀ p, p ∉ range b ∨ p ∈ e '' {q | q.2 < δ} →
      (p ∈ L.carrier W ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W ↔ p ∈ L.dots W₀)) →
      P ⊆ ⋃ K ∈ 𝒞, D K → L.IsClosedOff e δ (⋃ K ∈ 𝒞, D K) P W W' → ∀ p ∉ range b,
        (p ∈ L.carrier W' ↔ p ∈ L.carrier W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪
          e '' ⋃ K ∈ 𝒞, D K) ∧
        (p ∈ L.dots W' ↔ p ∈ L.dots W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪ e '' P) := by
    intro W W' P hW hP hW' p hp
    by_cases hpe : p ∈ e '' {q | -δ < q.2}
    · have h1 : ∀ A : Set (ℂ × ℝ), p ∉ A \ (range b ∪ e '' {q | -δ < q.2}) := fun A h' =>
        h'.2 (Or.inr hpe)
      obtain ⟨q, hq, rfl⟩ := hpe
      simp only [mem_union, h1, false_or, he.injective.mem_set_image]
      rcases (not_lt.1 fun h' => hp ((heb q).2 h')).eq_or_lt with h2 | h2
      · obtain ⟨η, hη, hη'⟩ := hW'.exists_gap
        have h3 := hη' q.1 q.2 (by rwa [h2, abs_zero])
        have h4 : q ∉ ⋃ K ∈ 𝒞, D K := fun h' => (hD q h').2.ne h2
        exact ⟨iff_of_false (fun h' => h3.1.1 h') h4, iff_of_false h3.2 fun h' => h4 (hP h')⟩
      · exact hW'.lids q hq h2
    · have h1 : ∀ A ⊆ ⋃ K ∈ 𝒞, D K, p ∉ e '' A := fun A hA ⟨q, hq, hqp⟩ =>
        hpe ⟨q, (hD q (hA hq)).1, hqp⟩
      have h2 := hW'.agree p fun ⟨q, hq, hqp⟩ => hpe ⟨q, (abs_lt.1 (show |q.2| < δ from hq)).1, hqp⟩
      have h3 := hW p (Or.inl hp)
      simp only [mem_union, mem_sdiff, hp, hpe, h1 _ le_rfl, h1 P hP, or_false, not_false_eq_true,
        and_true]
      exact ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩
  -- their part in `b` is compact
  have hcpt : ∀ {W W' : S} {P : Set (ℂ × ℝ)}, (∀ p, p ∉ range b ∨ p ∈ e '' {q | q.2 < δ} →
      (p ∈ L.carrier W ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W ↔ p ∈ L.dots W₀)) →
      P ⊆ ⋃ K ∈ 𝒞, D K → L.IsClosedOff e δ (⋃ K ∈ 𝒞, D K) P W W' →
        IsCompact (b ⁻¹' L.carrier W') := by
    intro W W' P hW hP hW'
    have h1 : b ⁻¹' L.carrier W' = b ⁻¹' (B ∩ L.carrier W') := by
      rw [preimage_inter, preimage_eq_univ_iff.2 hbB, univ_inter]
    rw [h1, hb.isOpenEmbedding.isInducing.isCompact_preimage_iff]
    · exact hB.inter_right (L.isClosed W')
    · rintro p ⟨hpB, hp⟩
      by_contra h2
      rcases (hout hW hP hW' p h2).1.1 hp with h3 | ⟨q, hq, rfl⟩
      · rcases hBW p hpB h3.1 with h4 | ⟨q, hq, rfl⟩
        exacts [h2 h4, h3.2 (Or.inr ⟨q, by rw [mem_ofPred_eq, hq]; linarith, rfl⟩)]
      · exact (heB q hpB).not_gt (hD q hq).2
  -- the closed off surfaces
  have hself : ∀ p, p ∉ range b ∨ p ∈ e '' {q | q.2 < δ} →
      (p ∈ L.carrier W₀ ↔ p ∈ L.carrier W₀) ∧ (p ∈ L.dots W₀ ↔ p ∈ L.dots W₀) :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hne : ∀ A : Set (ℂ × ℝ), ∀ P ⊆ ⋃ K ∈ 𝒞, D K,
      b ⁻¹' (A \ (range b ∪ e '' {q | -δ < q.2}) ∪ e '' P) = ∅ := fun A P hP => by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    rcases hq with hq | ⟨q', hq', hqq⟩
    · exact hq.2 (Or.inl (mem_range_self q))
    · exact lt_asymm ((heb q').1 (hqq ▸ mem_range_self q)) (hD q' (hP hq')).2
  have hE : ∀ 𝒟, ∃ E, 𝒟 ⊆ 𝒞 → L.carrier E = L.carrier W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪
      e '' ⋃ K ∈ 𝒞, D K ∧
        L.dots E = L.dots W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪ e '' (x '' 𝒟) := fun 𝒟 => by
    obtain ⟨W', hW'⟩ := (hDW W₀ hW₀).1
    obtain ⟨E₀, hE₀, hWE⟩ := L.exists_implant W' hb rfl isClosed_empty (fun _ h => h.elim)
      (hcpt hself (empty_subset _) hW') (fun q hq => iff_of_false (notMem_empty q) hq) finite_empty
      (empty_subset _)
    have h1 : L.carrier E₀ = L.carrier W₀ \ (range b ∪ e '' {q | -δ < q.2}) ∪
        e '' ⋃ K ∈ 𝒞, D K := by
      ext p
      by_cases hp : p ∈ range b
      · obtain ⟨q, rfl⟩ := hp
        exact Set.ext_iff.1 (hE₀.1.trans (hne _ _ le_rfl).symm) q
      · rw [← (hWE.mem_iff hp).1, (hout hself (empty_subset _) hW' p hp).1]
    by_cases h𝒟 : 𝒟 ⊆ 𝒞
    · obtain ⟨E, hE, hE'⟩ := L.exists_change E₀ (L.isClosed E₀) (L.isSurfaceAt E₀) isCompact_empty
        (empty_subset _) (fun _ _ => Iff.rfl)
        (((L.finite_dots W₀).subset (sdiff_subset (t := range b ∪ e '' {q | -δ < q.2}))).union
          (((hf.subset h𝒟).image x).image e)) (by
        rintro p (hp | ⟨_, ⟨K, hK, rfl⟩, rfl⟩)
        · exact ⟨h1 ▸ Or.inl ⟨(L.dots_subset W₀ hp.1).1, hp.2⟩, (L.dots_subset W₀ hp.1).2⟩
        · exact ⟨h1 ▸ Or.inr (mem_image_of_mem e (mem_biUnion (h𝒟 hK) (hDx K (h𝒟 hK)).2)),
            he.range_subset (mem_range_self _)⟩)
      exact ⟨E, fun _ => ⟨hE.trans h1, hE'⟩⟩
    · exact ⟨E₀, fun h' => absurd h' h𝒟⟩
  choose E hE using hE
  refine ⟨D, x, E, hDx, hDd, hE, fun W hW => ?_⟩
  have hW' : L.IsProductNear e (⋃₀ 𝒞) δ W := fun y s hs => by
    have h1 := hW (e (y, s)) (Or.inr ⟨(y, s), (abs_lt.1 hs).2, rfl⟩)
    rw [h1.1, h1.2]
    exact hW₀ y s hs
  refine (hDW W hW').2 _ fun 𝒟 h𝒟 W' hW' => ?_
  have hx : x '' 𝒟 ⊆ ⋃ K ∈ 𝒞, D K := by
    rintro _ ⟨K, hK, rfl⟩
    exact mem_biUnion (h𝒟 hK) (hDx K (h𝒟 hK)).2
  obtain ⟨h1, h2⟩ := hE 𝒟 h𝒟
  refine AddSubgroup.closure_mono ?_ (hτ (E 𝒟) W' b hb (hcpt hW hx hW') ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro _ ⟨n, rfl⟩
    exact ⟨𝒟, h𝒟, n, rfl⟩
  · rw [h1, hne _ _ le_rfl]
  · rw [h2, hne _ _ hx]
  · ext p
    refine and_congr_left fun hp => ?_
    rw [h1, (hout hW hx hW' p hp).1]
  · ext p
    refine and_congr_left fun hp => ?_
    rw [h2, (hout hW hx hW' p hp).2]

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
