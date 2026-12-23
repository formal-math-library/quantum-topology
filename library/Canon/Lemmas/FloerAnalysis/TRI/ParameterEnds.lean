/-
The ends of a space of polygons with a parameter.
-/
import Canon.Lemmas.FloerAnalysis.TRI.VertexGluing

/-!
# Ends with a parameter

A space of pairs of a parameter and a polygon has two kinds of ends: at finitely many parameters
a polygon breaks at a vertex, and where the parameter runs off the structures no longer change,
so that the space is there a product of finitely many rigid polygons with a half line.  Then the
configurations of both kinds together are evenly many (Ozsváth and Szabó, Proposition 8.13).

## Main results

* `FloerAnalysis.natCast_card_add_eq_zero_of_parametrised_gluing`: the parity.
-/

open Set Filter Topology

noncomputable section

namespace FloerAnalysis

open GLUB

universe u v

variable {σ X : Type*} [MetricSpace X] [TopologicalSpace σ] [CompactSpace σ] {A : Type u}
  [TopologicalSpace A] {K : Type*} [TopologicalSpace K] [CompactSpace K] {ev : A → C(K, X)}

/-- The points with the parameter `1 < ℓ` that are given by it through `γ`. -/
def parameterEnd (ℓ : A → ℝ) (γ : ℝ → A) : Set A :=
  {a | 1 < ℓ a ∧ γ (ℓ a) = a}

omit [MetricSpace X] [TopologicalSpace σ] [CompactSpace σ] [CompactSpace K] in
/-- When finitely many of these sets cover the points with parameter above one and are disjoint,
each of them is open. -/
theorem isOpen_parameterEnd [T2Space A] {κ : Type*} [Finite κ] {ℓ : κ → A → ℝ} {γ : κ → ℝ → A}
    (hℓ : ∀ k, Continuous (ℓ k)) (hγ : ∀ k, ContinuousOn (γ k) (Ioi 1))
    (hdisj : Pairwise fun k k' => Disjoint (parameterEnd (ℓ k) (γ k)) (parameterEnd (ℓ k') (γ k')))
    (hcover : ∀ k a, 1 < ℓ k a → ∃ k', ℓ k' = ℓ k ∧ a ∈ parameterEnd (ℓ k') (γ k')) (k : κ) :
    IsOpen (parameterEnd (ℓ k) (γ k)) := by
  have hbig : IsOpen {a | 1 < ℓ k a} := isOpen_lt continuous_const (hℓ k)
  have hne : ∀ k', IsOpen {a | 1 < ℓ k' a ∧ γ k' (ℓ k' a) ≠ a} := fun k' =>
    ((((hγ k').comp (hℓ k').continuousOn fun a ha => ha).prodMk continuousOn_id)
      |>.isOpen_inter_preimage (isOpen_lt continuous_const (hℓ k'))
        isClosed_diagonal.isOpen_compl)
  have heq : parameterEnd (ℓ k) (γ k) =
      {a | 1 < ℓ k a} ∩ ⋂ k' : {k' // k' ≠ k ∧ ℓ k' = ℓ k},
        {a | 1 < ℓ k'.1 a ∧ γ k'.1 (ℓ k'.1 a) ≠ a} := by
    refine Subset.antisymm (fun a ha => ⟨ha.1, mem_iInter.2 fun k' => ⟨?_, fun e => ?_⟩⟩)
      fun a ha => ?_
    · rw [k'.2.2]; exact ha.1
    · exact disjoint_left.1 (hdisj k'.2.1) ⟨by rw [k'.2.2]; exact ha.1, e⟩ ha
    · obtain ⟨k', hk', hak⟩ := hcover k a ha.1
      rcases eq_or_ne k' k with rfl | hne'
      · exact hak
      · exact absurd hak.2 (mem_iInter.1 ha.2 ⟨k', hne', hk'⟩).2
  rw [heq]
  exact hbig.inter (isOpen_iInter_of_finite fun k' => hne k'.1)

/-- **Parity from gluing at vertices and the two directions of a parameter.** -/
theorem natCast_card_add_eq_zero_of_parametrised_gluing {ι κ : Type v} [Finite ι] [Finite κ]
    [T2Space A] [SecondCountableTopology A]
    (hA : ∀ a : A, ∃ Φ : OpenPartialHomeomorph A ℝ, a ∈ Φ.source)
    (hev : Continuous ev) {τ : A → ℝ} (hτ : Continuous τ) {τ₀ : ι → ℝ} {π : ι → σ → ℝ → K}
    {f₁ f₂ : ι → σ → ℝ → X} {x y z : ι → X} (h₁ : ∀ i, HasLimits (f₁ i) (x i) (y i))
    (h₂ : ∀ i, HasLimits (f₂ i) (y i) (z i))
    (hlim : ∀ i a, HasLimits (fun s t => ev a (π i s t)) (x i) (z i))
    (hne₁ : ∀ i, ∃ s t, f₁ i s t ≠ x i) (hne₂ : ∀ i, ∃ s t, f₂ i s t ≠ z i)
    (hc₁ : ∀ i, Continuous fun p : σ × ℝ => f₁ i p.1 p.2)
    (hc₂ : ∀ i, Continuous fun p : σ × ℝ => f₂ i p.1 p.2) {Φ : ι → A → ℝ → ℝ}
    (hΦ : ∀ i, IsCentre (fun a s t => ev a (π i s t)) (f₁ i) (f₂ i) (fun _ b => b) (Φ i))
    (hex : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a, |τ a - τ₀ i| ≤ ε ∧
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) ∧ Φ i a T = 0)
    (huniq : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a', |τ a - τ₀ i| ≤ ε →
      |τ a' - τ₀ i| ≤ ε →
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a (π i s t)) → Φ i a T = 0 →
      IsSplicedAt (f₁ i) (f₂ i) ε 0 T (fun s t => ev a' (π i s t)) → Φ i a' T = 0 → a = a')
    (hdiff : ∀ i j, i ≠ j → ∃ ε > 0, ∀ a, |τ a - τ₀ i| ≤ ε → |τ a - τ₀ j| ≤ ε →
      ¬ (IsNearVertex (f₁ i) (f₂ i) ε (fun s t => ev a (π i s t)) ∧
        IsNearVertex (f₁ j) (f₂ j) ε fun s t => ev a (π j s t)))
    {ℓ : κ → A → ℝ} {γ : κ → ℝ → A} (hℓ : ∀ k, Continuous (ℓ k))
    (hγ : ∀ k, ContinuousOn (γ k) (Ioi 1)) (hℓγ : ∀ k, ∀ g > 1, ℓ k (γ k g) = g)
    (hdisjoint : Pairwise fun k k' =>
      Disjoint (parameterEnd (ℓ k) (γ k)) (parameterEnd (ℓ k') (γ k')))
    (hcover : ∀ k a, 1 < ℓ k a → ∃ k', ℓ k' = ℓ k ∧ a ∈ parameterEnd (ℓ k') (γ k'))
    (hfar : ∀ i k, ∃ ε > 0, ∀ a, |τ a - τ₀ i| ≤ ε → ℓ k a ≤ 1)
    (hbreak : ∀ w : ℕ → A, (∃ p, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (w ∘ k) atTop (𝓝 p)) ∨
      (∃ i, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop, |τ (w (k n)) - τ₀ i| ≤ ε ∧
        IsNearVertex (f₁ i) (f₂ i) ε fun s t => ev (w (k n)) (π i s t)) ∨
      ∃ j, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => ℓ j (w (k n))) atTop atTop) :
    (Nat.card ι : ZMod 2) + Nat.card κ = 0 := by
  -- one width of the parameter for all configurations
  choose u hu Tu huq using huniq
  choose d hd hdj using hdiff
  choose f hf hfk using hfar
  obtain ⟨e, he, heu, hed, hef⟩ : ∃ e > 0, (∀ i, 2 * e ≤ u i) ∧
      (∀ i j (h : i ≠ j), 2 * e ≤ d i j h) ∧ ∀ i k, 2 * e ≤ f i k := by
    have h2 : ∀ {c : ℝ}, 0 < c → ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * e ≤ c := fun hc =>
      eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero 2)).eventually
          (eventually_le_nhds hc))
    have hev' : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ∈ Ioi (0 : ℝ) ∧ (∀ i, 2 * e ≤ u i) ∧
        (∀ i j (h : i ≠ j), 2 * e ≤ d i j h) ∧ ∀ i k, 2 * e ≤ f i k :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i => h2 (hu i)).and
        ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
          h2 (hd i j h)).and (eventually_all.2 fun i => eventually_all.2 fun k => h2 (hf i k))))
    exact hev'.exists.imp fun e h => ⟨h.1, h.2⟩
  -- near its parameter a configuration has a neck length
  set B : ι → Set A := fun i => {a | |τ a - τ₀ i| < 2 * e}
  have hB : ∀ i, IsOpen (B i) := fun i =>
    isOpen_lt ((hτ.sub continuous_const).abs) continuous_const
  choose L c hc hcont hlarge hglue hinj hlimit using fun i =>
    exists_vertex_length (A := B i) (ev := fun a => ev a.1) (π := π i)
      (S := {a | |τ a.1 - τ₀ i| < e}) (hev.comp continuous_subtype_val) (h₁ i) (h₂ i)
      (fun a => hlim i a.1) (hne₁ i) (hne₂ i) (hc₁ i) (hc₂ i) (Φ := fun a => Φ i a.1)
      ⟨(hΦ i).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
        fun a b r h => (hΦ i).shift a.1 b.1 r h, by
          obtain ⟨δ, hδ, h⟩ := (hΦ i).exists_unique
          exact ⟨δ, hδ, fun η hη => (h η hη).imp fun ε hε => ⟨hε.1, fun a => hε.2 a.1⟩⟩⟩
      (fun ε hε => by
        obtain ⟨T₀, hT₀⟩ := hex i (min ε (e / 2)) (lt_min hε (half_pos he))
        refine ⟨T₀, fun T hT => ?_⟩
        obtain ⟨a, ha, hs, h0⟩ := hT₀ T hT
        have hlt : |τ a - τ₀ i| < e := by
          linarith [ha.trans (min_le_right ε (e / 2))]
        exact ⟨⟨a, show |τ a - τ₀ i| < 2 * e by linarith⟩, hlt,
          hs.mono (lt_min hε (half_pos he)) (min_le_left _ _), h0⟩)
      ⟨u i, hu i, Tu i, fun T hT a a' hs h0 hs' h0' => Subtype.ext
        (huq i T hT a.1 a'.1 (a.2.le.trans (heu i)) (a'.2.le.trans (heu i)) hs h0 hs' h0')⟩
  obtain ⟨ε₀, hε₀, hεc, hεd⟩ : ∃ ε > 0, (∀ i, ε ≤ c i) ∧ ∀ i j (h : i ≠ j), ε ≤ d i j h := by
    have hev' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ (∀ i, ε ≤ c i) ∧
        ∀ i j (h : i ≠ j), ε ≤ d i j h :=
      eventually_mem_nhdsWithin.and ((eventually_all.2 fun i =>
        eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hc i))).and
          (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun h =>
            eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hd i j h))))
    exact hev'.exists.imp fun ε h => ⟨h.1, h.2⟩
  set L' : ι → A → ℝ := fun i => Function.extend Subtype.val (L i) 0
  have hL' : ∀ i (a : B i), L' i a.1 = L i a := fun i a =>
    Subtype.val_injective.extend_apply _ _ a
  let N : ι ⊕ κ → ℝ → Set A := fun q ε =>
    q.elim (fun i => {a | |τ a - τ₀ i| < e} ∩
        {a | IsNearVertex (f₁ i) (f₂ i) ε fun s t => ev a (π i s t)})
      fun k => {a | ε⁻¹ < ℓ k a} ∩ parameterEnd (ℓ k) (γ k)
  have hNB : ∀ i ε, N (.inl i) ε ⊆ B i := fun i ε a ha =>
    lt_trans (show |τ a - τ₀ i| < e from ha.1) (by linarith)
  have hends : GluedEnds N (fun q => q.elim L' ℓ) ε₀ := by
    refine ⟨hε₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w => ?_⟩
    · rintro (i | k) ε
      · exact (isOpen_lt ((hτ.sub continuous_const).abs) continuous_const).inter
          (isOpen_isNearVertex hev _ _ _ ε)
      · exact (isOpen_lt continuous_const (hℓ k)).inter
          (isOpen_parameterEnd hℓ hγ hdisjoint hcover k)
    · rintro (i | k) ε ε' hε hle a ha
      · exact ⟨ha.1, IsNearVertex.mono ha.2 hε hle⟩
      · exact ⟨(inv_anti₀ hε hle).trans_lt ha.1, ha.2⟩
    · rintro (i | k) (j | k') hne <;> refine disjoint_left.2 fun a ha ha' => ?_
      · have hij : i ≠ j := fun h => hne (congrArg Sum.inl h)
        have hi : |τ a - τ₀ i| < e := ha.1
        have hj : |τ a - τ₀ j| < e := ha'.1
        exact hdj i j hij a (by linarith [hed i j hij]) (by linarith [hed i j hij])
          ⟨IsNearVertex.mono ha.2 hε₀ (hεd i j hij), IsNearVertex.mono ha'.2 hε₀ (hεd i j hij)⟩
      · have hi : |τ a - τ₀ i| < e := ha.1
        exact (hfk i k' a (by linarith [hef i k'])).not_gt ha'.2.1
      · have hj : |τ a - τ₀ j| < e := ha'.1
        exact (hfk j k a (by linarith [hef j k])).not_gt ha.2.1
      · exact disjoint_left.1 (hdisjoint fun h => hne (congrArg Sum.inr h)) ha.2 ha'.2
    · rintro (i | k)
      · rintro a ha
        have hcw : ContinuousWithinAt (L i) (Subtype.val ⁻¹' N (.inl i) ε₀) ⟨a, hNB i _ ha⟩ :=
          (hcont i).mono (fun b (hb : (b : A) ∈ N (.inl i) ε₀) =>
            IsNearVertex.mono hb.2 hε₀ (hεc i)) ⟨a, hNB i _ ha⟩ ha
        have h : Tendsto (L' i ∘ Subtype.val)
            (𝓝[Subtype.val ⁻¹' N (.inl i) ε₀] (⟨a, hNB i _ ha⟩ : B i)) (𝓝 (L' i a)) := by
          rw [show L' i a = L i ⟨a, hNB i _ ha⟩ from hL' i ⟨a, hNB i _ ha⟩]
          exact Tendsto.congr (fun b => (hL' i b).symm) hcw
        rw [← tendsto_map'_iff, Subtype.val_injective.isEmbedding_induced.map_nhdsWithin_eq] at h
        rwa [image_preimage_eq_inter_range, Subtype.range_coe,
          inter_eq_left.2 (hNB i ε₀)] at h
      · exact (hℓ k).continuousOn
    · rintro (i | k) T
      · obtain ⟨ε, hε, h⟩ := hlarge i T
        exact ⟨ε, hε, fun a ha => (h ⟨a, hNB i ε ha⟩ ha.2).trans_eq (hL' i _).symm⟩
      · refine ⟨(|T| + 1)⁻¹, by positivity, fun a ha => ?_⟩
        have h : |T| + 1 < ℓ k a := by simpa using ha.1
        exact (le_abs_self T).trans_lt ((lt_add_one |T|).trans h)
    · rintro (i | k) ε hε
      · obtain ⟨T, hT⟩ := hglue i ε hε
        refine ⟨T, fun g hg => ?_⟩
        obtain ⟨a, ha, hn, hL⟩ := hT g hg
        exact ⟨a.1, ⟨ha, hn⟩, (hL' i a).trans hL⟩
      · refine ⟨max 1 ε⁻¹, fun g hg => ⟨γ k g, ?_, hℓγ k g ((le_max_left _ _).trans_lt hg)⟩⟩
        have h := hℓγ k g ((le_max_left _ _).trans_lt hg)
        exact ⟨show ε⁻¹ < ℓ k (γ k g) by rw [h]; exact (le_max_right _ _).trans_lt hg,
          show 1 < ℓ k (γ k g) by rw [h]; exact (le_max_left _ _).trans_lt hg, by rw [h]⟩
    · rintro (i | k)
      · obtain ⟨ε, hε, h⟩ := hinj i
        refine ⟨ε, hε, fun a ha a' ha' heq => congrArg Subtype.val
          (h (x₁ := ⟨a, hNB i ε ha⟩) ha.2 (x₂ := ⟨a', hNB i ε ha'⟩) ha'.2 ?_)⟩
        rw [← hL' i, ← hL' i]
        exact heq
      · refine ⟨1, one_pos, fun a ha a' ha' heq => ?_⟩
        rw [← ha.2.2, ← ha'.2.2]
        exact congrArg (γ k) heq
    · rintro (i | k) p
      · by_cases hp : p ∈ B i
        · obtain ⟨ε, hε, h⟩ := hlimit i ⟨p, hp⟩
          refine ⟨ε, hε, ?_⟩
          rw [← (hB i).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨p, hp⟩, eventually_map]
          exact h.mono fun b hb hn => hb hn.2
        · have hlt : e < |τ p - τ₀ i| :=
            lt_of_lt_of_le (by linarith) (not_lt.1 (show ¬|τ p - τ₀ i| < 2 * e from hp))
          refine ⟨1, one_pos, ?_⟩
          filter_upwards [((hτ.sub continuous_const).abs.tendsto p).eventually
            (eventually_gt_nhds hlt)] with a ha hn
          exact (not_lt.2 ha.le) hn.1
      · refine ⟨(|ℓ k p| + 1)⁻¹, by positivity, ?_⟩
        filter_upwards [((hℓ k).tendsto p).eventually
          (eventually_lt_nhds ((le_abs_self (ℓ k p)).trans_lt (lt_add_one _)))] with a ha hn
        have h : |ℓ k p| + 1 < ℓ k a := by simpa using hn.1
        linarith
    · rcases hbreak w with h | ⟨i, k, hk, h⟩ | ⟨j, k, hk, h⟩
      · exact .inl h
      · exact .inr ⟨.inl i, k, hk, fun ε hε => ((h ε hε).and (h (e / 2) (half_pos he))).mono
          fun n hn => ⟨show |τ (w (k n)) - τ₀ i| < e by linarith [hn.2.1], hn.1.2⟩⟩
      · -- one of the finitely many half lines occurs infinitely often
        obtain ⟨j', hjℓ, hj'⟩ : ∃ j', ℓ j' = ℓ j ∧
            ∃ᶠ n in atTop, w (k n) ∈ parameterEnd (ℓ j') (γ j') := by
          by_contra hno
          push Not at hno
          obtain ⟨n, hn, hn'⟩ := ((h.eventually_gt_atTop 1).and (eventually_all.2 fun j' =>
            (show ∀ᶠ n in atTop, ℓ j' = ℓ j → w (k n) ∉ parameterEnd (ℓ j') (γ j') from
              (em (ℓ j' = ℓ j)).elim (fun he' => (hno j' he').mono fun n hn _ => hn)
                fun he' => Eventually.of_forall fun n he'' => absurd he'' he'))).exists
          obtain ⟨j', hj₁, hj₂⟩ := hcover j _ hn
          exact hn' j' hj₁ hj₂
        obtain ⟨l, hl, hlmem⟩ := extraction_of_frequently_atTop hj'
        refine .inr ⟨.inr j', k ∘ l, hk.comp hl, fun ε hε => ?_⟩
        filter_upwards [(h.comp hl.tendsto_atTop).eventually_gt_atTop ε⁻¹] with n hn
        exact ⟨show ε⁻¹ < ℓ j' (w (k (l n))) by rw [hjℓ]; exact hn, hlmem n⟩
  simpa using hends.natCast_card_add_eq_zero hA

end FloerAnalysis
