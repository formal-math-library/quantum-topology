import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Displacement

/-!
# Families of compact submanifolds are locally trivial

A family of submanifolds of a Euclidean space, over any topological space of parameters, is given
near each of its points by equations which are smooth along the fibres and regular.  The points of
a compact part of a member are displaced in normal directions onto the members over the near
parameters, in exactly one way.

## Main definitions

* `FurtherTheorems.TopologicalCobordism.IsCutOut`: families given by equations.
* `FurtherTheorems.TopologicalCobordism.IsNormalMap`: displacements in normal directions.

## Main results

* `FurtherTheorems.TopologicalCobordism.IsCutOut.exists_isNormalMap`
-/

open Set Filter Function Metric Canon.Bordism
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.TopologicalCobordism

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : Type*}
  [TopologicalSpace P] {k : ℕ} {S : Set (V × P)}

/-- Near each of its points the set `S ⊆ V × P` consists of the zeros of a map to `ℝ^k` which is
smooth along the fibres with surjective derivatives. -/
def IsCutOut (k : ℕ) (S : Set (V × P)) : Prop :=
  ∀ p ∈ S, ∃ (f : V × P → EuclideanSpace ℝ (Fin k)) (O : Set (V × P)), IsOpen O ∧ p ∈ O ∧
    IsSmoothAlongFibres f O ∧ (∀ q ∈ O, Surjective (fibreDeriv f q)) ∧ ∀ q ∈ O, (q ∈ S ↔ f q = 0)

/-- The point `e` lies in normal direction from the point `w` of `A`. -/
def IsNormal (A : Set V) (w e : V) : Prop :=
  e - w ∈ (Submodule.span ℝ (tangentConeAt ℝ A w))ᗮ

theorem isNormal_self (A : Set V) (w : V) : IsNormal A w w := by
  simp [IsNormal]

variable [FiniteDimensional ℝ V]

/-- The tangent spaces of a family are the kernels of the derivatives of its equations. -/
theorem span_tangentConeAt_slice {f : V × P → EuclideanSpace ℝ (Fin k)} {O : Set (V × P)}
    (hO : IsOpen O) (hf : IsSmoothAlongFibres f O) (hs : ∀ q ∈ O, Surjective (fibreDeriv f q))
    (hS : ∀ q ∈ O, (q ∈ S ↔ f q = 0)) {q : V × P} (hq : q ∈ O) (hqS : q ∈ S) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) = (fibreDeriv f q).ker :=
  span_tangentConeAt_eq_ker ((hf.1 q hq).of_le (mod_cast le_top)) (hs q hq) ((hS q hq).1 hqS)
    (eventually_of_mem ((hO.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) fun _ he ↦ hS _ he)

/-- Near a point of a family, the points of one member are displaced in normal directions onto the
near members, in exactly one way and smoothly along the fibres. -/
theorem IsCutOut.exists_displacement (hS : IsCutOut k S) {w₀ : V} {s₀ : P} (hp : (w₀, s₀) ∈ S) :
    ∃ (N : Set (V × P)) (F : V × P → V) (B : Set V), IsOpen N ∧ (w₀, s₀) ∈ N ∧ IsOpen B ∧ w₀ ∈ B ∧
      F (w₀, s₀) = w₀ ∧ IsSmoothAlongFibres F N ∧
      (∀ q ∈ N, (q.1, s₀) ∈ S → (F q, q.2) ∈ S ∧ IsNormal {e | (e, s₀) ∈ S} q.1 (F q)) ∧
      ∀ q ∈ N, (q.1, s₀) ∈ S → ∀ e ∈ B, (e, q.2) ∈ S →
        IsNormal {e | (e, s₀) ∈ S} q.1 e → e = F q := by
  obtain ⟨f, O, hO, hpO, hf, hs, hfS⟩ := hS _ hp
  obtain ⟨N, F, B, hN, hpN, hB, hwB, hF₀, hF, hFN, huniq⟩ :=
    TopologicalCobordism.exists_displacement hO hf hs hpO ((hfS _ hpO).1 hp)
  obtain ⟨u, v, hu, hwu, hv, hsv, huv⟩ := mem_nhds_prod_iff'.1 (hO.mem_nhds hpO)
  have hk : ∀ q ∈ N, (q.1, s₀) ∈ S → Submodule.span ℝ (tangentConeAt ℝ {e | (e, s₀) ∈ S} q.1) =
      (fibreDeriv f (q.1, s₀)).ker := fun q hq hqS ↦
    span_tangentConeAt_slice hO hf hs hfS (hFN q hq).1 hqS
  refine ⟨N ∩ Prod.snd ⁻¹' v, F, B ∩ u, hN.inter (hv.preimage continuous_snd), ⟨hpN, hsv⟩,
    hB.inter hu, ⟨hwB, hwu⟩, hF₀, isSmoothAlongFibres_mono hF inter_subset_left,
    fun q hq hqS ↦ ⟨(hfS _ (hFN q hq.1).2.1).2 (hFN q hq.1).2.2.1, ?_⟩,
    fun q hq hqS e he heS hn ↦ ?_⟩
  · rw [IsNormal, hk q hq.1 hqS]
    exact (hFN q hq.1).2.2.2
  · rw [IsNormal, hk q hq.1 hqS] at hn
    have heO : (e, q.2) ∈ O := huv ⟨he.2, hq.2⟩
    exact huniq q hq.1 e he.1 heO ((hfS _ heO).1 heS) hn

/-- Near a point of a member, every point lies in normal direction from exactly one near point of
the member, which depends smoothly on it. -/
theorem IsCutOut.exists_foot (hS : IsCutOut k S) {w₀ : V} {s₀ : P} (hp : (w₀, s₀) ∈ S) :
    ∃ (B : Set V) (ζ : V → V), IsOpen B ∧ w₀ ∈ B ∧ ContDiffOn ℝ ∞ ζ B ∧
      (∀ e ∈ B, (ζ e, s₀) ∈ S ∧ IsNormal {e | (e, s₀) ∈ S} (ζ e) e) ∧
      ∀ w ∈ B, (w, s₀) ∈ S → ∀ e ∈ B, IsNormal {e | (e, s₀) ∈ S} w e → w = ζ e := by
  obtain ⟨f, O, hO, hpO, hf, hs, hfS⟩ := hS _ hp
  obtain ⟨B, ζ, hB, hwB, hBO, hζ, hζB, huniq⟩ := TopologicalCobordism.exists_foot
    (g := fun e ↦ f (e, s₀)) (hO.preimage (Continuous.prodMk_left s₀))
    (fun e he ↦ (hf.1 (e, s₀) he).contDiffWithinAt) (fun w hw ↦ hs (w, s₀) hw) hpO
    ((hfS _ hpO).1 hp)
  have hk : ∀ w, (w, s₀) ∈ O → (w, s₀) ∈ S → Submodule.span ℝ (tangentConeAt ℝ
      {e | (e, s₀) ∈ S} w) = (fderiv ℝ (fun e ↦ f (e, s₀)) w).ker := fun w hw hwS ↦
    span_tangentConeAt_slice hO hf hs hfS hw hwS
  refine ⟨B, ζ, hB, hwB, hζ, fun e he ↦ ?_, fun w hw hwS e he hn ↦ ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hζB e he
    have h := (hfS (ζ e, s₀) h₁).2 h₂
    exact ⟨h, by rwa [IsNormal, hk _ h₁ h]⟩
  · rw [IsNormal, hk w (hBO hw) hwS] at hn
    exact huniq w hw ((hfS _ (hBO hw)).1 hwS) e he hn

/-- The map `F` displaces the points of the part `K` of the member over `s₀`, by less than `δ` and
in normal directions, onto the members over the parameters in `U`. -/
structure IsNormalMap (S : Set (V × P)) (s₀ : P) (K : Set V) (δ : ℝ) (U : Set P) (F : V × P → V) :
    Prop where
  mem : ∀ w ∈ K, ∀ s ∈ U, (F (w, s), s) ∈ S
  dist_lt : ∀ w ∈ K, ∀ s ∈ U, dist (F (w, s)) w < δ
  isNormal : ∀ w ∈ K, ∀ s ∈ U, IsNormal {e | (e, s₀) ∈ S} w (F (w, s))
  eq_of_isNormal : ∀ w ∈ K, ∀ s ∈ U, ∀ e, (e, s) ∈ S → dist e w < δ →
    IsNormal {e | (e, s₀) ∈ S} w e → e = F (w, s)
  exists_smooth : ∀ w ∈ K, ∀ s ∈ U, ∃ (N : Set (V × P)) (F' : V × P → V), IsOpen N ∧ (w, s) ∈ N ∧
    IsSmoothAlongFibres F' N ∧ ∀ q ∈ N, q.1 ∈ K → q.2 ∈ U → F q = F' q
  exists_foot : ∀ w ∈ K, ∃ ζ : V → V, ContDiffOn ℝ ∞ ζ (ball w (2 * δ)) ∧
    ∀ w' ∈ ball w (2 * δ), (w', s₀) ∈ S → ∀ e ∈ ball w (2 * δ),
      IsNormal {e | (e, s₀) ∈ S} w' e → w' = ζ e

open Classical in
/-- **Local triviality.** The points of a compact part of a member are displaced in normal
directions onto the near members, and all points near the compact part are displaced points of the
member. -/
theorem IsCutOut.exists_isNormalMap (hS : IsCutOut k S) {s₀ : P} {K : Set V} (hK : IsCompact K)
    (hKS : ∀ w ∈ K, (w, s₀) ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (U : Set P) (F : V × P → V) (A : Set V), 0 < δ ∧ δ ≤ ε ∧ IsOpen U ∧ s₀ ∈ U ∧
      IsNormalMap S s₀ K δ U F ∧ IsOpen A ∧ K ⊆ A ∧
        ∀ e ∈ A, ∃ w, (w, s₀) ∈ S ∧ dist e w < δ ∧ IsNormal {e | (e, s₀) ∈ S} w e := by
  choose N F B hN hwN hB hwB hF₀ hF hFS huniq using
    fun w : K ↦ hS.exists_displacement (hKS w w.2)
  choose B' ζ hB' hwB' hζ hζS hζu using fun w : K ↦ hS.exists_foot (hKS w w.2)
  choose u v hu hwu hv hsv huv using fun w : K ↦ mem_nhds_prod_iff'.1 ((hN w).mem_nhds (hwN w))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun w ↦ u w ∩ B w) (fun w ↦ (hu w).inter (hB w))
    fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, hwu _, hwB _⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : t ↦ u i ∩ B i) (fun w ↦ (hu w).inter (hB w)) fun w hw ↦ by
      obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (ht hw)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, h⟩
  obtain ⟨δ₂, hδ₂, hb₂⟩ := lebesgue_number_lemma_of_metric hK hB'
    fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, hwB' _⟩
  set δ := min ε (min δ₁ (δ₂ / 2))
  have hδ : 0 < δ := lt_min hε (lt_min hδ₁ (half_pos hδ₂))
  have hδ₁' : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂' : 2 * δ ≤ δ₂ := by
    linarith [(min_le_right ε (min δ₁ (δ₂ / 2))).trans (min_le_right _ _)]
  -- displaced points exist over near parameters
  have hex : ∀ᶠ s in 𝓝 s₀, ∀ w ∈ K, ∃ e, (e, s) ∈ S ∧ dist e w < δ ∧
      IsNormal {e | (e, s₀) ∈ S} w e := by
    have h : ∀ᶠ s in 𝓝 s₀, ∀ w ∈ K, w ∈ K → ∃ e, (e, s) ∈ S ∧ dist e w < δ ∧
        IsNormal {e | (e, s₀) ∈ S} w e := by
      refine hK.eventually_forall_of_forall_eventually fun w hw ↦ ?_
      have hc : ContinuousAt (fun q : V × P ↦ dist (F ⟨w, hw⟩ q) q.1) (w, s₀) :=
        ((continuousOn_of_isSmoothAlongFibres (hF ⟨w, hw⟩)).continuousAt
          ((hN _).mem_nhds (hwN ⟨w, hw⟩))).dist continuousAt_fst
      have h₀ : dist (F ⟨w, hw⟩ (w, s₀)) w < δ := by rwa [hF₀ ⟨w, hw⟩, dist_self]
      filter_upwards [(continuous_swap.tendsto (s₀, w)).eventually ((hN _).mem_nhds (hwN ⟨w, hw⟩)),
        (continuous_swap.tendsto (s₀, w)).eventually (hc.eventually_lt continuousAt_const h₀)]
        with q hq hq' hqK
      exact ⟨_, (hFS _ q.swap hq (hKS _ hqK)).1, hq', (hFS _ q.swap hq (hKS _ hqK)).2⟩
    exact h.mono fun s hs w hw ↦ hs w hw hw
  obtain ⟨U₁, hU₁, hU₁o, hsU₁⟩ := _root_.eventually_nhds_iff.1 hex
  let U : Set P := U₁ ∩ ⋂ i ∈ t, v i
  have hU : IsOpen U := hU₁o.inter (isOpen_biInter_finset fun i _ ↦ hv i)
  let G : V × P → V := fun q ↦ if h : ∃ e, (e, q.2) ∈ S ∧ dist e q.1 < δ ∧
    IsNormal {e | (e, s₀) ∈ S} q.1 e then h.choose else q.1
  have hG : ∀ w ∈ K, ∀ s ∈ U, (G (w, s), s) ∈ S ∧ dist (G (w, s)) w < δ ∧
      IsNormal {e | (e, s₀) ∈ S} w (G (w, s)) := fun w hw s hs ↦ by
    have h := hU₁ s hs.1 w hw
    rw [show G (w, s) = h.choose from dif_pos h]
    exact h.choose_spec
  have hGu : ∀ w ∈ K, ∀ s ∈ U, ∃ i : K, (w, s) ∈ N i ∧ ∀ e, (e, s) ∈ S → dist e w < δ →
      IsNormal {e | (e, s₀) ∈ S} w e → e = F i (w, s) := fun w hw s hs ↦ by
    obtain ⟨i, hi⟩ := hb₁ w hw
    have hm : (w, s) ∈ N i := huv i ⟨(hi (mem_ball_self hδ₁)).1, mem_iInter₂.1 hs.2 i i.2⟩
    exact ⟨i, hm, fun e he hd hn ↦ huniq i (w, s) hm (hKS w hw) e
      (hi (mem_ball.2 (hd.trans_le hδ₁'))).2 he hn⟩
  have huq : ∀ w ∈ K, ∀ s ∈ U, ∀ e, (e, s) ∈ S → dist e w < δ →
      IsNormal {e | (e, s₀) ∈ S} w e → e = G (w, s) := fun w hw s hs e he hd hn ↦ by
    obtain ⟨i, -, hi⟩ := hGu w hw s hs
    obtain ⟨h₁, h₂, h₃⟩ := hG w hw s hs
    exact (hi e he hd hn).trans (hi _ h₁ h₂ h₃).symm
  have hmap : IsNormalMap S s₀ K δ U G := by
    refine ⟨fun w hw s hs ↦ (hG w hw s hs).1, fun w hw s hs ↦ (hG w hw s hs).2.1,
      fun w hw s hs ↦ (hG w hw s hs).2.2, huq, fun w hw s hs ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨i, hm, hi⟩ := hGu w hw s hs
      obtain ⟨h₁, h₂, h₃⟩ := hG w hw s hs
      refine ⟨N i ∩ (fun q ↦ dist (F i q) q.1) ⁻¹' Iio δ, F i,
        (continuous_dist.comp_continuousOn ((continuousOn_of_isSmoothAlongFibres (hF i)).prodMk
          continuous_fst.continuousOn)).isOpen_inter_preimage (hN i) isOpen_Iio, ⟨hm, ?_⟩,
        isSmoothAlongFibres_mono (hF i) inter_subset_left, fun q hq hqK hqU ↦ ?_⟩
      · show dist (F i (w, s)) w < δ
        rwa [← hi _ h₁ h₂ h₃]
      · obtain ⟨h₁, h₂⟩ := hFS i q hq.1 (hKS _ hqK)
        exact (huq q.1 hqK q.2 hqU _ h₁ hq.2 h₂).symm
    · obtain ⟨j, hj⟩ := hb₂ w hw
      have hs := (ball_subset_ball hδ₂').trans hj
      exact ⟨ζ j, (hζ j).mono hs, fun w' hw' hwS e he hn ↦ hζu j w' (hs hw') hwS e (hs he) hn⟩
  refine ⟨δ, U, G, ⋃ w : K, B' w ∩ (fun e ↦ dist e (ζ w e)) ⁻¹' Iio δ, hδ, min_le_left _ _, hU,
    ⟨hsU₁, mem_iInter₂.2 fun i _ ↦ hsv i⟩, hmap, isOpen_iUnion fun w ↦
      (continuous_dist.comp_continuousOn (continuousOn_id.prodMk
        (hζ w).continuousOn)).isOpen_inter_preimage (hB' w) isOpen_Iio,
    fun w hw ↦ mem_iUnion.2 ⟨⟨w, hw⟩, hwB' ⟨w, hw⟩, ?_⟩, fun e he ↦ ?_⟩
  · have h : w = ζ ⟨w, hw⟩ w := hζu ⟨w, hw⟩ w (hwB' ⟨w, hw⟩) (hKS w hw) w (hwB' ⟨w, hw⟩)
      (isNormal_self _ w)
    show dist w (ζ ⟨w, hw⟩ w) < δ
    rwa [← h, dist_self]
  · obtain ⟨w, hw, hd⟩ := mem_iUnion.1 he
    exact ⟨ζ w e, (hζS w e hw).1, hd, (hζS w e hw).2⟩

end FurtherTheorems.TopologicalCobordism
