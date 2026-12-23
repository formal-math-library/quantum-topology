/-
The leaves of the model of a node.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.RoomStep
import Canon.Lemmas.DiscEmbedding.HandleModel.LastStage

/-!
# The leaves of the model of a node

The model of a node ends on sockets, each leaf read at twice the thickness of the reading; above
it, in the room left by the model, lie a box of the socket and the part which hangs on the socket
shifted there, and nothing else is left to be covered.

## Main definitions

* `DiscEmbedding.NodeLeaves`: the leaf condition.

## Main results

* `DiscEmbedding.isSigmaClosed_nodeLeaves`: it holds for separated families together.
* `DiscEmbedding.exists_nodeLeaves`: thin rooms about sockets and parts satisfy it.
-/

open Set Metric Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open StageEmbedding (stageFibre)

variable {M : Type*} [TopologicalSpace M]

/-- Leaves on some of the sockets, read at twice their thickness, with the boxes and parts above
them in the room and nothing else to be covered. -/
def NodeLeaves {μ : Type} (sock : μ → ℂ × ℂ → M) (part : ℝ → μ → Set M) (δ : ℝ) :
    LeafCondition M := fun ι α U Q =>
  ∃ (f : ι → μ) (η ν : ι → ℝ), Injective f ∧
    (∀ i, η i ∈ Ioo 0 (δ / 3) ∧ |ν i| = 1 ∧
      EqOn (α i) (socketReading (sock (f i)) (η i) (2 * η i) (ν i)) handleEdge ∧
      (∀ (s ρ : ℝ) (u : ℂ), ρ ∈ Ioc (2 * η i) (3 * η i) → ‖u‖ ≤ 2 * η i →
        stateCollar (sock (f i)) 1 s ρ u ∈ U) ∧
      part (2 * η i) (f i) \ range (fun s : ℝ => shiftCircle (sock (f i)) (2 * η i) ((s : ℂ), 0))
        ⊆ U) ∧
    Q ⊆ ⋃ i, part (2 * η i) (f i)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]

omit [TopologicalSpace M] [ChartedSpace HM M] in
theorem stateCollar_one (C : ℂ × ℂ → M) (s ρ : ℝ) (u : ℂ) :
    stateCollar C 1 s ρ u = C (⟨s, u.re⟩, ⟨ρ, u.im⟩) := by
  simp [stateCollar]

/-- A point at a level off `σ` is not on the circle at level `σ`. -/
theorem IsTube.notMem_range_shiftCircle {C : ℂ × ℂ → M} (hC : IsTube J circlePeriods C) {σ : ℝ}
    {p : ℂ × ℂ} (hp : p.2.re ≠ σ) :
    C p ∉ range fun s : ℝ => DiscEmbedding.shiftCircle C σ ((s : ℂ), 0) := by
  rintro ⟨s, hs⟩
  have h := ((hC.eq_iff _ _).1 hs).1
  simp only [zero_add] at h
  exact hp (by rw [← h, Complex.ofReal_re])

/-- Node leaves hold for separated families together. -/
theorem isSigmaClosed_nodeLeaves {μ : Type} {sock : μ → ℂ × ℂ → M} {part : ℝ → μ → Set M}
    {δ : ℝ} (hsock : ∀ c, IsTube J circlePeriods (sock c))
    (hmark : ∀ c, ∀ ε ∈ Ioo (0 : ℝ) δ, sock c (0, (δ : ℂ)) ∈ part ε c) :
    IsSigmaClosed (NodeLeaves sock part δ) := by
  intro P ι κ e α β U Q V R _ _ heq hV hVU _ hQ h
  choose f η ν hinj hleaf hcov using h
  let p : κ → P := fun k => (e.symm k).1
  let i : ∀ k, ι (p k) := fun k => (e.symm k).2
  have hek : ∀ k, e ⟨p k, i k⟩ = k := fun k => e.apply_symm_apply k
  refine ⟨fun k => f _ (i k), fun k => η _ (i k), fun k => ν _ (i k), fun k l hkl => ?_,
    fun k => ?_, fun y hy => ?_⟩
  · -- the points at the top level tell the leaves apart
    have hm : ∀ q j, sock (f q j) (0, (δ : ℂ)) ∈ V q := fun q j => by
      obtain ⟨hη, -, -, -, hpart⟩ := hleaf q j
      refine hpart ⟨hmark _ _ ⟨by linarith [hη.1], by linarith [hη.1, hη.2]⟩,
        (hsock _).notMem_range_shiftCircle ?_⟩
      simp only [Complex.ofReal_re]
      linarith [hη.1, hη.2]
    refine e.symm.injective ?_
    suffices hσ : Injective fun x : Σ q, ι q => f x.1 x.2 from hσ hkl
    rintro ⟨q, a⟩ ⟨q', b⟩ hab
    obtain rfl : q = q' := by_contra fun hne =>
      disjoint_left.1 (hV hne) (hm q a) ((show f q a = f q' b from hab) ▸ hm q' b)
    exact congrArg _ (hinj q hab)
  · obtain ⟨hη, hν, hα, hbox, hpart⟩ := hleaf (p k) (i k)
    refine ⟨hη, hν, ?_, fun s ρ u h1 h2 => hVU _ (hbox s ρ u h1 h2), hpart.trans (hVU _)⟩
    have he := heq (p k) (i k)
    rw [hek] at he
    exact he.symm.trans hα
  · obtain ⟨q, hq⟩ := mem_iUnion.1 (hQ hy)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov q hq)
    refine mem_iUnion.2 ⟨e ⟨q, j⟩, ?_⟩
    show y ∈ part (2 * η _ (e.symm (e ⟨q, j⟩)).2) (f _ (e.symm (e ⟨q, j⟩)).2)
    rw [e.symm_apply_apply]
    exact hj

variable [T2Space M]

/-- **Node leaves in thin rooms.** Sockets with apart cores and parts which make up `Z` with
their collars satisfy the leaf condition in every thin neighbourhood of `Z` less what is up to
twice a small thickness. -/
theorem exists_nodeLeaves {μ ι : Type} [Finite ι] {sock : μ → ℂ × ℂ → M}
    {part : ℝ → μ → Set M} {δ : ℝ} (hδ : 0 < δ) (hsock : ∀ c, IsTube J circlePeriods (sock c))
    (g : ι → μ) (hg : Injective g)
    (hapart : Pairwise fun i j => ∀ s t : ℝ, sock (g i) ((s : ℂ), 0) ≠ sock (g j) ((t : ℂ), 0))
    {Z : Set M} (hZ : ∀ ε ∈ Ioo (0 : ℝ) δ,
      Z = (⋃ i, rimCollar (sock (g i)) ε) ∪ ⋃ i, part ε (g i))
    (hpart : ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ i j, part ε (g j) ∩ rimCollar (sock (g i)) ε ⊆
      range fun s : ℝ => shiftCircle (sock (g j)) ε ((s : ℂ), 0))
    (hcol : ∀ i, ∃ δ' > (0 : ℝ), ∀ z w : ℂ, |z.im| < δ' → ‖w‖ < δ' →
      sock (g i) (z, w) ∈ Z → z.im = 0 ∧ w.im = 0 ∧ 0 ≤ w.re) :
    ∃ κ₀ > (0 : ℝ), ∀ κ ∈ Ioc 0 κ₀, ∀ W : Set M, IsOpen W → Z ⊆ W →
      ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc 0 η₀, ∀ ν : ι → ℝ, (∀ i, |ν i| = 1) →
        NodeLeaves sock part δ ι (fun i => socketReading (sock (g i)) η (2 * η) (ν i))
          (W \ ⋃ i, lowBox (sock (g i)) κ (2 * η))
          (Z \ ⋃ i, lowBox (sock (g i)) κ (2 * η)) := by
  have hev : ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      (∀ i j, i ≠ j → Disjoint (tubeBox (sock (g i)) κ) (tubeBox (sock (g j)) κ)) ∧
      ∀ i, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → sock (g i) p ∈ Z →
        p.1.im = 0 ∧ p.2.im = 0 ∧ 0 ≤ p.2.re := by
    refine Filter.Eventually.and
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)
      (Filter.eventually_all.2 fun i => ?_)
    · by_cases hij : i = j
      · exact .of_forall fun _ hne => (hne hij).elim
      obtain ⟨a, ha, hd⟩ := exists_disjoint_tubeBox (hsock (g i)) (hsock (g j)) (hapart hij)
      filter_upwards [Ioc_mem_nhdsGT ha] with κ hκ
      exact fun _ => hd.mono (tubeBox_mono _ hκ.2) (tubeBox_mono _ hκ.2)
    · obtain ⟨a, ha, hd⟩ := hcol i
      filter_upwards [Ioo_mem_nhdsGT ha] with κ hκ p h1 h2 hp
      exact hd p.1 p.2 (h1.trans_lt hκ.2) (h2.trans_lt hκ.2) hp
  obtain ⟨κ₀, hκ₀, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  refine ⟨κ₀, hκ₀, fun κ hκ W hW hZW => ?_⟩
  obtain ⟨hdisj, hray⟩ := hsmall hκ
  have hwide : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ p : ℂ × ℂ, |p.1.im| ≤ 6 * η → ‖p.2‖ ≤ 6 * η →
      sock (g i) p ∈ W := by
    refine Filter.eventually_all.2 fun i => ?_
    obtain ⟨a, ha, hin⟩ := (hsock (g i)).exists_circle_mem hW fun t => hZW (by
      rw [hZ (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩]
      exact Or.inl (mem_iUnion.2 ⟨i, t, 0, ⟨le_rfl, (half_pos hδ).le⟩, by simp⟩))
    filter_upwards [Ioo_mem_nhdsGT (div_pos ha (by norm_num : (0 : ℝ) < 6))] with η hη p h1 h2
    exact hin p.1 p.2 (by linarith [hη.2]) (by linarith [hη.2])
  obtain ⟨ηW, hηW, hwide'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hwide
  refine ⟨min (min ηW (κ / 6)) (δ / 4),
    lt_min (lt_min hηW (by linarith [hκ.1])) (by linarith), fun η hη ν hν => ?_⟩
  simp only [mem_Ioc, le_min_iff] at hη
  obtain ⟨hη0, ⟨hηW', hηκ⟩, hηδ⟩ := hη
  have hεδ : 2 * η ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  refine ⟨g, fun _ => η, ν, hg, fun i => ⟨⟨hη0, by linarith⟩, hν i, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro s ρ u hρ hu
    rw [stateCollar_one]
    set p : ℂ × ℂ := (⟨s, u.re⟩, ⟨ρ, u.im⟩) with hp
    have h1 : |p.1.im| ≤ 2 * η := (Complex.abs_re_le_norm u).trans hu
    have h2 : ‖p.2‖ ≤ 5 * η := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |ρ| + |u.im| ≤ _
      rw [abs_of_nonneg (by linarith [hρ.1])]
      linarith [(Complex.abs_im_le_norm u).trans hu, hρ.2]
    refine ⟨hwide' ⟨hη0, hηW'⟩ i p (by linarith) (by linarith), fun hm => ?_⟩
    obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hm
    by_cases hij : i = j
    · subst hij
      have hpq := ((hsock (g i)).eq_iff _ _).1 he
      have hre := hq.2.2
      rw [hpq.1] at hre
      exact absurd hre (not_le.2 hρ.1)
    · exact disjoint_left.1 (hdisj i j hij) ⟨p, ⟨by linarith, by linarith⟩, rfl⟩
        ⟨q, ⟨hq.1, hq.2.1⟩, he⟩
  · rintro y ⟨hy, hyc⟩
    have hyZ : y ∈ Z := (hZ _ hεδ).superset (Or.inr (mem_iUnion.2 ⟨i, hy⟩))
    refine ⟨hZW hyZ, fun hm => hyc ?_⟩
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hm
    obtain ⟨h1, h2, h3⟩ := hray j q hq.1 hq.2.1 hyZ
    refine hpart _ hεδ j i ⟨hy, q.1.re, q.2.re, ⟨h3, hq.2.2⟩, congrArg (sock (g j)) ?_⟩
    exact Prod.ext (Complex.ext rfl h1.symm) (Complex.ext rfl h2.symm)
  · rintro y ⟨hy, hyl⟩
    rw [hZ _ hεδ] at hy
    rcases hy with hy | hy
    · obtain ⟨j, s, t, ht, rfl⟩ := mem_iUnion.1 hy
      refine absurd (mem_iUnion.2 ⟨j, ?_⟩) hyl
      refine ⟨((s : ℂ), (t : ℂ)), ⟨by simpa using hκ.1.le, ?_, by simpa using ht.2⟩, rfl⟩
      simp only [Complex.norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    · exact hy

end DiscEmbedding

end
