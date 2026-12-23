/-
Part of a thickened graph moved off curves by an isotopy that fixes a closed set.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.BoxChart
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.FurtherProofs.Exterior.BoxChart
import Canon.Lemmas.FurtherProofs.Manifold.BoxPush

/-!
# Graphs pushed off curves

A box of an oriented parametrisation is pushed off a closed set of countably many curves by a
compactly supported isotopy away from a given closed set, keeping its slices.  So the boxes of
some of the coupons of a ribbon graph, closed under the arcs, and of their arcs are pushed off
such curves by an isotopy that fixes a neighbourhood of a closed set off them.

## Main results

* `ShortProofs.SurgeryHQFT.exists_isPush_boxPush`: one box.
* `ShortProofs.SurgeryHQFT.exists_isPush_graph_avoid`: part of a graph.
-/

open Set Filter Function RibbonGraphB FieldTheoryResults.SurgeryHQFT DefectTQFT HQFT
open HQFTExterior (portPlace_mem_Ioo)
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- A squeeze of one coordinate, weighted by plateaus in the others, as a family of space. -/
theorem exists_squeeze_inverse {r : ℝ} (hr : 0 < r) {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    {W : ℝ × ℝ × ℝ → ℝ} (hW : ContDiff ℝ ∞ W) (h0 : ∀ x, 0 ≤ W x) (h1 : ∀ x, W x < 1) :
    ∃ G : (ℝ × ℝ × ℝ) × ℝ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ x u, G (x, squeezeLine r a b c (W x) u) = u) ∧
      ∀ x u, squeezeLine r a b c (W x) (G (x, u)) = u := by
  obtain ⟨G, hG, hl, hr'⟩ := Real.exists_contDiff_fibrewise_inverse (P := ℝ × ℝ × ℝ)
    (f := fun p => squeezeLine r a b c (W p.1) p.2)
    ((contDiff_squeezeLine r a b c).comp ((hW.comp contDiff_fst).prodMk contDiff_snd))
    (fun x _ => deriv_squeezeLine_pos hr hac hcb (h0 x) (h1 x))
    (fun x => (squeezeLine_surjective hr : Surjective (squeezeLine r a b c (W x))))
  exact ⟨G, hG, hl, hr'⟩

/-- **The squeeze of a box across itself** onto a thin neighbourhood of a line along the second
axis, as a family supported near the box. -/
theorem exists_squeezeFamily {r : ℝ} (hr : 0 < r) {u v : ℝ} {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    {p₁ p₃ : ℝ} (hp₁ : p₁ ∈ Icc (0 : ℝ) 1) (hp₃ : p₃ ∈ Icc (-1 : ℝ) 1)
    {O : Set (ℝ × ℝ × ℝ)}
    (hO : Icc (0 - r) (1 + r) ×ˢ Icc (u - r) (v + r) ×ˢ Icc (-1 - r) (1 + r) ⊆ O) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      (∀ z, z.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc (-1 : ℝ) 1 →
        (Θ 1 z).1 ∈ Icc (0 : ℝ) 1 ∧ (Θ 1 z).2.1 = z.2.1 ∧ (Θ 1 z).2.2 ∈ Icc (-1 : ℝ) 1) ∧
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1,
        Θ 1 z = (p₁ + (1 - s) * (z.1 - p₁), z.2.1, p₃ + (1 - s) * (z.2.2 - p₃)) := by
  let W : ℝ × ℝ × ℝ → ℝ := fun x =>
    s * Real.smoothTransition x.1 * plateau r u v x.2.1 * plateau r 0 1 x.2.2
  let V : ℝ × ℝ × ℝ → ℝ := fun x =>
    s * Real.smoothTransition x.1 * plateau r u v x.2.1 * plateau r (-1) 1 x.2.2
  have hst : ∀ t, 0 ≤ s * Real.smoothTransition t ∧ s * Real.smoothTransition t < 1 := fun t =>
    ⟨mul_nonneg hs.1 (Real.smoothTransition.nonneg t),
      (mul_le_of_le_one_right hs.1 (Real.smoothTransition.le_one t)).trans_lt hs.2⟩
  have hw : ∀ (t : ℝ) (a b a' b' x y : ℝ),
      0 ≤ s * Real.smoothTransition t * plateau r a b x * plateau r a' b' y ∧
        s * Real.smoothTransition t * plateau r a b x * plateau r a' b' y < 1 :=
    fun t a b a' b' x y => weight_mem (r := r) ⟨(hst t).1, (hst t).2⟩ a b a' b' x y
  have hWs : ∀ a' b', ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      s * Real.smoothTransition x.1 * plateau r u v x.2.1 * plateau r a' b' x.2.2 := fun a' b' =>
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      ((contDiff_plateau r u v).comp (contDiff_fst.comp contDiff_snd))).mul
      ((contDiff_plateau r a' b').comp (contDiff_snd.comp contDiff_snd))
  obtain ⟨G, hG, hGl, hGr⟩ := exists_squeeze_inverse hr (a := -1) (b := 1) (c := p₃) hp₃.1 hp₃.2
    (hWs 0 1) (fun x => (hw _ _ _ _ _ _ _).1) (fun x => (hw _ _ _ _ _ _ _).2)
  obtain ⟨F, hF, hFl, hFr⟩ := exists_squeeze_inverse hr (a := 0) (b := 1) (c := p₁) hp₁.1 hp₁.2
    (hWs (-1) 1) (fun x => (hw _ _ _ _ _ _ _).1) (fun x => (hw _ _ _ _ _ _ _).2)
  let hz : ℝ → ℝ × ℝ × ℝ → ℝ := fun t z => squeezeLine r (-1) 1 p₃ (W (t, z.2.1, z.1)) z.2.2
  let Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t z =>
    (squeezeLine r 0 1 p₁ (V (t, z.2.1, hz t z)) z.1, z.2.1, hz t z)
  let back : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t z =>
    (F ((t, z.2.1, z.2.2), z.1), z.2.1, G ((t, z.2.1, F ((t, z.2.1, z.2.2), z.1)), z.2.2))
  have hsq : ∀ (a b c : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun e => squeezeLine r a b c (f e) (g e) :=
    fun a b c _ _ _ _ _ hf hg => (contDiff_squeezeLine r a b c).comp (hf.prodMk hg)
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => x.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hzs : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => hz x.1 x.2 :=
    hsq _ _ _ ((hWs 0 1).comp (contDiff_fst.prodMk (h2.prodMk h1))) h3
  have hΘs : ContDiff ℝ ∞ (uncurry Θ) :=
    (hsq _ _ _ ((hWs (-1) 1).comp (contDiff_fst.prodMk (h2.prodMk hzs))) h1).prodMk (h2.prodMk hzs)
  have hFs : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × ℝ => F ((x.1, x.2.2.1, x.2.2.2), x.2.1) :=
    hF.comp ((contDiff_fst.prodMk (h2.prodMk h3)).prodMk h1)
  have hbacks : ContDiff ℝ ∞ (uncurry back) :=
    hFs.prodMk (h2.prodMk (hG.comp ((contDiff_fst.prodMk (h2.prodMk hFs)).prodMk h3)))
  have hfix : ∀ t, ∀ z ∉ Icc (0 - r) (1 + r) ×ˢ Icc (u - r) (v + r) ×ˢ Icc (-1 - r) (1 + r),
      Θ t z = z := fun t z hz' => by
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hz'
    rcases hz' with e | e | e <;>
      have := plateau_eq_zero hr (e.imp le_of_lt le_of_lt) <;>
      simp [Θ, hz, W, V, squeezeLine, this]
  have hzero : ∀ z, Θ 0 z = z := fun z => by simp [Θ, hz, W, V, squeezeLine]
  have hbox : ∀ z, z.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc (-1 : ℝ) 1 →
      (Θ 1 z).1 ∈ Icc (0 : ℝ) 1 ∧ (Θ 1 z).2.1 = z.2.1 ∧ (Θ 1 z).2.2 ∈ Icc (-1 : ℝ) 1 :=
    fun z hx hy => ⟨squeezeLine_mem_interval hr hp₁ (hw _ _ _ _ _ _ _).1 (hw _ _ _ _ _ _ _).2 hx,
      rfl, squeezeLine_mem_interval hr hp₃ (hw _ _ _ _ _ _ _).1 (hw _ _ _ _ _ _ _).2 hy⟩
  refine ⟨Θ, ⟨hΘs, hzero, ⟨back, hbacks, fun t z => ⟨?_, ?_⟩⟩, _,
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), hO, hfix⟩, hbox, fun z hzB => ?_⟩
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact hFl (t, z.2.1, hz t z) z.1
    · show G ((t, z.2.1, F ((t, z.2.1, hz t z), (Θ t z).1)), hz t z) = z.2.2
      rw [show F ((t, z.2.1, hz t z), (Θ t z).1) = z.1 from hFl (t, z.2.1, hz t z) z.1]
      exact hGl (t, z.2.1, z.1) z.2.2
  · have e : hz t (back t z) = z.2.2 :=
      hGr (t, z.2.1, F ((t, z.2.1, z.2.2), z.1)) z.2.2
    refine Prod.ext ?_ (Prod.ext rfl e)
    show squeezeLine r 0 1 p₁ (V (t, z.2.1, hz t (back t z))) (F ((t, z.2.1, z.2.2), z.1)) = z.1
    rw [e]
    exact hFr (t, z.2.1, z.2.2) z.1
  · obtain ⟨h₁, h₂, h₃⟩ := hzB
    have e : hz 1 z = p₃ + (1 - s) * (z.2.2 - p₃) := by
      simp [hz, W, plateau_eq_one hr h₁.1 h₁.2, plateau_eq_one hr h₂.1 h₂.2,
        squeezeLine_eq hr h₃.1 h₃.2]
    have hm : hz 1 z ∈ Icc (-1 : ℝ) 1 :=
      squeezeLine_mem_interval hr hp₃ (hw _ _ _ _ _ _ _).1 (hw _ _ _ _ _ _ _).2 h₃
    refine Prod.ext ?_ (Prod.ext rfl e)
    show squeezeLine r 0 1 p₁ (V (1, z.2.1, hz 1 z)) z.1 = _
    simp [V, plateau_eq_one hr h₂.1 h₂.2, plateau_eq_one hr hm.1 hm.2,
      squeezeLine_eq hr h₁.1 h₁.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M]

/-- **A box pushed off curves by an isotopy** away from a closed set, keeping its slices. -/
theorem exists_isPush_boxPush (o : Manifold.Orientation I M) {q : ℝ × ℝ × ℝ → M}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hq : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ q z ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o q z)
    (hinj : InjOn q U) {u v : ℝ} (hBU : Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1 ⊆ U)
    (huv : u ≤ v) {ι : Type*} [Countable ι] {Z : Set M} (hZ : IsClosed Z) {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (hZγ : Z ⊆ ⋃ i, range (γ i))
    {K : Set M} (hK : IsClosed K)
    (hKB : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1, q z ∉ K) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, Manifold.IsPush o Kᶜ Φ ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1, Φ (q z) ∉ Z) ∧
      ∀ z ∈ U, z.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Icc (-1 : ℝ) 1 →
        ∃ z' ∈ U, z'.1 ∈ Icc (0 : ℝ) 1 ∧ z'.2.1 = z.2.1 ∧ z'.2.2 ∈ Icc (-1 : ℝ) 1 ∧
          Φ (q z) = q z' := by
  set B : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc u v ×ˢ Icc (-1 : ℝ) 1
  have hBc : IsCompact B := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hqc : ContinuousOn q U := fun z hz =>
    (hq z hz).1.contMDiffAt.continuousAt.continuousWithinAt
  set W : Set (ℝ × ℝ × ℝ) := U ∩ q ⁻¹' Kᶜ
  have hW : IsOpen W := hqc.isOpen_inter_preimage hU hK.isOpen_compl
  obtain ⟨r, hr, hrW⟩ := hBc.exists_cthickening_subset_open hW fun z hz => ⟨hBU hz, hKB z hz⟩
  have hclamp : ∀ {lo hi t : ℝ}, lo ≤ hi → t ∈ Icc (lo - r) (hi + r) →
      max lo (min t hi) ∈ Icc lo hi ∧ dist t (max lo (min t hi)) ≤ r := fun {lo hi t} h ht => by
    refine ⟨⟨le_max_left _ _, max_le h (min_le_right _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total t lo with h1 | h1
    · rw [min_eq_left (h1.trans h), max_eq_left h1]
      constructor <;> linarith [ht.1]
    rcases le_total t hi with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self]
      constructor <;> linarith
    · rw [min_eq_right h2, max_eq_right h]
      constructor <;> linarith [ht.2]
  have hCW : Icc (0 - r) (1 + r) ×ˢ Icc (u - r) (v + r) ×ˢ Icc (-1 - r) (1 + r) ⊆ W := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    refine hrW (Metric.mem_cthickening_of_dist_le _
      (max 0 (min x 1), max u (min y v), max (-1) (min z 1)) r _
      ⟨(hclamp zero_le_one hx).1, (hclamp huv hy).1, (hclamp (by norm_num) hz).1⟩ ?_)
    simp only [Prod.dist_eq]
    exact max_le (hclamp zero_le_one hx).2
      (max_le (hclamp huv hy).2 (hclamp (by norm_num) hz).2)
  -- a line along the second axis off the curves
  obtain ⟨p, ⟨hp₁, -, hp₃⟩, hp⟩ := Manifold.exists_mem_forall_add_ne (P := ℝ × ℝ × ℝ)
    (by simp) (σ := fun t : ℝ => ((0 : ℝ), t, (0 : ℝ)))
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    (c := fun i => invFunOn q U ∘ γ i)
    (fun i => (Manifold.isOpen_image_of_isLocalDiffeomorphAt hU fun z hz => (hq z hz).1).preimage
      (hγ i).continuous)
    (fun i => contMDiffOn_iff_contDiffOn.1 fun t ht => by
      obtain ⟨z, hz, hzt⟩ := ht
      refine (ContMDiffAt.comp t ?_ (hγ i t)).contMDiffWithinAt
      rw [← hzt]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn hU hinj hz (hq z hz).1).contMDiffAt)
    (O := Ioo (0 : ℝ) 1 ×ˢ univ ×ˢ Ioo (-1 : ℝ) 1)
    (isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo))
    ⟨(1 / 2, 0, 0), by norm_num, mem_univ _, by norm_num⟩
  have hSZ : {p.1} ×ˢ Icc u v ×ˢ {p.2.2} ⊆ U ∩ q ⁻¹' Zᶜ := by
    rintro ⟨x, t, z⟩ ⟨rfl : x = p.1, ht, rfl : z = p.2.2⟩
    have hzU : (p.1, t, p.2.2) ∈ U := hBU ⟨Ioo_subset_Icc_self hp₁, ht, Ioo_subset_Icc_self hp₃⟩
    refine ⟨hzU, fun hz => ?_⟩
    obtain ⟨i, τ, hτ⟩ := mem_iUnion.1 (hZγ hz)
    refine hp i τ (show γ i τ ∈ q '' U from hτ ▸ mem_image_of_mem q hzU) (t - p.2.1) ?_
    show ((0 : ℝ), t - p.2.1, (0 : ℝ)) + p = invFunOn q U (γ i τ)
    rw [hτ, hinj.leftInvOn_invFunOn hzU]
    ext <;> simp
  obtain ⟨δ, hδ, hδZ⟩ := (isCompact_singleton.prod
    (isCompact_Icc.prod isCompact_singleton)).exists_cthickening_subset_open
      (hqc.isOpen_inter_preimage hU hZ.isOpen_compl) hSZ
  set s : ℝ := 1 - min (1 / 2) (δ / 2)
  have hs : s ∈ Ico (0 : ℝ) 1 :=
    ⟨by linarith [min_le_left (1 / 2) (δ / 2)],
      by linarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < δ / 2 by linarith)]⟩
  obtain ⟨Θ, hΘ, hslice, hval⟩ := exists_squeezeFamily hr (u := u) (v := v) hs
    (Ioo_subset_Icc_self hp₁) (Ioo_subset_Icc_self hp₃) hCW
  obtain ⟨Φ, hΦ, hΦq⟩ := hΘ.exists_isPush (o := o) spaceOrientation hW
    (fun z hz => (hq z hz.1).1.contMDiffAt.contMDiffWithinAt) (fun z hz => (hq z hz.1).2)
    (hinj.mono inter_subset_left)
  have hqW : q '' W ⊆ Kᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  have hU' : ∀ z ∈ U, Θ 1 z ∈ U ∧ Φ (q z) = q (Θ 1 z) := fun z hz => by
    by_cases hzW : z ∈ W
    · exact ⟨(hΘ.mapsTo 1 hzW).1, hΦq z hzW⟩
    · rw [hΘ.eq_of_notMem 1 hzW]
      exact ⟨hz, hΦ.eq_of_notMem fun ⟨z', hz', e⟩ => hzW (hinj hz'.1 hz e ▸ hz')⟩
  refine ⟨Φ, hΦ.mono hqW, fun z hz => ?_, fun z hz h1 h3 =>
    ⟨Θ 1 z, (hU' z hz).1, (hslice z h1 h3).1, (hslice z h1 h3).2.1, (hslice z h1 h3).2.2,
      (hU' z hz).2⟩⟩
  rw [(hU' z (hBU hz)).2, hval z hz]
  refine (hδZ (Metric.mem_cthickening_of_dist_le _ (p.1, z.2.1, p.2.2) δ _
    ⟨rfl, hz.2.1, rfl⟩ ?_)).2
  have hs2 : 1 - s ≤ δ / 2 := by rw [sub_sub_cancel]; exact min_le_right _ _
  have hs3 : 0 ≤ 1 - s := by linarith [hs.2]
  simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, abs_mul,
    abs_of_nonneg hs3]
  have d₁ : |z.1 - p.1| ≤ 2 := abs_le.2
    ⟨by linarith [hz.1.1, hp₁.2], by linarith [hz.1.2, hp₁.1]⟩
  have d₃ : |z.2.2 - p.2.2| ≤ 2 := abs_le.2
    ⟨by linarith [hz.2.2.1, hp₃.2], by linarith [hz.2.2.2, hp₃.1]⟩
  refine max_le ?_ (max_le hδ.le ?_) <;>
    nlinarith [abs_nonneg (z.1 - p.1), abs_nonneg (z.2.2 - p.2.2)]

variable {W : HQFT.Cobordism.{0} 2}

/-- **Part of a graph pushed off curves.**  The boxes of coupons closed under the arcs and of
their arcs, off a closed set, are pushed off countably many curves away from that set. -/
theorem exists_isPush_graph_avoid (Γ : RibbonGraph W) (J : Finset (Fin Γ.coupons))
    (hJ : ∀ a : Γ.Arc, a.1 ∈ J → (Γ.perm a).1 ∈ J) {K : Set W.W} (hK : IsClosed K)
    (hKc : ∀ c ∈ J, Disjoint (Γ.coupon c '' box) K)
    (hKa : ∀ a : Γ.Arc, a.1 ∈ J → Disjoint (Γ.arc a '' box) K)
    {ι : Type*} [Countable ι] {Z : Set W.W} (hZ : IsClosed Z) {γ : ι → ℝ → W.W}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) ∞ (γ i)) (hZγ : Z ⊆ ⋃ i, range (γ i)) :
    ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      Manifold.IsPush W.orientation.toOrientation Kᶜ Φ ∧
      (∀ c ∈ J, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z) ∧
      ∀ a : Γ.Arc, a.1 ∈ J → ∀ q ∈ box, Φ (Γ.arc a q) ∉ Z := by
  classical
  have hboxc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  choose Uc hUc hbUc hic hlc using fun c =>
    IsBoxEmbedding.exists_localDiffeomorph (Γ.isBoxEmbedding_coupon c)
  choose Ua hUa hbUa hia hla using fun a =>
    IsBoxEmbedding.exists_localDiffeomorph (Γ.isBoxEmbedding_arc a)
  have hcK : ∀ c, IsCompact (Γ.coupon c '' box) := fun c => hboxc.image_of_continuousOn
    fun q hq => (hlc c q (hbUc c hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have haK : ∀ a, IsCompact (Γ.arc a '' box) := fun a => hboxc.image_of_continuousOn
    fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hpull : ∀ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
      Φ ⁻¹' Z ⊆ ⋃ i, range (Φ.symm ∘ γ i) := fun Φ y hy => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hZγ hy)
    exact mem_iUnion.2 ⟨i, t, show Φ.symm (γ i t) = y by rw [ht]; exact Φ.symm_apply_apply y⟩
  set o := W.orientation.toOrientation
  -- first the coupons
  have hcoupons : ∀ A : Finset (Fin Γ.coupons), A ⊆ J →
      ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
        Manifold.IsPush o Kᶜ Φ ∧ ∀ c ∈ A, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact fun _ => ⟨Diffeomorph.refl _ _ ∞, Manifold.IsPush.refl _, by simp⟩
    | @insert c A hcA ih =>
      intro hAJ
      obtain ⟨Φ, hΦo, hΦ⟩ := ih fun c' h => hAJ (Finset.mem_insert_of_mem h)
      obtain ⟨Ψ, hΨ, hΨB, -⟩ := exists_isPush_boxPush o (hUc c) (hlc c) (hic c) (hbUc c)
        zero_le_one (hZ.preimage Φ.continuous) (fun i => Φ.symm.contMDiff.comp (hγ i)) (hpull Φ)
        (hK.union (A.finite_toSet.isCompact_biUnion fun c' _ => hcK c').isClosed)
        fun q hq hmem => by
          rcases hmem with hm | hm
          · exact (hKc c (hAJ (Finset.mem_insert_self c A))).notMem_of_mem_left
              (mem_image_of_mem _ hq) hm
          · obtain ⟨c', hc', hqc⟩ := mem_iUnion₂.1 hm
            exact (Γ.coupon_disjoint c c' fun e => hcA (e ▸ hc')).notMem_of_mem_left
              (mem_image_of_mem _ hq) hqc
      refine ⟨Ψ.trans Φ, (hΨ.mono (compl_subset_compl.2 subset_union_left)).trans hΦo,
        fun c' hc' q hq => ?_⟩
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · exact hΨB q hq
      · show Φ (Ψ (Γ.coupon c' q)) ∉ Z
        rw [hΨ.eq_of_notMem fun h => h (Or.inr
          (mem_iUnion₂.2 ⟨c', hc', mem_image_of_mem _ hq⟩))]
        exact hΦ c' hc' q hq
  -- then the arcs
  have harcs : ∀ A : Finset Γ.Arc, (∀ a ∈ A, a.1 ∈ J) →
      ∃ Φ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.W,
        Manifold.IsPush o Kᶜ Φ ∧ (∀ c ∈ J, ∀ q ∈ box, Φ (Γ.coupon c q) ∉ Z) ∧
          ∀ a ∈ A, ∀ q ∈ box, Φ (Γ.arc a q) ∉ Z := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨Φ, hΦo, hΦ⟩ := hcoupons J subset_rfl
      exact ⟨Φ, hΦo, hΦ, by simp⟩
    | @insert a A haA ih =>
      intro hAJ
      have haJ := hAJ a (Finset.mem_insert_self a A)
      obtain ⟨Φ, hΦo, hΦc, hΦa⟩ := ih fun a' h => hAJ a' (Finset.mem_insert_of_mem h)
      -- the ends of the arc are free
      set K₀ : Set (ℝ × ℝ × ℝ) := box ∩ Γ.arc a ⁻¹' (Φ ⁻¹' Z)
      have hK₀c : IsCompact K₀ := hboxc.of_isClosed_subset
        (ContinuousOn.preimage_isClosed_of_isClosed
          (fun q hq => (hla a q (hbUa a hq)).1.contMDiffAt.continuousAt.continuousWithinAt)
          hboxc.isClosed (hZ.preimage Φ.continuous)) inter_subset_left
      have hends : ∀ q ∈ K₀, 0 < min q.2.1 (1 - q.2.1) := by
        rintro ⟨s, t, z⟩ ⟨⟨hs, ht, hz⟩, hq⟩
        refine lt_min (ht.1.lt_of_ne' fun e => ?_) (sub_pos.2 (ht.2.lt_of_ne fun e => ?_))
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_end a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ (hJ a haJ) (portPlace (Γ.size (Γ.perm a).1) (Γ.perm a).2 s, 1, z)
            ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo (Γ.perm a).2 hs), by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
        · obtain ⟨δ, hδ, hd⟩ := Γ.arc_start a
          have e' := hd s hs z hz 0 (by simpa using hδ)
          rw [mul_zero, add_zero] at e'
          subst e
          exact hΦc _ haJ (portPlace (Γ.size a.1) a.2 s, 0, z)
            ⟨Ioo_subset_Icc_self (portPlace_mem_Ioo a.2 hs), by norm_num, hz⟩
            ((congrArg (fun y => Φ y ∈ Z) e').mp hq)
      obtain ⟨δ, hδ, hδK⟩ := hK₀c.exists_forall_le' (f := fun q => min q.2.1 (1 - q.2.1))
        (a := (0 : ℝ)) (by fun_prop) hends
      set ε := min (δ / 2) (1 / 4)
      have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
      have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
      have hε4 : ε ≤ 1 / 4 := min_le_right _ _
      have hsub : Icc (0 : ℝ) 1 ×ˢ Icc ε (1 - ε) ×ˢ Icc (-1 : ℝ) 1 ⊆ box := fun q hq =>
        ⟨hq.1, ⟨hε0.le.trans hq.2.1.1, hq.2.1.2.trans (by linarith)⟩, hq.2.2⟩
      obtain ⟨Ψ, hΨ, hΨB, hΨS⟩ := exists_isPush_boxPush o (hUa a) (hla a) (hia a)
        (hsub.trans (hbUa a)) (show ε ≤ 1 - ε by linarith) (hZ.preimage Φ.continuous)
        (fun i => Φ.symm.contMDiff.comp (hγ i)) (hpull Φ)
        (hK.union ((isCompact_iUnion hcK).union
          (A.finite_toSet.isCompact_biUnion fun a' _ => haK a')).isClosed)
        fun q hq hmem => by
          rcases hmem with hm | hm | hm
          · exact (hKa a haJ).notMem_of_mem_left (mem_image_of_mem _ (hsub hq)) hm
          · obtain ⟨c, p, hp, e⟩ := mem_iUnion.1 hm
            rcases Γ.arc_coupon a c q (hsub hq) p hp e.symm with ⟨h1, -⟩ | ⟨h0, -⟩
            · linarith [hq.2.1.2]
            · linarith [hq.2.1.1]
          · obtain ⟨a', ha', hqa⟩ := mem_iUnion₂.1 hm
            exact (Γ.arc_disjoint a a' fun e => haA (e ▸ ha')).notMem_of_mem_left
              (mem_image_of_mem _ (hsub hq)) hqa
      refine ⟨Ψ.trans Φ, (hΨ.mono (compl_subset_compl.2 subset_union_left)).trans hΦo,
        fun c hc q hq => ?_, fun a' ha' q hq => ?_⟩
      · show Φ (Ψ (Γ.coupon c q)) ∉ Z
        rw [hΨ.eq_of_notMem fun h => h (Or.inr (Or.inl
          (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)))]
        exact hΦc c hc q hq
      rcases Finset.mem_insert.1 ha' with rfl | ha'
      · by_cases hmid : q.2.1 ∈ Icc ε (1 - ε)
        · exact hΨB q ⟨hq.1, hmid, hq.2.2⟩
        obtain ⟨q', -, h1, h2, h3, e⟩ := hΨS q (hbUa a' hq) hq.1 hq.2.2
        show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [e]
        intro hZ'
        have hd := le_min_iff.1 (hδK q' ⟨⟨h1, h2 ▸ hq.2.1, h3⟩, hZ'⟩)
        rw [h2] at hd
        exact hmid ⟨by linarith [hd.1], by linarith [hd.2]⟩
      · show Φ (Ψ (Γ.arc a' q)) ∉ Z
        rw [hΨ.eq_of_notMem fun h => h (Or.inr (Or.inr
          (mem_iUnion₂.2 ⟨a', ha', mem_image_of_mem _ hq⟩)))]
        exact hΦa a' ha' q hq
  obtain ⟨Φ, hΦo, hΦc, hΦa⟩ := harcs (Finset.univ.filter fun a => a.1 ∈ J) (by simp)
  exact ⟨Φ, hΦo, hΦc, fun a ha => hΦa a (by simp [ha])⟩

end ShortProofs.SurgeryHQFT

end
