/-
A local diffeomorphism of the Whitney disc whose edge joins two opposite crossings.
-/
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.InteriorLoops
import Canon.Lemmas.DiscEmbedding.Dual.NullCorners
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.CrossingCharts
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.EdgeModel
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.GermExtension
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.Orientation.Pullback

/-!
# The Whitney disc of two opposite crossings

Two crossings of one disc with one sphere of opposite signs are the corners of an immersed
Whitney disc: an arc in the disc and an arc in the sphere, which miss all other special points,
are put into a model along the edge, and the model extends over the disc as the curves made of
arcs changing at the two corners are null-homotopic.  Along its edge the result is in position to
the two families; its inside is not yet in general position.

## Main definitions and results

* `DiscEmbedding.IsEdgePosition I q N F G`: position along the edge.
* `DiscEmbedding.exists_edgePosition`: the Whitney disc.
-/

open Set Function Filter Metric Manifold HandleCalculus.Wall
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- `q` is an immersed Whitney disc whose bottom edge lies in `F`, alone on the first sheet near
it, and whose top edge lies in `G` likewise; the two meet only in the corners and the edge is
embedded. -/
structure IsEdgePosition {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
    [TopologicalSpace HM] {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (I : ModelWithCorners ℝ EM HM) (q : ℂ × ℂ → M) (N : Set (ℂ × ℂ)) (F G : Set M) : Prop where
  /-- The neighbourhood is open. -/
  isOpen : IsOpen N
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ q p
  /-- The neighbourhood holds the disc. -/
  plate_subset : whitneyPlate ⊆ N
  /-- The bottom edge lies in `F`. -/
  bottom_mem : ∀ w ∈ bottomEdge, q (w, 0) ∈ F
  /-- Near the bottom edge `F` is the first sheet. -/
  bottom_sheet : ∀ w ∈ bottomEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ F → p ∈ sheet
  /-- The bottom edge meets `G` only in the corners. -/
  bottom_corner : ∀ w ∈ bottomEdge, q (w, 0) ∈ G → w ∈ topEdge
  /-- The top edge lies in `G`. -/
  top_mem : ∀ w ∈ topEdge, q (w, 0) ∈ G
  /-- Near the top edge `G` is the second sheet. -/
  top_sheet : ∀ w ∈ topEdge, ∀ᶠ p in 𝓝 ((w, 0) : ℂ × ℂ), q p ∈ G → p ∈ sheet'
  /-- The top edge meets `F` only in the corners. -/
  top_corner : ∀ w ∈ topEdge, q (w, 0) ∈ F → w ∈ bottomEdge
  /-- The edge is embedded. -/
  edge_injOn : InjOn (fun w => q (w, 0)) (bottomEdge ∪ topEdge)

/-- A point of the bottom edge is on the real segment. -/
theorem eq_of_mem_bottomEdge {w : ℂ} (hw : w ∈ bottomEdge) :
    w.re ∈ Icc (-1 : ℝ) 1 ∧ w = (w.re : ℂ) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hw
  rw [h2] at h1
  exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith : w.re ^ 2 ≤ (1 : ℝ) ^ 2) (by norm_num)),
    Complex.ext rfl (by simp [h2])⟩

/-- A point of the top edge is on the parabola over the segment. -/
theorem eq_of_mem_topEdge {w : ℂ} (hw : w ∈ topEdge) :
    w.re ∈ Icc (-1 : ℝ) 1 ∧ w = ⟨w.re, 1 - w.re ^ 2⟩ := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := hw
  exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith : w.re ^ 2 ≤ (1 : ℝ) ^ 2) (by norm_num)),
    Complex.ext rfl h2⟩

section Arcs

variable {M α : Type*}

/-- Near the image of a point with one preimage in a compact family, the family is what a
neighbourhood of that preimage gives. -/
theorem eventually_mem_image_of_unique [TopologicalSpace M] [T2Space M] [Finite α]
    {A : Type*} [TopologicalSpace A]
    {h : α → A → M} {s W : Set A} (hs : IsCompact s) (hh : ∀ a, ContinuousOn (h a) s)
    (hW : IsOpen W) {a : α} {x : A} (hx : x ∈ W)
    (huniq : ∀ a', ∀ x' ∈ s, h a' x' = h a x → (a', x') = (a, x)) {Z : Type*} [TopologicalSpace Z]
    {q : Z → M} {z : Z} (hq : ContinuousAt q z) (hz : q z = h a x) :
    ∀ᶠ p in 𝓝 z, q p ∈ (⋃ a', h a' '' s) → q p ∈ h a '' W := by
  classical
  set W' : α → Set A := fun a' => if a' = a then W else ∅
  have hW' : ∀ a', IsOpen (W' a') := fun a' => by
    simp only [W']
    split_ifs
    exacts [hW, isOpen_empty]
  have hK : IsClosed (⋃ a', h a' '' (s \ W' a')) := isClosed_iUnion_of_finite fun a' =>
    ((hs.diff (hW' a')).image_of_continuousOn ((hh a').mono sdiff_subset)).isClosed
  have hout : q z ∉ ⋃ a', h a' '' (s \ W' a') := by
    simp only [mem_iUnion, mem_image]
    rintro ⟨a', x', ⟨hx', hxW⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq a' x' hx' (he.trans hz))
    simp only [W', if_true] at hxW
    exact hxW hx
  filter_upwards [hq.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hout)] with p hp hpF
  obtain ⟨a', x', hx', he⟩ := mem_iUnion.1 hpF
  have hxW : x' ∈ W' a' := by_contra fun h' => hp (mem_iUnion.2 ⟨a', x', ⟨hx', h'⟩, he⟩)
  simp only [W'] at hxW
  split_ifs at hxW with ha
  · exact ⟨x', hxW, ha ▸ he⟩
  · exact hxW.elim

/-- A special point of an arc is one of its ends, so no other point has the image of a point of
the arc. -/
theorem eq_of_apply_eq_arc {A : Type*} {γ : Type*} {h : γ → A → M} {s : Set A} {C : Set (γ × A)}
    {c : γ} {η : ℂ → A} (hη : ∀ t : ℝ, t ∈ Icc (-1) 1 → η t ∈ s)
    (hend : ∀ t : ℝ, t ∈ Icc (-1) 1 → (c, η t) ∈ C → t = -1 ∨ t = 1)
    (hC : ∀ z : γ × A, z.2 ∈ s →
      (∃ z', z'.2 ∈ s ∧ z' ≠ z ∧ h z'.1 z'.2 = h z.1 z.2) → z ∈ C)
    (h₀ : ∀ c', ∀ x ∈ s, h c' x = h c (η (-1)) → (c', x) = (c, η (-1)))
    (h₁ : ∀ c', ∀ x ∈ s, h c' x = h c (η 1) → (c', x) = (c, η 1))
    {t : ℝ} (ht : t ∈ Icc (-1) 1) (c' : γ) (x : A) (hx : x ∈ s) (he : h c' x = h c (η t)) :
    (c', x) = (c, η t) := by
  by_contra hne
  rcases hend t ht (hC _ (hη t ht) ⟨(c', x), hx, hne, he⟩) with rfl | rfl
  · simp only [Complex.ofReal_neg, Complex.ofReal_one] at he hne
    exact hne (h₀ c' x hx he)
  · simp only [Complex.ofReal_one] at he hne
    exact hne (h₁ c' x hx he)

/-- Two arcs meeting only in the corners give an embedded edge. -/
theorem injOn_edge {A B : Type*} {f : A → M} {g : B → M} {s : Set A} {σ : ℂ → A} {τ : ℂ → B}
    {q : ℂ × ℂ → M} (hσ : Injective σ) (hτ : Injective τ)
    (hqb : ∀ w ∈ bottomEdge, q (w, 0) = f (σ (w.re : ℂ)))
    (hqt : ∀ w ∈ topEdge, q (w, 0) = g (τ (w.re : ℂ)))
    (hf : ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ x, x ∈ s ∧ f x = f (σ t) → x = σ t)
    (hg : ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ y, g y = g (τ t) → y = τ t) (hs : ∀ w, σ w ∈ s)
    (hfg : ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ t' : ℝ, f (σ t) = g (τ t') → (t : ℂ) ∈ topEdge) :
    InjOn (fun w => q (w, 0)) (bottomEdge ∪ topEdge) := by
  have hbb : ∀ u ∈ bottomEdge, ∀ v ∈ bottomEdge, q (u, 0) = q (v, 0) → u = v := by
    intro u hu v hv h
    obtain ⟨hsu, heu⟩ := eq_of_mem_bottomEdge hu
    obtain ⟨-, hev⟩ := eq_of_mem_bottomEdge hv
    rw [hqb u hu, hqb v hv] at h
    rw [heu, hev, hσ (hf u.re hsu _ ⟨hs _, h.symm⟩)]
  have htt : ∀ u ∈ topEdge, ∀ v ∈ topEdge, q (u, 0) = q (v, 0) → u = v := by
    intro u hu v hv h
    obtain ⟨hsu, heu⟩ := eq_of_mem_topEdge hu
    obtain ⟨-, hev⟩ := eq_of_mem_topEdge hv
    rw [hqt u hu, hqt v hv] at h
    have h' := hτ (hg u.re hsu _ h.symm)
    rw [heu, hev, Complex.ofReal_inj.1 h']
  have hbt : ∀ u ∈ bottomEdge, ∀ v ∈ topEdge, q (u, 0) = q (v, 0) → u = v := by
    intro u hu v hv h
    obtain ⟨hsu, heu⟩ := eq_of_mem_bottomEdge hu
    have hh := h
    rw [hqb u hu, hqt v hv] at hh
    exact htt u (heu ▸ hfg u.re hsu v.re hh) v hv h
  rintro u hu v hv h
  rcases hu with hu | hu <;> rcases hv with hv | hv
  exacts [hbb u hu v hv h, hbt u hu v hv h, (hbt v hv u hu h.symm).symm, htt u hu v hv h]

end Arcs

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] {α β : Type*} [Finite α] [Finite β]

/-- The second sheet as a graph over the plane. -/
def sheetGraph (u : ℂ) : ℂ × ℂ := ((⟨u.re, 1 - u.re ^ 2⟩ : ℂ), (⟨0, u.im⟩ : ℂ))

/-- The graph is continuous. -/
theorem continuous_sheetGraph : Continuous sheetGraph := by
  refine Continuous.prodMk ?_ ?_ <;>
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- Over the segment the graph is the top edge. -/
theorem sheetGraph_ofReal (t : ℝ) : sheetGraph t = ((⟨t, 1 - t ^ 2⟩ : ℂ), 0) := by
  simp only [sheetGraph, Complex.ofReal_re, Complex.ofReal_im]
  rfl

/-- A point of the segment gives a point of the bottom edge. -/
theorem ofReal_mem_bottomEdge {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : (t : ℂ) ∈ bottomEdge :=
  ⟨⟨by simp, by simpa using (sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)⟩, by simp⟩

/-- A point of the segment gives a point of the top edge. -/
theorem parabola_mem_topEdge {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (⟨t, 1 - t ^ 2⟩ : ℂ) ∈ topEdge :=
  ⟨⟨sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht)), le_rfl⟩, rfl⟩

omit [Finite α] [Finite β] in
/-- A local diffeomorphism of the whole disc along two planes crossing with opposite signs at the
ends of the segment. -/
theorem exists_edgeMap (o : Manifold.Orientation (𝓡∂ 4) M) {F₁ G₁ : ℂ → M}
    (hF₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ F₁) (hG₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ G₁)
    (hF₁i : ∀ w, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) F₁ w))
    (hG₁i : ∀ w, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) G₁ w))
    (hF₁int : ∀ w, F₁ w ∈ (𝓡∂ 4).interior M) (hG₁int : ∀ w, G₁ w ∈ (𝓡∂ 4).interior M)
    (oc oc' : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)))
    (hne : intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc') o F₁ G₁ 1 1 ≠ 0)
    (hopp : intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc') o F₁ G₁ (-1) (-1) =
      -intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc') o F₁ G₁ 1 1)
    (hnull : HasNullCorners F₁ G₁ univ {(-1, -1), (1, 1)}) :
    ∃ (q : ℂ × ℂ → M) (N : Set (ℂ × ℂ)), IsOpen N ∧ whitneyPlate ⊆ N ∧
      (∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ q z) ∧
      (∀ t : ℝ, t ∈ Icc (-1) 1 → q ((t : ℂ), 0) = F₁ t ∧
        ∃ B : Set ℂ, IsOpen B ∧ (t : ℂ) ∈ B ∧
          ∀ᶠ p in 𝓝 (((t : ℂ), 0) : ℂ × ℂ), q p ∈ F₁ '' B → p ∈ sheet) ∧
      ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ᶠ u in 𝓝 (t : ℂ),
        sheetGraph u ∈ N ∧ q (sheetGraph u) = G₁ u := by
  obtain ⟨Θ, N₀, hN₀, hN₀e, hΘ, hΘs⟩ := exists_edgeModel o hF₁ hG₁ hF₁i hG₁i hF₁int hG₁int oc oc'
    hne hopp
  obtain ⟨q, N, P, hN, hNp, hq, -, hP⟩ := exists_whitneyDisc_of_germ
    ((𝓡∂ 4).isOpen_interior (n := ∞) (M := M) (by simp)) subset_rfl (Θ := Θ)
    (fun γ c hc hγ => nullhomotopic_circle_interior γ (hnull _ (c ⁻¹' {w | w.im = 0})
      (c ⁻¹' {w | w.im = 1 - w.re ^ 2}) (fun θ => ((c θ).re : ℂ)) (fun θ => ((c θ).re : ℂ))
      ((isClosed_eq Complex.continuous_im continuous_const).preimage c.continuous)
      ((isClosed_eq Complex.continuous_im
        (continuous_const.sub (Complex.continuous_re.pow 2))).preimage c.continuous)
      (eq_univ_of_forall fun θ => (hc θ).2) (by fun_prop) (mapsTo_univ _ _) (by fun_prop)
      (fun θ hθ => by
        obtain ⟨hs, he⟩ := eq_of_mem_bottomEdge ⟨(hc θ).1, hθ⟩
        show (γ θ : M) = F₁ _
        rw [hγ, ← (hΘs _ hs).1, ← he])
      (fun θ hθ => by
        obtain ⟨hs, he⟩ := eq_of_mem_topEdge ⟨(hc θ).1, hθ⟩
        show (γ θ : M) = G₁ _
        rw [hγ, ← (hΘs _ hs).2.1, ← he])
      fun θ hθ => by
        have h0 : (c θ).im = 0 := hθ.1
        have h1 : (c θ).im = 1 - (c θ).re ^ 2 := hθ.2
        rcases sq_eq_one_iff.1 (show (c θ).re ^ 2 = 1 by linarith) with h | h <;> simp [h]))
    hN₀ hN₀e (fun z hz => (hΘ z hz).1) fun z hz => (hΘ z hz).2
  refine ⟨q, N, hN, hNp, hq, fun t ht => ?_, fun t ht => ?_⟩
  · have hw := ofReal_mem_bottomEdge ht
    obtain ⟨hPw, hPc, hqP, hPs, -⟩ := hP _ (Or.inl hw)
    refine ⟨by rw [hqP.self_of_nhds, hPw]; exact (hΘs t ht).1, ?_⟩
    obtain ⟨Φ, hwΦ, hΦ⟩ := (hΘ _ (hN₀e (show ((t : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) from
      ⟨⟨hw.1, Or.inl hw.2⟩, rfl⟩))).1
    set par₀ : ℂ → ℂ × ℂ := fun u => ((u.re : ℂ), (u.im : ℂ))
    have hpar₀ : par₀ t = ((t : ℂ), 0) := by simp [par₀]
    have hpc : Continuous par₀ := by fun_prop
    refine ⟨interior {u | par₀ u ∈ Φ.source ∧ Θ (par₀ u) = F₁ u}, isOpen_interior, ?_, ?_⟩
    · refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [(hpc.tendsto' _ _ hpar₀).eventually
        ((Φ.open_source.eventually_mem hwΦ).and (hΘs t ht).2.2.1)] with u hu
      refine ⟨hu.1, (hu.2 ⟨by simp [par₀], by simp [par₀]⟩).trans ?_⟩
      exact congrArg F₁ (Complex.ext rfl rfl)
    · filter_upwards [hqP, hPs hw, hPc.preimage_mem_nhds
        (hPw.symm ▸ Φ.open_source.mem_nhds hwΦ)] with p hpq hpS hpΦ
      rintro ⟨u, hu, hue⟩
      obtain ⟨huΦ, hue'⟩ := interior_subset hu
      have hEq : P p = par₀ u := Φ.injOn hpΦ huΦ (by
        rw [← hΦ hpΦ, ← hΦ huΦ, hue', hue, hpq])
      exact hpS.1 (hEq ▸ ⟨by simp [par₀], by simp [par₀]⟩)
  · have hw := parabola_mem_topEdge ht
    obtain ⟨-, -, hqP, -, hPid⟩ := hP _ (Or.inr hw)
    have hev : ∀ᶠ z in 𝓝 (((⟨t, 1 - t ^ 2⟩ : ℂ), 0) : ℂ × ℂ),
        z ∈ N ∧ (z ∈ sheet' → q z = G₁ ⟨z.1.re, z.2.im⟩) := by
      filter_upwards [hN.mem_nhds (hNp ⟨hw.1, rfl⟩), hqP, hPid hw, (hΘs t ht).2.2.2]
        with z h1 h2 h3 h4
      exact ⟨h1, fun hz => by rw [h2, h3, h4 hz]⟩
    filter_upwards [(continuous_sheetGraph.tendsto' _ _ (sheetGraph_ofReal t)).eventually hev]
      with u hu
    exact ⟨hu.1, (hu.2 ⟨rfl, rfl⟩).trans (congrArg G₁ (Complex.ext rfl rfl))⟩

omit [T2Space M] [Finite α] [Finite β] in
/-- The planes along two charts see the signs of the crossings. -/
theorem exists_chartSigns (o : Manifold.Orientation (𝓡∂ 4) M)
    {f : EuclideanSpace ℝ (Fin 2) → M} {g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {σ : ℂ → EuclideanSpace ℝ (Fin 2)} {τ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hσ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ σ) (hτ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ τ)
    (hf : ∀ w, MDifferentiableAt (𝓡 2) (𝓡∂ 4) f (σ w))
    (hg : ∀ w, MDifferentiableAt (𝓡 2) (𝓡∂ 4) g (τ w)) :
    ∃ oc oc' : _root_.Orientation ℝ ℂ (Fin (Module.finrank ℝ ℂ)), ∀ w w' : ℂ,
      intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc)
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) oc') o (f ∘ σ) (g ∘ τ) w w' =
      intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o f g
        (σ w) (τ w') := by
  have hσd : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ w) := fun w => by
    rw [← (hσ w).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hσ w).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hτd : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) τ w) := fun w => by
    rw [← (hτ w).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hτ w).mfderivToContinuousLinearEquiv (by simp)).bijective
  set oσ : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
    (Manifold.Orientation.euclidean 2).comap σ (hσ.contMDiff.of_le (by simp)) hσd
  set oτ : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
    (sphereOrientation 2).comap τ (hτ.contMDiff.of_le (by simp)) hτd
  have hmodel : ∀ oC : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      oC = Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (oC.toFun 0) := by
    intro oC
    refine (Manifold.Orientation.eq_or_eq_neg oC _).resolve_right fun h => ?_
    exact Module.Ray.ne_neg_self _ (congrArg (fun O : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ =>
      O.toFun 0) h)
  refine ⟨oσ.toFun 0, oτ.toFun 0, fun w w' => ?_⟩
  rw [← hmodel oσ, ← hmodel oτ]
  exact intersectionSign_comp o
    (Manifold.Orientation.preserves_comap _ σ (hσ.contMDiff.of_le (by simp)) hσd w)
    (Manifold.Orientation.preserves_comap _ τ (hτ.contMDiff.of_le (by simp)) hτd w')
    ((hσ.contMDiff w).mdifferentiableAt (by simp)) ((hτ.contMDiff w').mdifferentiableAt (by simp))
    (hf w) (hg w')

/-- **The Whitney disc of two opposite crossings.**  Besides the disc and its position along the
edge it gives the branch of the sphere along the top edge, lifted to the second sheet. -/
theorem exists_edgePosition (o : Manifold.Orientation (𝓡∂ 4) M)
    {f : α → EuclideanSpace ℝ (Fin 2) → M} {g : β → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    (hf : ∀ a, ContMDiffOn (𝓡 2) (𝓡∂ 4) ∞ (f a) (closedBall 0 1))
    (hfi : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Injective (mfderivWithin (𝓡 2) (𝓡∂ 4) (f a) (closedBall 0 1) x))
    (hfint : ∀ a, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f a x ∈ (𝓡∂ 4).interior M)
    (hg : ∀ b, ContMDiff (𝓡 2) (𝓡∂ 4) ∞ (g b))
    (hgi : ∀ b y, Injective (mfderiv (𝓡 2) (𝓡∂ 4) (g b) y))
    (hgint : ∀ b y, g b y ∈ (𝓡∂ 4).interior M) (hc : HasSimpleCrossings f g)
    (hDf : {z : α × EuclideanSpace ℝ (Fin 2) | z.2 ∈ closedBall 0 1 ∧
      ∃ z', z'.2 ∈ closedBall 0 1 ∧ z' ≠ z ∧ f z'.1 z'.2 = f z.1 z.2}.Finite)
    (hDg : {z : β × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ∃ z', z' ≠ z ∧ g z'.1 z'.2 = g z.1 z.2}.Finite)
    {a : α} {b : β} {x₀ x₁ : EuclideanSpace ℝ (Fin 2)}
    {y₀ y₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h₀ : ((a, x₀), (b, y₀)) ∈ crossings f g) (h₁ : ((a, x₁), (b, y₁)) ∈ crossings f g)
    (hne : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
      x₁ y₁ ≠ 0)
    (hopp : intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a) (g b)
      x₀ y₀ = -intersectionSign (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o (f a)
        (g b) x₁ y₁)
    (hnull : HasNullCorners (f a) (g b) (ball 0 1) {(x₀, y₀), (x₁, y₁)}) :
    ∃ (q : ℂ × ℂ → M) (N : Set (ℂ × ℂ))
      (U : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (ι : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ × ℂ),
      IsEdgePosition (𝓡∂ 4) q N (⋃ a, f a '' closedBall 0 1) (⋃ b, g b '' univ) ∧
      q '' (sheet ∩ sheet') = {f a x₀, f a x₁} ∧
      IsLiftOn q N (g b) U ι ∧ (∀ y ∈ U, ι y ∈ sheet') ∧
      IsCompact {y | y ∈ U ∧ ι y ∈ whitneyPlate} ∧
      ∀ b' y, g b' y ∈ (fun w => q (w, 0)) '' topEdge → b' = b ∧ y ∈ U ∧ ι y ∈ whitneyPlate := by
  classical
  obtain ⟨hx₀m, hx₀y⟩ := h₀
  obtain ⟨hx₁m, hx₁y⟩ := h₁
  have hx₀b : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hc.mem_ball ((a, x₀), (b, y₀)) ⟨hx₀m, hx₀y⟩
  have hx₁b : x₁ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hc.mem_ball ((a, x₁), (b, y₁)) ⟨hx₁m, hx₁y⟩
  have hxne : x₀ ≠ x₁ := fun h => by
    have hy : y₀ = y₁ := congrArg Prod.snd
      (hc.sphere_unique ((a, x₁), (b, y₁)) ⟨hx₁m, hx₁y⟩ b y₀
        (show g b y₀ = g b y₁ by rw [← hx₀y, ← hx₁y, h]))
    subst h hy
    omega
  have hyne : y₀ ≠ y₁ := fun h => hxne (congrArg Prod.snd
    (hc.disc_unique ((a, x₁), (b, y₁)) ⟨hx₁m, hx₁y⟩ a x₀ hx₀m
      (show f a x₀ = f a x₁ by rw [hx₀y, hx₁y, h])))
  -- the arcs
  set Cx := (Prod.fst '' crossings f g) ∪ {z : α × EuclideanSpace ℝ (Fin 2) |
    z.2 ∈ closedBall 0 1 ∧ ∃ z', z'.2 ∈ closedBall 0 1 ∧ z' ≠ z ∧ f z'.1 z'.2 = f z.1 z.2}
  set Cy := (Prod.snd '' crossings f g) ∪ {z : β × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
    ∃ z', z' ≠ z ∧ g z'.1 z'.2 = g z.1 z.2}
  have hPx : ((fun x => (a, x)) ⁻¹' Cx).Finite :=
    ((hc.finite.image _).union hDf).preimage (fun x _ x' _ h => congrArg Prod.snd h)
  have hPy : ((fun y => (b, y)) ⁻¹' Cy).Finite :=
    ((hc.finite.image _).union hDg).preimage (fun y _ y' _ h => congrArg Prod.snd h)
  obtain ⟨σ, hσ, hσi, hσb, hσ₀, hσ₁, hσP⟩ := exists_discChart hPx hx₀b hx₁b hxne
  obtain ⟨τ, hτ, hτi, hτ₀, hτ₁, hτP⟩ := exists_sphereChart hPy hyne
  have hσc : ∀ w, σ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun w => ball_subset_closedBall (hσb w)
  have hnhds : ∀ w, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∈ 𝓝 (σ w) :=
    fun w => mem_of_superset (isOpen_ball.mem_nhds (hσb w)) ball_subset_closedBall
  -- the planes along the arcs
  set F₁ : ℂ → M := fun w => f a (σ w)
  set G₁ : ℂ → M := fun w => g b (τ w)
  have hfat : ∀ w, ContMDiffAt (𝓡 2) (𝓡∂ 4) ∞ (f a) (σ w) := fun w =>
    (hf a).contMDiffAt (hnhds w)
  have hF₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ F₁ := fun w => (hfat w).comp w (hσ.contMDiff w)
  have hG₁ : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 4) ∞ G₁ := (hg b).comp hτ.contMDiff
  have hσd : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) σ w) := fun w => by
    rw [← (hσ w).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hσ w).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hτd : ∀ w, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) τ w) := fun w => by
    rw [← (hτ w).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hτ w).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hF₁i : ∀ w, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) F₁ w) := fun w => by
    have h := hfi a (σ w) (hσc w)
    rw [mfderivWithin_of_mem_nhds (hnhds w)] at h
    rw [show F₁ = f a ∘ σ from rfl, mfderiv_comp w ((hfat w).mdifferentiableAt (by simp))
      ((hσ.contMDiff w).mdifferentiableAt (by simp))]
    exact h.comp (hσd w).1
  have hG₁i : ∀ w, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 4) G₁ w) := fun w => by
    rw [show G₁ = g b ∘ τ from rfl, mfderiv_comp w ((hg b _).mdifferentiableAt (by simp))
      ((hτ.contMDiff w).mdifferentiableAt (by simp))]
    exact (hgi b _).comp (hτd w).1
  -- the signs through the arcs and the map
  obtain ⟨oc, oc', hsign⟩ := exists_chartSigns o (f := f a) (g := g b) hσ hτ
    (fun w => (hfat w).mdifferentiableAt (by simp))
    (fun w => (hg b _).mdifferentiableAt (by simp))
  obtain ⟨q, N, hN, hNp, hq, hbot, htop⟩ := exists_edgeMap o hF₁ hG₁ hF₁i hG₁i
    (fun w => hfint a _ (hσb w)) (fun w => hgint b _) oc oc'
    (by rw [show F₁ = f a ∘ σ from rfl, show G₁ = g b ∘ τ from rfl, hsign, hσ₁, hτ₁]; exact hne)
    (by rw [show F₁ = f a ∘ σ from rfl, show G₁ = g b ∘ τ from rfl, hsign, hsign, hσ₀, hσ₁, hτ₀,
      hτ₁]; exact hopp)
    (hnull.comp hσ.contMDiff.continuous hτ.contMDiff.continuous (fun w _ => hσb w) (by
      rintro _ (rfl | rfl) <;> simp [hσ₀, hσ₁, hτ₀, hτ₁]))
  have hqb : ∀ w ∈ bottomEdge, q (w, 0) = f a (σ (w.re : ℂ)) := fun w hw => by
    obtain ⟨hs, he⟩ := eq_of_mem_bottomEdge hw
    rw [he]
    exact (hbot w.re hs).1
  have hqt : ∀ w ∈ topEdge, q (w, 0) = g b (τ (w.re : ℂ)) := fun w hw => by
    obtain ⟨hs, he⟩ := eq_of_mem_topEdge hw
    have h := (htop w.re hs).self_of_nhds.2
    rwa [sheetGraph_ofReal, ← he] at h
  -- special points of the arcs are their ends
  have hendF : ∀ t : ℝ, t ∈ Icc (-1) 1 → (a, σ t) ∈ Cx → t = -1 ∨ t = 1 := fun t ht h => hσP t ht h
  have hendG : ∀ t : ℝ, t ∈ Icc (-1) 1 → (b, τ t) ∈ Cy → t = -1 ∨ t = 1 := fun t ht h => hτP t ht h
  have hFend : ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ a', ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f a' x = f a (σ t) → (a', x) = (a, σ t) := fun t ht => eq_of_apply_eq_arc
    (fun t _ => hσc _) hendF (fun z hz hz' => Or.inr ⟨hz, hz'⟩)
    (hσ₀ ▸ hc.disc_unique ((a, x₀), (b, y₀)) ⟨hx₀m, hx₀y⟩)
    (hσ₁ ▸ hc.disc_unique ((a, x₁), (b, y₁)) ⟨hx₁m, hx₁y⟩) ht
  have hGend : ∀ t : ℝ, t ∈ Icc (-1) 1 → ∀ b' y, g b' y = g b (τ t) → (b', y) = (b, τ t) :=
    fun t ht b' y => eq_of_apply_eq_arc (s := univ) (fun t _ => mem_univ _) hendG
      (fun z _ hz => Or.inr (hz.imp fun z' h => h.2))
      (hτ₀ ▸ fun b' y _ => hc.sphere_unique ((a, x₀), (b, y₀)) ⟨hx₀m, hx₀y⟩ b' y)
      (hτ₁ ▸ fun b' y _ => hc.sphere_unique ((a, x₁), (b, y₁)) ⟨hx₁m, hx₁y⟩ b' y) ht b' y
      (mem_univ _)
  have hcorner : ∀ t : ℝ, t = -1 ∨ t = 1 →
      (t : ℂ) ∈ bottomEdge ∧ (t : ℂ) ∈ topEdge ∧ (⟨t, 1 - t ^ 2⟩ : ℂ) = (t : ℂ) := by
    rintro t (rfl | rfl) <;>
      exact ⟨⟨⟨by simp, by simp⟩, by simp⟩, ⟨⟨by simp, by simp⟩, by simp⟩,
        Complex.ext rfl (by simp)⟩
  have hpl : ∀ w ∈ whitneyDisc, ((w, 0) : ℂ × ℂ) ∈ whitneyPlate := fun w hw => ⟨hw, rfl⟩
  refine ⟨q, N, ?_⟩
  set F := ⋃ a, f a '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  set G := ⋃ b, g b '' (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  -- the second sheet as seen on the sphere
  set V := interior {w | sheetGraph w ∈ N ∧ q (sheetGraph w) = g b (τ w)} with hVdef
  have hseg : ∀ t : ℝ, t ∈ Icc (-1) 1 → (t : ℂ) ∈ V := fun t ht =>
    mem_interior_iff_mem_nhds.2 (htop t ht)
  have hτe : Topology.IsOpenEmbedding τ :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hτ.contMDiff.continuous hτi
      hτ.isOpenMap
  set e := hτe.toOpenPartialHomeomorph τ with hedef
  have hes : ∀ w, e.symm (τ w) = w := fun w => e.left_inv (by simp [hedef])
  refine ⟨τ '' V, fun y => sheetGraph (e.symm y), ⟨hN, hq, hNp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
    ?_, fun y _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · exact fun w hw => mem_iUnion.2 ⟨a, _, hσc _, (hqb w hw).symm⟩
  · intro w hw
    obtain ⟨hs, he⟩ := eq_of_mem_bottomEdge hw
    obtain ⟨-, B, hB, htB, hBev⟩ := hbot w.re hs
    rw [← he] at hBev
    filter_upwards [hBev, eventually_mem_image_of_unique (isCompact_closedBall _ _)
      (fun a' => (hf a').continuousOn) (hσ.isOpenMap _ hB) (mem_image_of_mem σ htB)
      (hFend w.re hs) (hq _ (hNp (hpl w hw.1))).contMDiffAt.continuousAt (hqb w hw)]
      with p h1 h2 hpF
    refine h1 ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := h2 hpF
    exact ⟨u, hu, hue⟩
  · intro w hw hwG
    obtain ⟨hs, he⟩ := eq_of_mem_bottomEdge hw
    obtain ⟨b', y, -, hy⟩ := mem_iUnion.1 hwG
    rw [hqb w hw] at hy
    have := hendF w.re hs (Or.inl ⟨((a, σ (w.re : ℂ)), (b', y)), ⟨hσc _, hy.symm⟩, rfl⟩)
    rw [he]
    exact (hcorner _ this).2.1
  · exact fun w hw => mem_iUnion.2 ⟨b, _, mem_univ _, (hqt w hw).symm⟩
  · intro w hw
    obtain ⟨hs, he⟩ := eq_of_mem_topEdge hw
    obtain ⟨Φ, hwΦ, hΦ⟩ := hq _ (hNp (hpl w hw.1))
    have hBo : IsOpen (V ∩ sheetGraph ⁻¹' Φ.source) :=
      isOpen_interior.inter (Φ.open_source.preimage continuous_sheetGraph)
    have htB : (w.re : ℂ) ∈ V ∩ sheetGraph ⁻¹' Φ.source :=
      ⟨hseg _ hs, by rw [mem_preimage, sheetGraph_ofReal, ← he]; exact hwΦ⟩
    filter_upwards [Φ.open_source.mem_nhds hwΦ, eventually_mem_image_of_unique
      isCompact_univ (fun b' => (hg b').continuous.continuousOn) (hτ.isOpenMap _ hBo)
      (mem_image_of_mem τ htB) (fun b' y _ => hGend w.re hs b' y)
      (hq _ (hNp (hpl w hw.1))).contMDiffAt.continuousAt (hqt w hw)] with p hpΦ h2 hpG
    obtain ⟨_, ⟨u, hu, rfl⟩, hue⟩ := h2 hpG
    have hEq : p = sheetGraph u := Φ.injOn hpΦ hu.2 (by
      rw [← hΦ hpΦ, ← hΦ hu.2, (interior_subset hu.1).2, hue])
    exact hEq ▸ ⟨rfl, rfl⟩
  · intro w hw hwF
    obtain ⟨hs, he⟩ := eq_of_mem_topEdge hw
    obtain ⟨a', x, hx, hxe⟩ := mem_iUnion.1 hwF
    rw [hqt w hw] at hxe
    have := hendG w.re hs (Or.inl ⟨((a', x), (b, τ (w.re : ℂ))), ⟨hx, hxe⟩, rfl⟩)
    rw [he, (hcorner _ this).2.2]
    exact (hcorner _ this).1
  · exact injOn_edge hσi hτi hqb hqt (fun t ht x hx => (Prod.mk.inj (hFend t ht a x hx.1 hx.2)).2)
      (fun t ht y hy => (Prod.mk.inj (hGend t ht b y hy)).2) hσc fun t ht t' h => (hcorner t
        (hendF t ht (Or.inl ⟨((a, σ (t : ℂ)), (b, τ (t' : ℂ))), ⟨hσc _, h⟩, rfl⟩))).2.1
  · rw [sheet_inter_sheet', image_pair]
    have h0 := hqb ((-1 : ℝ) : ℂ) (hcorner _ (Or.inl rfl)).1
    have h1 := hqb ((1 : ℝ) : ℂ) (hcorner _ (Or.inr rfl)).1
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.neg_re, Complex.one_re,
      hσ₀, hσ₁] at h0 h1
    rw [h0, h1]
  · refine ⟨hτ.isOpenMap _ isOpen_interior, ?_, ?_, ?_⟩
    · refine continuous_sheetGraph.comp_continuousOn (e.continuousOn_symm.mono ?_)
      rintro _ ⟨w, -, rfl⟩
      simp [hedef]
    · rintro _ ⟨w, hw, rfl⟩
      show sheetGraph (e.symm (τ w)) ∈ N
      rw [hes]
      exact (interior_subset hw).1
    · rintro _ ⟨w, hw, rfl⟩
      show q (sheetGraph (e.symm (τ w))) = _
      rw [hes]
      exact (interior_subset hw).2
  · have hA : {y | y ∈ τ '' V ∧ sheetGraph (e.symm y) ∈ whitneyPlate} =
        (fun t : ℝ => τ t) '' Icc (-1) 1 := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨w, hw, rfl⟩, hwp⟩
        rw [hes] at hwp
        obtain ⟨hd, hz⟩ := hwp
        have him : w.im = 0 := congrArg Complex.im hz
        have hsq : w.re ^ 2 ≤ (1 : ℝ) ^ 2 := by
          have := hd.1
          simp only [sheetGraph] at this
          linarith
        exact ⟨w.re, abs_le.1 (abs_le_of_sq_le_sq hsq (by norm_num)),
          congrArg τ (Complex.ext rfl (by simp [him]))⟩
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨⟨t, hseg t ht, rfl⟩, ?_⟩
        have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        rw [hes]
        exact ⟨⟨by simp [sheetGraph, this], by simp [sheetGraph]⟩,
      Complex.ext rfl (by simp [sheetGraph])⟩
    rw [hA]
    exact isCompact_Icc.image (hτ.contMDiff.continuous.comp Complex.continuous_ofReal)
  · rintro b' y ⟨w, hw, hwy⟩
    obtain ⟨hs, he⟩ := eq_of_mem_topEdge hw
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hGend w.re hs b' y (hwy.symm.trans (hqt w hw)))
    refine ⟨rfl, ⟨_, hseg _ hs, rfl⟩, ?_⟩
    have : w.re ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    show sheetGraph (e.symm (τ _)) ∈ whitneyPlate
    rw [hes]
    exact ⟨⟨by simp [sheetGraph, this], by simp [sheetGraph]⟩,
      Complex.ext rfl (by simp [sheetGraph])⟩

end DiscEmbedding
