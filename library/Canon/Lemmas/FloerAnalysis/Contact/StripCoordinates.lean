/-
Coordinates at the distinguished points of a contact diagram.
-/
import Canon.HeegaardFloer.Contact
import Canon.Lemmas.FloerAnalysis.Contact.PageRegion
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The distinguished points of a contact diagram

In the diagram of a supporting open book and a basis of arcs, the two wide sectors at each
distinguished point lie in the region of the basepoint.  So a domain from the distinguished
generator that vanishes at the basepoint vanishes in these two quarters, and when it is non-negative
in the others it ends at the same generator.

## Main results

* `HeegaardFloer.IsContactDiagram.exists_stripCoordinates`
* `HeegaardFloer.IsContactDiagram.eq_of_isDomain`
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Contact
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer.IsContactDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {D : AnalyticDiagram (-o)}
  {x : D.Generator}

/-- Strip coordinates at the distinguished points of a contact diagram: of local degree one,
with the arc and its push as the curves, and with every function on the regions taking at the
wide sectors its value at the basepoint. -/
theorem exists_stripCoordinates (hx : IsContactDiagram o α D x) :
    ∃ (G : Fin (D.genus + 1 - 1) → ℂ → D.Surface) (p : Fin (D.genus + 1 - 1) → D.Surface),
      (∀ i, ContinuousOn (G i) openStrip ∧ InjOn (G i) openStrip ∧
        HasLocalDegree (G i) (1 / 2) 1 ∧ G i (1 / 2) = p i ∧
        (∀ z ∈ openStrip, G i z ∈ ⋃ k, range (D.lower k) ↔ z.im = 2 * z.re - 1) ∧
        (∀ z ∈ openStrip, G i z ∈ ⋃ k, range (D.upper k) ↔ z.im = 0) ∧
        ∀ f : D.Surface → ℤ,
          (∀ q ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k),
            ∀ q' ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ q,
              f q' = f q) →
          ∀ z ∈ openStrip,
            (0 < z.im ∧ 2 * z.re - 1 < z.im) ∨ (z.im < 0 ∧ z.im < 2 * z.re - 1) →
              f (G i z) = f D.basepoint) ∧
      Injective p ∧ SymmetricProductSpace.mk p = x.1 := by
  obtain ⟨n, L, π, ⟨-, ⟨-, -, T, hT, hπ⟩, -⟩, hup, hlow, H, F, p, ⟨-, -, hfix, hturn⟩,
    ⟨hstrip, hdisj, ⟨e⟩⟩, hupper₀, hlower₀, hz, hp, hpx⟩ := hx
  -- the circles meet the closed page of angle `π` in the arcs
  have harc : ∀ (i : Fin (D.genus + 1 - 1)) (s : ℝ) (u : ℝ), s ∈ Icc (0 : ℝ) 1 →
      u ∈ Icc (-1 : ℝ) 1 → F i (s, u) ∈ {q | π q = -1} ∪ ⋃ j, range (L j) := by
    intro i s u hs hu
    obtain ⟨-, -, hin, ⟨j, φ, -, hj⟩, k, ψ, -, hk⟩ := hstrip i
    rcases hs.1.eq_or_lt with h0 | h0
    · exact Or.inr (mem_iUnion.2 ⟨k, ψ (-u), by
        rw [← h0]; simpa using (hk (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).symm⟩)
    rcases hs.2.eq_or_lt with h1 | h1
    · exact Or.inr (mem_iUnion.2 ⟨j, φ u, by rw [h1]; exact (hj u hu).symm⟩)
    exact Or.inl (hin ⟨(s, u), ⟨⟨h0, h1⟩, hu⟩, rfl⟩).1
  have hback : ∀ q : M, q ∈ {q | π q = -1} ∪ ⋃ j, range (L j) →
      H Real.pi q ∈ {q | π q = -1} ∪ ⋃ j, range (L j) → H Real.pi q = q := by
    intro q hq hq'
    by_cases hqL : q ∈ ⋃ j, range (L j)
    · exact hfix Real.pi q hqL
    rcases hq' with hq' | hq'
    · have h := hturn Real.pi q hqL
      rw [show π (H Real.pi q) = -1 from hq', show π q = -1 from hq.resolve_right hqL,
        Circle.coe_exp, Complex.exp_pi_mul_I] at h
      norm_num at h
    · exact (H Real.pi).injective (hfix Real.pi _ hq')
  have hupper : ∀ i, range (D.inclusion ∘ D.upper i) ∩ ({q | π q = -1} ∪ ⋃ j, range (L j)) =
      (fun s => F i (s, 0)) '' Icc 0 1 := by
    intro i
    rw [hupper₀ i]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro q ⟨hq | ⟨s, hs, he⟩, hq'⟩
      · exact hq
      · have he' : H Real.pi q = F i (s, 0) := he.symm
        have h := hback q hq' (he' ▸ harc i s 0 hs ⟨by norm_num, by norm_num⟩)
        exact ⟨s, hs, he'.symm.trans h⟩
    · obtain ⟨s, hs, rfl⟩ := hq
      exact ⟨Or.inl ⟨s, hs, rfl⟩, harc i s 0 hs ⟨by norm_num, by norm_num⟩⟩
  have hlower : ∀ i, range (D.inclusion ∘ D.lower i) ∩ ({q | π q = -1} ∪ ⋃ j, range (L j)) =
      (fun s => F i (s, 2 * s - 1)) '' Icc 0 1 := by
    intro i
    rw [hlower₀ i]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro q ⟨hq | ⟨_, ⟨s, hs, rfl⟩, rfl⟩, hq'⟩
      · exact hq
      · exact ⟨s, hs,
          (hback _ (harc i s _ hs ⟨by linarith [hs.1], by linarith [hs.2]⟩) hq').symm⟩
    · obtain ⟨s, hs, rfl⟩ := hq
      exact ⟨Or.inl ⟨s, hs, rfl⟩, harc i s _ hs ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  set P : Set M := {q | π q = -1} \ ⋃ i, range (L i) with hPdef
  have hS := D.isDiagram.complexStructure
  set ι := D.inclusion with hι
  -- the handlebodies in the tubes
  have hnotL : ∀ (j : Fin n) t (w : ℂ), w ≠ 0 → T j (t, w) ∉ ⋃ i, range (L i) := by
    intro j t w hw h
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
    rw [← T.core' k s] at hs
    exact hw (T.injective hs.symm).2.1
  have him : ∀ (j : Fin n) t (w : ℂ), w ≠ 0 → (π (T j (t, w))).im = w.im / ‖w‖ := by
    intro j t w hw
    rw [hπ j t w hw, Complex.div_ofReal_im]
  have hT₁ : ∀ j t w, T j (t, w) ∈ D.lowerBody ↔ w.im ≤ 0 := by
    intro j t w
    rw [hlow]
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [Complex.zero_im, le_refl, iff_true]
      exact Or.inl (mem_iUnion.2 ⟨j, t, (T.core' j t).symm⟩)
    · simp only [mem_ofPred_eq, hnotL j t w hw, false_or, him j t w hw,
        div_le_iff₀ (norm_pos_iff.2 hw), zero_mul]
  have hT₂ : ∀ j t w, T j (t, w) ∈ D.upperBody ↔ 0 ≤ w.im := by
    intro j t w
    rw [hup]
    rcases eq_or_ne w 0 with rfl | hw
    · simp only [Complex.zero_im, le_refl, iff_true]
      exact Or.inl (mem_iUnion.2 ⟨j, t, (T.core' j t).symm⟩)
    · simp only [mem_ofPred_eq, hnotL j t w hw, false_or, him j t w hw,
        le_div_iff₀ (norm_pos_iff.2 hw), zero_mul]
  -- the page and the binding lie on the surface
  have hrange : ∀ q, q ∈ ⋃ i, range (L i) ∨ π q = -1 → q ∈ range ι := by
    intro q hq
    rw [hS.range_eq, hlow, hup]
    rcases hq with hq | hq
    · exact ⟨Or.inl hq, Or.inl hq⟩
    · exact ⟨Or.inr (by simp [hq]), Or.inr (by simp [hq])⟩
  have hopenP : ∀ i, ∀ z ∈ closedStrip, z.re ∈ Ioo (0 : ℝ) 1 → F i (z.re, z.im) ∈ P :=
    fun i z hz hre => (hstrip i).2.2.1 (mem_image_of_mem _
      (show (z.re, z.im) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from ⟨hre, hz.2⟩))
  have hendL : ∀ i, ∀ z ∈ closedStrip, z.re ∉ Ioo (0 : ℝ) 1 →
      F i (z.re, z.im) ∈ ⋃ j, range (L j) := by
    intro i z hz hre
    obtain ⟨-, -, -, ⟨j, φ, -, hj⟩, k, ψ, -, hk⟩ := hstrip i
    rcases lt_or_eq_of_le hz.1.2 with h1 | h1
    · rcases lt_or_eq_of_le hz.1.1 with h0 | h0
      · exact absurd ⟨h0, h1⟩ hre
      · rw [← h0]
        exact mem_iUnion.2 ⟨k, ψ (-z.im),
          by simpa using (hk (-z.im) ⟨by linarith [hz.2.2], by linarith [hz.2.1]⟩).symm⟩
    · rw [h1]
      exact mem_iUnion.2 ⟨j, φ z.im, (hj _ hz.2).symm⟩
  have hmaps : ∀ i, MapsTo (F i) (Icc 0 1 ×ˢ Icc (-1) 1) (range ι) := by
    rintro i ⟨s, u⟩ hsu
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · exact hrange _ (Or.inr (hopenP i ⟨s, u⟩ ⟨hsu.1, hsu.2⟩ hs).1)
    · exact hrange _ (Or.inl (hendL i ⟨s, u⟩ ⟨hsu.1, hsu.2⟩ hs))
  set G : Fin (D.genus + 1 - 1) → ℂ → D.Surface := fun i => Contact.stripMap ι (F i) with hG
  have hιG : ∀ i, ∀ z ∈ closedStrip, ι (G i z) = F i (z.re, z.im) :=
    fun i z hz => comp_stripMap (hmaps i) hz
  have hGc : ∀ i, ContinuousOn (G i) closedStrip :=
    fun i => continuousOn_stripMap hS.isEmbedding (hmaps i) (hstrip i).1
  have hGi : ∀ i, InjOn (G i) closedStrip :=
    fun i => injOn_stripMap (hmaps i) (hstrip i).2.1
  have hGd : Pairwise fun i j => Disjoint (G i '' closedStrip) (G j '' closedStrip) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have h := congrArg ι hwz
    rw [hιG j w hw, hιG i z hz] at h
    exact Set.disjoint_left.1 (hdisj hij) ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, rfl⟩
      ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, h⟩
  have hGo : ∀ i, IsOpen (G i '' openStrip) := fun i =>
    isOpen_image_plane isOpen_openStrip ((hGc i).mono openStrip_subset_closedStrip)
      ((hGi i).mono openStrip_subset_closedStrip)
  have hGP : ∀ i, ∀ z ∈ closedStrip, G i z ∈ ι ⁻¹' P ↔ z.re ∈ Ioo (0 : ℝ) 1 := by
    intro i z hz
    rw [mem_preimage, hιG i z hz]
    exact ⟨fun h => by_contra fun hre => h.2 (hendL i z hz hre), hopenP i z hz⟩
  -- the cut page
  have hmid : ι '' (ι ⁻¹' P \ ⋃ i, G i '' midLine) = P \ ⋃ i, (fun s => F i (s, 0)) '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨q, ⟨hqP, hq⟩, rfl⟩
      refine ⟨hqP, fun h => hq ?_⟩
      obtain ⟨i, s, hs, hsq⟩ := mem_iUnion.1 h
      have hmem : (s : ℂ) ∈ closedStrip := ⟨by simpa using hs, by simp⟩
      refine mem_iUnion.2 ⟨i, (s : ℂ), ⟨hmem, by simp⟩, hS.isEmbedding.injective ?_⟩
      simpa [hιG i _ hmem] using hsq
    · rintro q ⟨hqP, hq⟩
      obtain ⟨q', rfl⟩ := hrange q (Or.inr hqP.1)
      refine ⟨q', ⟨hqP, fun h => hq ?_⟩, rfl⟩
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
      refine mem_iUnion.2 ⟨i, z.re, hz.1.1, ?_⟩
      rw [hιG i z hz.1, hz.2]
  have hconn : IsPreconnected (ι ⁻¹' P \ ⋃ i, G i '' midLine) := by
    rw [← hS.isEmbedding.isInducing.isPreconnected_image, hmid,
      isPreconnected_iff_preconnectedSpace]
    have : PreconnectedSpace (ball (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  obtain ⟨C, hC, hCP, hCarc, hCoff, hCwide⟩ :=
    exists_isPreconnected_wide (P := ι ⁻¹' P) hGc hGi hGd hGo hGP hconn
  have harcL : ∀ i, ∀ q ∈ range (D.lower i), ι q ∈ P → q ∈ G i '' arcLines := by
    intro i q hq hqP
    obtain ⟨u, rfl⟩ := hq
    obtain ⟨s, hs, hsq⟩ := (hlower i).subset
      (show ι (D.lower i u) ∈ _ from ⟨⟨u, rfl⟩, Or.inl hqP.1⟩)
    have hmem : (⟨s, 2 * s - 1⟩ : ℂ) ∈ closedStrip :=
      ⟨hs, by simp only [mem_preimage, mem_Icc]; constructor <;> linarith [hs.1, hs.2]⟩
    exact ⟨_, ⟨hmem, Or.inr rfl⟩, hS.isEmbedding.injective ((hιG i _ hmem).trans hsq)⟩
  have harcU : ∀ i, ∀ q ∈ range (D.upper i), ι q ∈ P → q ∈ G i '' arcLines := by
    intro i q hq hqP
    obtain ⟨u, rfl⟩ := hq
    obtain ⟨s, hs, hsq⟩ := (hupper i).subset
      (show ι (D.upper i u) ∈ _ from ⟨⟨u, rfl⟩, Or.inl hqP.1⟩)
    have hmem : (⟨s, 0⟩ : ℂ) ∈ closedStrip := ⟨hs, by simp⟩
    exact ⟨_, ⟨hmem, Or.inl rfl⟩, hS.isEmbedding.injective ((hιG i _ hmem).trans hsq)⟩
  have hCoffcurves : C ⊆ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ := by
    intro q hq h
    rcases h with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact Set.disjoint_left.1 (hCarc k) hq (harcL k q hk (hCP hq))
    · exact Set.disjoint_left.1 (hCarc k) hq (harcU k q hk (hCP hq))
  have hbase : D.basepoint ∈ C := by
    refine hCoff _ hz.1 fun i h => hz.2 (mem_iUnion.2 ⟨i, ?_⟩)
    obtain ⟨w, hw, hwz⟩ := h
    exact ⟨(w.re, w.im), ⟨hw.1, hw.2⟩, ((hιG i w hw).symm.trans (congrArg ι hwz))⟩
  -- the middles of the strips
  have hhalf : (1 / 2 : ℂ) ∈ closedStrip := by norm_num [closedStrip]
  have hGp : ∀ i, G i (1 / 2) = p i := fun i => hS.isEmbedding.injective (by
    rw [hιG i _ hhalf, hp i]
    norm_num)
  refine ⟨G, p, fun i => ⟨(hGc i).mono openStrip_subset_closedStrip,
    (hGi i).mono openStrip_subset_closedStrip, ?_, hGp i, fun z hz' => ?_, fun z hz' => ?_,
    fun f hf z hzo hzw => ?_⟩, fun i j h => ?_, hpx⟩
  · obtain ⟨hc, hi, hP, ⟨j, φ, hφ, hj⟩, -⟩ := hstrip i
    exact hasLocalDegree_stripMap hT hS hπ hT₁ hT₂ (hmaps i) hc hi hP hφ hj
  · have hzc := openStrip_subset_closedStrip hz'
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have hPz := (hGP i z hzc).2 hz'.1
      obtain ⟨u, hu⟩ := hk
      obtain ⟨s, hs, hsq⟩ := (hlower k).subset
        (show ι (G i z) ∈ _ from ⟨⟨u, congrArg ι hu⟩, Or.inl hPz.1⟩)
      rw [hιG i z hzc] at hsq
      have hmem : (s, 2 * s - 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hs, by constructor <;> linarith [hs.1, hs.2]⟩
      obtain rfl : k = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ⟨_, hmem, hsq⟩ ⟨(z.re, z.im), ⟨hzc.1, hzc.2⟩, rfl⟩
      have heq := (hstrip k).2.1 hmem (show (z.re, z.im) ∈ _ from ⟨hzc.1, hzc.2⟩) hsq
      simp only [Prod.mk.injEq] at heq
      linarith [heq.1, heq.2]
    · intro h
      obtain ⟨⟨u, hu⟩, -⟩ := (hlower i).symm.subset
        (show ι (G i z) ∈ _ from ⟨z.re, hzc.1, by simp only; rw [hιG i z hzc, h]⟩)
      exact mem_iUnion.2 ⟨i, u, hS.isEmbedding.injective hu⟩
  · have hzc := openStrip_subset_closedStrip hz'
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have hPz := (hGP i z hzc).2 hz'.1
      obtain ⟨u, hu⟩ := hk
      obtain ⟨s, hs, hsq⟩ := (hupper k).subset
        (show ι (G i z) ∈ _ from ⟨⟨u, congrArg ι hu⟩, Or.inl hPz.1⟩)
      rw [hιG i z hzc] at hsq
      have hmem : (s, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hs, by simp⟩
      obtain rfl : k = i := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) ⟨_, hmem, hsq⟩ ⟨(z.re, z.im), ⟨hzc.1, hzc.2⟩, rfl⟩
      have heq := (hstrip k).2.1 hmem (show (z.re, z.im) ∈ _ from ⟨hzc.1, hzc.2⟩) hsq
      simp only [Prod.mk.injEq] at heq
      exact heq.2.symm
    · intro h
      obtain ⟨⟨u, hu⟩, -⟩ := (hupper i).symm.subset
        (show ι (G i z) ∈ _ from ⟨z.re, hzc.1, by simp only; rw [hιG i z hzc, h]⟩)
      exact mem_iUnion.2 ⟨i, u, hS.isEmbedding.injective hu⟩
  · refine hf _ (hCoffcurves hbase) _ (hC.subset_connectedComponentIn hbase hCoffcurves
      (hCwide i ⟨z, ⟨openStrip_subset_closedStrip hzo, hzo.1, hzw⟩, rfl⟩))
  · by_contra hne
    exact Set.disjoint_left.1 (hGd hne) ⟨_, hhalf, (hGp i).trans h⟩ ⟨_, hhalf, hGp j⟩

/-- **No non-negative domain leaves the distinguished generator** without passing the basepoint: a
class from it to `y` with such a domain ends where it begins. -/
theorem eq_of_isDomain (hx : IsContactDiagram o α D x) {y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f : D.Surface → ℤ} (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hz : f D.basepoint = 0)
    (hnonneg : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) : y = x := by
  classical
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · refine Subtype.ext (SymmetricProductSpace.ext ?_)
    rw [Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points y.1).trans hd),
      Multiset.card_eq_zero.1 ((SymmetricProductSpace.card_points x.1).trans hd)]
  obtain ⟨G, p, hG, hpinj, hpx⟩ := hx.exists_stripCoordinates
  let PD := AnalyticBridge.pointed D hd
  set A := ⋃ k, range (D.lower k) with hA
  set B := ⋃ k, range (D.upper k) with hB
  have hreg : ∀ q ∉ A ∪ B, ∀ q' ∈ connectedComponentIn (A ∪ B)ᶜ q, f q' = f q :=
    fun q hq q' hq' => hf.eq_of_mem_connectedComponentIn (fun k => (PD.isClosed_circles k).1)
      (fun k => (PD.isClosed_circles k).2) hq hq'
  have hcor := hf.hasCorners PD.isCurveFamily_lower PD.isCurveFamily_upper PD.crosses
  have hmem : ∀ i, p i ∈ SymmetricProductSpace.points y.1 := by
    intro i
    obtain ⟨hc, hi, hdeg, hGp, hGA, hGB, hGf⟩ := hG i
    have hhalf : (1 / 2 : ℂ) ∈ openStrip := by norm_num [openStrip]
    have hpA : p i ∈ A := hGp ▸ (hGA _ hhalf).2 (by norm_num)
    have hpB : p i ∈ B := hGp ▸ (hGB _ hhalf).2 (by norm_num)
    obtain ⟨Ψ, hΨ, hax, hsum⟩ := hcor (p i) ⟨hpA, hpB⟩
    obtain ⟨h0, h2⟩ := quarters_eq_zero isOpen_openStrip hc hi hhalf one_ne_zero
      (show IsStraightening 1 (G i (1 / 2)) Ψ by rwa [hGp]) hax hreg hGA hGB hdeg
      fun w hw hw' => (hGf f hreg w hw hw').trans hz
    have hchart :=
      CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have hq : ∀ j, 0 ≤ f (quadrantPoint (CornerChart.onUniv Ψ) j) := fun j => hnonneg _ (by
      have h := hchart.cornerSet_subset j
      rw [← compl_eq_univ_sdiff] at h
      exact h ⟨_, CornerChart.middle_mem_sector j, rfl⟩)
    have hcount : (SymmetricProductSpace.points x.1).count (p i) = 1 := by
      rw [← hpx, SymmetricProductSpace.points_mk]
      exact Multiset.count_eq_one_of_mem
        (by simpa using List.nodup_ofFn.2 hpinj) (by simp)
    have h1 := hq 1
    have h3 := hq 3
    simp only [CornerChart.alternatingSum, h0, h2, hcount] at hsum
    refine Multiset.count_pos.1 ?_
    push_cast at hsum
    omega
  refine Subtype.ext (SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le ?_ ?_).symm)
  · refine (Multiset.le_iff_subset ?_).2 fun q hq => ?_
    · rw [← hpx, SymmetricProductSpace.nodup_points_mk]
      exact hpinj
    · rw [← hpx, SymmetricProductSpace.mem_points_mk] at hq
      obtain ⟨i, rfl⟩ := hq
      exact hmem i
  · rw [SymmetricProductSpace.card_points, SymmetricProductSpace.card_points]

end HeegaardFloer.IsContactDiagram

end
