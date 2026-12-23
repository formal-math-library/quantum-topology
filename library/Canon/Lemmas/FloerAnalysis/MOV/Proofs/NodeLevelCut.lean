/-
The planar cut of the middle surface of a node off two points over its source.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeSurface
import Canon.Lemmas.FloerAnalysis.MOV.SpherePlane
import Canon.Bridge.Proofs.Heegaard.KnotFlowDisc
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Planar cuts off two points

Two points of the middle surface over the source go to zero and infinity of a coordinate of that
part, a punctured sphere.  Walls which on the surface are thin bands about the cores and the
sector about the positive axis, with the height in the bands and the imaginary part in the sector
as coordinates, make a planar cut of the surface without the two points.

## Main definitions

* `FloerAnalysis.MOV.twoPointsFree`, `FloerAnalysis.MOV.ReachesPoints`.

## Main results

* `FloerAnalysis.MOV.exists_thin_bands`, `FloerAnalysis.MOV.exists_levelCut`.
* `FloerAnalysis.MOV.isEndProperty_reaches`.
-/

noncomputable section

open Set Function Filter Real Canon Canon.HeegaardFlow.MiddleSurface
open scoped Manifold ContDiff Topology

namespace FloerAnalysis.MOV

/-- A disc of the plane without its centre is preconnected. -/
theorem isPreconnected_ball_sdiff_center (p : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball p r \ {p}) := by
  set Φ := OpenPartialHomeomorph.univBall p r
  have hs : Φ.source = univ := OpenPartialHomeomorph.univBall_source p r
  have ht : Φ.target = Metric.ball p r := OpenPartialHomeomorph.univBall_target p hr
  have h0 : Φ 0 = p := OpenPartialHomeomorph.univBall_apply_zero p r
  have himg : Φ '' {0}ᶜ = Metric.ball p r \ {p} := by
    ext ζ
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨ht ▸ Φ.map_source (hs ▸ mem_univ v),
        fun h => hv (Φ.injOn (hs ▸ mem_univ v) (hs ▸ mem_univ 0) (h.trans h0.symm))⟩
    · rintro ⟨hζ, hne⟩
      have hζt : ζ ∈ Φ.target := ht.symm ▸ hζ
      exact ⟨Φ.symm ζ, fun h => hne (by rw [← Φ.right_inv hζt, h, h0]; rfl), Φ.right_inv hζt⟩
  rw [← himg]
  exact (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall (c := p) (r := r)).continuousOn

/-- A simple closed curve of an open subset is one of the manifold. -/
theorem exists_range_eq_image_val {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {U : TopologicalSpace.Opens X} (γ : SimpleClosedCurve (𝓡 2) U) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) X, γ'.range = Subtype.val '' γ.range := by
  refine ⟨⟨Subtype.val ∘ γ.toFun, contMDiff_subtype_val.comp γ.contMDiff_toFun,
    fun t => congrArg Subtype.val (γ.periodic t),
    fun s t h => γ.injective_mod s t (Subtype.val_injective h), fun t h => γ.immersion t ?_⟩, ?_⟩
  · have hv : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → X) := U.isLocalDiffeomorph_val
    rw [mfderiv_comp t (hv.contMDiff.mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
    exact ((hv _).mfderivToContinuousLinearEquiv (by simp)).injective
      (h.trans (map_zero _).symm)
  · exact (range_comp Subtype.val γ.toFun)
variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- Diffeomorphisms of an open part of a surface which move only points of a compact set keep the
sets coming close to given missing points. -/
theorem isEndProperty_reaches {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {V : TopologicalSpace.Opens X} {F : Set X}
    (hF : Disjoint F V) : IsEndProperty fun C : Set V => F ⊆ closure (Subtype.val '' C) := by
  rintro ψ ⟨L, hL, hfix⟩ C hC p hp
  refine mem_closure_iff.2 fun W hW hpW => ?_
  have hpL : p ∉ Subtype.val '' L := by
    rintro ⟨q, -, rfl⟩
    exact disjoint_left.1 hF hp q.2
  obtain ⟨_, ⟨hcW, hcL⟩, c, hc, rfl⟩ := mem_closure_iff.1 (hC hp) (W ∩ (Subtype.val '' L)ᶜ)
    (hW.inter (hL.image continuous_subtype_val).isClosed.isOpen_compl) ⟨hpW, hpL⟩
  exact ⟨c.1, hcW, c, ⟨c, hc, hfix c fun h => hcL ⟨c, h, rfl⟩⟩, rfl⟩

/-- The middle surface without two points. -/
def twoPointsFree (m : H.MiddleSurface) (a b : m.surface.carrier) :
    TopologicalSpace.Opens m.surface.carrier :=
  ⟨{a, b}ᶜ, (toFinite _).isClosed.isOpen_compl⟩

/-- The set reaches both points. -/
def ReachesPoints (m : H.MiddleSurface) (a b : m.surface.carrier)
    (C : Set (twoPointsFree m a b)) : Prop :=
  {a, b} ⊆ closure (Subtype.val '' C)

variable {m : H.MiddleSurface} (B : m.SaddleBands)

/-- Thin bands about the cores miss any compact set off the cores. -/
theorem exists_thin_bands {n : ℕ} (e : Fin n → H.zeros 1) {T : Set m.surface.carrier}
    (hT : IsCompact T) (hcore : ∀ i t, B.band (e i) (t, 0) ∉ T) :
    ∃ r > (0 : ℝ), r < 1 / 4 ∧
      ∀ i, Disjoint T (B.band (e i) '' (univ ×ˢ Ioo (-(2 * r)) (2 * r))) := by
  choose δ hδ hsub using fun i =>
    (B.isAnnularBand (e i)).exists_image_prod_subset hT.isClosed.isOpen_compl (hcore i)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 / 4 ∧ ∀ i, 2 * r < δ i :=
    nhdsWithin_le_nhds ((eventually_lt_nhds (by norm_num)).and (eventually_all.2 fun i =>
      ContinuousAt.eventually_lt (continuous_const.mul continuous_id).continuousAt
        continuousAt_const (by simp [hδ i])))
  obtain ⟨r, ⟨hr4, hr⟩, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨r, hpos, hr4, fun i => disjoint_left.2 fun y hyT hy => hsub i
    (image_mono (prod_mono subset_rfl (Ioo_subset_Ioo ?_ (hr i).le)) hy) hyT⟩
  linarith [hr i]
/-- **The planar cut off two points.**  Walls with the given traces are a planar cut. -/
theorem exists_levelCut {n : ℕ} (e : Fin n ≃ H.zeros 1)
    {a b : m.surface.carrier} {f : m.surface.carrier → ℂ} {P : Set ℂ} {η : ℝ} (hη : 0 < η)
    (hP : P.Finite) (hf : Topology.IsEmbedding ((m.comingFrom H.source \ {a, b}).domRestrict f))
    (himg : f '' (m.comingFrom H.source \ {a, b}) = (insert 0 P)ᶜ)
    (hPη : ∀ p ∈ P, ¬|p.im| ≤ η * p.re)
    (hball : ∀ K : Set m.surface.carrier, IsCompact K → K ⊆ m.comingFrom H.source →
      ∀ p ∈ P, ∃ r > 0, Disjoint (Metric.ball p r) (f '' (K \ {a, b})))
    (hends : ∀ C ⊆ m.comingFrom H.source \ {a, b},
      (b ∈ closure C ↔ (0 : ℂ) ∈ closure (f '' C)) ∧
        (a ∈ closure C ↔ ¬Bornology.IsBounded (f '' C)))
    {r : ℝ} (hr : 0 < r)
    (hband2 : ∀ i, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-(2 * r)) (2 * r) →
      B.band (e i) q ≠ a ∧ B.band (e i) q ≠ b)
    (W' : Walls (twoPointsFree m a b) (Option (Fin n)))
    (hW' : ∀ x : twoPointsFree m a b,
      (x ∈ W'.nbhd none ↔ (x : m.surface.carrier) ∈ (m.comingFrom H.source \ {a, b}) ∩
        f ⁻¹' {ζ | |ζ.im| < η * ζ.re}) ∧
      W'.coord none x = (f x).im ∧
      ∀ i, (x ∈ W'.nbhd (some i) ↔
          (x : m.surface.carrier) ∈ B.band (e i) '' (univ ×ˢ Ioo (-r) r)) ∧
        ∀ t u, u ∈ Ioo (-r) r → (x : m.surface.carrier) = B.band (e i) (t, u) →
          W'.coord (some i) x = 4 / 3 * arctan u) :
    ∃ (x₀ : CutVertex n (twoPointsFree m a b))
      (Q : PlanarCut (twoPointsFree m a b) (Fin n)),
      IsCutBy x₀ (ReachesPoints m a b) Q ∧ Q.walls = W' := by
  classical
  have := m.connectedSpace
  have hp : H.source ∈ H.zeros 0 := H.mem_zeros_zero_iff.2 rfl
  set A := m.comingFrom H.source
  have hAeq : (⋃ i, (B.core (e i)).range)ᶜ = A :=
    (congrArg compl (iUnion_congr_of_surjective e e.surjective fun _ => rfl)).trans
      (B.compl_iUnion_core hp)
  have hnotA : ∀ i t, B.band (e i) (t, 0) ∉ A := fun i t hA =>
    hAeq.symm.subset hA (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hAmem : ∀ y, (∀ i, y ∉ (B.core (e i)).range) → y ∈ A := fun y hy =>
    hAeq.subset (by simpa using hy)
  set A₀ := A \ {a, b} with hA₀
  have hfc : ContinuousOn f A₀ := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  set Sect := A₀ ∩ f ⁻¹' {ζ | |ζ.im| < η * ζ.re}
  set φ : ℝ → ℝ := fun s => 4 * r / π * arctan s with hφd
  have hk : 0 < 4 * r / π := by positivity
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul contDiff_arctan
  have hφm : StrictMono φ := fun s t hst =>
    mul_lt_mul_of_pos_left (arctan_strictMono hst) hk
  have hφ' : ∀ s, deriv φ s ≠ 0 := fun s => by
    rw [((hasDerivAt_arctan s).const_mul (4 * r / π)).deriv]
    exact (mul_pos hk (by positivity)).ne'
  have hφ1 : φ 1 = r := by rw [hφd]; simp only [arctan_one]; field_simp
  have hφ0 : φ 0 = 0 := by simp [hφd]
  have hφneg : ∀ s, φ (-s) = -φ s := fun s => by simp [hφd]
  have hφrange : ∀ s, φ s ∈ Ioo (-(2 * r)) (2 * r) := fun s => by
    have key : 4 * r / π * (π / 2) = 2 * r := by field_simp; ring
    constructor
    · have := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan s) hk
      rw [mul_neg, key] at this
      exact this
    · have := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two s) hk
      rw [key] at this
      exact this
  let eF : Fin n → ℝ × ℝ → (twoPointsFree m a b) := fun i q =>
    ⟨B.band (e i) (q.1, φ q.2), fun hm => by
      obtain ⟨h1, h2⟩ := hband2 i (q.1, φ q.2) (hφrange q.2)
      rcases hm with hm | hm
      exacts [h1 hm, h2 hm]⟩
  have heF : ∀ i, IsAnnularBand (𝓡 2) (eF i) := fun i => by
    have hb := (B.isAnnularBand (e i)).comp_height hφ hφm.injective hφ'
    have hec : Continuous (eF i) := hb.contMDiff.continuous.subtype_mk _
    have hld : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (eF i) := fun q =>
      (((twoPointsFree m a b)).isLocalDiffeomorph_val _).of_comp hec.continuousAt
        (hb.isLocalDiffeomorph q)
    exact ⟨hld.contMDiff, fun x s => Subtype.ext (hb.periodic x s),
      fun p q h => hb.injective_mod p q (congrArg Subtype.val h),
      fun q => ((hld q).mfderivToContinuousLinearEquiv (by simp)).bijective⟩
  have hnone : ∀ x, x ∈ W'.nbhd none ↔ (x : m.surface.carrier) ∈ Sect := fun x => (hW' x).1
  have hrφ : ∀ {u : ℝ}, u ∈ Ioo (-r) r ↔ ∃ s ∈ Ioo (-1 : ℝ) 1, φ s = u := fun {u} => by
    constructor
    · intro hu
      obtain ⟨s, hs, hsu⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num)
        hφ.continuous.continuousOn (show u ∈ Ioo (φ (-1)) (φ 1) by rwa [hφneg, hφ1])
      exact ⟨s, hs, hsu⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨by rw [← hφ1, ← hφneg]; exact hφm hs.1, by rw [← hφ1]; exact hφm hs.2⟩
  have hsome : ∀ i x, x ∈ W'.nbhd (some i) ↔ x ∈ eF i '' (univ ×ˢ Ioo (-1) 1) := fun i x => by
    refine (((hW' x).2.2 i).1).trans ?_
    constructor
    · rintro ⟨⟨t, u⟩, ⟨-, hu⟩, hx⟩
      obtain ⟨s, hs, rfl⟩ := hrφ.1 hu
      exact ⟨(t, s), ⟨trivial, hs⟩, Subtype.ext hx⟩
    · rintro ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩
      exact ⟨(t, φ s), ⟨trivial, hrφ.2 ⟨s, hs, rfl⟩⟩, rfl⟩
  have hsgn : ∀ i, ∀ q : ℝ × ℝ, q.2 ∈ Ioo (-1 : ℝ) 1 →
      (W'.coord (some i) (eF i q) < 0 ↔ q.2 < 0) ∧
        (W'.coord (some i) (eF i q) = 0 ↔ q.2 = 0) := fun i q hq => by
    have hval : W'.coord (some i) (eF i q) = 4 / 3 * arctan (φ q.2) :=
      ((hW' (eF i q)).2.2 i).2 q.1 _ (hrφ.2 ⟨_, hq, rfl⟩) rfl
    rw [hval]
    have hm : StrictMono fun s => 4 / 3 * arctan (φ s) := fun s t hst =>
      mul_lt_mul_of_pos_left (arctan_strictMono (hφm hst)) (by norm_num)
    have hz : 4 / 3 * arctan (φ 0) = 0 := by simp [hφ0]
    exact ⟨by rw [← hm.lt_iff_lt (a := q.2) (b := 0), hz],
      by rw [← hm.injective.eq_iff (a := q.2) (b := 0), hz]⟩
  have hcut : ∀ x, x ∈ W'.cutSpace ↔ (x : m.surface.carrier) ∈ A := fun x => by
    constructor
    · intro hx
      refine hAmem _ ?_
      rintro i ⟨t, ht⟩
      have hxe : x = eF i (t, 0) := Subtype.ext (ht.symm.trans (by
        show B.band (e i) (t, 0) = B.band (e i) (t, φ 0); rw [hφ0]))
      refine hx i ⟨(hsome i x).2 ⟨(t, 0), ⟨trivial, by norm_num⟩, hxe.symm⟩, ?_⟩
      rw [hxe]
      exact (hsgn i (t, 0) (by norm_num)).2.2 rfl
    · rintro hx i ⟨hn, h0⟩
      obtain ⟨⟨t, s⟩, ⟨-, hs⟩, rfl⟩ := (hsome i x).1 hn
      obtain rfl : s = 0 := (hsgn i (t, s) hs).2.1 h0
      exact hnotA i t (by simpa [eF, hφ0] using hx)
  have hnab : ∀ x : (twoPointsFree m a b), (x : m.surface.carrier) ∉ ({a, b} : Set _) :=
    fun x hx => x.2 hx
  have hcut₀ : ∀ x, x ∈ W'.cutSpace → (x : m.surface.carrier) ∈ A₀ := fun x hx =>
    ⟨(hcut x).1 hx, hnab x⟩
  have himgV : Subtype.val '' W'.cutSpace = A₀ := Subset.antisymm
    (image_subset_iff.2 hcut₀) fun y hy => ⟨⟨y, hy.2⟩, (hcut _).2 hy.1, rfl⟩
  have hchart : (fun x : (twoPointsFree m a b) => f x) '' W'.cutSpace = (insert 0 P)ᶜ := by
    rw [← himg, ← himgV, image_image]
  have hemb : Topology.IsEmbedding (W'.cutSpace.domRestrict fun x => f x) :=
    hf.comp ((Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).codRestrict A₀
      fun x : W'.cutSpace => hcut₀ x x.2)
  -- about each puncture lies one band
  have hnbhd : ∀ p ∈ P, ∃ ρ > 0, ∃ i, ∀ ζ ∈ Metric.ball p ρ, ζ ≠ p →
      ∃ x ∈ W'.nbhd (some i), x ∈ W'.cutSpace ∧ f x = ζ := by
    intro p hp'
    set O : Fin n → Set m.surface.carrier := fun i => B.band (e i) '' (univ ×ˢ Ioo (-r) r)
    have hOo : ∀ i, IsOpen (O i) := fun i =>
      (B.isAnnularBand (e i)).isLocalDiffeomorph.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    obtain ⟨ρ₁, hρ₁, hd₁⟩ := hball (⋃ i, O i)ᶜ (isOpen_iUnion hOo).isClosed_compl.isCompact
      (fun y hy => hAmem y fun i ⟨t, ht⟩ =>
        hy (mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, by linarith, hr⟩, ht⟩)) p hp'
    obtain ⟨ρ₂, hρ₂, hd₂⟩ := Metric.isOpen_iff.1
      (((hP.insert 0).sdiff (t := {p})).isClosed.isOpen_compl) p fun hm => hm.2 rfl
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    set L : Set A₀ := A₀.domRestrict f ⁻¹' (Metric.ball p ρ \ {p})
    have hLimg : A₀.domRestrict f '' L = Metric.ball p ρ \ {p} := by
      rw [image_preimage_eq_iff, range_domRestrict, himg]
      intro ζ hζ hm
      exact hd₂ (Metric.ball_subset_ball (min_le_right _ _) hζ.1) ⟨hm, hζ.2⟩
    have hL : IsPreconnected L := hf.toIsInducing.isPreconnected_image.1
      (hLimg ▸ isPreconnected_ball_sdiff_center p hρ)
    have hLO : ∀ y ∈ L, ∃ i, (y : m.surface.carrier) ∈ O i := fun y hy => by
      by_contra hcon
      exact disjoint_left.1 hd₁ (Metric.ball_subset_ball (min_le_left _ _) hy.1)
        ⟨y, ⟨by simpa using hcon, y.2.2⟩, rfl⟩
    have hne : L.Nonempty := by
      refine image_nonempty.1 (?_ : (A₀.domRestrict f '' L).Nonempty)
      rw [hLimg]
      refine ⟨p + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hρ)]
        linarith
      · simp [hρ.ne']
    obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨i, hi⟩ := hLO y₀ hy₀
    have hdO : ∀ k, k ≠ i → Disjoint (O i) (O k) := fun k hk =>
      (B.disjoint (e.injective.ne (Ne.symm hk))).mono (image_subset_range _ _)
        (image_subset_range _ _)
    have hsub : L ⊆ Subtype.val ⁻¹' O i := by
      refine hL.subset_left_of_subset_union ((hOo i).preimage continuous_subtype_val)
        ((isOpen_biUnion (s := {k | k ≠ i}) fun k _ => hOo k).preimage continuous_subtype_val)
        ?_ (fun y hy => ?_) ⟨y₀, hy₀, hi⟩
      · exact (disjoint_iUnion₂_right.2 hdO).preimage _
      · obtain ⟨k, hk⟩ := hLO y hy
        rcases eq_or_ne k i with rfl | hki
        · exact Or.inl hk
        · exact Or.inr (mem_iUnion₂.2 ⟨k, hki, hk⟩)
    refine ⟨ρ, hρ, i, fun ζ hζ hζp => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hLimg.symm.subset ⟨hζ, hζp⟩
    exact ⟨⟨y, y.2.2⟩, ((hW' ⟨y, y.2.2⟩).2.2 i).1.2 (hsub hy),
      (hcut _).2 y.2.1, rfl⟩
  have hhalf : ∀ (i : Fin n) {pr : ℝ → Prop} {S : Set ℝ}, IsPreconnected S →
      S ⊆ Ioo (-1) 1 → (∀ s ∈ Ioo (-1 : ℝ) 1, s ∈ S ↔ pr s) →
      IsPreconnected (eF i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1 ∧ pr q.2}) := fun i pr S hS hsub hiff => by
    have hset : {q : ℝ × ℝ | q.2 ∈ Ioo (-1 : ℝ) 1 ∧ pr q.2} = univ ×ˢ S := by
      ext q
      exact ⟨fun hq => ⟨trivial, (hiff _ hq.1).2 hq.2⟩,
        fun hq => ⟨hsub hq.2, (hiff _ (hsub hq.2)).1 hq.2⟩⟩
    exact hset ▸ (isPreconnected_univ.prod hS).image _ (heF i).contMDiff.continuous.continuousOn
  have hpieces : ∀ i (pr : ℝ → Prop), (∀ q : ℝ × ℝ, q.2 ∈ Ioo (-1 : ℝ) 1 →
      (pr (W'.coord (some i) (eF i q)) ↔ pr q.2)) →
      {x ∈ W'.nbhd (some i) | pr (W'.coord (some i) x)} =
        eF i '' {q | q.2 ∈ Ioo (-1 : ℝ) 1 ∧ pr q.2} := fun i pr hpr => by
    ext x
    constructor
    · rintro ⟨hx, hp⟩
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := (hsome i x).1 hx
      exact ⟨q, ⟨hq, (hpr q hq).1 hp⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hp⟩, rfl⟩
      exact ⟨(hsome i _).2 ⟨q, ⟨trivial, hq⟩, rfl⟩, (hpr q hq).2 hp⟩
  let Q : PlanarCut ((twoPointsFree m a b)) (Fin n) :=
    { walls := W'
      chart := fun x => f x
      punctures := P
      slope := η
      finite_punctures := hP
      slope_pos := hη
      isEmbedding := hemb
      image_eq := hchart
      nbhd_none := by
        ext x
        refine (hnone x).trans ⟨fun hs => ⟨(hcut x).2 hs.1.1, hs.2⟩,
          fun hs => ⟨hcut₀ x hs.1, hs.2⟩⟩
      coord_none := fun x _ => (hW' x).2.1
      notMem_sector := fun p hp' hs => hPη p hp' hs.le
      isPreconnected_neg := fun i => by
        rw [hpieces i (· < 0) fun q hq => (hsgn i q hq).1]
        exact hhalf i (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 0))
          (Ioo_subset_Ioo_right zero_le_one) fun s hs => ⟨fun h => h.2, fun h => ⟨hs.1, h⟩⟩
      isPreconnected_pos := fun i => by
        rw [hpieces i (0 < ·) fun q hq => by
          have := hsgn i q hq
          rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, this.1, this.2]]
        exact hhalf i (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
          (Ioo_subset_Ioo_left (by norm_num)) fun s hs => ⟨fun h => h.1, fun h => ⟨h, hs.2⟩⟩
      exists_nbhd := hnbhd }
  -- the cut system
  let curve : Fin n → SimpleClosedCurve (𝓡 2) ((twoPointsFree m a b)) := fun i => (heF i).parallel 0
  have hrange : ∀ i, (curve i).range =
      Subtype.val ⁻¹' (B.core (e i)).range := fun i => by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t, by show B.band (e i) (t, 0) = B.band (e i) (t, φ 0); rw [hφ0]⟩
    · rintro ⟨t, ht⟩
      refine ⟨t, Subtype.ext ?_⟩
      show B.band (e i) (t, φ 0) = x
      rw [hφ0]
      exact ht
  have hcompl : (⋃ i, (curve i).range)ᶜ = W'.cutSpace := by
    ext x
    simp only [hrange, hcut, mem_compl_iff, mem_iUnion, mem_preimage, ← hAeq]
  have hCconn : IsConnected W'.cutSpace := by
    have h1 : IsConnected ((insert 0 P)ᶜ : Set ℂ) :=
      (hP.insert 0).countable.isConnected_compl_of_one_lt_rank (by simp)
    refine ⟨image_nonempty.1 (hchart ▸ h1.nonempty), ?_⟩
    rw [← Subtype.range_coe (s := W'.cutSpace), ← image_univ,
      Topology.IsInducing.subtypeVal.isPreconnected_image, ← hemb.toIsInducing.isPreconnected_image,
      image_univ, range_domRestrict, hchart]
    exact h1.isPreconnected
  let x₀ : CutVertex n ((twoPointsFree m a b)) :=
    { curve := curve
      isCutSystem := ⟨fun i k hik => by
        show Disjoint (curve i).range (curve k).range
        rw [hrange, hrange]
        exact (B.disjoint_range_core (e.injective.ne hik)).preimage _, hcompl ▸ hCconn⟩
      maximal := fun γ hγ hpre => by
        obtain ⟨γ', hγ'⟩ := exists_range_eq_image_val γ
        have hγA : γ'.range ⊆ A₀ := by
          rw [hγ', ← himgV]
          refine image_mono fun x hx => ?_
          rw [← hcompl, mem_compl_iff, mem_iUnion]
          exact fun ⟨i, hi⟩ => disjoint_left.1 (hγ i) hi hx
        refine B.not_isPreconnected_compl_core_sdiff e γ' (fun i => disjoint_left.2 fun y hy hy' =>
          hAeq.symm.subset (hγA hy').1 (mem_iUnion.2 ⟨i, hy⟩)) ?_
        rw [hAeq]
        have hS : IsPreconnected (A₀ \ γ'.range) := by
          rw [hγ', ← himgV, ← hcompl, ← image_sdiff Subtype.val_injective]
          exact Topology.IsInducing.subtypeVal.isPreconnected_image.2 hpre
        have hcγ : IsCompact (f '' γ'.range) := by
          obtain ⟨u, hu, -, hur⟩ := γ'.exists_circleMap
          exact (hur ▸ isCompact_range hu).image_of_continuousOn (hfc.mono hγA)
        have hfin := hP.insert 0
        have hcov : (univ : Set ℂ) ⊆ f '' (A₀ \ γ'.range) ∪ (insert 0 P ∪ f '' γ'.range) :=
          fun ζ _ => by
            by_cases hζ : ζ ∈ (insert 0 P : Set ℂ)
            · exact Or.inr (Or.inl hζ)
            obtain ⟨y, hy, rfl⟩ := himg.symm.subset hζ
            by_cases hyγ : y ∈ γ'.range
            · exact Or.inr (Or.inr (mem_image_of_mem f hyγ))
            · exact Or.inl (mem_image_of_mem f ⟨hy, hyγ⟩)
        have hab := hends (A₀ \ γ'.range) sdiff_subset
        have haC : a ∈ closure (A₀ \ γ'.range) := hab.2.2 fun hbd =>
          NormedSpace.unbounded_univ ℝ ℂ
            ((hbd.union (hfin.isBounded.union hcγ.isBounded)).subset hcov)
        have hbC : b ∈ closure (A₀ \ γ'.range) := hab.1.2 (mem_closure_iff.2 fun O hO h0 => by
          obtain ⟨ζ, hζ, hζc⟩ := (hfin.countable.dense_compl ℝ).inter_open_nonempty
            (O ∩ (f '' γ'.range)ᶜ) (hO.inter hcγ.isClosed.isOpen_compl) ⟨0, h0, fun ⟨y, hy, hy0⟩ =>
              himg.subset (mem_image_of_mem f (hγA hy)) (Or.inl hy0)⟩
          exact ⟨ζ, hζ.1, (hcov trivial).resolve_right fun hh => hh.elim hζc hζ.2⟩)
        refine hS.subset_closure (sdiff_subset_sdiff_left sdiff_subset) fun y hy => ?_
        by_cases hyab : y ∈ ({a, b} : Set _)
        · rcases hyab with rfl | rfl
          exacts [haC, hbC]
        · exact subset_closure ⟨⟨hy.1, hyab⟩, hy.2⟩ }
  refine ⟨x₀, Q, ⟨fun i => ⟨eF i, heF i, 1, one_pos, rfl, Set.ext (hsome i), hsgn i⟩,
    fun C hC => ?_⟩, rfl⟩
  obtain ⟨hb', ha'⟩ := hends (Subtype.val '' C)
      ((image_mono hC).trans himgV.subset)
  rw [image_image] at hb' ha'
  simp only [ReachesPoints, insert_subset_iff, singleton_subset_iff]
  exact ⟨fun hh => ⟨hb'.1 hh.2, ha'.1 hh.1⟩, fun hh => ⟨ha'.2 hh.2, hb'.2 hh.1⟩⟩
end FloerAnalysis.MOV

end
