import Canon.Lemmas.Bordism.Torus.Model
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# The simplices of the bordisms of a model

A model that fits intervals `I` along a smooth parameter `μ` with values in `[0, 1]` gives a
simplex of embedded bordisms with these intervals: its manifold is the image of the product of
the manifold of the model with the extended simplex, over the family of boxes.  The vertical
tangent spaces are the images of the tangent spaces of the manifold of the model.

## Main definitions

* `HigherBord.Model.pBordSimplex`: the simplex of embedded bordisms.

## Main results

* `HigherBord.Model.verticalSpace_totalSpace`: its vertical tangent spaces.
-/

open Bundle Set Function Filter
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n r d l : ℕ} {k : Fin d → ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- The product of the extended simplex with a manifold of a vector space, as a subset of the
product of the vector spaces, has the pair of a local equation and of the sum of the simplex
coordinates minus one as a local equation. -/
theorem exists_isLocalEquation_prod_simplex {M : Set V} (hM : IsSubmanifold n M) {v : V}
    (hv : v ∈ M) (s : ExtSimplex l) :
    ∃ (c : ℕ) (G : V × (Fin (l + 1) → ℝ) → Fin c → ℝ),
      c + (n + l) = Module.finrank ℝ (V × (Fin (l + 1) → ℝ)) ∧
        IsLocalEquation (M ×ˢ range (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ)) (v, s.1) G ∧
        ∀ e : V × (Fin (l + 1) → ℝ), fderiv ℝ G (v, s.1) e = 0 ↔
          e.1 ∈ tangentSpace M v ∧ e.2 ∈ simplexDirection l := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, G₀, hc, hG₀⟩ := hM v hv
  let L : (Fin (l + 1) → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ => ∑ i, ContinuousLinearMap.proj i
  have hL : ∀ t a, L t a = ∑ i, t i := fun t a => by simp [L]
  have hmem : ∀ t : Fin (l + 1) → ℝ, L t = 0 ↔ t ∈ simplexDirection l := fun t => by
    rw [mem_simplexDirection]
    exact ⟨fun h => (hL t 0).symm.trans (congrFun h 0), fun h => funext fun a => (hL t a).trans h⟩
  let e : ((Fin c → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin (c + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨hsm, hsur, U, hU, hvU, hMU⟩ := id hG₀
  let G : V × (Fin (l + 1) → ℝ) → Fin (c + 1) → ℝ := fun z => e (G₀ z.1, L z.2 - fun _ => 1)
  have hG : ContDiff ℝ ∞ G := e.contDiff.comp
    ((hsm.comp contDiff_fst).prodMk ((L.contDiff.comp contDiff_snd).sub contDiff_const))
  have hd : ∀ a, fderiv ℝ G (v, s.1) a = e (fderiv ℝ G₀ v a.1, L a.2) := fun a => by
    have h1 : HasFDerivAt (fun z : V × (Fin (l + 1) → ℝ) => G₀ z.1)
        ((fderiv ℝ G₀ v).comp (ContinuousLinearMap.fst ℝ V _)) (v, s.1) :=
      ((hsm.differentiable (by simp) v).hasFDerivAt).comp (v, s.1) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : V × (Fin (l + 1) → ℝ) => L z.2 - fun _ => (1 : ℝ))
        (L.comp (ContinuousLinearMap.snd ℝ V _)) (v, s.1) :=
      (L.hasFDerivAt.comp (v, s.1) hasFDerivAt_snd).sub_const _
    have h3 : HasFDerivAt G _ (v, s.1) := e.hasFDerivAt.comp (v, s.1) (h1.prodMk h2)
    rw [h3.fderiv]
    rfl
  refine ⟨c + 1, G, ?_, ⟨hG, fun w => ?_, U ×ˢ univ, hU.prod isOpen_univ, ⟨hvU, trivial⟩, ?_⟩,
    fun a => ?_⟩
  · rw [Module.finrank_prod, Module.finrank_fin_fun]
    omega
  · obtain ⟨u, hu⟩ := hsur (e.symm w).1
    refine ⟨(u, Pi.single 0 ((e.symm w).2 0)), ?_⟩
    rw [hd]
    have : L (Pi.single 0 ((e.symm w).2 0)) = (e.symm w).2 := funext fun a => by
      rw [hL, Fin.fin_one_eq_zero a]
      simp
    rw [hu, this]
    simp
  · ext ⟨w, t⟩
    have hw := Set.ext_iff.1 hMU w
    simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff, mem_univ, and_true,
      G, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero, sub_eq_zero, mem_range] at hw ⊢
    constructor
    · rintro ⟨⟨hwM, q, rfl⟩, hwU⟩
      exact ⟨⟨(hw.1 ⟨hwM, hwU⟩).1, funext fun a => (hL _ a).trans q.2⟩, hwU⟩
    · rintro ⟨⟨hw0, ht⟩, hwU⟩
      exact ⟨⟨(hw.2 ⟨hw0, hwU⟩).1, ⟨t, (hL t 0).symm.trans (congrFun ht 0)⟩, rfl⟩, hwU⟩
  · rw [hd, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero, tangentSpace_eq_ker hG₀ hv, hmem]
    rfl

/-- A family of boxes is open in `ℝ^d × |Δ^l|_e`. -/
theorem isOpen_boxFamily (I : ∀ i : Fin d, IntSimplex (k i) l) : IsOpen (boxFamily I) := by
  obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box 0 I
  have : boxFamily I = (fun q : (Fin d → ℝ) × ExtSimplex l =>
      Total.toAmbient (r := 0) (0, q)) ⁻¹' O := Set.ext fun q => (hOI (0, q)).symm
  rw [this]
  exact hO.preimage (Total.continuous_toAmbient.comp (continuous_const.prodMk continuous_id))

namespace Model

variable (m : Model F E n r d V) {I : ∀ i : Fin d, IntSimplex (k i) l}
  {μ : (Fin (l + 1) → ℝ) → ℝ}

omit [FiniteDimensional ℝ V] in
/-- The preimage of a point of the manifold of a model over a neighbourhood. -/
theorem eventually_mem_image_totalMap (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) {x : Total r d l} {v : V} (hv : v ∈ m.M)
    (h : m.map (v, μ x.2.2.1) = (x.1, x.2.1)) :
    ∀ W ∈ 𝓝 ((v, x.2.2.1) : V × (Fin (l + 1) → ℝ)), ∀ᶠ y in 𝓝 (m.totalMap μ (v, x.2.2.1)),
      y ∈ Total.toAmbient '' m.totalSpace I μ →
        y ∈ m.totalMap μ ''
            ((m.M ×ˢ range (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ)) ∩ W) := by
  intro W hW
  obtain ⟨⟨C, hCM, hC, hbox⟩, -⟩ := hfit
  obtain ⟨O, hOW, hO, hvO⟩ := mem_nhds_iff.1 hW
  let K : Set (V × (Fin (l + 1) → ℝ)) := (C ×ˢ Metric.closedBall x.2.2.1 1) \ O
  have hK : IsCompact (m.totalMap μ '' K) :=
    ((hC.prod (isCompact_closedBall _ _)).diff hO).image (m.contDiff_totalMap hμ).continuous
  have hnot : m.totalMap μ (v, x.2.2.1) ∉ m.totalMap μ '' K := by
    rintro ⟨⟨w, t⟩, ⟨⟨hwC, -⟩, hwO⟩, hwt⟩
    have ht : t = x.2.2.1 := congrArg (fun a : Ambient r d l => a.2.2) hwt
    subst ht
    refine hwO ?_
    have : m.map (w, μ x.2.2.1) = m.map (v, μ x.2.2.1) := Prod.ext
      (congrArg (fun a : Ambient r d l => a.1) hwt :)
      (congrArg (fun a : Ambient r d l => a.2.1) hwt :)
    obtain rfl : w = v := m.injOn _ (hμI _) (hCM hwC) hv this
    exact hvO
  have hball : (fun a : Ambient r d l => a.2.2) ⁻¹' Metric.ball x.2.2.1 1 ∈
      𝓝 (m.totalMap μ (v, x.2.2.1)) :=
    (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_snd)).mem_nhds
      (Metric.mem_ball_self one_pos)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot, hball] with y hy hyball
  rintro ⟨z, ⟨hzbox, w, hwM, hw⟩, rfl⟩
  rw [m.toAmbient_eq_totalMap hw] at hy ⊢
  refine ⟨(w, z.2.2.1), ⟨⟨hwM, z.2.2, rfl⟩, hOW ?_⟩, rfl⟩
  by_contra hzO
  refine hy ⟨(w, z.2.2.1), ⟨⟨hbox w hwM z.2.2 ?_, ?_⟩, hzO⟩, rfl⟩
  · rw [hw]
    exact hzbox
  · exact Metric.ball_subset_closedBall hyball

omit [FiniteDimensional ℝ V] in
/-- Near a point, the map of a model takes the product of the manifold with the simplex into the
manifold over the family of boxes. -/
theorem eventually_totalMap_mem {x : Total r d l} (hx : x ∈ m.totalSpace I μ) {v : V}
    (hμ : ContDiff ℝ ∞ μ) (h : m.map (v, μ x.2.2.1) = (x.1, x.2.1)) :
    ∀ᶠ z in 𝓝 ((v, x.2.2.1) : V × (Fin (l + 1) → ℝ)),
      z ∈ m.M ×ˢ range (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ) →
        m.totalMap μ z ∈ Total.toAmbient '' m.totalSpace I μ := by
  obtain ⟨O, hO, hOI⟩ := exists_isOpen_ambient_box r I
  have hxO : m.totalMap μ (v, x.2.2.1) ∈ O := by
    rw [← m.toAmbient_eq_totalMap h]
    exact (hOI x).2 hx.1
  filter_upwards [(hO.preimage (m.contDiff_totalMap hμ).continuous).mem_nhds hxO]
    with ⟨w, t⟩ hz ⟨hwM, s, hs⟩
  obtain rfl : s.1 = t := hs
  exact ⟨((m.map (w, μ s.1)).1, (m.map (w, μ s.1)).2, s), m.mem_totalSpace_mk hwM
    ((hOI ((m.map (w, μ s.1)).1, (m.map (w, μ s.1)).2, s)).1 hz), rfl⟩

/-- A linear map is submersive on the manifold over a family of boxes when its composite with the
derivative of the map of the model is so on the product with the simplex. -/
theorem isSubmersiveOnAt_totalSpace (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) {x : Total r d l} (hx : x ∈ m.totalSpace I μ) {v : V} (hv : v ∈ m.M)
    (h : m.map (v, μ x.2.2.1) = (x.1, x.2.1)) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (p : Ambient r d l →ₗ[ℝ] G) (T : Submodule ℝ G)
    (hT : ∀ u ∈ tangentSpace m.M v, ∀ δ ∈ simplexDirection l,
      p (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, δ)) ∈ T)
    (hsurj : ∀ w ∈ T, ∃ u ∈ tangentSpace m.M v, ∃ δ ∈ simplexDirection l,
      p (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, δ)) = w) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' m.totalSpace I μ) p T x.toAmbient := by
  obtain ⟨c, G₀, hc, hG₀, hker⟩ := exists_isLocalEquation_prod_simplex m.isSubmanifold hv x.2.2
  have hsub : IsSubmersiveOnAt (n + l)
      (m.M ×ˢ range (Subtype.val : ExtSimplex l → Fin (l + 1) → ℝ))
      (p ∘ₗ (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) :
        V × (Fin (l + 1) → ℝ) →ₗ[ℝ] Ambient r d l)) T (v, x.2.2.1) := by
    refine ⟨⟨hv, x.2.2, rfl⟩, c, G₀, hc, hG₀, fun e he => ?_, fun w hw => ?_⟩
    · obtain ⟨hu, hδ⟩ := (hker e).1 he
      exact hT e.1 hu e.2 hδ
    · obtain ⟨u, hu, δ, hδ, rfl⟩ := hsurj w hw
      exact ⟨(u, δ), (hker _).2 ⟨hu, hδ⟩, rfl⟩
  rw [m.toAmbient_eq_totalMap h]
  exact hsub.image (m.contDiff_totalMap hμ) (m.injective_fderiv_totalMap hμ hμI hv _)
    (m.eventually_totalMap_mem hx hμ h) (m.eventually_mem_image_totalMap hμ hμI hfit hv h)
    fun e => rfl

omit [FiniteDimensional ℝ V] in
/-- The manifold of a model over a family of boxes has closed parts over compact sets. -/
theorem isCompact_totalSpace_inter (hμ : ContDiff ℝ ∞ μ) (hfit : m.Fits I μ)
    {K : Set ((Fin d → ℝ) × ExtSimplex l)} (hKI : K ⊆ boxFamily I) (hK : IsCompact K) :
    IsCompact (m.totalSpace I μ ∩ Prod.snd ⁻¹' K) := by
  obtain ⟨⟨C, hCM, hC, hbox⟩, -⟩ := hfit
  let ψ : V × ExtSimplex l → Total r d l := fun z =>
    ((m.map (z.1, μ z.2.1)).1, (m.map (z.1, μ z.2.1)).2, z.2)
  have hψ : Continuous ψ := by
    have h : Continuous fun z : V × ExtSimplex l => m.map (z.1, μ z.2.1) :=
      m.contDiff.continuous.comp (continuous_fst.prodMk (hμ.continuous.comp
        (continuous_subtype_val.comp continuous_snd)))
    exact h.fst.prodMk (h.snd.prodMk continuous_snd)
  have : m.totalSpace I μ ∩ Prod.snd ⁻¹' K = (ψ '' C ×ˢ (Prod.snd '' K)) ∩ Prod.snd ⁻¹' K := by
    ext x
    constructor
    · rintro ⟨⟨hxbox, v, hv, h⟩, hxK⟩
      refine ⟨⟨(v, x.2.2), ⟨hbox v hv x.2.2 ?_, ⟨x.2, hxK, rfl⟩⟩, ?_⟩, hxK⟩
      · rw [h]
        exact hxbox
      · simp [ψ, h]
    · rintro ⟨⟨⟨v, s⟩, ⟨hvC, -⟩, rfl⟩, hxK⟩
      exact ⟨⟨hKI hxK, v, hCM hvC, rfl⟩, hxK⟩
  rw [this]
  exact ((hC.prod (hK.image continuous_snd)).image hψ).inter_right
    (hK.isClosed.preimage continuous_snd)

/-- The simplex of embedded bordisms of a model. -/
def pBordSimplex (I : ∀ i : Fin d, IntSimplex (k i) l) (μ : (Fin (l + 1) → ℝ) → ℝ)
    (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1) (hfit : m.Fits I μ) :
    PBordSimplex r n d k l where
  I := I
  M := m.totalSpace I μ
  subset_box _ hx := hx.1
  isBounded := by
    obtain ⟨⟨C, hCM, hC, hbox⟩, -⟩ := hfit
    refine ((hC.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
      (m.contDiff.continuous.fst : Continuous fun z => (m.map z).1)).isBounded.subset ?_
    rintro _ ⟨x, ⟨hxbox, v, hv, h⟩, rfl⟩
    refine ⟨(v, μ x.2.2.1), ⟨hbox v hv x.2.2 ?_, hμI _⟩, ?_⟩
    · rw [h]
      exact hxbox
    · exact congrArg Prod.fst h
  isClosed x hx hxbox := by
    have : LocallyCompactSpace (ExtSimplex l) :=
      (ExtendedSimplex.chart l).isClosedEmbedding.locallyCompactSpace
    refine mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxFamily I)
      (fun K hKI hK => m.isCompact_totalSpace_inter hμ hfit hKI hK) hx hxbox
  proper _ hKI hK := m.isCompact_totalSpace_inter hμ hfit hKI hK
  submersion x hx := by
    obtain ⟨-, v, hv, h⟩ := id hx
    refine m.isSubmersiveOnAt_totalSpace hμ hμI hfit hx hv h _ _ (fun u _ δ hδ => ?_)
      fun w hw => ⟨0, zero_mem _, w, hw, ?_⟩
    · change (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, δ)).2.2 ∈ _
      rwa [m.snd_snd_fderiv_totalMap hμ]
    · change (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (0, w)).2.2 = w
      rw [m.snd_snd_fderiv_totalMap hμ]
  cut_submersive i j x hx ha hb := by
    obtain ⟨hbox, v, hv, h⟩ := id hx
    have ht : (m.map (v, μ x.2.2.1)).2 = x.2.1 := congrArg Prod.snd h
    refine m.isSubmersiveOnAt_totalSpace hμ hμI hfit hx hv h _ _ (fun u _ δ hδ => ⟨trivial, ?_⟩)
      fun w hw => ?_
    · change (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, δ)).2.2 ∈ _
      rwa [m.snd_snd_fderiv_totalMap hμ]
    obtain ⟨u, hu, hui⟩ := hfit.2 i j v hv x.2.2 (by rw [ht]; exact hbox) (by rw [ht]; exact ha)
      (by rw [ht]; exact hb) fun i' => if h' : i ≤ i' then
        w.1 ⟨i', h'⟩ - (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (0, w.2)).2.1 i' else 0
    refine ⟨u, hu, w.2, hw.2, Prod.ext (funext fun i' => ?_) ?_⟩
    · have hadd : ((u, w.2) : V × (Fin (l + 1) → ℝ)) = (u, 0) + (0, w.2) := by simp
      change (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, w.2)).2.1 i'.1 = _
      rw [hadd, map_add, m.fderiv_totalMap_inl hμ]
      change (fderiv ℝ (fun z => m.map (z, μ x.2.2.1)) v u).2 i'.1 + _ = _
      rw [hui i'.1 i'.2, dif_pos i'.2]
      ring
    · change (fderiv ℝ (m.totalMap μ) (v, x.2.2.1) (u, w.2)).2.2 = w.2
      rw [m.snd_snd_fderiv_totalMap hμ]

/-- The vertical tangent spaces of the simplex of a model are the images of the tangent spaces of
its manifold. -/
theorem verticalSpace_totalSpace (hμ : ContDiff ℝ ∞ μ) (hμI : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hfit : m.Fits I μ) {x : Total r d l} (hx : x ∈ m.totalSpace I μ) {v : V} (hv : v ∈ m.M)
    (h : m.map (v, μ x.2.2.1) = (x.1, x.2.1)) :
    verticalSpace (m.totalSpace I μ) x = (tangentSpace m.M v).map
      (fderiv ℝ (fun w => m.map (w, μ x.2.2.1)) v : V →ₗ[ℝ] (Fin r → ℝ) × (Fin d → ℝ)) := by
  obtain ⟨c, G₀, -, hG₀, hker⟩ := exists_isLocalEquation_prod_simplex m.isSubmanifold hv x.2.2
  have htan := tangentSpace_image hG₀ ⟨hv, x.2.2, rfl⟩ (m.contDiff_totalMap hμ)
    (m.injective_fderiv_totalMap hμ hμI hv _) (m.eventually_totalMap_mem hx hμ h)
    (m.eventually_mem_image_totalMap hμ hμI hfit hv h)
  rw [← m.toAmbient_eq_totalMap h] at htan
  ext a
  unfold verticalSpace
  rw [Submodule.mem_comap, htan, tangentSpace_eq_ker hG₀ ⟨hv, x.2.2, rfl⟩]
  simp only [Submodule.mem_map, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hker]
  constructor
  · rintro ⟨⟨u, δ⟩, ⟨hu, -⟩, he⟩
    obtain rfl : δ = 0 := by
      change (u, δ).2 = 0
      rw [← m.snd_snd_fderiv_totalMap hμ (v, x.2.2.1) (u, δ), he]
      rfl
    rw [m.fderiv_totalMap_inl hμ] at he
    exact ⟨u, hu, Prod.ext (congrArg (fun b : Ambient r d l => b.1) he :)
      (congrArg (fun b : Ambient r d l => b.2.1) he :)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u, 0), ⟨hu, zero_mem _⟩, m.fderiv_totalMap_inl hμ _ _ _⟩

end Model

end HigherBord
