/-
A planar spine drawn inside a banded graph onto which the surface retracts fills the plane less
its points.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Topology.Tree
import Canon.Skein.StripGraph
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Spines of banded graphs fill

A planar surface embedded as the plane less some points carries a banded graph onto which it
deformation retracts.  A planar spine whose squares lie in the discs of the graph and whose bands
follow the strips, the width reparametrised, fills the plane less the points.  Functions on the
graph are glued from functions on discs and strips, the graph is connected as a retract of a
connected surface, and logarithms are lifted along the deformation through the covering `exp`.

## Main results

* `Standardisation.Extraction.hasLogOn_univ_of_isDeformationRetract`: logarithms on a deformation
  retract extend to the whole space.
* `Standardisation.Extraction.fills_of_retract`: the spine fills.
-/

noncomputable section

open Set Metric ContinuousLog Function Topology
open scoped Topology Real

namespace Standardisation.Extraction

section General

variable {X : Type*} [TopologicalSpace X]

/-- A function without zeros has a logarithm on a copy of the closed disc. -/
theorem hasLogOn_of_homeomorph_closedBall {s : Set X}
    (φ : s ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {f : X → ℂ} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ 0) : HasLogOn f s := by
  classical
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let p : X → EuclideanSpace ℝ (Fin 2) := fun x => if h : x ∈ s then φ ⟨x, h⟩ else 0
  let q : EuclideanSpace ℝ (Fin 2) → X := fun y =>
    if h : y ∈ B then φ.symm ⟨y, h⟩ else φ.symm ⟨0, mem_closedBall_self zero_le_one⟩
  have hq : ContinuousOn q B := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp φ.symm.continuous).congr fun y => ?_
    have hy : (y : EuclideanSpace ℝ (Fin 2)) ∈ B := y.2
    simp only [comp_apply, domRestrict_apply, q, dif_pos hy]
  have hp : ContinuousOn p s := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp φ.continuous).congr fun x => ?_
    simp only [comp_apply, domRestrict_apply, p, dif_pos x.2, Subtype.coe_eta]
  have hqs : MapsTo q B s := fun y hy => by simp only [q, dif_pos hy, Subtype.coe_prop]
  refine ((hasLogOn_of_isCompact_convex (isCompact_closedBall _ _) (convex_closedBall _ _)
    (hf.comp hq hqs) fun y hy => h0 _ (hqs hy)).comp hp fun x hx => ?_).congr fun x hx => ?_
  · simp only [p, dif_pos hx]
    exact (φ ⟨x, hx⟩).2
  · have hm : (φ ⟨x, hx⟩ : EuclideanSpace ℝ (Fin 2)) ∈ B := (φ ⟨x, hx⟩).2
    simp only [comp_apply, p, q, dif_pos hx, dif_pos hm, Subtype.coe_eta,
      Homeomorph.symm_apply_apply]

/-- **Logarithms extend from a deformation retract.** -/
theorem hasLogOn_univ_of_isDeformationRetract {A : Set X}
    (hA : Topology.IsDeformationRetract A) {f : X → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hlog : HasLogOn f A) : HasLogOn f univ := by
  obtain ⟨r, hr, ⟨H⟩⟩ := hA
  obtain ⟨φ, hφ, hfφ⟩ := hlog
  let K : C(unitInterval × X, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨f (H.symm p), h0 _⟩, (hf.comp (map_continuous H.symm)).subtype_mk _⟩
  let L₀ : C(X, ℂ) := ⟨φ ∘ r, hφ.comp_continuous r.continuous hr⟩
  have hK0 : ∀ x, K (0, x) = (⟨Complex.exp (L₀ x), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    fun x => Subtype.ext (by
      show f (H.symm (0, x)) = Complex.exp (φ (r x))
      rw [H.symm.apply_zero, hfφ _ (hr x)])
  let L := Complex.isCoveringMap_exp.liftHomotopy K L₀ hK0
  refine ⟨fun x => L (1, x), (L.continuous.comp (by fun_prop)).continuousOn, fun x _ => ?_⟩
  have h := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts K L₀ hK0) (1, x))
  change Complex.exp (L (1, x)) = f (H.symm (1, x)) at h
  rw [h, H.symm.apply_one]
  rfl

end General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE g : ℕ}

/-- **Gluing on a banded graph.**  Functions on the discs and on the parameters of the strips that
agree at the ends of the strips are one continuous function on the graph. -/
theorem exists_continuousOn_support {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (G : Skein.StripGraph F nV nE) (φ : Fin nV → F → Y) (χ : Fin nE → ℝ × ℝ → Y)
    (hφ : ∀ v, ContinuousOn (φ v) (G.disc v))
    (hχ : ∀ j, ContinuousOn (χ j) (Icc 0 1 ×ˢ Icc (-1) 1))
    (hagree : ∀ j b, ∀ s ∈ Icc (-1 : ℝ) 1,
      χ j (endRe b, s) = φ (G.ends j b) (G.strip j (endRe b, s))) :
    ∃ Φ : F → Y, ContinuousOn Φ G.support ∧ (∀ v, EqOn Φ (φ v) (G.disc v)) ∧
      ∀ j, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Φ (G.strip j q) = χ j q := by
  classical
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 with hQdef
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hc : ∀ j, ContinuousOn (G.strip j) Q := fun j => (G.contMDiffOn_strip j).continuousOn
  have hi : ∀ j, InjOn (G.strip j) Q := fun j q hq q' hq' h =>
    (G.strip_injective j j q hq q' hq' h).2
  have hinv : ∀ j, LeftInvOn (invFunOn (G.strip j) Q) (G.strip j) Q :=
    fun j => (hi j).leftInvOn_invFunOn
  let A : Fin nV ⊕ Fin nE → Set F := Sum.elim G.disc fun j => G.strip j '' Q
  let ψ : Fin nV ⊕ Fin nE → F → Y := Sum.elim φ fun j => χ j ∘ invFunOn (G.strip j) Q
  have hA : ∀ i, IsClosed (A i) := by
    rintro (v | j)
    · obtain ⟨e⟩ := G.disc_homeomorph v
      have := isCompact_iff_compactSpace.1
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      have := e.symm.compactSpace
      exact (isCompact_iff_compactSpace.2 this).isClosed
    · exact (hQ.image_of_continuousOn (hc j)).isClosed
  have hψ : ∀ i, ContinuousOn (ψ i) (A i) := by
    rintro (v | j)
    · exact hφ v
    · refine (hχ j).comp (Standardisation.continuousOn_invFunOn hQ (hc j) (hi j)) ?_
      rintro _ ⟨q, hq, rfl⟩
      rwa [hinv j hq]
  have hmix : ∀ v j, EqOn (φ v) (χ j ∘ invFunOn (G.strip j) Q) (G.disc v ∩ G.strip j '' Q) := by
    rintro v j x ⟨hv, hj⟩
    obtain ⟨b, rfl, s, hs, rfl⟩ := (G.strip_inter_disc j v).le ⟨hj, hv⟩
    have hb : ((if b then 1 else 0 : ℝ), s) ∈ Q := ⟨endRe_mem b, hs⟩
    rw [comp_apply, hinv j hb]
    exact (hagree j b s hs).symm
  have hag : ∀ i i', EqOn (ψ i) (ψ i') (A i ∩ A i') := by
    rintro (v | j) (w | k)
    · intro x hx
      rcases eq_or_ne v w with rfl | hne
      · rfl
      · exact absurd hx.2 (disjoint_left.1 (G.disjoint_disc v w hne) hx.1)
    · exact hmix v k
    · exact fun x hx => (hmix w j ⟨hx.2, hx.1⟩).symm
    · rintro x ⟨⟨q, hq, rfl⟩, q', hq', h⟩
      obtain ⟨rfl, -⟩ := G.strip_injective j k q hq q' hq' h.symm
      rfl
  obtain ⟨Φ, hΦc, hΦ⟩ := exists_continuousOn_glue hA hψ hag
  have hsub : G.support ⊆ ⋃ i, A i :=
    union_subset (iUnion_subset fun v => subset_iUnion A (Sum.inl v))
      (iUnion_subset fun j => subset_iUnion A (Sum.inr j))
  refine ⟨Φ, hΦc.mono hsub, fun v => hΦ (Sum.inl v), fun j q hq => ?_⟩
  rw [hΦ (Sum.inr j) ⟨q, hq, rfl⟩]
  show χ j (invFunOn (G.strip j) Q (G.strip j q)) = _
  rw [hinv j hq]

/-- A property of vertices that every edge carries from one end to the other is constant on a
connected banded graph. -/
theorem iff_of_isPreconnected_support (G : Skein.StripGraph F nV nE)
    (hG : IsPreconnected G.support) (P : Fin nV → Prop)
    (hP : ∀ j, P (G.ends j false) ↔ P (G.ends j true)) (v w : Fin nV) : P v ↔ P w := by
  classical
  obtain ⟨Φ, hΦ, hΦv, -⟩ := exists_continuousOn_support G (Y := Bool)
    (fun u _ => decide (P u)) (fun j _ => decide (P (G.ends j false)))
    (fun _ => continuousOn_const) (fun _ => continuousOn_const) fun j b _ _ => by
      cases b
      · rfl
      · exact decide_eq_decide.2 (hP j)
  have hd : ∀ u, ∃ x ∈ G.disc u, x ∈ G.support := fun u => by
    obtain ⟨e⟩ := G.disc_homeomorph u
    exact ⟨e.symm ⟨0, mem_closedBall_self zero_le_one⟩, Subtype.coe_prop _,
      Or.inl (mem_iUnion.2 ⟨u, Subtype.coe_prop _⟩)⟩
  obtain ⟨x, hxv, hx⟩ := hd v
  obtain ⟨y, hyw, hy⟩ := hd w
  have h := hG.constant hΦ hx hy
  rw [hΦv v hxv, hΦv w hyw] at h
  exact decide_eq_decide.1 h

/-- The core of a spine is connected when every property of vertices that edges carry is
constant. -/
theorem isPreconnected_core (S : PlanarSpine nV nE g)
    (hS : ∀ P : Fin nV → Prop, (∀ j, P (S.ends j false) ↔ P (S.ends j true)) →
      ∀ v w, P v ↔ P w) : IsPreconnected S.core := by
  have hband : ∀ j, IsPreconnected (S.band j '' bandCore) := fun j =>
    ((((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)).isPreconnected.image _
      ((S.continuousOn_band j).mono bandCore_subset))
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro U W hU hW hcov hdis
  rw [eq_empty_iff_forall_notMem] at hdis
  let P : Fin nV → Prop := fun v => S.vertexCore v ⊆ U
  have hv : ∀ v, S.vertexCore v ⊆ U ∨ S.vertexCore v ⊆ W := fun v =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (S.isPreconnected_vertexCore v) U W hU hW
      ((S.vertexCore_subset_core v).trans hcov)
      (eq_empty_of_forall_notMem fun x hx => hdis x ⟨S.vertexCore_subset_core v hx.1, hx.2⟩)
  have hj : ∀ j, S.band j '' bandCore ⊆ U ∨ S.band j '' bandCore ⊆ W := fun j =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hband j) U W hU hW
      ((S.band_core_subset j).trans hcov)
      (eq_empty_of_forall_notMem fun x hx => hdis x ⟨S.band_core_subset j hx.1, hx.2⟩)
  have hjP : ∀ j b, S.band j '' bandCore ⊆ U ↔ P (S.ends j b) := fun j b => by
    have hz : (endRe b : ℂ) ∈ endSegment b 1 :=
      ⟨Complex.ofReal_re _, by simp⟩
    have hzc : (endRe b : ℂ) ∈ bandCore :=
      ⟨by simpa using endRe_mem b, hz.2⟩
    have hx := S.band_mem_vertexCore j b hz
    have hxj : S.band j (endRe b : ℂ) ∈ S.band j '' bandCore := ⟨_, hzc, rfl⟩
    exact ⟨fun h => (hv _).resolve_right fun h' =>
        hdis _ ⟨S.band_core_subset j hxj, h hxj, h' hx⟩,
      fun h => (hj j).resolve_right fun h' =>
        hdis _ ⟨S.band_core_subset j hxj, h hx, h' hxj⟩⟩
  have hall := hS P fun j => (hjP j false).symm.trans (hjP j true)
  rw [S.core_eq]
  by_cases hP : ∀ v, P v
  · exact Or.inl (union_subset (iUnion_subset hP)
      (iUnion_subset fun j => (hjP j false).2 (hP _)))
  · obtain ⟨u, hu⟩ := not_forall.1 hP
    refine Or.inr (union_subset (iUnion_subset fun v => (hv v).resolve_left ?_)
      (iUnion_subset fun j => (hj j).resolve_left fun h => hu ?_))
    · exact fun h => hu ((hall v u).1 h)
    · exact (hall _ u).1 ((hjP j false).1 h)

/-- **The spine fills.**  Let a planar surface, embedded as the plane less some points, retract
onto a banded graph.  A planar spine whose squares are in the discs and whose bands follow the
strips fills the plane less the points. -/
theorem fills_of_retract (G : Skein.StripGraph F nV nE)
    (hret : Topology.IsDeformationRetract G.support) (hne : Nonempty (Fin nV))
    (S : PlanarSpine nV nE g) (hP : Injective S.puncture) (e : F → ℂ) (he : IsEmbedding e)
    (hrange : range e = (range S.puncture)ᶜ) (hends : S.ends = G.ends)
    (hchart : ∀ v, S.chart v '' stdSquare ⊆ e '' G.disc v) (σ : ℝ → ℝ) (sgn : Fin nE → ℝ)
    (hsgn : ∀ j, sgn j = 1 ∨ sgn j = -1) (hσ : ContinuousOn σ (Icc (-2) 2))
    (hσm : MapsTo σ (Icc (-2) 2) (Icc (-1) 1))
    (hband : ∀ j, ∀ z ∈ bandRect, S.band j z = e (G.strip j (z.re, sgn j * σ z.im))) :
    S.Fills := by
  classical
  obtain ⟨v₀⟩ := hne
  obtain ⟨φ₀⟩ := G.disc_homeomorph v₀
  have : Nonempty F := ⟨φ₀.symm ⟨0, mem_closedBall_self zero_le_one⟩⟩
  have hinv : ∀ x, invFun e (e x) = x := leftInverse_invFun he.injective
  have hinvc : ContinuousOn (invFun e) (range e) := by
    rw [he.toIsInducing.continuousOn_iff]
    refine continuousOn_id.congr ?_
    rintro _ ⟨x, rfl⟩
    simp only [comp_apply, hinv, id]
  let κ : Fin nE → ℂ → ℝ × ℝ := fun j z => (z.re, sgn j * σ z.im)
  have hκ : ∀ j, MapsTo (κ j) bandRect (Icc 0 1 ×ˢ Icc (-1) 1) := fun j z hz => by
    obtain ⟨h1, h2⟩ := hσm hz.2
    refine ⟨hz.1, ?_⟩
    rcases hsgn j with h | h <;> simp only [κ, h, mem_Icc, one_mul, neg_one_mul] <;>
      constructor <;> linarith
  have hκc : ∀ j, ContinuousOn (κ j) bandRect := fun j =>
    Complex.continuous_re.continuousOn.prodMk
      (continuousOn_const.mul (hσ.comp Complex.continuous_im.continuousOn fun z hz => hz.2))
  have hvc : ∀ v, S.vertexCore v ⊆ e '' G.disc v := fun v =>
    (S.vertexCore_subset v).trans (hchart v)
  have hpt : ∀ v, S.chart v 0 ∈ S.vertexCore v := fun v =>
    ⟨0, Or.inl (by rw [stateRect, Complex.mem_reProdIm]; norm_num), rfl⟩
  obtain ⟨r, hr, ⟨H⟩⟩ := hret
  have hfix : ∀ x ∈ G.support, r x = x := fun x hx => (H.fst_eq_snd hx).symm
  have hdisc : ∀ v, G.disc v ⊆ G.support := fun v x hx => Or.inl (mem_iUnion.2 ⟨v, hx⟩)
  have hstrip : ∀ j, G.strip j '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ G.support := fun j x hx =>
    Or.inr (mem_iUnion.2 ⟨j, hx⟩)
  refine ⟨hP, fun v => ?_, fun j => ?_, ?_, ?_, fun j => ?_, fun f hf h0 hlog => ?_⟩
  · exact disjoint_compl_left.mono_left
      ((hchart v).trans ((image_subset_range _ _).trans hrange.le))
  · refine disjoint_compl_left.mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← hrange, hband j z hz]
    exact mem_range_self _
  · exact ⟨_, S.vertexCore_subset_core v₀ (hpt v₀)⟩
  · have huniv : IsPreconnected (univ : Set F) := by
      rw [← he.toIsInducing.isPreconnected_image, image_univ, hrange]
      exact ((countable_range S.puncture).isConnected_compl_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isPreconnected
    have hK : IsPreconnected G.support := by
      have : r '' univ = G.support := by
        rw [image_univ]
        exact Subset.antisymm (range_subset_iff.2 hr) fun x hx => ⟨x, hfix x hx⟩
      rw [← this]
      exact huniv.image _ r.continuous.continuousOn
    exact isPreconnected_core S fun P hP' => iff_of_isPreconnected_support G hK P (hends ▸ hP')
  · -- turn once along the strip `j`
    obtain ⟨Φ, hΦ, hΦv, hΦs⟩ := exists_continuousOn_support G (fun _ _ => (1 : ℂ))
      (fun k q => if k = j then Complex.exp (2 * π * q.1 * Complex.I) else 1)
      (fun _ => continuousOn_const) (fun k => by
        by_cases hk : k = j
        · simp only [hk, if_true]
          fun_prop
        · simp only [hk, if_false]
          exact continuousOn_const) fun k b s _ => by
        cases b <;> simp [endRe, Complex.exp_two_pi_mul_I]
    refine ⟨fun z => Φ (r (invFun e z)), id, ?_, fun z _ => ?_, continuous_id, rfl, rfl,
      fun z hz hzj => ?_, fun z hz => ?_⟩
    · rw [← hrange]
      exact hΦ.comp (r.continuous.comp_continuousOn hinvc) fun z _ => hr _
    · show Φ (r (invFun e z)) ≠ 0
      rcases hr (invFun e z) with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      · rw [hΦv k hk]
        exact one_ne_zero
      · obtain ⟨q, hq, hqe⟩ := hk
        rw [← hqe, hΦs k q hq]
        split_ifs
        exacts [Complex.exp_ne_zero _, one_ne_zero]
    · show Φ (r (invFun e z)) = 1
      rw [S.core_eq] at hz
      rcases hz with hz | hz <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hz
      · obtain ⟨x, hx, rfl⟩ := hvc k hk
        rw [hinv, hfix x (hdisc k hx), hΦv k hx]
      · obtain ⟨w, hw, rfl⟩ := hk
        have hkj : k ≠ j := fun h => hzj (h ▸ mem_image_of_mem _ hw)
        have hq := hκ k (bandCore_subset hw)
        rw [hband k w (bandCore_subset hw), hinv, hfix _ (hstrip k ⟨_, hq, rfl⟩), hΦs k _ hq,
          if_neg hkj]
    · show Φ (r (invFun e (S.band j z))) = _
      have hq := hκ j (bandCore_subset hz)
      rw [hband j z (bandCore_subset hz), hinv, hfix _ (hstrip j ⟨_, hq, rfl⟩), hΦs j _ hq,
        if_pos rfl]
      rfl
  · -- logarithms
    obtain ⟨φ, hφ, hfφ⟩ := hlog
    rw [← hrange] at hf h0 ⊢
    have hfe : Continuous (f ∘ e) := hf.comp_continuous he.continuous fun x => mem_range_self x
    have hfe0 : ∀ x, (f ∘ e) x ≠ 0 := fun x => h0 _ (mem_range_self x)
    have hψ : ∀ v, ∃ ψ : F → ℂ, ContinuousOn ψ (G.disc v) ∧
        (∀ x ∈ G.disc v, f (e x) = Complex.exp (ψ x)) ∧
        ∀ w ∈ S.vertexCore v, ψ (invFun e w) = φ w := fun v => by
      obtain ⟨d⟩ := G.disc_homeomorph v
      obtain ⟨ℓ, hℓ, hfℓ⟩ :=
        hasLogOn_of_homeomorph_closedBall d hfe.continuousOn fun x _ => hfe0 x
      have hmaps : MapsTo (invFun e) (S.vertexCore v) (G.disc v) := fun w hw => by
        obtain ⟨x, hx, rfl⟩ := hvc v hw
        rwa [hinv]
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq (S.isPreconnected_vertexCore v)
        (hφ.mono (S.vertexCore_subset_core v))
        (hℓ.comp (hinvc.mono ((hvc v).trans (image_subset_range _ _))) hmaps)
        (fun w hw => by
          obtain ⟨x, hx, rfl⟩ := hvc v hw
          rw [← hfφ _ (S.vertexCore_subset_core v hw), comp_apply, hinv, ← hfℓ x hx]
          rfl) (hpt v)
      refine ⟨fun x => ℓ x + n * (2 * π * Complex.I), hℓ.add continuousOn_const,
        fun x hx => ?_, fun w hw => (hn w hw).symm⟩
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact hfℓ x hx
    choose ψ hψc hψf hψφ using hψ
    have hχ : ∀ j, ∃ χ : ℝ × ℝ → ℂ, ContinuousOn χ (Icc 0 1 ×ˢ Icc (-1) 1) ∧
        (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, f (e (G.strip j q)) = Complex.exp (χ q)) ∧
        ∀ z ∈ bandCore, χ (κ j z) = φ (S.band j z) := fun j => by
      obtain ⟨ℓ, hℓ, hfℓ⟩ := hasLogOn_of_isCompact_convex (f := (f ∘ e) ∘ G.strip j)
        (isCompact_Icc.prod isCompact_Icc) ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1))
        (hfe.comp_continuousOn (G.contMDiffOn_strip j).continuousOn) fun q _ => hfe0 _
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq
        (((convex_Icc _ _).linear_preimage Complex.reLm).inter
          ((convex_Icc _ _).linear_preimage Complex.imLm)).isPreconnected
        (hφ.comp ((S.continuousOn_band j).mono bandCore_subset)
          fun z hz => S.band_core_subset j ⟨z, hz, rfl⟩)
        (hℓ.comp ((hκc j).mono bandCore_subset) ((hκ j).mono_left bandCore_subset))
        (fun z hz => by
          have hz' : z ∈ bandCore := hz
          rw [comp_apply, comp_apply, ← hfφ _ (S.band_core_subset j ⟨z, hz', rfl⟩),
            ← hfℓ _ (hκ j (bandCore_subset hz')), hband j z (bandCore_subset hz')]
          rfl)
        (x₀ := (0 : ℂ)) ⟨by simp, by simp⟩
      refine ⟨fun q => ℓ q + n * (2 * π * Complex.I), hℓ.add continuousOn_const,
        fun q hq => ?_, fun z hz => (hn z hz).symm⟩
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      exact hfℓ q hq
    choose χ hχc hχf hχφ using hχ
    have hagree : ∀ j b, ∀ s ∈ Icc (-1 : ℝ) 1,
        χ j (endRe b, s) = ψ (G.ends j b) (G.strip j (endRe b, s)) := by
      intro j b s hs
      have hseg : MapsTo (fun t : ℝ => (endRe b, t)) (Icc (-1) 1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
        fun t ht => ⟨endRe_mem b, ht⟩
      have hd : ∀ t ∈ Icc (-1 : ℝ) 1, G.strip j (endRe b, t) ∈ G.disc (G.ends j b) :=
        fun t ht => ((G.strip_inter_disc j (G.ends j b)).ge ⟨b, rfl, t, ht, rfl⟩).2
      have hz : (endRe b : ℂ) ∈ endSegment b 1 :=
        ⟨Complex.ofReal_re _, by simp⟩
      have hzc : (endRe b : ℂ) ∈ bandCore :=
        ⟨by simpa using endRe_mem b, hz.2⟩
      set s₀ := sgn j * σ 0
      have hκ0 : κ j (endRe b : ℂ) = (endRe b, s₀) := by simp [κ, s₀]
      have hs₀ : s₀ ∈ Icc (-1 : ℝ) 1 := (hκ0 ▸ hκ j (bandCore_subset hzc)).2
      obtain ⟨n, hn⟩ := exists_int_of_exp_eq isPreconnected_Icc
        ((hχc j).comp (by fun_prop) hseg)
        ((hψc (G.ends j b)).comp
          ((G.contMDiffOn_strip j).continuousOn.comp (by fun_prop) hseg) hd)
        (fun t ht => by
          simp only [comp_apply]
          rw [← hχf j _ (hseg ht), hψf _ _ (hd t ht)]) hs₀
      have h0' : χ j (endRe b, s₀) = ψ (G.ends j b) (G.strip j (endRe b, s₀)) := by
        rw [← hκ0, hχφ j _ hzc, ← hψφ (G.ends j b) _ (hends ▸ S.band_mem_vertexCore j b hz),
          hband j _ (bandCore_subset hzc), hinv]
      have h1 := hn s hs
      have h2 := hn s₀ hs₀
      simp only [comp_apply] at h1 h2
      linear_combination h1 - h2 + h0'
    obtain ⟨Φ, hΦ, hΦv, hΦs⟩ := exists_continuousOn_support G ψ χ hψc hχc hagree
    have hK : HasLogOn (f ∘ e) G.support := by
      refine ⟨Φ, hΦ, fun x hx => ?_⟩
      rcases hx with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
      · rw [hΦv k hk]
        exact hψf k x hk
      · obtain ⟨q, hq, rfl⟩ := hk
        rw [hΦs k q hq]
        exact hχf k q hq
    refine ((hasLogOn_univ_of_isDeformationRetract ⟨r, hr, ⟨H⟩⟩ hfe hfe0 hK).comp hinvc
      (mapsTo_univ _ _)).congr ?_
    rintro _ ⟨x, rfl⟩
    simp only [comp_apply, hinv]

end Standardisation.Extraction
