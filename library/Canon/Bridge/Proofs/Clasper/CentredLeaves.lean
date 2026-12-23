/-
Simple claspers in hairpin charts may be centred at their disk-leaves.
-/
import Canon.Bridge.Proofs.Clasper.CarriedLink
import Canon.Lemmas.Manifold.MovePoints
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SurgeredKnot
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper

/-!
# Centring the disk-leaves of a simple clasper

A knot crosses each disk-leaf of a simple clasper in one vertical segment.  A change of the chart
of the disk-leaf, supported in a closed box that misses the hairpin and the joint, moves the
segment to the axis.  It keeps the region, the hairpins and the germs of their framing planes, so
a framed link carried onto the link of the centred clasper is carried onto the link of the given
one.

## Main results

* `Canon.Clasper.exists_centringMap`: the change of coordinates.
* `Canon.GraphClasper.exists_centred`: the centred clasper.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon

open Clasper
open UnknotTube (V)

namespace Clasper

/-- The closed box in which the crossing of a disk-leaf is moved, up to the bound `b`. -/
def centringBox (b : ℝ) : Set V := {p | p 0 ∈ Icc (-1 / 2 : ℝ) b ∧ p 1 ∈ Icc (-1 / 2 : ℝ) (1 / 2)}

/-- The determinant of a map of space that fixes a neighbourhood of a point and has nowhere a
singular derivative is positive everywhere. -/
theorem det_fderiv_pos_of_eventuallyEq_id {g : V → V} (hg : ContDiff ℝ ∞ g)
    (hd : ∀ p, (fderiv ℝ g p).det ≠ 0) {q : V} (hq : g =ᶠ[𝓝 q] id) (p : V) :
    0 < (fderiv ℝ g p).det := by
  have hc : Continuous fun p => (fderiv ℝ g p).det :=
    ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  have hone : (fderiv ℝ g q).det = 1 := by
    rw [hq.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_contra hle
  obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, not_lt.1 hle⟩
    ⟨q, show (0 : ℝ) ≤ _ by rw [hone]; exact zero_le_one⟩
  exact hd z hz

/-- A point of the disc of the hairpin is moved to the origin by a positive embedding of space
that keeps the vertical lines and fixes the outside of a box missing the hairpin and the
joint. -/
theorem exists_centringMap {c : ℝ × ℝ}
    (hc : c.1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧ c.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ∃ g : V → V, IsPositiveEmbeddingOn (standardOrientation 3) univ g ∧ g '' slab = slab ∧
      (∀ p, p 0 = 0 ∧ p 1 = 0 ↔ g p 0 = c.1 ∧ g p 1 = c.2) ∧
      ∃ b < 4, ∀ p ∉ centringBox b, g p = p := by
  obtain ⟨b, hb0, hb4⟩ :=
    exists_between (max_lt (show c.1 < 4 from hc.1.2) (by norm_num : (0 : ℝ) < 4))
  obtain ⟨hbc, hb0'⟩ := max_lt_iff.1 hb0
  -- the plane map
  let P := EuclideanSpace ℝ (Fin 2)
  let π : V →L[ℝ] P :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => EuclideanSpace.proj (Fin.castSucc i : Fin 3))
  have hπ : ∀ p : V, π p 0 = p 0 ∧ π p 1 = p 1 := fun p => ⟨rfl, rfl⟩
  set R : Set P := {z | z 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)} with hR
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hRc : Convex ℝ R := fun x hx y hy s t hs ht hst =>
    ⟨convex_Ioo (-1 / 2 : ℝ) b hx.1 hy.1 hs ht hst,
      convex_Ioo (-1 / 2 : ℝ) (1 / 2) hx.2 hy.2 hs ht hst⟩
  obtain ⟨φ, hφ0, hφfix, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 2) hRo hRc.isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint)
    (a := (0 : P)) (b := !₂[c.1, c.2])
    ⟨⟨by simp; norm_num, by simpa using hb0'⟩, by simp; norm_num, by simp⟩
    ⟨⟨by simpa using hc.1.1, by simpa using hbc⟩, by simpa using hc.2⟩
  -- its product with the identity of the third coordinate
  let lift : (P → P) → V → V := fun f p => !₂[f (π p) 0, f (π p) 1, p 2]
  have hlift : ∀ f : P → P, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (lift f) := fun f hf => by
    refine contDiff_euclidean.2 fun i => ?_
    have h := fun j => contDiff_euclidean.1 (hf.comp π.contDiff) j
    fin_cases i
    · exact h 0
    · exact h 1
    · exact contDiff_euclidean.1 contDiff_id 2
  have hπl : ∀ (f : P → P) (p : V), π (lift f p) = f (π p) := fun f p => by
    ext i; fin_cases i <;> rfl
  have hid : ∀ p : V, !₂[π p 0, π p 1, p 2] = p := fun p => by
    ext i; fin_cases i <;> rfl
  have hcomp : ∀ (f f' : P → P), (∀ z, f (f' z) = z) → ∀ p, lift f (lift f' p) = p :=
    fun f f' hff p => by
      show !₂[f (π (lift f' p)) 0, f (π (lift f' p)) 1, (lift f' p) 2] = p
      rw [hπl, hff]
      exact hid p
  set g := lift φ
  set g' := lift φ.symm
  have hgg : ∀ p, g (g' p) = p := hcomp φ φ.symm φ.apply_symm_apply
  have hg'g : ∀ p, g' (g p) = p := hcomp φ.symm φ φ.symm_apply_apply
  have hgs : ContDiff ℝ ∞ g := hlift φ (contMDiff_iff_contDiff.1 φ.contMDiff)
  have hg's : ContDiff ℝ ∞ g' := hlift φ.symm (contMDiff_iff_contDiff.1 φ.symm.contMDiff)
  have hbox : ∀ p, π p ∈ R → p ∈ centringBox b := fun p hp =>
    ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hfix : ∀ p ∉ centringBox b, g p = p := fun p hp => by
    show !₂[φ (π p) 0, φ (π p) 1, p 2] = p
    rw [hφfix _ fun h => hp (hbox p h)]
    exact hid p
  have hd : ∀ p, (fderiv ℝ g p).det ≠ 0 := fun p h0 => by
    have e : (fderiv ℝ g' (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp p (hg's.differentiable (by simp) _) (hgs.differentiable (by simp) _),
        show g' ∘ g = id from funext hg'g, fderiv_id]
    have e1 : (fderiv ℝ g' (g p)).toLinearMap ∘ₗ (fderiv ℝ g p).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap e
    have e' : LinearMap.det ((fderiv ℝ g' (g p)).toLinearMap ∘ₗ (fderiv ℝ g p).toLinearMap) = 1 :=
        by
      rw [e1, LinearMap.det_id]
    rw [LinearMap.det_comp, show LinearMap.det (fderiv ℝ g p).toLinearMap = 0 from h0,
      mul_zero] at e'
    exact zero_ne_one e'
  have hfar : g =ᶠ[𝓝 (EuclideanSpace.single (0 : Fin 3) (9 : ℝ))] id := by
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show (5 : ℝ) < (EuclideanSpace.single (0 : Fin 3) (9 : ℝ) : V) 0 by simp; norm_num)]
      with p (hp : (5 : ℝ) < p 0)
    exact hfix p fun h => by linarith [h.1.2]
  refine ⟨g, isPositiveEmbeddingOn_of_det_pos isOpen_univ hgs.contDiffOn
    (fun x _ y _ h => by rw [← hg'g x, h, hg'g]) (fun p _ => ⟨_,
      (hgs.differentiable (by simp) p).hasFDerivAt,
      det_fderiv_pos_of_eventuallyEq_id hgs hd hfar p⟩), ?_, fun p => ?_, b, hb4, hfix⟩
  · have hsub : ∀ f : P → P, (∀ z ∉ R, f z = z) → Injective f → MapsTo (lift f) slab slab := by
      intro f hf hinj p hp
      by_cases hm : π p ∈ R
      · have hm' : f (π p) ∈ R := by
          by_contra h
          exact h ((hinj (hf _ h)).symm ▸ hm)
        obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hm'
        exact ⟨⟨by show -3 ≤ f (π p) 0; linarith, by show f (π p) 0 ≤ 6; linarith⟩,
          ⟨by show -2 ≤ f (π p) 1; linarith, by show f (π p) 1 ≤ 2; linarith⟩, hp.2.2⟩
      · have e : lift f p = p := by
          show !₂[f (π p) 0, f (π p) 1, p 2] = p
          rw [hf _ hm]
          exact hid p
        rw [e]
        exact hp
    refine Subset.antisymm (hsub φ hφfix φ.injective).image_subset fun p hp =>
      ⟨g' p, hsub φ.symm (fun z hz => ?_) φ.symm.injective hp, hgg p⟩
    conv_lhs => rw [← hφfix z hz]
    exact φ.symm_apply_apply z
  · have e : φ (π p) = !₂[c.1, c.2] ↔ π p = 0 := by rw [← hφ0]; exact φ.injective.eq_iff
    constructor
    · rintro ⟨h0, h1⟩
      have h := e.2 (by ext i; fin_cases i <;> [exact h0; exact h1])
      exact ⟨by show φ (π p) 0 = c.1; rw [h]; rfl, by show φ (π p) 1 = c.2; rw [h]; rfl⟩
    · rintro ⟨h0, h1⟩
      have h : φ (π p) = !₂[c.1, c.2] := by
        ext i; fin_cases i <;> [exact h0; exact h1]
      rw [e] at h
      exact ⟨congrArg (fun z : P => z 0) h, congrArg (fun z : P => z 1) h⟩

/-- The centring box misses the hairpin and the joint. -/
theorem notMem_centringBox {b : ℝ} (hb : b < 4) {p : V} (hp : p ∈ hairpin ∪ joint) :
    p ∉ centringBox b := by
  rintro ⟨h0, h1⟩
  rcases hp with hp | hp
  · have h := hp.2.1
    rw [profile_eq_one h0.1] at h
    nlinarith [h1.1, h1.2]
  · linarith [hp.1.1, h0.2]

end Clasper

namespace GraphClasper

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- A simple clasper has a centred version: a clasper with the same constituents, edges and
region, whose disk-leaves are crossed on their axes, and such that every framed link carried onto
its link is carried onto the link of the given one. -/
theorem exists_centred (G : GraphClasper o) {γ : Set M} (h : G.IsSimpleFor γ) :
    ∃ G' : GraphClasper o, G'.IsSimpleFor γ ∧
      (∀ v, G'.kind v = .diskLeaf → G'.DiskLeafMeets γ v {((0 : ℝ), (0 : ℝ))}) ∧
      (G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧ G'.treeDegree = G.treeDegree ∧
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧
      G'.region = G.region ∧ ∃ f : Fin G'.numEdges × Bool ≃ Fin G.numEdges × Bool,
        ∀ {κ : Type} {Φ : M → M} {e : κ ≃ Fin G'.numEdges × Bool} {τ : κ → Circle × ℂ → M},
          Continuous Φ → G'.IsCarriedLink Φ e τ → G.IsCarriedLink Φ (e.trans f) τ := by
  classical
  have hcg : ∀ v, ∃ (g : V → V) (b : ℝ), IsPositiveEmbeddingOn (standardOrientation 3) univ g ∧
      g '' slab = slab ∧ b < 4 ∧ (∀ p ∉ centringBox b, g p = p) ∧
      (G.kind v = .diskLeaf → ∀ p ∈ slab, (G.constituentChart v (g p) ∈ γ ↔ p 0 = 0 ∧ p 1 = 0)) ∧
      (G.kind v ≠ .diskLeaf → g = id) := by
    intro v
    by_cases hk : G.kind v = .diskLeaf
    · obtain ⟨P, hP, hcard⟩ := h.2 v hk
      obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hcard
      obtain ⟨g, hg, hgs, hgc, b, hb, hfix⟩ :=
        exists_centringMap (hP.1 c (Finset.mem_singleton_self c))
      refine ⟨g, b, hg, hgs, hb, hfix, fun _ p hp => ?_, fun hn => absurd hk hn⟩
      rw [hP.2 (g p) (hgs ▸ mem_image_of_mem g hp), Finset.mem_singleton, Prod.ext_iff]
      exact (hgc p).symm
    · refine ⟨id, 0, ?_, image_id _, by norm_num, fun _ _ => rfl, fun hd => absurd hd hk,
        fun _ => rfl⟩
      exact isPositiveEmbeddingOn_of_det_pos isOpen_univ contDiffOn_id (injective_id.injOn)
        fun p _ => ⟨_, hasFDerivAt_id p, by simp⟩
  choose g b hg hgs hb hfix hcen hid using hcg
  set χ := fun v => G.constituentChart v ∘ g v with hχ
  have hreg : ∀ v, g v '' (G.kind v).region = (G.kind v).region := fun v => by
    by_cases hk : G.kind v = .diskLeaf
    · rw [hk]; exact hgs v
    · rw [hid v hk, image_id]
  have hjoint : ∀ v (j : Fin (G.kind v).numEnds), ∀ p ∈ hairpin ∪ joint,
      g v ((G.kind v).turn j p) = (G.kind v).turn j p := by
    intro v j p hp
    by_cases hk : G.kind v = .diskLeaf
    · refine hfix v _ ?_
      rw [ClasperModels.turn_eq_self (by rw [hk]; decide)]
      exact notMem_centringBox (hb v) hp
    · rw [hid v hk]; rfl
  have himg : ∀ v, χ v '' (G.kind v).region = G.constituentChart v '' (G.kind v).region :=
    fun v => by rw [hχ, image_comp, hreg]
  let G' : GraphClasper o :=
    { numConstituents := G.numConstituents
      numEdges := G.numEdges
      kind := G.kind
      endEquiv := G.endEquiv
      constituentChart := χ
      edgeChart := G.edgeChart
      constituentChart_isPositiveEmbeddingOn := fun v => by
        by_cases hk : G.kind v = .diskLeaf
        · have hv : IsPositiveEmbeddingOn o univ (G.constituentChart v) := by
            simpa [hk, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn v
          show IsPositiveEmbeddingOn o (G.kind v).domain (χ v)
          rw [hk]
          exact (hg v).comp_on isOpen_univ isOpen_univ (fun _ _ => mem_univ _) hv
        · show IsPositiveEmbeddingOn o (G.kind v).domain (G.constituentChart v ∘ g v)
          rw [hid v hk]
          exact G.constituentChart_isPositiveEmbeddingOn v
      edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
      constituents_disjoint := fun v w hvw => by
        show Disjoint _ _
        rw [himg, himg]
        exact G.constituents_disjoint hvw
      edges_disjoint := G.edges_disjoint
      joined := fun x => by
        obtain ⟨s, hs⟩ := G.joined x
        exact ⟨s, fun p hp => (congrArg _ (hjoint x.1 x.2 p (.inr hp))).trans (hs p hp)⟩
      inter_subset := fun v e => by
        rw [himg]
        refine (G.inter_subset v e).trans (iUnion_mono fun j => iUnion_mono fun _ => ?_)
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨_, mem_image_of_mem _ hp, congrArg _ (hjoint v j p (.inr hp))⟩ }
  have hmeets : ∀ v, G.kind v = .diskLeaf → G'.DiskLeafMeets γ v {((0 : ℝ), (0 : ℝ))} := by
    refine fun v hk => ⟨fun a ha => ?_, fun p hp => ?_⟩
    · rw [Finset.mem_singleton.1 ha]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
    · show χ v p ∈ γ ↔ _
      show G.constituentChart v (g v p) ∈ γ ↔ _
      rw [hcen v hk p hp, Finset.mem_singleton, Prod.ext_iff]
  have hfor : G'.IsFor γ := by
    refine ⟨h.1.1, fun v => ⟨fun hk => ⟨_, hmeets v hk⟩, fun hk => ?_⟩⟩
    show Disjoint (χ v '' _) γ
    rw [himg]
    exact (h.1.2 v).2 hk
  refine ⟨G', ⟨hfor, fun v hk => ⟨_, hmeets v hk, Finset.card_singleton _⟩⟩, hmeets, id, id, rfl,
    id, rfl, ?_, Equiv.refl _, fun {κ Φ e τ} hΦ hc => ⟨hc.link, fun i => ?_, fun i z => ?_⟩⟩
  · exact congrArg (· ∪ _) (iUnion_congr himg)
  · rw [hc.core i]
    show χ _ '' _ ∪ _ = G.constituentChart _ '' _ ∪ _
    refine congrArg (· ∪ _) ?_
    rw [hχ, image_comp]
    refine congrArg _ ?_
    rw [image_image]
    exact image_congr fun p hp => hjoint _ _ p (.inl hp)
  · set v₀ := (G.endEquiv.symm (e i)).1
    set x₀ := Φ (τ i (z, 0))
    have hx₀ : x₀ ∈ G'.halfEdgeImage (e i) hairpin := (hc.core i) ▸ ⟨z, rfl⟩
    -- the points moved in the chart stay away from the core
    have hK : ∃ U, IsOpen U ∧ x₀ ∈ U ∧ ∀ q ∈ slab, G.kind v₀ = .diskLeaf →
        g v₀ q ≠ q → χ v₀ q ∉ U := by
      by_cases hk : G.kind v₀ = .diskLeaf
      · have hdom : (G.kind v₀).domain = univ := by rw [hk]; rfl
        have hdm : ∀ q, q ∈ (G.kind v₀).domain := fun q => hdom ▸ mem_univ q
        have hclosed : IsClosed (χ v₀ '' (slab ∩ centringBox (b v₀))) := by
          refine (IsCompact.image_of_continuousOn (isCompact_slab.inter_right ?_) ?_).isClosed
          · exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
              (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
          · exact (G'.constituentChart_isPositiveEmbeddingOn v₀).2.1.continuousOn.mono
              fun q _ => hdm q
        refine ⟨_, hclosed.isOpen_compl, ?_, fun q hq _ hne hn => hn
          ⟨q, ⟨hq, not_not.1 fun hm => hne (hfix _ q hm)⟩, rfl⟩⟩
        rintro ⟨q, ⟨hq, hqb⟩, hqx⟩
        rcases hx₀ with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ⟨_, ⟨p, hp, rfl⟩, hpx⟩
        · have hinj := (G'.constituentChart_isPositiveEmbeddingOn v₀).injOn
          have e1 : q = (G.kind v₀).turn (G.endEquiv.symm (e i)).2 p :=
            hinj (hdm _) (hdm _) (hqx.trans hpx.symm)
          rw [ClasperModels.turn_eq_self (by rw [hk]; decide)] at e1
          exact notMem_centringBox (hb v₀) (.inl hp) (e1 ▸ hqb)
        · have hmem : χ v₀ q ∈
              χ v₀ '' (G.kind v₀).region ∩ G.edgeChart (e i).1 '' edgeRegion := by
            refine ⟨mem_image_of_mem _ (by rw [hk]; exact hq), ?_⟩
            rw [hqx, ← hpx]
            exact mem_image_of_mem _ (mem_iUnion.2 ⟨(e i).2, mem_image_of_mem _
              (hairpinBox_subset_slab (hairpin_bounds hp).1)⟩)
          obtain ⟨j', -, _, ⟨r, hr, rfl⟩, hrq⟩ := by
            simpa only [mem_iUnion] using G'.inter_subset v₀ (e i).1 hmem
          have e1 : q = (G.kind v₀).turn j' r :=
            (G'.constituentChart_isPositiveEmbeddingOn v₀).injOn (hdm _) (hdm _) hrq.symm
          rw [ClasperModels.turn_eq_self (by rw [hk]; decide)] at e1
          exact notMem_centringBox (hb v₀) (.inr hr) (e1 ▸ hqb)
      · exact ⟨univ, isOpen_univ, mem_univ _, fun q _ hd => absurd hd hk⟩
    obtain ⟨U, hU, hxU, hout⟩ := hK
    have hcont : Continuous fun t : ℝ => Φ (τ i (z, (t : ℂ))) :=
      hΦ.comp ((hc.link.tube i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal))
    filter_upwards [hc.plane i z, hcont.continuousAt.eventually_mem
      (hU.mem_nhds (show Φ (τ i (z, ((0 : ℝ) : ℂ))) ∈ U by rwa [Complex.ofReal_zero]))]
      with t ht htU
    rcases ht with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ht
    · refine Or.inl ⟨_, mem_image_of_mem _ hp, Eq.trans ?_ hpx⟩
      show G.constituentChart v₀ _ = G.constituentChart v₀ (g v₀ _)
      refine congrArg _ ?_
      by_contra hne
      have hk : G.kind v₀ = .diskLeaf := by_contra fun hk => hne (by rw [hid v₀ hk]; rfl)
      have hturn : ∀ j, (G.kind v₀).turn j p = p := fun j =>
        ClasperModels.turn_eq_self (show G.kind v₀ ≠ .node by rw [hk]; decide) j p
      refine hout _ ((hturn _).symm ▸ hp.1 : (G.kind v₀).turn _ p ∈ slab) hk (Ne.symm hne) ?_
      rw [← hpx] at htU
      exact htU
    · exact Or.inr ht

end GraphClasper

end Canon
