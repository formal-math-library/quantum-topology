import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MovedVectors
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SlabFamily
import Canon.Lemmas.CobordismSingularities.Structured.ProductTop

/-!
# The moved fibres as strata

The images of a smooth move form, over the times of a link, families of bordisms; their vectors
in the orthant are the moved vectors of the strata of the fibres, and read through a family of
frames they take the values of the fibres, linearly and continuously: the strata of the moved
fibres are strata with structure.

## Main results

* `CobordismSingularities.StrataSmoothing.IsSmoothMove.isBundleStratum_smoothedCylinder`
* `CobordismSingularities.StrataSmoothing.IsMove.apply_eq_zero_of_smoothedCylinder`
-/

open Set Filter Bundle HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ} {X : StructuredSingularityDatum n (k + 1)} {N : ℕ}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ} {j : Fin (k + 1)}

section Image

variable {u : ExtSimplex l → X.topBundle.Base} {s : ExtSimplex l}

/-- The moved double over a parameter. -/
theorem mem_moveImage_chart {f : Fin N → ℝ} :
    (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j ↔
      ∃ e ∈ doublePoints X j (u s), σ j s e = extendZero N f := by
  simp [moveImage]

/-- The images of a move are compact over compact sets of parameters. -/
theorem IsMove.isCompact_moveImage (h : IsMove X u univ N σ) (hu : Continuous u)
    (K : Set (Fin l → ℝ)) (hK : IsCompact K) :
    IsCompact (moveImage X u N σ j ∩ Prod.snd ⁻¹' K) := by
  have hc := (h.isCompact_image hu j (hK.image (ExtSimplex.chart l).symm.continuous)
    (subset_univ _)).image (f := fun p : ExtSimplex l × (ℕ → ℝ) ↦
      ((fun i : Fin N ↦ p.2 i), ExtSimplex.chart l p.1))
    ((continuous_pi fun i : Fin N ↦ (continuous_apply (i : ℕ)).comp continuous_snd).prodMk
      ((ExtSimplex.chart l).continuous.comp continuous_fst))
  convert hc using 1
  ext ⟨f, y⟩
  constructor
  · rintro ⟨⟨e, he, hf⟩, hy⟩
    exact ⟨_, ⟨((ExtSimplex.chart l).symm y, e), ⟨⟨y, hy, rfl⟩, he⟩, rfl⟩,
      Prod.ext (funext fun i ↦ by simp [hf, Generic.extendZero_val]) (by simp)⟩
  · rintro ⟨_, ⟨⟨s, e⟩, ⟨⟨y', hy', rfl⟩, he⟩, rfl⟩, hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    refine ⟨mem_moveImage_chart.2 ⟨e, he, ?_⟩, by simpa using hy'⟩
    exact eq_extendZero_restrict fun p hp ↦ h.support j _ (mem_univ _) e he p (Or.inr hp)

/-- The images of a move are bounded. -/
theorem IsMove.isBounded_moveImage (h : IsMove X u univ N σ) :
    Bornology.IsBounded (Prod.fst '' moveImage X u N σ j) := by
  obtain ⟨R, hR⟩ := h.bounded
  refine isBounded_iff_forall_norm_le.2 ⟨max R 0, ?_⟩
  rintro _ ⟨⟨f, y⟩, ⟨e, he, hf⟩, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (le_max_right R 0)).2 fun i ↦ ?_
  have h1 := hR j _ (mem_univ _) e he i
  rw [hf, Generic.extendZero_val] at h1
  exact (Real.norm_eq_abs _).trans_le (h1.trans (le_max_left R 0))

/-- The tangent space of a moved double is the moved tangent space of the double. -/
theorem IsSmoothMove.span_tangentConeAt_moved (h : IsSmoothMove X u N σ) {M : ℕ}
    {Ψ : Fin (k + 1) → (Fin M → ℝ) → (Fin N → ℝ)} (hw : IsMoveAt X u N σ s M Ψ) {e : Fin M → ℝ}
    (he : extendZero M e ∈ doublePoints X j (u s)) :
    Submodule.span ℝ (tangentConeAt ℝ
        {f | (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j} (Ψ j e)) =
      (doubleTangent X j (u s) e).map (fderiv ℝ (Ψ j) e).toLinearMap := by
  have hp : (Ψ j e, ExtSimplex.chart l s) ∈ moveImage X u N σ j :=
    mem_moveImage_chart.2 ⟨_, he, hw.eq j e he⟩
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact apply_mem_tangent_of_mapsTo ((hw.smooth j).differentiable (by simp) e).hasFDerivAt
      (Eventually.of_forall fun f hf ↦ mem_moveImage_chart.2 ⟨_, hf, hw.eq j f hf⟩) hv
  · obtain ⟨c, g, O, hO, hpO, hc, hg, hsurj, hgO⟩ := exists_global_equation (h.image_smooth j) hp
    have hspan := span_tangentConeAt_member hp hO hpO hg hsurj hgO
    rw [hspan]
    let f := (fderiv ℝ (Ψ j) e).toLinearMap.comp (doubleTangent X j (u s) e).subtype
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv ↦
      Subtype.ext (hw.injective j e he v v.2 hv)
    have hrange : LinearMap.range f =
        (doubleTangent X j (u s) e).map (fderiv ℝ (Ψ j) e).toLinearMap := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← hrange, LinearMap.finrank_range_of_inj hf, finrank_doubleTangent (hw.exists_eq j) he]
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (fibreDeriv g (Ψ j e, ExtSimplex.chart l s)).toLinearMap
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun] at h1
    omega

/-- A tangent vector of a moved double at a point with nonnegative radial coordinates is the
moved vector of a vector of the stratum. -/
theorem IsSmoothMove.exists_source (h : IsSmoothMove X u N σ) {f w : Fin N → ℝ}
    (hf : (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j)
    (hpos : ∀ p : Fin N, (p : ℕ) < k - (j : ℕ) → 0 ≤ f p)
    (hw : w ∈ Submodule.span ℝ (tangentConeAt ℝ
      {f | (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j} f)) :
    ∃ q, ((s, q), (extendZero N f, extendZero N w)) ∈ moveGraph X u N σ j := by
  obtain ⟨M, Ψ, hw'⟩ := h.toIsMove.exists_moveAt (mem_univ s)
  obtain ⟨e', he', hval⟩ := mem_moveImage_chart.1 hf
  obtain ⟨e, rfl⟩ := hw'.exists_eq j e' he'
  obtain rfl : Ψ j e = f := extendZero_injective N ((hw'.eq j e he').symm.trans hval)
  rw [h.span_tangentConeAt_moved hw' he'] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨_, h.toIsMove.exists_source (mem_univ s) hw' he' hv hpos⟩

/-- A moved vector is a tangent vector of the moved double at a point with nonnegative radial
coordinates. -/
theorem IsSmoothMove.exists_image (h : IsSmoothMove X u N σ) {q y : PointVector}
    (hy : ((s, q), y) ∈ moveGraph X u N σ j) :
    ∃ f w : Fin N → ℝ, y = (extendZero N f, extendZero N w) ∧
      (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j ∧
      (∀ p : Fin N, (p : ℕ) < k - (j : ℕ) → 0 ≤ f p) ∧
      w ∈ Submodule.span ℝ (tangentConeAt ℝ
        {f | (f, ExtSimplex.chart l s) ∈ moveImage X u N σ j} f) := by
  obtain ⟨M, Ψ, hw⟩ := h.toIsMove.exists_moveAt (mem_univ s)
  obtain ⟨e, v, rfl, hd, hn, hv, rfl⟩ := hw.mem_moveGraph_iff.1 hy
  refine ⟨_, _, rfl, mem_moveImage_chart.2 ⟨_, hd, hw.eq j e hd⟩, fun p hp ↦ ?_, ?_⟩
  · have h1 := h.sign j s (mem_univ s) _ hd p hp (hn p hp)
    rwa [hw.eq j e hd, Generic.extendZero_val] at h1
  · rw [h.span_tangentConeAt_moved hw hd]
    exact ⟨v, hv, rfl⟩

end Image

variable {β : C(ExtSimplex l, X.TopFrame)}

/-- Moved vectors lie in the coordinates of their stratum. -/
theorem IsMove.apply_eq_zero_of_smoothedCylinder (h : IsMove X (fun s ↦ (β s).proj) univ N σ)
    {z : X.below.toStructuredShape.Graph j l}
    (hz : z ∈ X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) j) {p : ℕ}
    (hp : p ∉ stratumCoords k (j : ℕ)) : z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  obtain ⟨-, -, e, he, -⟩ := hz
  exact h.apply_eq_zero (mem_univ _) he (Or.inl fun h' ↦ hp h'.1)

/-- A box vector without looped components is read linearly and continuously as a radial component
and frame coordinates. -/
theorem exists_readTime (hn : k < n) :
    ∃ rd : (Fin n → ℝ) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin (n - (k + 1))),
      ∀ w : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < k → w d = 0) →
        w = linkDirection n k (rd w).1 (rd w).2 := by
  let rd₂ : (Fin n → ℝ) →L[ℝ] Fin (n - (k + 1)) → ℝ := ContinuousLinearMap.pi fun p ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ)
      ⟨k + 1 + (p : ℕ), by have := p.isLt; omega⟩
  refine ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨k, hn⟩).prod
    ((EuclideanSpace.equiv (Fin (n - (k + 1))) ℝ).symm.toContinuousLinearMap.comp rd₂),
    fun w hw ↦ funext fun d ↦ ?_⟩
  rcases lt_trichotomy (d : ℕ) k with hd | hd | hd
  · rw [hw d hd, linkDirection_of_lt _ _ _ hd]
  · obtain rfl : d = ⟨k, hn⟩ := Fin.ext hd
    simp [linkDirection]
  · simp only [linkDirection, dif_pos hd, ContinuousLinearMap.prod_apply]
    exact congrArg w (Fin.ext (show (d : ℕ) = k + 1 + ((d : ℕ) - (k + 1)) by omega))

/-- **The moved fibres are strata.** -/
theorem IsSmoothMove.isBundleStratum_smoothedCylinder
    (h : IsSmoothMove X (fun s ↦ (β s).proj) N σ) (j : Fin (k + 1)) :
    IsBundleStratum (K := fun d ↦ (morphismIndex n k d).len) (k - (j : ℕ))
      (StructuredSingularityDatum.linkIntervalsOver n k l)
      fun _ : Fin 1 ↦ X.smoothedCylinder β (moveGraph X (fun s ↦ (β s).proj) N σ) j := by
  classical
  have hkn : k < n := Nat.lt_of_succ_le X.length_le
  set u : ExtSimplex l → X.topBundle.Base := fun s ↦ (β s).proj with hudef
  have hu : Continuous u := OrthonormalFrameB.continuous_proj.comp β.continuous
  set S := moveGraph X u N σ
  obtain ⟨slab, hslabI, hslabM, hslabV⟩ := exists_slabSimplex (d' := n - (j : ℕ)) hkn.le
    (by have := j.isLt; omega) (h.image_smooth j) (h.toIsMove.isCompact_moveImage hu)
    h.toIsMove.isBounded_moveImage
  obtain ⟨rd, hrd⟩ := exists_readTime hkn
  obtain ⟨τ, hτc, hτ⟩ := exists_continuousOn_inverse (β := β) hu (h.toIsMove.isSmoothingMap j)
  obtain ⟨Fl, hFl, hlink⟩ := (X.isLinkBundle (Fin.last k)).1 j
  have hval : ∀ z ∈ X.link (Fin.last k) j, ∀ hz : z.1 ∈ Prod.fst '' X.link (Fin.last k) j,
      z.2 = Fl ⟨z.1, hz⟩ := by
    intro z hz hz1
    have hz' : z ∈ range fun q ↦ (q.1, Fl q) := hlink ▸ hz
    obtain ⟨q, rfl⟩ := hz'
    rfl
  have hreg := isRegularLink_last X j
  -- the vectors of the slab in the orthant are the moved vectors
  have hmem : ∀ q ∈ cornerBundle slab.M (k - (j : ℕ)),
      q.1.2 ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) ∧
      (∀ d : Fin n, (d : ℕ) < k → q.1.2.1 d = 1 / 2) ∧
      (∀ d : Fin n, (d : ℕ) < k → q.2.2 d = 0) ∧
      ∃ e, ((q.1.2.2, e), (extendZero N q.1.1, extendZero N q.2.1)) ∈ S j := by
    rintro ⟨x, w⟩ ⟨⟨hx, hwx⟩, hpos⟩
    obtain ⟨h1, h2⟩ := (hslabV x hx w).1 hwx
    have hx' := hx
    rw [hslabM] at hx'
    exact ⟨hx'.1, hx'.2.1, h2, h.exists_source hx'.2.2 hpos h1⟩
  choose hbox hhalf hflat src hsrc using hmem
  let pt : cornerBundle slab.M (k - (j : ℕ)) →
      PointVector × (ℝ × X.topBundle.Total) := fun q ↦
    (τ (q.1.1.2.2, (extendZero N q.1.1.1, extendZero N q.1.2.1)), ((rd q.1.2.2).1,
      ⟨(β q.1.1.2.2).proj, (β q.1.1.2.2).basis.repr.symm (rd q.1.2.2).2⟩))
  have hτq : ∀ q : cornerBundle slab.M (k - (j : ℕ)), (pt q).1 = src q.1 q.2 :=
    fun q ↦ hτ _ (hsrc q.1 q.2)
  have hptmem : ∀ q, pt q ∈ Prod.fst '' X.link (Fin.last k) j := fun q ↦ by
    obtain ⟨zE, hE, he⟩ : (u q.1.1.2.2, (pt q).1) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j := by
      rw [hτq]
      exact (hsrc q.1 q.2).1
    obtain ⟨v, hv⟩ := hreg.full zE hE (pt q).2.1 (pt q).2.2 (congrArg Prod.fst he).symm
    exact ⟨_, hv, Prod.ext (congrArg Prod.snd he) rfl⟩
  let F : cornerBundle slab.M (k - (j : ℕ)) → (X.below.bundle j).Total :=
    fun q ↦ Fl ⟨pt q, hptmem q⟩
  have hext : Continuous (extendZero N) := continuous_pi fun i ↦ by
    unfold extendZero
    split_ifs <;> fun_prop
  have hs : Continuous fun q : cornerBundle slab.M (k - (j : ℕ)) ↦ q.1.1.2.2 :=
    continuous_subtype_val.fst.snd.snd
  have hcpt : Continuous pt := by
    refine Continuous.prodMk (hτc.comp_continuous (hs.prodMk
      ((hext.comp continuous_subtype_val.fst.fst).prodMk
        (hext.comp continuous_subtype_val.snd.fst)))
      fun q ↦ ⟨_, hsrc q.1 q.2, rfl⟩) ?_
    have hr := rd.continuous.comp
      (continuous_subtype_val.snd.snd :
        Continuous fun q : cornerBundle slab.M (k - (j : ℕ)) ↦ q.1.2.2)
    exact hr.fst.prodMk ((StructuredSingularityDatum.continuous_frameVector X).comp
      ((β.continuous.comp hs).prodMk hr.snd))
  refine ⟨N, fun _ ↦ slab, fun a b hab ↦ absurd (Subsingleton.elim a b) hab,
    fun _ ↦ ⟨hslabI, ?_, F, hFl.comp (hcpt.subtype_mk hptmem), fun x hx hpos ↦ ?_, Set.ext ?_⟩⟩
  · intro x hx p hp
    rw [hslabM] at hx ⊢
    obtain ⟨hb, hh, hZ⟩ := hx
    obtain ⟨e, he, hval⟩ := mem_moveImage_chart.1 hZ
    refine ⟨hb, hh, mem_moveImage_chart.2
      ⟨_, update_neg_mem_doublePoints X hp he, ?_⟩⟩
    rw [h.flip j _ (mem_univ _) e he p hp, hval, Generic.extendZero_val]
    exact (extendZero_update p.2 x.1 (-(x.1 p))).symm
  · -- the value is a linear bijection onto one fibre
    have hx' := hx
    rw [hslabM] at hx'
    obtain ⟨hb, hh, hZ⟩ := hx'
    set s := x.2.2
    obtain ⟨M, Ψ, hw⟩ := h.toIsMove.exists_moveAt (mem_univ s)
    obtain ⟨e', he', hev⟩ := mem_moveImage_chart.1 hZ
    obtain ⟨e, rfl⟩ := hw.exists_eq j e' he'
    have hxe : Ψ j e = x.1 := extendZero_injective N ((hw.eq j e he').symm.trans hev)
    set T := doubleTangent X j (u s) e
    let D : T →ₗ[ℝ] (Fin N → ℝ) := (fderiv ℝ (Ψ j) e).toLinearMap.comp T.subtype
    have hD : Function.Injective D := (injective_iff_map_eq_zero D).2 fun v hv ↦
      Subtype.ext (hw.injective j e he' v v.2 hv)
    have hV : ∀ w, w ∈ verticalSpace slab.M x ↔ w.1 ∈ LinearMap.range D ∧
        ∀ d : Fin n, (d : ℕ) < k → w.2 d = 0 := fun w ↦ by
      rw [hslabV x hx w, ← hxe, h.span_tangentConeAt_moved hw he', LinearMap.range_comp,
        Submodule.range_subtype]
    have hnn : ∀ p < k - (j : ℕ), 0 ≤ extendZero M e p := fun p hp ↦
      h.toIsMove.nonneg_of_image_nonneg (mem_univ s) he' (fun p hp ↦ by
        rw [hev]
        unfold extendZero
        split_ifs with hpN
        · exact hpos ⟨p, hpN⟩ hp
        · exact le_rfl) hp
    -- the cylinder of the fibre at the slice
    obtain ⟨r, cyl, -, hcyl⟩ := (X.isLink (Fin.last k) (β s)).1 j
    obtain ⟨-, -, Fc, -, hlin, hG⟩ := hcyl 0
    replace hG : X.toStructuredShape.frameCylinder (Fin.last k) (β s) j = _ := hG
    set t := Collar.sliceTime n k
    set s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
    have hlv : ∀ v : T, (u s, (extendZero M e, extendZero M v.1)) ∈
        X.toStructuredShape.linkVectors (Fin.last k) j := fun v ↦
      (mem_linkVectors_iff (hw.exists_eq j)).2 ⟨e, v, rfl, he', hnn, v.2⟩
    have hfull : ∀ (v : T) (b : ℝ) (c : EuclideanSpace ℝ (Fin (n - (k + 1)))), ∃ val,
        (((extendZero M e, extendZero M v.1), (b, (⟨u s, (β s).basis.repr.symm c⟩ :
          X.topBundle.Total))), val) ∈ X.link (Fin.last k) j := by
      intro v b c
      obtain ⟨zE, hE, he2⟩ := hlv v
      obtain ⟨val, hval'⟩ := hreg.full zE hE b ⟨u s, (β s).basis.repr.symm c⟩
        (congrArg Prod.fst he2).symm
      rw [show zE.1.1 = (extendZero M e, extendZero M v.1) from congrArg Prod.snd he2] at hval'
      exact ⟨val, hval'⟩
    -- every vector of the slab at the point has a vector of the cylinder
    have hcylV : ∀ (v : T) (w : Fin n → ℝ), (∀ d : Fin n, (d : ℕ) < k → w d = 0) →
        ∃ q : cornerBundle (cyl 0).M (k - (j : ℕ)),
          q.1.1 = (padTo M r e, t, s₀) ∧ q.1.2 = (padTo M r v.1, w) ∧
          ∀ z ∈ X.link (Fin.last k) j, z.1 = ((extendZero M e, extendZero M v.1),
            ((rd w).1, (⟨u s, (β s).basis.repr.symm (rd w).2⟩ : X.topBundle.Total))) →
              Fc q = z.2 := by
      intro v w hw0
      obtain ⟨val, hv⟩ := hfull v (rd w).1 (rd w).2
      have hz : ((((extendZero M e, (t, s₀)), (extendZero M v.1, w)), val) :
          (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph j 0) ∈
            X.toStructuredShape.frameCylinder (Fin.last k) (β s) j :=
        ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ if_neg hd.ne, _, _, hrd w hw0, hv⟩
      rw [hG] at hz
      obtain ⟨q, hq⟩ := hz
      have hres : ∀ {f : Fin M → ℝ} {g : Fin r → ℝ}, extendZero r g = extendZero M f →
          g = padTo M r f := fun {f g} hfg ↦ funext fun i ↦ by
        rw [padTo_apply, ← hfg, Generic.extendZero_val]
      refine ⟨q, Prod.ext (hres (congrArg (fun y ↦ y.1.1.1) hq :))
        (congrArg (fun y ↦ y.1.1.2) hq :), Prod.ext (hres (congrArg (fun y ↦ y.1.2.1) hq :))
        (congrArg (fun y ↦ y.1.2.2) hq :), fun z hz hz1 ↦ ?_⟩
      rw [show Fc q = val from (congrArg Prod.snd hq :)]
      exact (hval _ hv ⟨_, hv, rfl⟩).trans
        ((congrArg Fl (Subtype.ext hz1.symm)).trans (hval z hz ⟨z, hz, rfl⟩).symm)
    obtain ⟨q₀, hq₀, -, -⟩ := hcylV 0 0 fun _ _ ↦ rfl
    obtain ⟨a, lin, hlin'⟩ := hlin q₀.1.1 q₀.2.1.1 q₀.2.2
    -- the linear map to the vectors of the cylinder
    let P : LinearMap.range D →ₗ[ℝ] T := (LinearEquiv.ofInjective D hD).symm.toLinearMap
    have hsplit : ∀ w : verticalSpace slab.M x, w.1.1 ∈ LinearMap.range D := fun w ↦
      ((hV w.1).1 w.2).1
    let A : verticalSpace slab.M x →ₗ[ℝ] T := P.comp (((LinearMap.fst ℝ _ _).comp
      (verticalSpace slab.M x).subtype).codRestrict (LinearMap.range D) hsplit)
    have hA : ∀ w : verticalSpace slab.M x, D (A w) = w.1.1 := fun w ↦
      congrArg Subtype.val ((LinearEquiv.ofInjective D hD).apply_symm_apply ⟨_, hsplit w⟩)
    have hAmem : ∀ w : verticalSpace slab.M x,
        (padTo M r (A w).1, w.1.2) ∈ verticalSpace (cyl 0).M q₀.1.1 := fun w ↦ by
      obtain ⟨q, hq1, hq2, -⟩ := hcylV (A w) w.1.2 ((hV w.1).1 w.2).2
      rw [← hq2, hq₀, ← hq1]
      exact q.2.1.2
    let L : verticalSpace slab.M x →ₗ[ℝ] verticalSpace (cyl 0).M q₀.1.1 :=
      LinearMap.codRestrict _ ((((padTo M r).toLinearMap.comp T.subtype).comp A).prod
        ((LinearMap.snd ℝ _ _).comp (verticalSpace slab.M x).subtype)) hAmem
    have hLinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero L).2 fun w hw0 ↦ ?_
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val hw0)
      obtain ⟨q, -, hq2, -⟩ := hcylV (A w) w.1.2 ((hV w.1).1 w.2).2
      have h3 : (A w : Fin M → ℝ) = 0 := funext fun p ↦ by
        have hp : (p : ℕ) < r → (A w : Fin M → ℝ) p = 0 := fun hp ↦ by
          have := (padTo_apply (A w).1 (⟨p, hp⟩ : Fin r)).symm.trans (congrFun h1 ⟨p, hp⟩)
          simpa [extendZero] using this
        rcases lt_or_ge (p : ℕ) r with hp' | hp'
        · exact hp hp'
        · obtain ⟨val, hv⟩ := hfull (A w) (rd w.1.2).1 (rd w.1.2).2
          have hz : ((((extendZero M e, (t, s₀)), (extendZero M (A w).1, w.1.2)), val) :
              (X.toStructuredShape.truncate k (Nat.le_succ k)).Graph j 0) ∈
                X.toStructuredShape.frameCylinder (Fin.last k) (β s) j :=
            ⟨Collar.sliceTime_mem_box _ _, fun d hd ↦ if_neg hd.ne, _, _,
              hrd _ ((hV w.1).1 w.2).2, hv⟩
          rw [hG] at hz
          obtain ⟨q', hq'⟩ := hz
          have h4 := congrFun (congrArg (fun y ↦ y.1.2.1) hq' :
            extendZero r q'.1.2.1 = extendZero M (A w).1) p
          rw [extendZero, dif_neg hp'.not_gt, Generic.extendZero_val] at h4
          exact h4.symm
      refine Subtype.ext (Prod.ext ?_ h2)
      rw [← hA w, show A w = 0 from Subtype.ext h3, map_zero]
      rfl
    have hfin : Module.finrank ℝ (verticalSpace slab.M x) =
        Module.finrank ℝ (verticalSpace (cyl 0).M q₀.1.1) :=
      (slab.finrank_verticalSpace hx).trans ((cyl 0).finrank_verticalSpace q₀.2.1.1).symm
    let Le := LinearEquiv.ofBijective L ⟨hLinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hLinj⟩
    let Leq := Le.trans lin
    refine ⟨a, Leq, fun q hq ↦ ?_⟩
    subst hq
    set w : verticalSpace slab.M q.1.1 := ⟨q.1.2, q.2.1.2⟩
    obtain ⟨qc, hqc1, hqc2, hqc⟩ := hcylV (A w) w.1.2 ((hV w.1).1 w.2).2
    have hFc : Fc qc = F q := by
      obtain ⟨z, hz, hz1⟩ := hptmem q
      refine (hqc z hz ?_).trans ((hval z hz ⟨z, hz, rfl⟩).trans (congrArg Fl (Subtype.ext hz1)))
      rw [hz1]
      refine Prod.ext ?_ rfl
      rw [hτq]
      refine h.toIsMove.eq_of_image_eq (mem_univ _) (hsrc q.1 q.2) ?_
      have := h.toIsMove.exists_source (mem_univ _) hw he' (A w).2
        (fun p hp ↦ by rw [hxe]; exact q.2.2 p hp)
      rwa [hxe, show fderiv ℝ (Ψ j) e (A w).1 = q.1.2.1 from hA w] at this
    rw [← hFc]
    refine (hlin' qc (hqc1.trans hq₀.symm)).trans ?_
    exact congrArg (TotalSpace.mk a) (congrArg lin (Subtype.ext hqc2))
  · -- the graph
    intro z
    constructor
    · rintro ⟨hb, hh, e, he, b, v, hv, hlink'⟩
      obtain ⟨f, w, hfw, hfmem, hpos, hw⟩ := h.exists_image he
      obtain ⟨hf1, hw1⟩ := Prod.mk.inj hfw
      have hxM : (f, z.1.1.2) ∈ slab.M := by
        rw [hslabM]
        exact ⟨hb, hh, hfmem⟩
      have hV : (w, z.1.2.2) ∈ verticalSpace slab.M (f, z.1.1.2) :=
        (hslabV _ hxM _).2 ⟨hw, fun d hd ↦ by
          show z.1.2.2 d = 0
          rw [hv]
          exact linkDirection_of_lt _ _ _ hd⟩
      let q : cornerBundle slab.M (k - (j : ℕ)) :=
        ⟨((f, z.1.1.2), (w, z.1.2.2)), ⟨hxM, hV⟩, hpos⟩
      refine ⟨q, Prod.ext (Prod.ext (Prod.ext hf1.symm rfl) (Prod.ext hw1.symm rfl)) ?_⟩
      obtain ⟨hb', hv'⟩ := linkDirection_inj hkn
        ((hrd z.1.2.2 fun d hd ↦ by rw [hv]; exact linkDirection_of_lt _ _ _ hd).symm.trans
          hv)
      show Fl ⟨pt q, hptmem q⟩ = z.2
      rw [hval _ hlink' ⟨_, hlink', rfl⟩]
      refine congrArg Fl (Subtype.ext (Prod.ext ?_ (Prod.ext hb' ?_)))
      · show τ (z.1.1.2.2, (extendZero N f, extendZero N w)) = e
        rw [← hf1, ← hw1]
        exact hτ _ he
      · show TotalSpace.mk _ _ = TotalSpace.mk _ _
        rw [hv']
    · rintro ⟨q, rfl⟩
      obtain ⟨zE, hE, hz1⟩ := hptmem q
      refine ⟨hbox q.1 q.2, hhalf q.1 q.2, src q.1 q.2, hsrc q.1 q.2, (rd q.1.2.2).1,
        (rd q.1.2.2).2, hrd _ (hflat q.1 q.2), ?_⟩
      rw [← hτq q]
      have hzv : zE.2 = F q := (hval zE hE ⟨_, hE, rfl⟩).trans (congrArg Fl (Subtype.ext hz1))
      show (pt q, F q) ∈ X.link (Fin.last k) j
      rw [← hzv, ← hz1]
      exact hE

end CobordismSingularities.StrataSmoothing
