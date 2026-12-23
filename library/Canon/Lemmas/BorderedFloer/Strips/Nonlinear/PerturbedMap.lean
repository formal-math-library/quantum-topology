/-
The tautological maps and the domains of the late terms of a perturbation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedReference
import Canon.Lemmas.BorderedFloer.Strips.Generic.Constancy
import Canon.Lemmas.BorderedFloer.Strips.Source.Completion
import Canon.Lemmas.RiemannSurface.DiscFibreTupleLimit

/-!
# The maps of the late terms of a perturbation

The tuples of the fibres of the completed deformed projections tend to that of the projection,
and the maps to the surface tend to the given one near every point, so the tautological maps
converge.  As domains are locally constant in the tautological map, late terms that are curves
have the domain of the limit.

## Main results

* `BorderedFloer.Strips.exists_tuple_of_isStripMap`: the tuple of the fibres of a map to the strip.
* `BorderedFloer.Strips.DeformationData.tendsto_tautological_deform`: tautological maps depend
  continuously on the parameter and the map to the surface.
* `BorderedFloer.Strips.IsPerturbationFamily.exists_tautological`: late terms have tautological
  maps.
* `BorderedFloer.Strips.IsPerturbationFamily.tendsto_tautological`: they converge.
* `BorderedFloer.Strips.IsPerturbation.eventually_isDomain`: late curves have the same domain.
-/

open scoped Manifold ContDiff Topology Uniformity
open Set Filter Metric HeegaardFloer FloerAnalysis DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X]

/-- A map to the strip with as many lower punctures as the genus has a tuple of its completed
fibres, without repeats over a dense set, and the values of a continuous map on this tuple are
its tautological map. -/
theorem exists_tuple_of_isStripMap [ChartedSpace (EuclideanHalfSpace 2) X]
    [BorderedRiemannSurface X] [CompactSpace X] {v : X → ℂ} {Pm Pp : Set X}
    (hv : IsStripMap v Pm Pp) (hPm : Pm.ncard = H.genus) :
    ∃ G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus),
      (∀ z x, x ∈ SymmetricProductSpace.points (G z) ↔ completion v Pm Pp x = (z : ℂ)) ∧
      Dense {z | (SymmetricProductSpace.points (G z)).Nodup} ∧
      ∀ u : X → H.Surface, Continuous u → ∃ w, IsTautological H Pm Pp u v w ∧
        ∀ z ζ : closedBall (0 : ℂ) 1,
          (ζ : ℂ) = Complex.I * z → w z = SymmetricProductSpace.map u (G ζ) := by
  set f := completion v Pm Pp
  have hf := hv.isDiscMap
  have hnc : IsNowhereConstant f := hv.isNowhereConstant
  obtain ⟨d, hd⟩ := hf.exists_degree hnc
  obtain rfl : d = H.genus := by
    rw [← hPm, ← (hd 1 (by simp)).2 fun q hq => hf.isSimplePoint_of_mem_boundary hnc
      (hf.mem_boundary_of_norm_eq_one hnc (by
        rw [show completion v Pm Pp q = 1 from hq, norm_one]))]
    exact congrArg Set.ncard (Set.ext fun q => hv.completion_eq_one_iff)
  obtain ⟨G, hmem, hsimp⟩ := hf.exists_fibreTuple hnc (fun w hw hs => (hd w hw).2 hs)
    continuous_id
  refine ⟨G, fun z x => (hmem z x).trans (by simp [f]), ?_, fun u hu => ?_⟩
  · intro z₀
    refine mem_closure_iff_nhds.2 fun W hW => ?_
    set B := f '' {q | ¬ IsSimplePoint f q}
    have hB : IsClosed (B \ {(z₀ : ℂ)}) :=
      (((hf.finite_not_isSimplePoint hnc).image f).subset sdiff_subset).isClosed
    obtain ⟨N, hN, hNW⟩ := mem_nhds_subtype _ _ _ |>.1 hW
    obtain ⟨c, ⟨hcN, hcB⟩, hc, hne⟩ := IsDiscMap.exists_ne_of_eventually
      (mem_closedBall_zero_iff.1 z₀.2)
      (P := fun c => c ∈ N ∧ c ∉ B \ {(z₀ : ℂ)})
      ((eventually_mem_set.2 hN).and (hB.isOpen_compl.mem_nhds fun h => h.2 rfl))
    refine ⟨⟨c, mem_closedBall_zero_iff.2 hc⟩, hNW hcN, ?_⟩
    show (SymmetricProductSpace.points _).Nodup
    rw [hsimp _ fun q hq => by_contra fun hns => hcB ⟨⟨q, hns, hq⟩, hne⟩, Multiset.map_id]
    exact Finset.nodup _
  let rot : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hmap : Continuous (SymmetricProductSpace.map u :
      SymmetricProductSpace X H.genus → SymmetricProductSpace H.Surface H.genus) := by
    simpa [← continuousOn_univ] using
      SymmetricProductSpace.continuousOn_map (d := H.genus) isOpen_univ hu.continuousOn
  suffices hT : IsTautological H Pm Pp u v ((ContinuousMap.mk _ hmap).comp (G.comp rot)) from
    ⟨_, hT, fun z ζ hζ => by rw [show ζ = rot z from Subtype.ext hζ]; rfl⟩
  refine ⟨(fun c : ℂ => (c.re, c.im)) '' (v '' {q | ¬ IsSimplePoint f q}),
    ((hf.finite_not_isSimplePoint hnc).image v).image _, fun p hp hp1 => ?_⟩
  have hre : ((p.1 : ℂ) + p.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by
    simpa using Ioo_subset_Icc_self hp1
  have hz := StripDisc.stripMap_mem_closedBall hre
  have htoDisc : ((rot ⟨_, hz⟩ : closedBall (0 : ℂ) 1) : ℂ) =
      toDisc (p.1 + p.2 * Complex.I) := by
    show Complex.I * stripMap _ = _
    have harg : (Real.pi : ℂ) * Complex.I = Complex.I * Real.pi := mul_comm _ _
    rw [stripMap, toDisc, harg, mul_div_assoc', ← mul_assoc, mul_neg, Complex.I_mul_I,
      neg_neg, one_mul]
  have hfib : ∀ q, f q = toDisc (p.1 + p.2 * Complex.I) ↔
      q ∉ Pm ∪ Pp ∧ v q = p.1 + p.2 * Complex.I := fun q => by
    simpa using Set.ext_iff.1 (hv.completion_fibre hre) q
  refine ⟨(hf.finite_fibre hnc (rot ⟨_, hz⟩ : ℂ)).toFinset, fun q => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, htoDisc]
    exact hfib q
  · rw [stripForm, diskExtension, dif_pos hz]
    show (SymmetricProductSpace.points (G (rot ⟨_, hz⟩))).map u = _
    rw [hsimp _ fun q hq => by_contra fun hns => hp
      ⟨v q, ⟨q, hns, rfl⟩, by simp [((hfib q).1 (hq.trans htoDisc)).2]⟩, Multiset.map_id]

section Deform

variable [cs : ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ) {Pm Pp : Set X}

omit [BorderedRiemannSurface X] [Fintype ι] in
/-- For a deformation with a structure in which it is a map to the strip the fibres of the completed
map have a tuple, whose values are the tautological map of any continuous map. -/
theorem DeformationData.exists_deformTuple (hPm : Pm.ncard = H.genus) {b : D.Parameter}
    (hb : let w := D.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp) :
    (∀ r, ‖completion (D.deform b) Pm Pp r‖ ≤ 1) ∧ Continuous (completion (D.deform b) Pm Pp) ∧
      ∃ G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus),
        (∀ z r, r ∈ SymmetricProductSpace.points (G z) ↔
          completion (D.deform b) Pm Pp r = (z : ℂ)) ∧
        Dense {z | (SymmetricProductSpace.points (G z)).Nodup} ∧
        ∀ u : X → H.Surface, Continuous u → ∃ w, IsTautological H Pm Pp u (D.deform b) w ∧
          ∀ z ζ : closedBall (0 : ℂ) 1,
            (ζ : ℂ) = Complex.I * z → w z = SymmetricProductSpace.map u (G ζ) := by
  obtain ⟨C, hC, hvC⟩ := hb
  refine ⟨fun r => ?_, @StripCover.IsStripMap.continuous_completion X _ C _ _ _ hvC
    (@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC),
    @exists_tuple_of_isStripMap k Z H X _ C
      (@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC) _ _ _ _ hvC hPm⟩
  rw [completion]
  split_ifs with hP hQ
  · simp
  · simp
  · exact norm_toDisc_le (@StripCover.IsStripMap.strip X _ C _ _ _ hvC r fun h => h.elim hP hQ)

/-- **Tautological maps depend continuously** on the parameter and the map to the surface, at every
parameter with a structure in which the deformation is a map to the strip. -/
theorem DeformationData.tendsto_tautological_deform {α : Type*} {l : Filter α}
    (hv : IsStripMap v Pm Pp) (hPm : Pm.ncard = H.genus) {b₁ : D.Parameter}
    (hb₁ : let w := D.deform b₁
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    {β : α → D.Parameter} (hβ : Tendsto β l (𝓝 b₁))
    (hadapt : ∀ᶠ a in l, let w := D.deform (β a)
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    {u₁ : X → H.Surface} {U : α → X → H.Surface} (hu₁ : Continuous u₁)
    (hUc : ∀ᶠ a in l, Continuous (U a))
    (hU : ∀ r, Tendsto (fun a : α × X => U a.1 a.2) (l ×ˢ 𝓝 r) (𝓝 (u₁ r)))
    {w₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    {w : α → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw₁ : IsTautological H Pm Pp u₁ (D.deform b₁) w₁)
    (hw : ∀ᶠ a in l, IsTautological H Pm Pp (U a) (D.deform (β a)) (w a)) :
    Tendsto w l (𝓝 w₁) := by
  rcases eq_or_neBot l with rfl | hl
  · exact tendsto_bot
  obtain ⟨hle₁, hcont, G₀, hG₀, hdense, hval₀⟩ := D.exists_deformTuple hPm hb₁
  obtain ⟨w₀, hw₀, hval₀⟩ := hval₀ u₁ hu₁
  obtain rfl := hw₁.unique hw₀
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus) := ⟨G₀⟩
  obtain ⟨G, hG⟩ := Filter.Eventually.choice (r := fun a
      (G : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X H.genus)) =>
      (∀ z r, r ∈ SymmetricProductSpace.points (G z) ↔
        completion (D.deform (β a)) Pm Pp r = (z : ℂ)) ∧
      ∀ z ζ : closedBall (0 : ℂ) 1, (ζ : ℂ) = Complex.I * z →
        w a z = SymmetricProductSpace.map (U a) (G ζ)) <| by
    filter_upwards [hadapt, hw, hUc] with a ha hwa hc
    obtain ⟨-, -, G, h1, -, h2⟩ := D.exists_deformTuple hPm ha
    obtain ⟨w', hw', h2⟩ := h2 _ hc
    exact ⟨G, h1, hwa.unique hw' ▸ h2⟩
  have hle : ∀ᶠ a in l, ∀ r, ‖completion (D.deform (β a)) Pm Pp r‖ ≤ 1 :=
    hadapt.mono fun a ha => (D.exists_deformTuple (H := H) hPm ha).1
  have hstrip : ∀ q ∉ Pm ∪ Pp, (D.deform b₁ q).re ∈ Icc (0 : ℝ) 1 := fun q hq => by
    obtain ⟨C, -, hvC⟩ := hb₁
    exact @StripCover.IsStripMap.strip X _ C _ _ _ hvC q hq
  have hlim : ∀ r, Tendsto (fun a : α × X => completion (D.deform (β a.1)) Pm Pp a.2)
      (l ×ˢ 𝓝 r) (𝓝 (completion (D.deform b₁) Pm Pp r)) := fun r =>
    (D.tendsto_completion_deform_at hv hstrip r).comp
      ((hβ.comp tendsto_fst).prodMk_nhds tendsto_snd)
  have hunif : TendstoUniformly (fun a => completion (D.deform (β a)) Pm Pp)
      (completion (D.deform b₁) Pm Pp) l :=
    tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.1
      (tendstoLocallyUniformly_iff_forall_tendsto.2 fun r =>
        (((hcont.tendsto r).comp tendsto_snd).prodMk_nhds (hlim r)).mono_right
          (nhds_le_uniformity _))
  have htup := tendsto_fibreTuples hcont hG₀ (hG.mono fun a ha => ha.1) hle hunif hdense
  let rot : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_I, one_mul]; exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩
  have hjoint : ∀ z, Tendsto (fun a : α × closedBall (0 : ℂ) 1 => w a.1 a.2) (l ×ˢ 𝓝 z)
      (𝓝 (w₁ z)) := fun z => by
    rw [hval₀ z (rot z) rfl]
    refine ((SymmetricProductSpace.tendsto_map (g := u₁) (M := G₀ (rot z))
      fun r _ => hU r).comp (tendsto_fst.prodMk ((htup (rot z)).comp
        (tendsto_fst.prodMk ((rot.continuous.tendsto z).comp tendsto_snd))))).congr' ?_
    filter_upwards [tendsto_fst.eventually hG] with a ha
    exact (ha.2 a.2 (rot a.2) rfl).symm
  refine ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK O hO hKO => ?_
  refine hK.induction_on (p := fun s => ∀ᶠ a in l, MapsTo (w a) s O)
    (.of_forall fun n r hr => hr.elim) (fun s t hst h => h.mono fun n hn => hn.mono_left hst)
    (fun s t hs ht => (hs.and ht).mono fun n hn r hr => hr.elim (fun h => hn.1 h) fun h => hn.2 h)
    fun z hz => ?_
  obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
    eventually_prod_iff.1 ((hjoint z).eventually (hO.mem_nhds (hKO hz)))
  exact ⟨{a | pb a}, mem_nhdsWithin_of_mem_nhds hpb, hpa.mono fun n hn a ha => hab hn ha⟩

end Deform

namespace IsPerturbationFamily

variable [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hU : IsPerturbationFamily H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

/-- Late terms have tautological maps. -/
theorem exists_tautological :
    ∀ᶠ n in atTop, ∃ w', IsTautological H Pm Pp (U n) (D.deform (b n)) w' := by
  have := hR.source.1
  filter_upwards [hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap)]
    with n hn
  have hc := hU.continuous n
  have hPm : Pm.ncard = H.genus := by
    rw [← hR.asymptotic.1.1.ncard_image, hR.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨C, hC, hvC⟩ := hn
  obtain ⟨G, -, -, h2⟩ := @exists_tuple_of_isStripMap k Z H X _ C
    (@BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC) _ _ _ _ hvC hPm
  exact (h2 _ hc).imp fun _ h => h.1

/-- **The tautological maps converge.** -/
theorem tendsto_tautological (hw : IsTautological H Pm Pp u v w)
    (hwn : ∀ᶠ n in atTop, IsTautological H Pm Pp (U n) (D.deform (b n)) (wn n)) :
    Tendsto wn atTop (𝓝 w) := by
  have := hR.source.1
  have hPm : Pm.ncard = H.genus := by
    rw [← hR.asymptotic.1.1.ncard_image, hR.asymptotic.1.2, CurveProjection.ncard_generator]
  have hadapt := D.eventually_exists_adapted hR.isStripMap
  exact D.tendsto_tautological_deform (u₁ := u) hR.isStripMap hPm hadapt.self_of_nhds
    hU.tendsto_param (hU.tendsto_param.eventually hadapt) hR.continuous (.of_forall hU.continuous)
    hU.tendsto (by simpa using hw) hwn

end IsPerturbationFamily

namespace IsPerturbation

variable [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  (hU : IsPerturbation H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

/-- **Late curves have the domain of the limit.** -/
theorem eventually_isDomain (h : IsSimpleCurve H (P₀ : H.StructureFamily) x y ρs Pm Pp E u v)
    {n₀ : H.Surface → ℤ} (hn₀ : H.IsDomain u n₀)
    (hcur : ∀ᶠ n in atTop, ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C (P n) x y ρs' Pm Pp (E' n) (U n)
        (@DeformationData.deform X _ cs v ι κ _ D (b n))) :
    ∀ᶠ n in atTop, H.IsDomain (U n) n₀ := by
  have := hR.source.1
  obtain ⟨w, hw, -⟩ := h.exists_isTautological
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) := ⟨w⟩
  obtain ⟨wn, hwn⟩ := Filter.Eventually.choice
    (r := fun n w' => IsTautological H Pm Pp (U n) (D.deform (b n)) w') <| hcur.mono fun n hn => by
      obtain ⟨C, hC⟩ := hn
      obtain ⟨w', hw', -⟩ := @IsCurveData.exists_isTautological k Z H X _ C _ _ _ _ _ _ _ _ _
        (@isSimpleCurve_of_isCurve k Z H X _ C _ _ _ _ _ _ _ _ _ hC).toIsCurveData
      exact ⟨w', hw'⟩
  filter_upwards [hcur, hwn, (hU.tendsto_tautological hR hw hwn).eventually
    (h.eventually_isDomain hw hU.split.2.1 hn₀)] with n hn hwnn hdom
  have hPn := hU.split.2.2 n
  obtain ⟨C, hC⟩ := hn
  exact @hdom X _ C (P n) x y ρs' Pm Pp (E' n) (U n) _
    (@isSimpleCurve_of_isCurve k Z H X _ C _ _ _ _ _ _ _ _ _ hC) hPn hwnn

end IsPerturbation

end BorderedFloer.Strips
