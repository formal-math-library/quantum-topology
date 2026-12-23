import Canon.Bridge.Proofs.Skein.Ribbon.Arcs
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsRestrict
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.SharedRegion

/-!
# What a move leaves in a neighbouring region

Two graphs with one picture in a region have the same decorated points at the limits of their
common points there, as strands are closed and framings and velocities are continuous. So a move
in a region leaves the picture in a neighbouring one, as soon as the points on the common border
are such limits and no coupon lies on the border.

## Main results

* `RibbonSkein.OtherBridge.exists_strand_of_mem_closure`.
* `RibbonSkein.OtherBridge.restrict_spacePicture_eq_of_restrict_eq`.
* `RibbonSkein.OtherBridge.restrict_spacePicture_eq_of_limits`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph EmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture IsPositiveEmbedding)

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The fibre coordinate of the tangent bundle near a point. -/
private theorem tendsto_snd_trivializationAt {α : Type*} {l : Filter α}
    {f : α → TangentBundle I M} {b : TangentBundle I M} (h : Tendsto f l (𝓝 b)) :
    Tendsto (fun a => (trivializationAt E (TangentSpace I : M → Type _) b.proj (f a)).2) l
      (𝓝 (trivializationAt E (TangentSpace I : M → Type _) b.proj b).2) :=
  (continuous_snd.tendsto _).comp (((trivializationAt E (TangentSpace I : M → Type _)
    b.proj).continuousAt ((trivializationAt E (TangentSpace I : M → Type _) _).mem_source.2
        (mem_baseSet_trivializationAt _ _ _))).tendsto.comp h)

/-- **Limits of common points are common**: at a point of a strand that is a limit of its points in
a region where two graphs have one picture, the other graph has a strand with the same framing and
colour and the same direction. -/
theorem exists_strand_of_mem_closure [T2Space M] {T T' : EmbeddedRibbonGraph κ Coupon I M}
    {U : Set M} (h : (RibbonPicture.ofGraph T).restrict U = (RibbonPicture.ofGraph T').restrict U)
    (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e)
    (hcl : T.curve e t ∈ closure ((RibbonPicture.ofGraph T).ribbonSet ∩ U)) :
    ∃ (e' : T'.Strand) (t' : ℝ), t' ∈ T'.domain e' ∧ T'.band e' t' = T.band e t ∧
      T'.strandColour e' = T.strandColour e ∧
      ∃ c : ℝ, 0 < c ∧ (T.velocity e t : E) = c • T'.velocity e' t' := by
  set x := T.curve e t with hx
  set A := (RibbonPicture.ofGraph T).ribbonSet ∩ U
  have hA : A ⊆ (RibbonPicture.ofGraph T').ribbonSet := by
    rintro y ⟨⟨d, hd, rfl⟩, hy⟩
    exact ⟨d, ((congrArg RibbonPicture.ribbons h).subset ⟨hd, hy⟩).1, rfl⟩
  obtain ⟨d', ⟨e', t', ht', r', -, rfl⟩, hx'⟩ :=
    closure_minimal hA (RibbonPicture.isOfArcs_ofGraph T').isClosed_ribbonSet hcl
  change T'.curve e' t' = x at hx'
  obtain ⟨L, N, hN, hxN, hL, hLleft, honly⟩ := T.exists_localParameter e ht
  obtain ⟨L', N', hN', hxN', hL', hLleft', honly'⟩ := T'.exists_localParameter e' ht'
  rw [hx'] at hxN'
  have hne : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hev : ∀ᶠ y in 𝓝[A] x, L y ∈ T.domain e ∧ L' y ∈ T'.domain e' ∧
      T'.band e' (L' y) = T.band e (L y) ∧ T'.strandColour e' = T.strandColour e ∧
      ∃ c : ℝ, 0 < c ∧ (T.velocity e (L y) : E) = c • T'.velocity e' (L' y) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hxN),
      mem_nhdsWithin_of_mem_nhds (hN'.mem_nhds hxN')] with y hy hyN hyN'
    obtain ⟨⟨d, ⟨e₁, s, hs, r, hr, rfl⟩, rfl⟩, hyU⟩ := hy
    change T.curve e₁ s ∈ U at hyU
    change T.curve e₁ s ∈ N at hyN
    change T.curve e₁ s ∈ N' at hyN'
    obtain ⟨e₂, s', hs', hb, hc, hcol, c, hc0, hv⟩ :=
      EmbeddedRibbonGraph.exists_strand_of_restrict_eq h e₁ hs hyU
    obtain ⟨rfl, hLd, hLb⟩ := honly e₁ s hs hyN
    obtain ⟨rfl, hLd', hLb'⟩ := honly' e₂ s' hs' (hc ▸ hyN')
    rw [hc] at hLd' hLb'
    refine ⟨hLd, hLd', ?_, hcol, c, hc0, ?_⟩
    · show T'.band e₂ (L' (T.curve e₁ s)) = T.band e₁ (L (T.curve e₁ s))
      rw [hLb', hb, ← hLb]
    · show (T.velocity e₁ (L (T.curve e₁ s)) : E) = c • T'.velocity e₂ (L' (T.curve e₁ s))
      rw [T.velocity_eq_of_curve_eq hLd hs (congrArg Bundle.TotalSpace.proj hLb), hv,
        T'.velocity_eq_of_curve_eq hLd' hs' (congrArg Bundle.TotalSpace.proj hLb')]
  have htend : Tendsto L (𝓝[A] x) (𝓝[T.domain e] t) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [x, hLleft.self_of_nhdsWithin ht] using
        (hL.continuousOn.continuousAt (hN.mem_nhds hxN)).tendsto), hev.mono fun _ h => h.1⟩
  have htend' : Tendsto L' (𝓝[A] x) (𝓝[T'.domain e'] t') :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [← hx', hLleft'.self_of_nhdsWithin ht'] using
        (hL'.continuousOn.continuousAt (hN'.mem_nhds hxN')).tendsto), hev.mono fun _ h => h.2.1⟩
  set τ := trivializationAt E (TangentSpace I : M → Type _) x
  have hb : T'.band e' t' = T.band e t := by
    have h1 := tendsto_snd_trivializationAt
      (((T.contMDiffOn_band e).continuousOn t ht).tendsto.comp htend)
    have h2 := tendsto_snd_trivializationAt
      (((T'.contMDiffOn_band e').continuousOn t' ht').tendsto.comp htend')
    rw [show (T.band e t).proj = x from rfl] at h1
    rw [show (T'.band e' t').proj = x from hx'] at h2
    have hsnd := tendsto_nhds_unique_of_eventuallyEq h2 h1
      (hev.mono fun y hy => congrArg (fun b => (τ b).2) hy.2.2.1)
    have hm : (T'.band e' t').proj ∈ τ.baseSet := by
      rw [show (T'.band e' t').proj = x from hx']
      exact mem_baseSet_trivializationAt _ _ _
    have hm' : (T.band e t).proj ∈ τ.baseSet := mem_baseSet_trivializationAt _ _ _
    exact τ.toPartialEquiv.injOn (τ.mem_source.2 hm) (τ.mem_source.2 hm')
      (Prod.ext ((τ.coe_fst' hm).trans (hx'.trans (τ.coe_fst' hm').symm)) hsnd)
  refine ⟨e', t', ht', hb, hev.exists.choose_spec.2.2.2.1, ?_⟩
  -- the direction, in the coordinates of the fibre
  have hp : ∀ (G : EmbeddedRibbonGraph κ Coupon I M) (f : G.Strand), ∀ s ∈ G.domain f,
      ContinuousWithinAt (fun u => (⟨G.curve f u, G.velocity f u⟩ : TangentBundle I M))
        (G.domain f) s := fun G f s hs => by
    have h1 : ContinuousOn (fun u : ℝ => (⟨u, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) (G.domain f) :=
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    exact ((G.contMDiffOn_curve f).continuousOn_tangentMapWithin (by simp)
      (G.uniqueMDiffOn_domain f)).comp h1 (fun u hu => hu) s hs
  set w : M → E := fun y => (τ ⟨T.curve e (L y), T.velocity e (L y)⟩).2
  set w' : M → E := fun y => (τ ⟨T'.curve e' (L' y), T'.velocity e' (L' y)⟩).2
  have hw : Tendsto w (𝓝[A] x) (𝓝 (τ ⟨x, T.velocity e t⟩).2) :=
    tendsto_snd_trivializationAt (b := (⟨x, T.velocity e t⟩ : TangentBundle I M))
      ((hp T e t ht).tendsto.comp htend)
  have hw' : Tendsto w' (𝓝[A] x) (𝓝 (τ ⟨x, T'.velocity e' t'⟩).2) := by
    have := tendsto_snd_trivializationAt ((hp T' e' t' ht').tendsto.comp htend')
    simp only [hx'] at this
    have he : (⟨T'.curve e' t', T'.velocity e' t'⟩ : TangentBundle I M) =
        ⟨x, T'.velocity e' t'⟩ := Bundle.TotalSpace.ext hx' HEq.rfl
    rw [he] at this
    exact this
  set Φ := τ.continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt _ _ _)
  have hΦ : ∀ v : E, Φ v = (τ ⟨x, v⟩).2 := fun v => rfl
  have hne0 : ∀ v : E, v ≠ 0 → (τ ⟨x, v⟩).2 ≠ 0 := fun v hv h0 =>
    hv (Φ.injective ((hΦ v).trans (h0.trans (map_zero Φ).symm)))
  have h0 : (τ ⟨x, T.velocity e t⟩).2 ≠ 0 :=
    hne0 _ ((T.linearIndependent_band e ht).ne_zero (0 : Fin 2))
  have h0' : (τ ⟨x, T'.velocity e' t'⟩).2 ≠ 0 :=
    hne0 _ ((T'.linearIndependent_band e' ht').ne_zero (0 : Fin 2))
  set c := ‖(τ ⟨x, T.velocity e t⟩).2‖ / ‖(τ ⟨x, T'.velocity e' t'⟩).2‖
  refine ⟨c, div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 h0'), Φ.injective ?_⟩
  show Φ (T.velocity e t) = _
  refine Eq.trans ?_ (Φ.map_smul c _).symm
  rw [hΦ, hΦ]
  refine tendsto_nhds_unique_of_eventuallyEq hw
      ((hw.norm.div hw'.norm (norm_ne_zero_iff.2 h0')).smul
    hw') ?_
  have hbase : ∀ᶠ y in 𝓝[A] x, T'.curve e' (L' y) ∈ τ.baseSet :=
    (((T'.contMDiffOn_curve e').continuousOn t' ht').tendsto.comp htend').eventually
      (τ.open_baseSet.mem_nhds (hx' ▸ mem_baseSet_trivializationAt _ _ _))
  filter_upwards [hev, hbase, hw'.eventually_ne h0'] with y hy hyB hy0
  obtain ⟨-, -, hyb, -, a, ha, hyv⟩ := hy
  have hcy : T'.curve e' (L' y) = T.curve e (L y) := congrArg Bundle.TotalSpace.proj hyb
  have hwy : w y = a • w' y := by
    simp only [w, w']
    rw [← hcy, hyv]
    exact (τ.continuousLinearEquivAt ℝ _ hyB).map_smul a _
  show w y = (‖w y‖ / ‖w' y‖) • w' y
  rw [hwy, norm_smul, Real.norm_of_nonneg ha.le,
    mul_div_assoc, div_self (norm_ne_zero_iff.2 hy0), mul_one]

section Space

variable [FiniteDimensional ℝ E] [T2Space M] {o : ManifoldOrientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {C C' D : Set (EuclideanSpace ℝ (Fin 3))}
  {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A move in a region is one in a larger region. -/
theorem IsMovedIn.mono (h : IsMovedIn φ C T T') (hC : C ⊆ C') : IsMovedIn φ C' T T' := by
  have e : ∀ P : RibbonPicture κ Coupon I M,
      P.restrict (φ '' C')ᶜ = (P.restrict (φ '' C)ᶜ).restrict (φ '' C')ᶜ := fun P => by
    have hs := compl_subset_compl.2 (image_mono (f := φ) hC)
    exact Prod.ext (Set.ext fun d => ⟨fun hd => ⟨⟨hd.1, hs hd.2⟩, hd.2⟩, fun hd => ⟨hd.1.1, hd.2⟩⟩)
      (Set.ext fun c => ⟨fun ⟨hc, p, hp⟩ => ⟨⟨hc, p, hs hp⟩, p, hp⟩, fun hc => ⟨hc.1.1, hc.2⟩⟩)
  exact ⟨h.1, by rw [e, h.2, ← e]⟩

omit [T2Space M] in
/-- Graphs with one picture outside a region cover the same points there. -/
theorem strandSet_diff_of_restrict_eq (hφ : IsPositiveEmbedding o φ)
    (h : (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ) :
    strandSet φ T' \ C = strandSet φ T \ C := by
  have key : ∀ {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M},
      (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ →
      strandSet φ T' \ C ⊆ strandSet φ T \ C := fun {T T'} h q ⟨hq, hqC⟩ => by
    obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 (show φ q ∈ ⋃ e, T'.1.curve e '' T'.1.domain e from hq)
    obtain ⟨e', t', ht', -, hc, -⟩ := EmbeddedRibbonGraph.exists_strand_of_restrict_eq h e ht
      (he ▸ fun hm => hqC (hφ.1.injective.mem_set_image.1 hm))
    exact ⟨mem_iUnion.2 ⟨e', t', ht', hc.trans he⟩, hqC⟩
  exact (key h).antisymm (key h.symm)

omit [T2Space M] in
/-- Away from the region the graphs cover the same points. -/
theorem IsMovedIn.strandSet_diff (h : IsMovedIn φ C T T') (hφ : IsPositiveEmbedding o φ) :
    strandSet φ T' \ C = strandSet φ T \ C :=
  strandSet_diff_of_restrict_eq hφ h.2

/-- **Graphs with one picture outside a region** have one picture in a neighbouring region, as soon
as the common points on the common border are limits of points outside and no coupon is hidden. -/
theorem restrict_spacePicture_eq_of_restrict_eq (hφ : IsPositiveEmbedding o φ)
    (h : (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
      (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ)
    (hp : ∀ q ∈ D, q ∈ C → q ∈ strandSet φ T ∨ q ∈ strandSet φ T' →
      q ∈ closure (strandSet φ T \ C))
    (hc : ∀ c ∈ ((spacePicture φ T).restrict D).coupons, ∃ p, c.1 p ∉ C)
    (hc' : ∀ c ∈ ((spacePicture φ T').restrict D).coupons, ∃ p, c.1 p ∉ C) :
    (spacePicture φ T').restrict D = (spacePicture φ T).restrict D := by
  suffices key : ∀ {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M},
      (RibbonPicture.ofGraph T'.1).restrict (φ '' C)ᶜ =
        (RibbonPicture.ofGraph T.1).restrict (φ '' C)ᶜ →
      (∀ q ∈ D, q ∈ C → q ∈ strandSet φ T' → q ∈ closure (strandSet φ T' \ C)) →
      (∀ c ∈ ((spacePicture φ T').restrict D).coupons, ∃ p, c.1 p ∉ C) →
      ((spacePicture φ T').restrict D).ribbons ⊆ ((spacePicture φ T).restrict D).ribbons ∧
      ((spacePicture φ T').restrict D).coupons ⊆ ((spacePicture φ T).restrict D).coupons by
    obtain ⟨h1, h2⟩ := key h (fun q hq hqC hq' =>
      strandSet_diff_of_restrict_eq hφ h ▸ hp q hq hqC (Or.inr hq')) hc'
    obtain ⟨h3, h4⟩ := key h.symm (fun q hq hqC hq' => hp q hq hqC (Or.inl hq')) hc
    exact Prod.ext (h1.antisymm h3) (h2.antisymm h4)
  intro T T' h hlim hcl
  refine ⟨fun d hd => ⟨?_, hd.2⟩, fun c hc => ⟨?_, hc.2⟩⟩
  · obtain ⟨hd, hdD⟩ := hd
    by_cases hdC : d.framed.proj ∈ C
    swap
    · exact ((congrArg RibbonPicture.ribbons h).subset
        ⟨hd, fun hm => hdC (hφ.1.injective.mem_set_image.1 hm)⟩).1
    obtain ⟨e, t, ht, r, hr, hd'⟩ := hd
    have hqs : d.framed.proj ∈ strandSet φ T' := mem_iUnion.2 ⟨e, t, ht,
      (congrArg (fun x : RibbonPoint κ I M => x.1.proj) hd').symm⟩
    have hx : T'.1.curve e t = φ d.framed.proj :=
      (congrArg (fun x : RibbonPoint κ I M => x.1.proj) hd').symm
    have hmem : T'.1.curve e t ∈
        closure ((RibbonPicture.ofGraph T'.1).ribbonSet ∩ (φ '' C)ᶜ) := by
      rw [hx]
      refine mem_of_mem_of_subset (mem_image_of_mem φ (hlim _ hdD hdC hqs))
        ((image_closure_subset_closure_image hφ.1.continuous).trans (closure_mono ?_))
      rintro _ ⟨q, ⟨hq, hqC⟩, rfl⟩
      obtain ⟨f, s, hs, hfs⟩ := mem_iUnion.1
        (show φ q ∈ ⋃ e, T'.1.curve e '' T'.1.domain e from hq)
      exact ⟨⟨_, ⟨f, s, hs, 1, one_pos, rfl⟩, hfs⟩, fun hm =>
          hqC (hφ.1.injective.mem_set_image.1 hm)⟩
    obtain ⟨e', t', ht', hb, hcol, c, hc0, hv⟩ := exists_strand_of_mem_closure h e ht hmem
    refine ⟨e', t', ht', r * c, mul_pos hr hc0, hd'.trans ?_⟩
    refine Prod.ext hb.symm (Prod.ext ?_ hcol.symm)
    have hp : T'.1.curve e t = T.1.curve e' t' := (congrArg Bundle.TotalSpace.proj hb).symm
    refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
    show r • (T'.1.velocity e t : E) = (r * c) • (T.1.velocity e' t' : E)
    rw [hv, smul_smul]
  · obtain ⟨p, hp⟩ := hcl c hc
    exact ((congrArg RibbonPicture.coupons h).subset
      ⟨hc.1, p, fun hm => hp (hφ.1.injective.mem_set_image.1 hm)⟩).1

/-- **A neighbouring region keeps its picture.** -/
theorem restrict_spacePicture_eq_of_limits (hφ : IsPositiveEmbedding o φ)
    (h : IsMovedIn φ C T T')
    (hp : ∀ q ∈ D, q ∈ C → q ∈ strandSet φ T ∨ q ∈ strandSet φ T' →
      q ∈ closure (strandSet φ T \ C))
    (hc : ∀ c ∈ ((spacePicture φ T).restrict D).coupons, ∃ p, c.1 p ∉ C)
    (hc' : ∀ c ∈ ((spacePicture φ T').restrict D).coupons, ∃ p, c.1 p ∉ C) :
    (spacePicture φ T').restrict D = (spacePicture φ T).restrict D :=
  restrict_spacePicture_eq_of_restrict_eq hφ h.2 hp hc hc'

end Space

end RibbonSkein.OtherBridge
