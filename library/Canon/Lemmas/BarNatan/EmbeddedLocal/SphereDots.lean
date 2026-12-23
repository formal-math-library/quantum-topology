/-
Spheres on surfaces with dots.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Balloon
import Canon.Lemmas.BarNatan.EmbeddedLocal.DotRelations
import Canon.Lemmas.BarNatan.EmbeddedLocal.FourTubeWindow
import Canon.Lemmas.BarNatan.EmbeddedLocal.Prolong
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherNotions.AnnularCobordism.SphereWindow
import Canon.Lemmas.Topology.PathAvoidBall

/-!
# Spheres on surfaces with dots

The class of a surface with dots is zero if there is a small sphere without dots: the dots are
replaced along lines that stay away from the sphere.  A small sphere with one dot may be left out,
since a suitable tube from the sphere to another sheet is the sum of a dot on the sphere and one on
the sheet.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isDotLine_disjoint`: a dot outside a compact set that does not
  disconnect has a line outside this set.
* `RefinedNotions.EmbeddedLocal.dotCls_eq_zero_of_sphere`: a sphere without dots.
* `RefinedNotions.EmbeddedLocal.dotCls_eq_of_dottedSphere`: a sphere with one dot.
-/

open Set Function Topology Manifold FurtherNotions.AnnularCobordism
open Metric hiding sphere
open ComparisonTheorems.WehrliEmbedded (exists_planeWindow)
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U U' P K : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} {b p x : ℂ × ℝ}

theorem one_lt_rank_space : 1 < Module.rank ℝ (ℂ × ℝ) := by
  simp [← Module.finrank_eq_rank]

/-- A connected open set stays connected without a ball. -/
theorem isPreconnected_sdiff_ball (hc : IsPreconnected Ω) (he : IsWindow Ω e) :
    IsPreconnected (Ω \ e '' closedBall 0 2) := by
  have hce := he.contDiff.continuous
  have h1 : IsPreconnected (Ω \ ⋃ _ : Unit, e '' closedBall 0 2) := by
    refine hc.sdiff_iUnion_of_shell (N := fun _ => range e) ?_
      (fun _ => he.isOpenEmbedding.isOpen_range) (fun _ => image_subset_range _ _)
      (fun _ => he.range_subset) (fun i j hij => (hij rfl).elim) fun _ => ?_
    · rw [iUnion_const]
      exact ((isCompact_closedBall 0 2).image hce).isClosed
    · rw [← image_univ, ← image_sdiff he.injective, ← compl_eq_univ_sdiff]
      exact (isPathConnected_compl_closedBall one_lt_rank_space
        zero_le_two).isConnected.isPreconnected.image e hce.continuousOn
  rwa [iUnion_const] at h1

/-- Inside the open set `Ω`, a component that leaves `Ω` is not covered by a compact part of `Ω`. -/
theorem exists_mem_connectedComponentIn_notMem (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hb : b ∉ Ω) (hx : x ∈ connectedComponentIn U b) (hxΩ : x ∈ Ω) :
    ∃ y ∈ connectedComponentIn U b, y ∈ Ω \ K := by
  have hbU : b ∈ U := by
    by_contra h
    rwa [connectedComponentIn_eq_empty h] at hx
  exact isPreconnected_connectedComponentIn Ω Kᶜ hΩ hK.isClosed.isOpen_compl
    (fun y _ => or_iff_not_imp_right.2 fun h => hKΩ (not_not.1 h)) ⟨x, hx, hxΩ⟩
    ⟨b, mem_connectedComponentIn hbU, fun h => hb (hKΩ h)⟩

variable {V : Type*} [AddCommGroup V] {L : TubeTheory Ω V} {n : ℕ}

/-- A dot outside a compact set that does not disconnect has a line outside this set. -/
theorem exists_isDotLine_disjoint (hL : HasLines L b) (hb : b ∉ Ω) (h : IsDotted L U P n)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hc : IsPreconnected (Ω \ K)) (hp : p ∈ P) (hpK : p ∉ K) :
    ∃ m f, IsDotLine Ω b U P m f ∧ f (lastPoint m) = p ∧ Disjoint (range f) K := by
  have hPf : (P \ {p}).Finite := h.finite.sdiff
  -- the rest of the open set
  set O := (Ω \ K) \ (P \ {p})
  have hO : IsOpen O := (L.isOpen.sdiff hK.isClosed).sdiff hPf.isClosed
  have hOc : IsPreconnected O := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ × ℝ))
    one_lt_rank_space (L.isOpen.sdiff hK.isClosed) hc
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hPf
  have hOΩ : O ⊆ Ω := sdiff_subset.trans sdiff_subset
  have hpO : p ∈ O := ⟨⟨(h.subset hp).2, hpK⟩, fun h => h.2 rfl⟩
  have hs : ∀ q ∈ U ∩ O, IsSurfaceAt U q := fun q hq =>
    L.isSurfaceAt h.isSurface q ⟨hq.1, hOΩ hq.2⟩
  -- a point of the component of `b`
  obtain ⟨k, f₀, hf₀, -, -⟩ := hL h.isSurface (h.subset hp) isClosed_empty
    (isThin_of_finite finite_empty) (notMem_empty p)
  obtain ⟨y, hyb, hyΩ, hyK⟩ := exists_mem_connectedComponentIn_notMem L.isOpen
    (hK.union hPf.isCompact) (union_subset hKΩ fun q hq => (h.subset hq.1).2) hb hf₀.base_mem
    (hf₀.isWindow.range_subset (mem_range_self _))
  have hyU : y ∈ U ∩ O := ⟨connectedComponentIn_subset _ _ hyb, ⟨hyΩ, fun h => hyK (Or.inl h)⟩,
    fun h => hyK (Or.inr h)⟩
  -- a window about the dot
  have hpU := (h.subset hp).1
  obtain ⟨e, he, he0, heU⟩ := exists_planeWindow (hs p ⟨hpU, hpO⟩) hpU hO hpO
  have hg : IsWindow O (e ∘ toPlane 0) := (isWindow_toPlane 0).comp he.contDiff he.injective
    he.bijective_fderiv fun q _ => he.range_subset (mem_range_self q)
  have hgU : (e ∘ toPlane 0) ⁻¹' U = planes 1 := by
    ext q
    rw [mem_preimage, comp_apply, heU, planes, mem_ofPred_eq]
    simp [toPlane, sub_eq_zero]
  obtain ⟨j, δ, f, hδ, hf, hj, hfU, hf1, hfg⟩ :=
    exists_longerWindow hO hOc (L.isClosed h.isSurface) hs hg le_rfl hgU hyU
  have hfp : f (lastPoint j) = p := by
    have h1 : f (1 + j, 0) = e (toPlane 0 (1, 0)) := by simpa using hfg (1, 0) (by simp) (by simp)
    have h2 : toPlane 0 (1, 0) = 0 := by simp [toPlane, Prod.ext_iff, Complex.ext_iff]
    rw [lastPoint, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, add_comm, h1, h2,
      he0]
  refine ⟨j, f, ⟨⟨{ hf with range_subset := hf.range_subset.trans hOΩ }, hfU, ?_⟩, ?_⟩, hfp, ?_⟩
  · rw [connectedComponentIn_eq hyb]
    exact connectedComponentIn_mono _ inter_subset_left hf1
  · refine Subset.antisymm (fun q hq => ?_) ?_
    · by_contra hne
      exact (hf.range_subset (mem_range_self q)).2
        ⟨hq, fun h => hne (hf.injective (h.trans hfp.symm))⟩
    · rintro _ rfl
      rwa [mem_preimage, hfp]
  · exact disjoint_left.2 fun q hq => (hf.range_subset hq).1.2

/-- The part of the window inside the ball of radius `2` sees the sphere. -/
theorem exists_smallSphereWindow (he : IsWindow Ω e) (hU : e ⁻¹' U = sphere) :
    ∃ e', IsWindow Ω e' ∧ range e' ⊆ e '' closedBall 0 2 ∧ e' ⁻¹' U = sphere := by
  obtain ⟨w, hw, hwi, hwd, hwR, hwr⟩ := FurtherNotions.exists_embedding_ball (0 : ℂ) one_pos one_lt_two
  obtain ⟨v, hv, hvi, hvd, hvR, hvr⟩ := FurtherNotions.exists_embedding_ball (0 : ℝ) one_pos one_lt_two
  set κ : ℂ × ℝ → ℂ × ℝ := Prod.map w v
  have hκi : Injective κ := hwi.prodMap hvi
  have hκ : IsWindow univ κ := by
    refine ⟨(hw.comp contDiff_fst).prodMk (hv.comp contDiff_snd), hκi, fun q => ?_, subset_univ _⟩
    rw [((hw.differentiable (by simp) q.1).hasFDerivAt.prodMap q
      (hv.differentiable (by simp) q.2).hasFDerivAt).fderiv]
    exact (hwd _).prodMap (hvd _)
  have h1 : ∀ q ∈ sphere, κ q = q := fun q hq => by
    have h2 := mem_closedBall_zero_iff.1 (unitSphere_subset_closedBall hq)
    exact Prod.ext (hwr _ (mem_closedBall_zero_iff.2 ((norm_fst_le q).trans h2)))
      (hvr _ (mem_closedBall_zero_iff.2 ((norm_snd_le q).trans h2)))
  refine ⟨e ∘ κ, hκ.comp he.contDiff he.injective he.bijective_fderiv fun q _ =>
    he.range_subset (mem_range_self q), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    refine mem_image_of_mem e (mem_closedBall_zero_iff.2 (max_le ?_ ?_))
    · exact (mem_ball_zero_iff.1 (hwR (mem_range_self q.1))).le
    · exact (mem_ball_zero_iff.1 (hvR (mem_range_self q.2))).le
  · rw [preimage_comp, hU]
    ext q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := hκi (h1 _ h)
      rwa [← h2]
    · rwa [mem_preimage, h1 q h]

/-- **A sphere without dots.**  The class of a surface with dots is zero if it has a small sphere
without dots. -/
theorem dotCls_eq_zero_of_sphere (hL : HasLines L b) (hD : HasDot L b) (hb : b ∉ Ω)
    (hc : IsPreconnected Ω) (h : IsDotted L U P n) (he : IsWindow Ω e) (hU : e ⁻¹' U = sphere)
    (hP : e ⁻¹' P = ∅) : dotCls L b n U P = 0 := by
  induction n generalizing U P e with
  | zero => exact L.cls_eq_zero_of_sphere h.isSurface he hU
  | succ n ih =>
    obtain ⟨p, hp⟩ : P.Nonempty := nonempty_of_ncard_ne_zero (by rw [h.ncard_eq]; omega)
    have hPe : ∀ p ∈ P, p ∉ range e := by
      rintro _ hp ⟨q, rfl⟩
      exact (hP.subset hp : q ∈ (∅ : Set (ℂ × ℝ)))
    obtain ⟨m, f, hf, -, hfe⟩ := exists_isDotLine_disjoint hL hb h
      ((isCompact_closedBall 0 2).image he.contDiff.continuous)
      ((image_subset_range _ _).trans he.range_subset) (isPreconnected_sdiff_ball hc he) hp
      fun h => hPe p hp (image_subset_range _ _ h)
    obtain ⟨e', he', hr, hU'⟩ := exists_smallSphereWindow he hU
    rw [(isInvariant_and_isExpanded hL hD hb n).2 h hf, ← map_zero (expand f U m)]
    refine expand_congr fun M hM => ih (h.implant hf hM) he' ?_ ?_
    · rw [preimage_implant_of_disjoint (hfe.mono_right hr).symm, hU']
    · refine eq_empty_of_forall_notMem fun q hq => hPe _ hq.1 ?_
      exact image_subset_range _ _ (hr (mem_range_self q))

/-- The class does not change under isotopies away from the dots. -/
theorem dotCls_eq_of_isotopicIn (hn : IsInvariant L b n) (h : IsDotted L U P n)
    (hU' : L.IsSurface U') (hUU' : IsotopicIn (Ω \ P) U U') :
    dotCls L b n U P = dotCls L b n U' P := by
  obtain ⟨Θ, hΘ, hΘU⟩ := hUU'
  refine hn h hU' (hΘ.mono sdiff_subset) hΘU fun y => ?_
  by_cases hy : y ∈ Ω \ P
  · exact iff_of_false ((hΘ.mem_iff 1 y).2 hy).2 hy.2
  · rw [hΘ.eq_of_notMem 1 hy]

/-- **A sphere with one dot** may be left out. -/
theorem dotCls_eq_of_dottedSphere {η : V →+ V} (hη : HasTube L b η) (hL : HasLines L b)
    (hD : HasDot L b) (hb : b ∉ Ω) (hc : IsPreconnected Ω) (h : IsDotted L U P (n + 1))
    (he : IsWindow Ω e) (hU : e ⁻¹' U = sphere) (hP : e ⁻¹' P = {p}) :
    dotCls L b (n + 1) U P = dotCls L b n (U \ range e) (P \ range e) := by
  have hpP : e p ∈ P := hP.symm.subset rfl
  have hPe : insert (e p) (P \ range e) = P := by
    refine Subset.antisymm (insert_subset hpP sdiff_subset) fun x hx => ?_
    by_cases hxe : x ∈ range e
    · obtain ⟨q, rfl⟩ := hxe
      exact Or.inl (congrArg e (hP.subset hx))
    · exact Or.inr ⟨hx, hxe⟩
  set P' := P \ range e
  have hP' : e ⁻¹' P' = ∅ := eq_empty_of_forall_notMem fun q hq => hq.2 (mem_range_self q)
  have hpP' : e p ∉ P' := fun h => h.2 (mem_range_self p)
  rw [← hPe] at h
  have hdot : IsDotted L U P' n := h.of_insert hpP'
  have hO : IsOpen (Ω \ P') := L.isOpen.sdiff hdot.finite.isClosed
  have hOc : IsPreconnected (Ω \ P') := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ × ℝ))
    one_lt_rank_space L.isOpen hc (fun _ _ => BoundarylessManifold.isInteriorPoint) hdot.finite
  have heO : IsWindow (Ω \ P') e := { he with
    range_subset := subset_sdiff.2 ⟨he.range_subset, disjoint_sdiff_right⟩ }
  -- the sphere is not everything
  obtain ⟨k, f, hf, -, -⟩ := hL h.isSurface (h.subset (mem_insert _ _)) isClosed_empty
    (isThin_of_finite finite_empty) (notMem_empty _)
  obtain ⟨y, hyb, hyΩ, hyK⟩ := exists_mem_connectedComponentIn_notMem L.isOpen
    (((isCompact_closedBall 0 1).image he.contDiff.continuous).union hdot.finite.isCompact)
    (union_subset ((image_subset_range _ _).trans he.range_subset) fun q hq => (hdot.subset hq).2)
    hb hf.base_mem (hf.isWindow.range_subset (mem_range_self _))
  have hyU : y ∈ U := connectedComponentIn_subset _ _ hyb
  have hye : y ∉ range e := by
    rintro ⟨q, rfl⟩
    exact hyK (Or.inl (mem_image_of_mem e (unitSphere_subset_closedBall (hU.subset hyU))))
  -- a tube from the sphere to another sheet
  obtain ⟨g, hg, hgU, hg1, hg2, hgt⟩ := exists_balloon hO hOc (L.isClosed h.isSurface)
    (fun q hq => L.isSurfaceAt h.isSurface q ⟨hq.1, hq.2.1⟩) heO hU
    ⟨y, ⟨hyU, hye⟩, hyΩ, fun h => hyK (Or.inr h)⟩
  have hgΩ : IsWindow Ω g := { hg with range_subset := hg.range_subset.trans sdiff_subset }
  have hgP : Disjoint P' (range g) := disjoint_right.2 fun _ hq => (hg.range_subset hq).2
  have hdots : ∀ q ∈ planes 2, IsDotted L U (insert (g q) P') (n + 1) := fun q hq =>
    hdot.insert ⟨hgU.superset hq, hgΩ.range_subset ⟨q, rfl⟩⟩ (disjoint_right.1 hgP ⟨q, rfl⟩)
  have h2 : lastPoint 1 = (2, 0) := by norm_num [lastPoint]
  have h3 : L.IsSurface (U \ range e) := by
    have h3 := L.isSurface_implant h.isSurface he isClosed_empty (fun _ => False.elim)
      (isCompact_closedBall 0 1) fun q hq => iff_of_false (notMem_empty q) fun h =>
        hq (unitSphere_subset_closedBall (hU.subset h))
    rwa [implant, image_empty, union_empty] at h3
  have h4 : e ⁻¹' insert (g (1, 0)) P' = ∅ := by
    rw [preimage_insert_of_notMem hg1.2, hP']
  have h1 := dotCls_tube_add hη hL hD hb hdot hgΩ hgU hgP
  rw [h2, dotCls_eq_zero_of_sphere hL hD hb hc hdot he hU hP', map_zero, add_zero,
    dotCls_eq_zero_of_sphere hL hD hb hc (hdots _ ⟨0, by simp⟩) he hU h4, zero_add,
    dotCls_eq_of_isotopicIn (isInvariant_and_isExpanded hL hD hb n).1 (hdot.implant_of_disjoint hgΩ
      hgU hgP (Or.inl ⟨0, one_pos, rfl⟩)) h3 (tubedPlanes_two_zero ▸ hgt)] at h1
  rw [← hPe, h1]
  refine dotCls_insert_eq hL hD hb h (hdots _ ⟨1, by norm_num⟩) hpP'
    (disjoint_right.1 hgP ⟨_, rfl⟩) ?_
  exact (isConnected_sphere.isPreconnected.image e he.contDiff.continuous.continuousOn
    ).subset_connectedComponentIn (mem_image_of_mem e (hU.subset (h.subset (mem_insert _ _)).1))
      (image_subset_iff.2 hU.superset) hg2

end RefinedNotions.EmbeddedLocal
