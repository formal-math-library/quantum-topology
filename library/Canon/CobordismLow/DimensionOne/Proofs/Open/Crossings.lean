import Canon.CobordismLow.DimensionOne.Proofs.Open.MidTime
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# The crossings of a family of framed bordisms with the centres of its intervals

A family of bordisms in dimension one crosses the centre of each interval transversally in
finitely many points, which move continuously with the parameter: over the simplex they are a
finite covering, so each crossing extends to a continuous section.  The framing gives each crossing
a sign, the direction of the time along the framing, which is constant along these sections.

## Main definitions

* `CobordismLow.DimensionOne.crossings`: the points over the centre of an interval.
* `CobordismLow.DimensionOne.crossingSection`: the section through a crossing.
* `CobordismLow.DimensionOne.isPositive`: whether the time increases along the framing.
-/

open CategoryTheory Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}

/-- Two points of the time space in dimension one are equal if their coordinates are. -/
theorem time_ext {t t' : Fin 1 → ℝ} (h : t 0 = t' 0) : t = t' :=
  funext fun i => by rw [Subsingleton.elim i 0, h]

/-- The points of a family whose time is the centre of the `j`-th interval. -/
def crossings (σ : BordismFamily 1 m k a.len) (j : Fin (k 0 + 1)) : Set (Point 1 a.len) :=
  σ.total ∩ {p | p.1.2 0 = (σ.intervals 0).midTime j p.2}

variable (σ : BordismFamily 1 m k a.len) (j : Fin (k 0 + 1))

/-- The centre of each interval lies in the box. -/
theorem mid_mem_box (s : Canon.TopologicalSimplex a.len) :
    ((fun _ => (σ.intervals 0).midTime j s, s) : (Fin 1 → ℝ) × _) ∈ σ.intervals.box := fun i => by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨h₁, h₂⟩ := (σ.intervals 0).midTime_mem_Ioo j s
  exact ⟨((σ.intervals 0).monotone_lo s (Fin.zero_le j)).trans_lt h₁,
    h₂.trans_le ((σ.intervals 0).monotone_hi s (Fin.le_last j))⟩

/-- The crossings of each centre form a compact set. -/
theorem isCompact_crossings : IsCompact (crossings σ j) := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  set c := fun s : Canon.TopologicalSimplex a.len =>
    (((fun _ => (σ.intervals 0).midTime j s) : Fin 1 → ℝ), s)
  have hc : Continuous c :=
    (continuous_pi fun _ => (σ.intervals 0).continuous_midTime j).prodMk continuous_id
  have he : crossings σ j = σ.total ∩ timeParam ⁻¹' range c := by
    ext p
    refine and_congr_right fun _ => ⟨fun h => ⟨p.2, Prod.ext (time_ext h.symm) rfl⟩, ?_⟩
    rintro ⟨s, hs⟩
    obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hs
    exact (congrFun h₁ 0).symm
  rw [he]
  exact σ.isBordismFamily_total.proper _ (isCompact_range hc)
    (range_subset_iff.2 fun s => mid_mem_box σ j s)

/-- At a crossing the tangent line projects onto the times. -/
theorem surjectsOntoTimes_of_mem_crossings {p : Point 1 a.len} (hp : p ∈ crossings σ j)
    (w : Fin 1 → ℝ) : ∃ v ∈ verticalTangent σ.total p, v.2 = w := by
  have h₂ : p.1.2 0 = (σ.intervals 0).midTime j p.2 := hp.2
  have hm := (σ.intervals 0).midTime_mem_Ioo j p.2
  obtain ⟨v, hv, hvw⟩ :=
    σ.isBordismFamily_total.submersive p hp.1 0 j (h₂ ▸ Ioo_subset_Icc_self hm) w
  exact ⟨v, hv, time_ext (hvw 0 le_rfl)⟩

/-- Near a crossing the points of the family are determined by their times and parameters. -/
theorem exists_isOpen_injOn_timeParam {p : Point 1 a.len} (hp : p ∈ crossings σ j) :
    ∃ W : Set (Point 1 a.len), IsOpen W ∧ p ∈ W ∧ InjOn timeParam (W ∩ σ.total) := by
  obtain ⟨N, hN, hfam⟩ := σ.isBordismFamily_total.exists_chart
  let τ : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))
  obtain ⟨q, rfl⟩ := exists_inclPoint (hN p hp.1)
  obtain ⟨v, hv, hv1⟩ := surjectsOntoTimes_of_mem_crossings σ j hp fun _ => 1
  rw [verticalTangent_inclPoint hN] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have hw1 : τ w = 1 := congrFun hv1 0
  obtain ⟨T, π, O, W, g, hT, -, hπτ, -, hW, hqW, -, -, huniq⟩ :=
    hfam.exists_graph_preserving hp.1 τ ⟨w, hw, hw1 ▸ one_ne_zero⟩
  -- the time is injective on the line `T`
  have hinj : ∀ x y : T, τ x = τ y → x = y := by
    have hs : Function.Surjective (τ.toLinearMap ∘ₗ T.subtype) := fun r =>
      ⟨r • π w, by simp [hπτ, hw1]⟩
    have : FiniteDimensional ℝ T := Module.finite_of_finrank_eq_succ hT
    exact fun x y h => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := τ.toLinearMap ∘ₗ T.subtype) (by simp [hT])).2 hs h
  refine ⟨(fun r => (projLinear 1 N r.1, r.2)) ⁻¹' W,
    hW.preimage (((projLinear 1 N).continuous.comp continuous_fst).prodMk continuous_snd), ?_, ?_⟩
  · change (projLinear 1 N (inclPoint N q).1, (inclPoint N q).2) ∈ W
    rw [inclPoint_eq, projLinear_inclLinear]
    exact hqW
  rintro x ⟨hxW, hx⟩ y ⟨hyW, hy⟩ hxy
  obtain ⟨ht, hs⟩ := Prod.ext_iff.1 hxy
  have ex := inclPoint_projLinear (hN x hx)
  have ey := inclPoint_projLinear (hN y hy)
  have hxS : ((projLinear 1 N x.1, x.2) : _ × _) ∈ inclPoint N ⁻¹' σ.total :=
    mem_preimage.2 (by rw [ex]; exact hx)
  have hyS : ((projLinear 1 N y.1, y.2) : _ × _) ∈ inclPoint N ⁻¹' σ.total :=
    mem_preimage.2 (by rw [ey]; exact hy)
  have hπ : π (projLinear 1 N x.1) = π (projLinear 1 N y.1) := hinj _ _ <| by
    rw [hπτ, hπτ]
    exact congrFun ht 0
  have gx : g (π (projLinear 1 N x.1), x.2) = projLinear 1 N x.1 := (huniq _ hxW hxS).2
  have gy : g (π (projLinear 1 N y.1), y.2) = projLinear 1 N y.1 := (huniq _ hyW hyS).2
  rw [← ex, ← ey, ← gx, ← gy, hπ, show x.2 = y.2 from hs]

/-- The projection of the crossings of a centre to the parameters is a covering map. -/
theorem isCoveringMap_crossings : IsCoveringMap fun p : crossings σ j => p.1.2 := by
  have : CompactSpace (crossings σ j) := isCompact_iff_compactSpace.1 (isCompact_crossings σ j)
  have hcont : Continuous fun p : crossings σ j => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hloc : IsLocalHomeomorph fun p : crossings σ j => p.1.2 := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro p
    obtain ⟨W, hW, hpW, hinj⟩ := exists_isOpen_injOn_timeParam σ j p.2
    refine ⟨Subtype.val ⁻¹' W, (hW.preimage continuous_subtype_val).mem_nhds hpW,
      .of_continuous_injective_isOpenMap (hcont.comp continuous_subtype_val) ?_
        (IsOpenMap.of_nhds_le ?_)⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ (h : x.1.2 = y.1.2)
      refine Subtype.ext (Subtype.ext (hinj ⟨hx, x.2.1⟩ ⟨hy, y.2.1⟩ (Prod.ext (time_ext ?_) h)))
      have hx2 : x.1.1.2 0 = (σ.intervals 0).midTime j x.1.2 := x.2.2
      have hy2 : y.1.1.2 0 = (σ.intervals 0).midTime j y.1.2 := y.2.2
      change x.1.1.2 0 = y.1.1.2 0
      rw [hx2, hy2, h]
    intro x V hV
    rw [mem_map, nhds_subtype_eq_comap, mem_comap] at hV
    obtain ⟨V₁, hV₁, hsub₁⟩ := hV
    rw [nhds_subtype_eq_comap, mem_comap] at hV₁
    obtain ⟨V₀, hV₀, hsub₀⟩ := hV₁
    have himg := σ.isBordismFamily_total.image_timeParam_mem_nhds x.1.2.1
      (surjectsOntoTimes_of_mem_crossings σ j x.1.2)
      (Filter.inter_mem hV₀ (hW.mem_nhds x.2))
    have hc : Continuous fun s : Canon.TopologicalSimplex a.len =>
        (((fun _ => (σ.intervals 0).midTime j s) : Fin 1 → ℝ), s) :=
      (continuous_pi fun _ => (σ.intervals 0).continuous_midTime j).prodMk continuous_id
    have hx0 : timeParam x.1.1 =
        (((fun _ => (σ.intervals 0).midTime j x.1.1.2) : Fin 1 → ℝ), x.1.1.2) :=
      Prod.ext (time_ext x.1.2.2) rfl
    rw [hx0] at himg
    refine mem_of_superset (hc.continuousAt.preimage_mem_nhds himg) ?_
    rintro s ⟨y, ⟨⟨hyV, hyW⟩, hy⟩, hys⟩
    obtain ⟨ht, rfl⟩ := Prod.ext_iff.1 hys
    have hyc : y ∈ crossings σ j := ⟨hy, congrFun ht 0⟩
    exact hsub₁ (a := ⟨⟨y, hyc⟩, hyW⟩) (hsub₀ (a := ⟨y, hyc⟩) hyV)
  exact isCoveringMap_iff_isCoveringMapOn_univ.2
    (IsCoveringMapOn.of_isLocalHomeomorphOn hcont hloc.isLocalHomeomorphOn)

/-- There are finitely many crossings of a centre over each parameter. -/
theorem finite_crossingsAt (s : Canon.TopologicalSimplex a.len) :
    {p : crossings σ j | p.1.2 = s}.Finite := by
  have : CompactSpace (crossings σ j) := isCompact_iff_compactSpace.1 (isCompact_crossings σ j)
  exact ((isClosed_singleton.preimage
      (continuous_snd.comp continuous_subtype_val)).isCompact).finite
    (isDiscrete_iff_discreteTopology.2 (isCoveringMap_crossings σ j s).discreteTopology_fiber)

/-- Over a simplex each crossing lies on exactly one continuous section of the crossings. -/
theorem existsUnique_section (p : crossings σ j) :
    ∃! F : C(Canon.TopologicalSimplex a.len, crossings σ j),
      F p.1.2 = p ∧ ∀ s, (F s).1.2 = s := by
  have : Nonempty (Canon.TopologicalSimplex a.len) := ⟨p.1.2⟩
  have : ContractibleSpace (Canon.TopologicalSimplex a.len) :=
    (convex_stdSimplex ℝ (Fin (a.len + 1))).contractibleSpace ⟨_, p.1.2.2⟩
  have : LocallyPathConnectedSpace (Canon.TopologicalSimplex a.len) :=
    (convex_stdSimplex ℝ (Fin (a.len + 1))).locallyPathConnectedSpace
  obtain ⟨F, ⟨h₁, h₂⟩, hu⟩ :=
    (isCoveringMap_crossings σ j).existsUnique_continuousMap_lifts (.id _) p.1.2 p rfl
  exact ⟨F, ⟨h₁, fun s => congrFun h₂ s⟩, fun G hG => hu G ⟨hG.1, funext hG.2⟩⟩

/-- The section through a crossing. -/
noncomputable def crossingSection (p : crossings σ j) :
    C(Canon.TopologicalSimplex a.len, crossings σ j) :=
  Classical.choose (existsUnique_section σ j p).exists

/-- The section through a crossing passes through it. -/
theorem crossingSection_self (p : crossings σ j) : crossingSection σ j p p.1.2 = p :=
  (Classical.choose_spec (existsUnique_section σ j p).exists).1

/-- The section through a crossing lies over the parameters. -/
theorem crossingSection_param (p : crossings σ j) (s : Canon.TopologicalSimplex a.len) :
    (crossingSection σ j p s).1.2 = s :=
  (Classical.choose_spec (existsUnique_section σ j p).exists).2 s

/-- A section is the section through each of its values. -/
theorem crossingSection_eq (F : C(Canon.TopologicalSimplex a.len, crossings σ j))
    (hF : ∀ s, (F s).1.2 = s) (s : Canon.TopologicalSimplex a.len) :
    crossingSection σ j (F s) = F :=
  (existsUnique_section σ j (F s)).unique
    ⟨crossingSection_self σ j _, crossingSection_param σ j _⟩ ⟨by rw [hF], hF⟩

section Sign

variable {T : Set (Point 1 a.len)}

open scoped Classical in
/-- Whether the time increases along the framing at a point. -/
noncomputable def isPositive (φ : Framing T) (p : T) : Bool :=
  decide (0 < (φ.vec p 0).2 0)

/-- Where the tangent line projects onto the times, the time changes along the framing. -/
theorem timeComp_ne_zero (φ : Framing T) (p : T)
    (h : ∀ w, ∃ v ∈ verticalTangent T p.1, v.2 = w) : (φ.vec p 0).2 0 ≠ 0 := by
  obtain ⟨v, hv, hvw⟩ := h fun _ => 1
  rw [← φ.span_eq, show range (φ.vec p) = {φ.vec p 0} by simp [Set.range_unique],
    Submodule.mem_span_singleton] at hv
  obtain ⟨r, rfl⟩ := hv
  intro h0
  have := congrFun hvw 0
  simp [h0] at this

variable (φ : Framing σ.total)

/-- The sign is constant along a section of crossings. -/
theorem isPositive_section (F : C(Canon.TopologicalSimplex a.len, crossings σ j))
    (s t : Canon.TopologicalSimplex a.len) :
    isPositive φ ⟨(F s).1, (F s).2.1⟩ = isPositive φ ⟨(F t).1, (F t).2.1⟩ := by
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  set f := fun u : Canon.TopologicalSimplex a.len => (φ.vec ⟨(F u).1, (F u).2.1⟩ 0).2 0
  have hf : Continuous f :=
    (continuous_apply 0).comp (continuous_snd.comp ((continuous_apply 0).comp
      (φ.continuous_vec.comp ((continuous_subtype_val.comp F.continuous).subtype_mk _))))
  have h0 : ∀ u, f u ≠ 0 := fun u =>
    timeComp_ne_zero φ ⟨(F u).1, (F u).2.1⟩ (surjectsOntoTimes_of_mem_crossings σ j (F u).2)
  have key : ∀ u v, 0 < f u → 0 < f v := fun u v hu => by
    by_contra hv
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hf (c := (0 : ℝ)) ⟨v, not_lt.1 hv⟩
      ⟨u, hu.le⟩
    exact h0 w hw
  simp only [isPositive, decide_eq_decide]
  exact ⟨key s t, key t s⟩

end Sign

end CobordismLow.DimensionOne
