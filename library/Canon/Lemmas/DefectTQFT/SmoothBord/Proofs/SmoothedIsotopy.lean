import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.C1Isotopy
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Existence

/-!
# Smoothed barycentric coordinates along isotopies of triangulations

An isotopy of class `C¹` carries a triangulation through `C¹` triangulations.  Smoothed coordinates
of one of these are smoothed coordinates of all that are near it.  As they exist for each of them,
any two, for two times, are joined by a finite chain in which neighbours are smoothed coordinates of
one triangulation.

## Main results

* `TriangulationB.IsC1Isotopy.eventually_isSmoothed`: smoothed coordinates of nearby triangulations.
* `TriangulationB.IsC1Isotopy.reflTransGen`: the chain.
-/

open Set Filter Topology AbstractSimplicialComplex Canon
open DefectTQFT (coordinates)
open FieldTheoryResults.Orbifold (continuous_coordinates)
open scoped Manifold ContDiff

/-- A point of a closed simplex moves inside it when only its positive coordinates change, and their
sum does not. -/
theorem AbstractSimplicialComplex.eventually_add_smul_mem_closedFace {ι : Type*} [Fintype ι]
    {s : Finset ι} {y c : ι → ℝ} (hy : y ∈ closedFace s) (hc : ∑ v, c v = 0)
    (hcy : ∀ v, c v ≠ 0 → 0 < y v) : ∀ᶠ a : ℝ in 𝓝 0, y + a • c ∈ closedFace s := by
  have h (v) : ∀ᶠ a in 𝓝 (0 : ℝ), 0 ≤ y v + (a • c) v := by
    by_cases hv : c v = 0
    · simp [hv, hy.1.1 v]
    · exact ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_const_lt
        (hcy v hv)).mono fun a ha => le_of_lt ha
  filter_upwards [eventually_all.2 h] with a ha
  refine ⟨⟨ha, by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy.1.2, hc]⟩, fun v hv => ?_⟩
  have : c v = 0 := by
    by_contra h
    exact (hcy v h).ne' (hy.2 v hv)
  simp [this, hy.2 v hv]

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : TriangulationB M} {P : unitInterval → M ≃ₜ M} {ε : ℝ}

/-- A function of class `C¹` is differentiable along the simplices, uniformly in the time. -/
theorem IsC1Isotopy.exists_uniformStrictWithin [IsManifold I 1 M] (hP : T.IsC1Isotopy I P)
    {k : M → F} (hk : ContMDiff I 𝓘(ℝ, F) 1 k) {h : (Fin T.numVertices → ℝ) → M}
    (hh : ∀ y : T.complex.stdRealization, h y = T.toHomeomorph y)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (t : unitInterval)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s) :
    ∃ A : (Fin T.numVertices → ℝ) →L[ℝ] F,
      UniformStrictWithin (fun t z => k (P t (h z))) A (closedFace s) t y := by
  have hsR {z} (hz : z ∈ closedFace s) : z ∈ T.complex.stdRealization := mem_iUnion₂.2 ⟨s, hs, hz⟩
  have hhc : ContinuousWithinAt h (closedFace s) y := by
    refine (continuousOn_iff_continuous_domRestrict.2 ?_) y hy
    exact (T.toHomeomorph.continuous.comp (continuous_subtype_val.subtype_mk fun z =>
      hsR z.2)).congr fun z => (hh ⟨z.1, hsR z.2⟩).symm
  have hc : Tendsto (fun q : unitInterval × (Fin T.numVertices → ℝ) => P q.1 (h q.2))
      (𝓝 t ×ˢ 𝓝[closedFace s] y) (𝓝 (P t (h y))) :=
    (hP.continuous.tendsto (t, h y)).comp (tendsto_fst.prodMk_nhds (hhc.tendsto.comp tendsto_snd))
  rcases I.isInteriorPoint_or_isBoundaryPoint (P t (h y)) with hx | hx
  · set φ := extChartAt I (P t (h y))
    obtain ⟨A, hA⟩ := hP.strict s hs h (fun y _ => hh y) (P t (h y)) t y hy
      ⟨mem_extChartAt_source _, hx⟩
    have hk' : ContDiffAt ℝ 1 (k ∘ φ.symm) (φ (P t (h y))) :=
      (hk.comp_contMDiffOn (contMDiffOn_extChartAt_symm _)).contDiffOn.contDiffAt
        (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hx))
    refine ⟨_, (hA.comp_strict ((continuousAt_extChartAt (I := I) (P t (h y))).tendsto.comp hc)
      (hk'.hasStrictFDerivAt one_ne_zero)).congr ?_⟩
    filter_upwards [hc.eventually (extChartAt_source_mem_nhds (I := I) (P t (h y)))] with q hq
    exact congrArg k (φ.left_inv hq).symm
  · obtain ⟨U, hU, hUI, hPU⟩ := hP.exists_isOpen
    have hxy : P t (h y) = h y := (P t).injective (hPU t _ (hUI hx))
    obtain ⟨g, hg, hgC, -⟩ := (hP.isOfClass 0).2 s hs
    have hgh {z} (hz : z ∈ closedFace s) : g z = h z :=
      (hg ⟨z, hsR hz⟩ hz).trans ((hP.zero_apply _).trans (hh ⟨z, hsR hz⟩).symm)
    obtain ⟨A, hA, -⟩ := StrictWithin.of_contDiffWithinAt (convex_closedFace s) hy
      (hk.comp_contMDiffOn hgC y hy).contDiffWithinAt
    refine ⟨A, (UniformStrictWithin.of_strictWithin (hA.congr_of_eqOn self_mem_nhdsWithin
      fun z hz => congrArg k (hgh hz).symm)).congr ?_⟩
    filter_upwards [tendsto_snd.eventually (hhc.eventually_mem (hU.mem_nhds (hxy ▸ hUI hx)))]
      with q hq
    exact congrArg k (hPU _ _ hq)

/-- **Smoothed coordinates of nearby triangulations.** -/
theorem IsC1Isotopy.eventually_isSmoothed [IsManifold I 1 M] (hP : T.IsC1Isotopy I P) (hε : 0 < ε)
    {t₀ : unitInterval} {l : M → Fin T.numVertices → ℝ}
    (hl : (T.mapHomeomorph (P t₀)).IsSmoothed I ε l) :
    ∀ᶠ t in 𝓝 t₀, (T.mapHomeomorph (P t)).IsSmoothed I ε l := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact .of_forall fun t => ⟨hl.contMDiff, fun x => (hM.false x).elim⟩
  have := T.compactSpace
  let h : (Fin T.numVertices → ℝ) → M :=
    Function.extend Subtype.val T.toHomeomorph fun _ => Classical.arbitrary M
  have hh (y : T.complex.stdRealization) : h y = T.toHomeomorph y :=
    Subtype.val_injective.extend_apply _ _ y
  have hc (t) (x : M) : coordinates (T.mapHomeomorph (P t)) (P t x) = coordinates T x :=
    congrArg (fun x => (T.toHomeomorph.symm x).1) ((P t).symm_apply_apply x)
  have hx {t : unitInterval} {x : M} {y : Fin T.numVertices → ℝ}
      (hxy : coordinates (T.mapHomeomorph (P t)) x = y) : P t (h y) = x := by
    obtain ⟨x, rfl⟩ := (P t).surjective x
    rw [← hxy, hc, coordinates, hh, T.toHomeomorph.apply_symm_apply]
  -- the directions of norm one at the points of a closed simplex
  let C (s : Finset (Fin T.numVertices)) :
      Set ((Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ)) :=
    {q | q.1 ∈ closedFace s ∧ ‖q.2‖ = 1 ∧ ∑ v, q.2 v = 0 ∧ ∀ v, q.2 v = 0 ∨ ε ≤ q.1 v}
  have hC (s : Finset (Fin T.numVertices)) : IsCompact (C s) := by
    have h0 : IsCompact (closedFace s : Set (Fin T.numVertices → ℝ)) :=
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedFace s) fun y hy => hy.1
    have h1 : IsClosed {q : (Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ) |
        ∀ v, q.2 v = 0 ∨ ε ≤ q.1 v} := by
      simp only [ofPred_forall, ofPred_or]
      exact isClosed_iInter fun v => (isClosed_eq (by fun_prop) continuous_const).union
        (isClosed_le continuous_const (by fun_prop))
    exact (h0.prod (isCompact_sphere (0 : Fin T.numVertices → ℝ) 1)).of_isClosed_subset
      (((isClosed_closedFace s).preimage continuous_fst).inter
        ((isClosed_eq (by fun_prop) continuous_const).inter
          ((isClosed_eq (by fun_prop) continuous_const).inter h1)))
      fun q hq => ⟨hq.1, mem_sphere_zero_iff_norm.2 hq.2.1⟩
  let Q (t : unitInterval) (q : (Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ)) (x : M)
      (γ : ℝ → M) : Prop := coordinates (T.mapHomeomorph (P t)) x = q.1 ∧
    ∀ᶠ a in 𝓝 0, coordinates (T.mapHomeomorph (P t)) (γ a) = q.1 + a • q.2
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ (univ : Set M), ‖l (P t x) - coordinates T x‖ < ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t x => ‖l (P t x) - coordinates T x‖ < ε) fun x _ => ?_
    have : Continuous fun z : unitInterval × M => ‖l (P z.1 z.2) - coordinates T z.2‖ :=
      ((hl.contMDiff.continuous.comp hP.continuous).sub
        ((continuous_coordinates (T := T)).comp continuous_snd)).norm
    refine this.continuousAt.eventually_lt_const ?_
    simpa only [hc] using (hl.isSmoothedAt (P t₀ x)).norm_sub_lt
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ s, s ∈ T.faces → ∀ q ∈ C s, q ∈ C s → ∀ x γ, Q t q x γ →
      0 < deriv (fun a => ∑ v, q.2 v * l (γ a) v) 0 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ T.faces
    swap
    · exact Eventually.of_forall fun p h => absurd h hs
    refine ((hC s).eventually_forall_of_forall_eventually (P := fun t q => q ∈ C s →
      ∀ x γ, Q t q x γ → 0 < deriv (fun a => ∑ v, q.2 v * l (γ a) v) 0)
        fun q₀ hq₀ => ?_).mono fun p hp _ => hp
    obtain ⟨y₀, c₀⟩ := q₀
    obtain ⟨A, hA⟩ := hP.exists_uniformStrictWithin (hl.contMDiff.of_le (by simp)) hh hs t₀ hq₀.1
    -- the derivatives near `y₀`
    have hd {η : ℝ} (hη : 0 < η) :
        ∀ᶠ z : unitInterval × (Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ) in
          𝓝 (t₀, y₀, c₀), z.2 ∈ C s → ∀ x γ, Q z.1 z.2 x γ →
            ∃ d, HasDerivAt (fun a => l (γ a)) d 0 ∧ ‖d - A z.2.2‖ ≤ η := by
      obtain ⟨V, hV, W', hW', hVW⟩ := mem_prod_iff.1 (Asymptotics.isLittleO_iff.1 hA hη)
      obtain ⟨W, hW, hWW⟩ := mem_prod_self_iff.1 hW'
      obtain ⟨O, hO, hyO, hOW⟩ := mem_nhdsWithin.1 hW
      filter_upwards [prod_mem_nhds hV (prod_mem_nhds (hO.mem_nhds hyO) univ_mem)]
        with ⟨t, y, c⟩ ⟨ht, hy, _⟩ hyc x γ ⟨hxy, hγ⟩
      obtain ⟨L, hL⟩ := (hP.isOfClass t).exists_forall_eventually_norm_sub_le
        ((hl.contMDiff.of_le (by simp)).contMDiffAt (x := x))
      have hcy (v) (hv : c v ≠ 0) : 0 < y v := hε.trans_le ((hyc.2.2.2 v).resolve_left hv)
      have hγ' : ∀ᶠ a in 𝓝 (0 : ℝ), coordinates (T.mapHomeomorph (P t)) (γ a) =
          coordinates (T.mapHomeomorph (P t)) x + a • c := by simpa only [hxy] using hγ
      have hd := hasDerivAt_of_forall_eventually hL (fun v hv => by
        by_contra h
        rw [hxy] at hv
        exact (hcy v h).ne' hv) hγ'
      refine ⟨L c, hd, ?_⟩
      have h3 := norm_sub_le_of_eventually (w := A c) hη.le hγ' hd ?_
      · rwa [hyc.2.1, mul_one] at h3
      have h4 : ∀ᶠ a : ℝ in 𝓝 0, y + a • c ∈ O :=
        (Continuous.tendsto' (by fun_prop) 0 y (by simp)).eventually (hO.mem_nhds hy)
      filter_upwards [hγ, h4, eventually_add_smul_mem_closedFace hyc.1 hyc.2.2.1 hcy]
        with a h5 h6 h7
      have h8 := hVW (mk_mem_prod ht (hWW (mk_mem_prod (hOW ⟨h6, h7⟩) (hOW ⟨hy, hyc.1⟩))))
      simpa [hx h5, hx hxy] using h8
    have hpos : 0 < ∑ v, c₀ v * A c₀ v := by
      have hxy : coordinates (T.mapHomeomorph (P t₀)) (P t₀ (h y₀)) = y₀ := by
        rw [hc, hh ⟨y₀, mem_iUnion₂.2 ⟨s, hs, hq₀.1⟩⟩]
        exact congrArg Subtype.val (T.toHomeomorph.symm_apply_apply _)
      have hcy (v) (hv : c₀ v ≠ 0) : ε ≤ y₀ v := (hq₀.2.2.2 v).resolve_left hv
      obtain ⟨γ, hγ⟩ := exists_curve (T := T.mapHomeomorph (P t₀)) (x := P t₀ (h y₀)) (c := c₀)
        (fun v hv => by
          by_contra h
          rw [hxy] at hv
          exact (hε.trans_le (hcy v h)).ne' hv) hq₀.2.2.1
      have h3 := (hl.isSmoothedAt (P t₀ (h y₀))).deriv_pos c₀ (by
        rintro rfl
        exact zero_ne_one (norm_zero.symm.trans hq₀.2.1)) hq₀.2.2.1 (by rwa [hxy]) γ hγ
      rw [hxy] at hγ
      obtain ⟨d, hd₀, -⟩ := (hd one_pos).self_of_nhds hq₀ _ γ ⟨hxy, hγ⟩
      have h4 : d = A c₀ := eq_of_forall_dist_le fun η hη => by
        obtain ⟨d', hd', h⟩ := (hd hη).self_of_nhds hq₀ _ γ ⟨hxy, hγ⟩
        rwa [hd₀.unique hd', dist_eq_norm]
      rwa [(hasDerivAt_sum_mul hd₀).deriv, h4] at h3
    set κ := ∑ v, c₀ v * A c₀ v with hκ
    have hη : 0 < κ / 2 / (T.numVertices + 1) := by positivity
    have h3 : ∀ᶠ z : unitInterval × (Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ) in
        𝓝 (t₀, y₀, c₀), κ / 2 < ∑ v, z.2.2 v * A z.2.2 v := by
      have : Continuous fun z : unitInterval × (Fin T.numVertices → ℝ) × (Fin T.numVertices → ℝ) =>
        ∑ v, z.2.2 v * A z.2.2 v := by fun_prop
      exact this.continuousAt.eventually_const_lt (half_lt_self hpos)
    filter_upwards [hd hη, h3] with z hz h3 hzC x γ hQ
    obtain ⟨d, hd, hdA⟩ := hz hzC x γ hQ
    rw [(hasDerivAt_sum_mul hd).deriv]
    have h4 := (abs_le.1 (abs_sum_mul_le z.2.2 (d - A z.2.2))).1
    have h5 : ∑ v, z.2.2 v * (d - A z.2.2) v =
        ∑ v, z.2.2 v * d v - ∑ v, z.2.2 v * A z.2.2 v := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [h5, hzC.2.1, one_mul] at h4
    have h6 : (T.numVertices : ℝ) * ‖d - A z.2.2‖ ≤ κ / 2 := by
      refine (mul_le_mul_of_nonneg_left hdA (Nat.cast_nonneg _)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨hl.contMDiff, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := (P t).surjective x
  refine ⟨by rw [hc]; exact h1 x (mem_univ x), fun c hc0 hcs hcx γ hγ => ?_⟩
  rw [hc] at hcx hγ
  obtain ⟨s, hs, hxs⟩ := exists_coordinates_mem (T := T) x
  have hn : 0 < ‖c‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hc0)
  have hq : (coordinates T x, ‖c‖⁻¹ • c) ∈ C s :=
    ⟨hxs, by simp [norm_smul, hc0], by simp [← Finset.mul_sum, hcs], fun v => by
      by_cases hv : c v = 0
      · exact Or.inl (by simp [hv])
      · exact Or.inr (hcx v hv)⟩
  have h3 := h2 s hs _ hq hq (P t x) (fun a => γ (‖c‖⁻¹ * a)) ⟨hc t x, by
    filter_upwards [(Continuous.tendsto' (f := fun a : ℝ => ‖c‖⁻¹ * a) (by fun_prop) 0 0
      (mul_zero _)).eventually hγ] with a ha
    rw [ha, smul_smul, mul_comm]⟩
  let f : ℝ → ℝ := fun a => ∑ v, c v * l (γ a) v
  have h4 : (fun a => ∑ v, (‖c‖⁻¹ • c) v * l (γ (‖c‖⁻¹ * a)) v) =
      fun a => ‖c‖⁻¹ * f (‖c‖⁻¹ * a) := by
    simp [f, Finset.mul_sum, mul_assoc]
  rw [h4, deriv_const_mul_field, deriv_comp_mul_left ‖c‖⁻¹ f, mul_zero, smul_eq_mul] at h3
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h3 hn.le) hn.le

omit [ChartedSpace H M] in
/-- A homeomorphism that is the identity near a point keeps the conditions on smoothed coordinates
at this point. -/
theorem IsSmoothedAt.mapHomeomorph {l : M → Fin T.numVertices → ℝ} {x : M}
    (hl : T.IsSmoothedAt ε l x) {e : M ≃ₜ M} (he : ∀ᶠ y in 𝓝 x, e y = y) :
    (T.mapHomeomorph e).IsSmoothedAt ε l x := by
  have hc : ∀ᶠ y in 𝓝 x, coordinates (T.mapHomeomorph e) y = coordinates T y :=
    he.mono fun y hy => congrArg (fun y => (T.toHomeomorph.symm y).1) (e.symm_apply_eq.2 hy.symm)
  refine ⟨by rw [hc.self_of_nhds]; exact hl.norm_sub_lt, fun c h0 h1 h2 γ hγ => ?_⟩
  refine hl.deriv_pos c h0 h1 (by rwa [← hc.self_of_nhds]) γ ?_
  filter_upwards [hγ, (tendsto_of_eventually_coordinates hγ).eventually hc] with a h3 h4
  rw [← h4, h3, hc.self_of_nhds]

/-- **Smoothed coordinates along isotopies of triangulations.**  Let an isotopy of a compact
manifold carry a triangulation through triangulations of class `C¹`, and let `l` and `l'` be
smoothed coordinates of the first and of the last one that agree near the boundary.  Then `l` and
`l'` are joined by a finite chain in which neighbours are smoothed coordinates of one triangulation
of the isotopy and agree near the boundary. -/
theorem IsC1Isotopy.reflTransGen [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    (hP : T.IsC1Isotopy I P) (hε : 0 < ε) {B : Set (Finset (Fin T.numVertices))}
    (hB : I.boundary M = ⋃ s ∈ B, T.simplex s) {l l' : M → Fin T.numVertices → ℝ}
    (hl : T.IsSmoothed I ε l) (hl' : (T.mapHomeomorph (P 1)).IsSmoothed I ε l')
    (hll' : l' =ᶠ[𝓝ˢ (I.boundary M)] l) :
    Relation.ReflTransGen (fun l l' => (∃ t, (T.mapHomeomorph (P t)).IsSmoothed I ε l ∧
      (T.mapHomeomorph (P t)).IsSmoothed I ε l') ∧ l' =ᶠ[𝓝ˢ (I.boundary M)] l) l l' := by
  set R : (M → Fin T.numVertices → ℝ) → (M → Fin T.numVertices → ℝ) → Prop := fun l l' =>
    (∃ t, (T.mapHomeomorph (P t)).IsSmoothed I ε l ∧ (T.mapHomeomorph (P t)).IsSmoothed I ε l') ∧
      l' =ᶠ[𝓝ˢ (I.boundary M)] l
  let Q (t : unitInterval) (k : M → Fin T.numVertices → ℝ) : Prop :=
    (T.mapHomeomorph (P t)).IsSmoothed I ε k ∧ k =ᶠ[𝓝ˢ (I.boundary M)] l
  obtain ⟨U, hU, hUI, hPU⟩ := hP.exists_isOpen
  have hB' (t) : I.boundary M = ⋃ s ∈ B, (T.mapHomeomorph (P t)).simplex s := by
    refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun s hs => ?_)
    · obtain ⟨s, hs, y, hy, rfl⟩ := mem_iUnion₂.1 (hB.subset hx)
      exact mem_iUnion₂.2 ⟨s, hs, y, hy, hPU t _ (hUI hx)⟩
    · rintro _ ⟨y, hy, rfl⟩
      have h2 : T.toHomeomorph y ∈ I.boundary M :=
        hB.superset (mem_iUnion₂.2 ⟨s, hs, y, hy, rfl⟩)
      exact (hPU t _ (hUI h2)).symm ▸ h2
  have hQ (t) : ∃ k, Q t k := by
    obtain ⟨k, hk, hkl⟩ := (hP.isOfClass t).exists_isSmoothed hε (B := B) (hB' t).subset hU
      ((hB' t).superset.trans hUI) (fun x _ => hl.contMDiff x) fun x hx =>
        (hl.isSmoothedAt x).mapHomeomorph ((hU.eventually_mem hx).mono fun y hy => hPU t y hy)
    exact ⟨k, hk, eventually_nhdsSet_iff_forall.2 fun x hx => hkl x ((hB' t).subset hx)⟩
  have hR {t k k'} (hk : Q t k) (hk' : Q t k') : R k k' := ⟨⟨t, hk.1, hk'.1⟩, hk'.2.trans hk.2.symm⟩
  have : Std.Symm R := ⟨fun k k' ⟨⟨t, h1, h2⟩, h3⟩ => ⟨⟨t, h2, h1⟩, h3.symm⟩⟩
  let P' (t t' : unitInterval) : Prop := ∀ k k', Q t k → Q t' k' → Relation.ReflTransGen R k k'
  have : Std.Symm P' := ⟨fun t t' h k k' hk hk' => symm (h k' k hk' hk)⟩
  have hl₀ : Q 0 l := ⟨⟨hl.contMDiff, fun x => (hl.isSmoothedAt x).mapHomeomorph
    (.of_forall hP.zero_apply)⟩, .rfl⟩
  refine PreconnectedSpace.induction₂ P' (fun t => ?_) ⟨fun r s t h1 h2 k k' hk hk' => ?_⟩ 0 1 l l'
    hl₀ ⟨hl', hll'⟩
  · obtain ⟨k₀, hk₀⟩ := hQ t
    filter_upwards [hP.eventually_isSmoothed hε hk₀.1] with s hs k k' hk hk'
    exact .tail (.single (hR hk hk₀)) (hR ⟨hs, hk₀.2⟩ hk')
  · obtain ⟨k₀, hk₀⟩ := hQ s
    exact (h1 k k₀ hk hk₀).trans (h2 k₀ k' hk₀ hk')

end TriangulationB
