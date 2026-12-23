import Canon.AlgebraicTopology.Spectrum.Equivariant.Transfer.TransitiveSphere.Spectra

/-!
# The radial map of a transitive representation

For a compact group `G` that is transitive on the unit sphere of `V`, the map
`g t v ↦ [g|_L, (t² - 1)/t · g v]` from `S^V` to `O(L, V)/H` is well defined and continuous.
-/

open CategoryTheory Topology OrthogonalEmbeddingSpace Filter
open scoped OnePoint

noncomputable section

namespace ComplementaryLemmas

section Norm

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {K : Type*} [Group K] {ρ : K →* (V ≃ₗᵢ[ℝ] V)}

/-- The length of `w` at the class of a point `(φ, w)`. -/
def levelNorm : SemifreeLevel W ρ → OnePoint ℝ :=
  Quot.lift (OnePoint.map fun p => ‖p.1.2‖) (by
    rintro x _ ⟨g, rfl⟩
    induction x using OnePoint.rec <;> rfl)

theorem continuous_levelNorm [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    Continuous (levelNorm (W := W) (ρ := ρ)) :=
  continuous_quot_lift _ (continuous_onePointMap_of_le (n := fun p => ‖p.1.2‖)
    (continuous_snd.comp continuous_subtype_val).norm continuous_id (fun _ => le_rfl)
      (isClosed_isCompact_bundle V W))

theorem levelNorm_eq_infty {x : SemifreeLevel W ρ} (h : levelNorm x = ∞) :
    x = SemifreeLevel.base W ρ := by
  obtain ⟨y⟩ := x
  induction y using OnePoint.rec with
  | infty => rfl
  | coe p => exact absurd h (OnePoint.coe_ne_infty _)

end Norm

variable {G : Type} [Group G] [TopologicalSpace G] {V : GInnerProductSpace.{0, 0} G}
  (v : Metric.sphere (0 : V) 1)

/-- The class of `(g|_L, s g v)` depends on `g v` and `s` alone. -/
theorem mk_radialPoint_eq {g g' : G} (h : V.act g v = V.act g' v) (s : ℝ) :
    (Quot.mk _ (OnePoint.some (radialPoint v g s)) : SemifreeLevel V (complementRep V v).act) =
      Quot.mk _ (OnePoint.some (radialPoint v g' s)) := by
  have hs : g⁻¹ * g' ∈ stabilizer V v := by
    change V.act (g⁻¹ * g') v = v
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, ← h, map_inv]
    exact (V.act g).symm_apply_apply v
  refine Quot.sound ⟨⟨_, hs⟩, congrArg OnePoint.some (Subtype.ext (Prod.ext ?_ ?_))⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change V.act g' x = V.act g (V.act (g⁻¹ * g') x)
    rw [← Function.comp_apply (f := V.act g), ← LinearIsometryEquiv.coe_mul, ← map_mul,
      mul_inv_cancel_left]
  · change s • V.act g' v = s • V.act g v
    rw [h]

/-- The point `(g|_L, s g v)` depends continuously on `g` and `s`. -/
theorem continuous_radialPoint : Continuous fun p : G × ℝ => radialPoint v p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_clm_apply.2 fun x => ?_) ?_) _
  · exact (V.continuous_act x).comp continuous_fst
  · exact continuous_snd.smul ((V.continuous_act v).comp continuous_fst)

/-- The orbit map `G → S(V)`, `g ↦ g v`. -/
def orbitMap (g : G) : Metric.sphere (0 : V) 1 :=
  ⟨V.act g v, by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 v.2]⟩

theorem isQuotientMap_orbitMap [CompactSpace G] (ht : ∀ w : V, ‖w‖ = 1 → ∃ g, V.act g v = w) :
    IsQuotientMap (orbitMap v) := by
  have hc : Continuous (orbitMap v) := (V.continuous_act v).subtype_mk _
  refine hc.isClosedMap.isQuotientMap hc fun w => ?_
  obtain ⟨g, hg⟩ := ht w (mem_sphere_zero_iff_norm.1 w.2)
  exact ⟨g, Subtype.ext hg⟩

variable {v} (ht : ∀ w : V, ‖w‖ = 1 → ∃ g, V.act g v = w)

/-- The class of `(g|_L, s u)` for a unit vector `u = g v` and a real number `s`. -/
def sphereClass (u : Metric.sphere (0 : V) 1) (s : ℝ) : SemifreeLevel V (complementRep V v).act :=
  Quot.mk _ (OnePoint.some (radialPoint v (ht u (mem_sphere_zero_iff_norm.1 u.2)).choose s))

theorem sphereClass_orbitMap (g : G) (s : ℝ) :
    sphereClass ht (orbitMap v g) s = Quot.mk _ (OnePoint.some (radialPoint v g s)) :=
  mk_radialPoint_eq v (ht _ (mem_sphere_zero_iff_norm.1 (orbitMap v g).2)).choose_spec s

theorem continuous_sphereClass [CompactSpace G] :
    Continuous fun p : Metric.sphere (0 : V) 1 × ℝ => sphereClass ht p.1 p.2 := by
  refine (isQuotientMap_orbitMap v ht).continuous_lift_prod_left ?_
  simp only [sphereClass_orbitMap]
  exact continuous_quot_mk.comp (OnePoint.continuous_coe.comp (continuous_radialPoint v))

/-- A neighbourhood of the base point of `O(L, V)/H` contains the classes of all points
`(g|_L, s g v)` with `|s|` large. -/
theorem exists_forall_mem_of_nhds_base {U : Set (SemifreeLevel V (complementRep V v).act)}
    (hU : U ∈ 𝓝 (SemifreeLevel.base V (complementRep V v).act)) :
    ∃ R : ℝ, ∀ u s, R < |s| → sphereClass ht u s ∈ U := by
  have h : Quot.mk _ ⁻¹' U ∈ 𝓝 (∞ : OrthogonalEmbeddingSpace (complement V v) V) :=
    continuous_quot_mk.continuousAt.preimage_mem_nhds hU
  obtain ⟨K, ⟨-, hK⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 h
  obtain ⟨R, hR⟩ := (hK.image (continuous_snd.comp continuous_subtype_val).norm).bddAbove
  refine ⟨R, fun u s hs => hKU (Or.inl ⟨_, fun hm => hs.not_ge ?_, rfl⟩)⟩
  have := hR ⟨_, hm, rfl⟩
  change ‖s • V.act _ v‖ ≤ R at this
  rwa [norm_smul, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 v.2, mul_one,
    Real.norm_eq_abs] at this

/-- The unit vector `w / ‖w‖` of a vector `w ≠ 0`. -/
def direction (w : {w : V // w ≠ 0}) : Metric.sphere (0 : V) 1 :=
  ⟨‖(w : V)‖⁻¹ • (w : V), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 w.2)]⟩

open Classical in
/-- The radial map `S^V → O(L, V)/H`, `g t v ↦ [g|_L, (t² - 1)/t · g v]`. -/
def radialMap : OnePoint V → SemifreeLevel V (complementRep V v).act
  | OnePoint.some w => if h : w = 0 then SemifreeLevel.base V _ else
      sphereClass ht (direction ⟨w, h⟩) ((‖w‖ ^ 2 - 1) / ‖w‖)
  | _ => SemifreeLevel.base V _

theorem radialMap_zero : radialMap ht ((0 : V) : OnePoint V) = SemifreeLevel.base V _ :=
  dif_pos rfl

theorem radialMap_of_ne (w : {w : V // w ≠ 0}) :
    radialMap ht ((w : V) : OnePoint V) =
      sphereClass ht (direction w) ((‖(w : V)‖ ^ 2 - 1) / ‖(w : V)‖) :=
  dif_neg w.2

theorem radialMap_smul (g : G) {t : ℝ} (h : 0 < t) :
    radialMap ht (V.act g (t • (v : V)) : V) =
      Quot.mk _ (OnePoint.some (radialPoint v g ((t ^ 2 - 1) / t))) := by
  have hn : ‖V.act g (t • (v : V))‖ = t := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_of_nonneg h.le]
  have h0 : V.act g (t • (v : V)) ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne h.ne')
  have hd : direction ⟨_, h0⟩ = orbitMap v g := Subtype.ext (by
    change ‖V.act g (t • (v : V))‖⁻¹ • V.act g (t • (v : V)) = V.act g v
    rw [hn, map_smul, smul_smul, inv_mul_cancel₀ h.ne', one_smul])
  rw [radialMap_of_ne ht ⟨_, h0⟩, hd, hn, sphereClass_orbitMap]

/-- `|(t² - 1)/t|` is large for small and for large `t > 0`. -/
theorem lt_abs_radius {R t : ℝ} (ht : 0 < t) (h : t < (|R| + 2)⁻¹ ∨ |R| + 2 < t) :
    R < |(t ^ 2 - 1) / t| := by
  have hR := le_abs_self R
  have h0 := abs_nonneg R
  have e : (t ^ 2 - 1) / t = t - t⁻¹ := by field_simp
  rw [e]
  rcases h with h | h
  · have h1 : |R| + 2 < t⁻¹ := (lt_inv_comm₀ ht (by positivity)).1 h
    have h2 : t < 1 := h.trans (inv_lt_one_of_one_lt₀ (by linarith))
    linarith [neg_abs_le (t - t⁻¹)]
  · have h1 : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith [le_abs_self (t - t⁻¹)]

/-- A continuous map with the values `[incl, (t² - 1)/t · v]` at `t v`, `t > 0`, sends `0` to the
base point. -/
theorem eq_base_of_forall_pos {r : OnePoint V → SemifreeLevel V (complementRep V v).act}
    (hr : Continuous r) (h : ∀ t : ℝ, 0 < t →
      r (t • (v : V) : V) = Quot.mk _ (OnePoint.some (radialPoint v 1 ((t ^ 2 - 1) / t)))) :
    r (0 : V) = SemifreeLevel.base V (complementRep V v).act := by
  refine levelNorm_eq_infty (tendsto_nhds_unique (f := fun t : ℝ => levelNorm (r (t • (v : V) : V)))
    (l := 𝓝[>] 0) ?_ ?_)
  · have hc : Continuous fun t : ℝ => levelNorm (r (t • (v : V) : V)) :=
      continuous_levelNorm.comp (hr.comp (OnePoint.continuous_coe.comp
        (continuous_id.smul continuous_const)))
    have h0 := hc.continuousAt (x := 0)
    rw [ContinuousAt, zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  · refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.2 fun K hK => ?_
    obtain ⟨R, hR⟩ := hK.2.bddAbove
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 (by positivity : 0 < |R| + 2))] with t ht
    refine Or.inl ⟨_, fun hm => (lt_abs_radius ht.1 (Or.inl ht.2)).not_ge (hR hm), ?_⟩
    rw [h t ht.1, ← Real.norm_eq_abs]
    refine congrArg OnePoint.some ?_
    change _ = ‖((t ^ 2 - 1) / t) • V.act 1 v‖
    rw [norm_smul, LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 v.2, mul_one]

/-- A neighbourhood of the base point of `O(L, V)/H` contains the images of all short and of all
long vectors. -/
theorem exists_radialMap_mem {U : Set (SemifreeLevel V (complementRep V v).act)}
    (hU : U ∈ 𝓝 (SemifreeLevel.base V (complementRep V v).act)) :
    ∃ R : ℝ, 0 < R ∧ ∀ w : V, ‖w‖ < R⁻¹ ∨ R < ‖w‖ → radialMap ht w ∈ U := by
  obtain ⟨R, hR⟩ := exists_forall_mem_of_nhds_base ht hU
  refine ⟨|R| + 2, by positivity, fun w hw => ?_⟩
  by_cases h0 : w = 0
  · rw [h0, radialMap_zero]
    exact mem_of_mem_nhds hU
  · rw [radialMap_of_ne ht ⟨w, h0⟩]
    exact hR _ _ (lt_abs_radius (norm_pos_iff.2 h0) hw)

theorem continuous_radialMap [CompactSpace G] : Continuous (radialMap ht) := by
  rw [continuous_iff_continuousAt]
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine fun U hU => ?_
    obtain ⟨R, hR, h⟩ := exists_radialMap_mem ht hU
    refine OnePoint.hasBasis_nhds_infty.mem_iff.2 ⟨Metric.closedBall 0 R,
      ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩, ?_⟩
    rintro _ (⟨w, hw, rfl⟩ | rfl)
    · exact h w (Or.inr (by simpa using hw))
    · exact show radialMap ht ∞ ∈ U from mem_of_mem_nhds hU
  | coe w =>
    refine OnePoint.continuousAt_coe.2 ?_
    by_cases h0 : w = 0
    · subst h0
      refine fun U hU => ?_
      rw [Function.comp_apply, radialMap_zero] at hU
      obtain ⟨R, hR, h⟩ := exists_radialMap_mem ht hU
      refine mem_map.2 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : V) (inv_pos.2 hR)] with w hw
      exact h w (Or.inl (by simpa using hw))
    · have hd : Continuous (direction (V := V)) :=
        ((continuous_subtype_val.norm.inv₀ fun w => norm_ne_zero_iff.2 w.2).smul
          continuous_subtype_val).subtype_mk _
      have hs : Continuous fun w : {w : V // w ≠ 0} => (‖(w : V)‖ ^ 2 - 1) / ‖(w : V)‖ :=
        ((continuous_subtype_val.norm.pow 2).sub continuous_const).div₀ continuous_subtype_val.norm
          fun w => norm_ne_zero_iff.2 w.2
      have hc : Continuous fun w : {w : V // w ≠ 0} => radialMap ht ((w : V) : OnePoint V) :=
        ((continuous_sphereClass ht).comp (hd.prodMk hs)).congr fun w =>
          (radialMap_of_ne ht w).symm
      exact (isOpen_ne.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨w, h0⟩)).1
        hc.continuousAt

end ComplementaryLemmas
