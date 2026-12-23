/-
Positive vector fields of disoriented one-manifolds.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DisorientedCurve.DirectionSigns
import Canon.Lemmas.Manifold.LocalFramePull
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Regular

/-!
# Positive vector fields

A closed disoriented one-manifold has a vector field which is positive off the marks and vanishes at
the marks, like `κ s ∂/∂s` in a coordinate `s` that grows in the direction of the fringe.

## Main definitions and results

* `ClarkMorrisonWalker.DisorientedCurve.IsMarkCurve`: the coordinate.
* `ClarkMorrisonWalker.DisorientedCurve.exists_positiveField`: the vector field.
-/

open Set Filter Function Topology Module Manifold
open scoped ContDiff

noncomputable section

namespace ClarkMorrisonWalker.DisorientedCurve

variable (X : DisorientedCurve)

/-- There are finitely many marks. -/
theorem finite_mark : X.mark.Finite := by
  by_contra h
  obtain ⟨x, hx⟩ := Set.Infinite.exists_accPt_principal h
  rw [accPt_iff_frequently_nhdsNE] at hx
  refine hx ?_
  by_cases hxm : x ∈ X.mark
  · obtain ⟨φ, -, -, -, κ, -, h1⟩ := X.exists_coordinate_of_mem hxm
    exact h1.mono fun y hy => hy.1
  · obtain ⟨φ, -, σ, -, h1⟩ := X.exists_coordinate_of_notMem hxm
    exact (h1.filter_mono nhdsWithin_le_nhds).mono fun y hy => hy.1

/-- The positive vectors at a point form a convex set. -/
theorem convex_isPositive {x : X.carrier} (hx : x ∉ X.mark) :
    Convex ℝ {w : TangentSpace (𝓡 1) x | X.IsPositive x w} := by
  obtain ⟨φ, -, σ, -, h1⟩ := X.exists_coordinate_of_notMem hx
  have h2 := h1.self_of_nhds.2
  intro w hw w' hw' a b ha hb hab
  rw [mem_ofPred_eq, h2] at hw hw' ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm,
    mul_left_comm σ b]
  rcases ha.eq_or_lt with rfl | ha
  · rwa [zero_mul, zero_add, ← zero_add b, hab, one_mul]
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hw) (mul_nonneg hb hw'.le)

/-- Near a point there is a field along which a coordinate grows as prescribed. -/
theorem eventually_mpullback {x₀ : X.carrier} {φ : X.carrier → ℝ}
    (hφ : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x₀) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞ (fun x => (⟨x, VectorField.mpullback (𝓡 1)
      𝓘(ℝ, ℝ) φ g x⟩ : TangentBundle (𝓡 1) X.carrier)) x ∧
      mvfderiv (𝓡 1) φ x (VectorField.mpullback (𝓡 1) 𝓘(ℝ, ℝ) φ g x) = g (φ x) := by
  obtain ⟨Φ, hx₀, hΦ⟩ := hφ
  filter_upwards [Φ.open_source.mem_nhds hx₀] with x hx
  have hd : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ x := ⟨Φ, hx, hΦ⟩
  exact ⟨ContMDiffAt.mpullback_vectorField_preimage
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 hg.contDiffAt) hd.contMDiffAt
      ⟨hd.mfderivToContinuousLinearEquiv (by simp), rfl⟩ (by simp), hd.mfderiv_mpullback g⟩

variable {X} in
/-- The curve `c` runs through the point `m` in the direction of the fringe, and along it the field
`v` is `κ s ∂/∂s`. -/
structure IsMarkCurve (v : (x : X.carrier) → TangentSpace (𝓡 1) x) (κ : ℝ) (m : X.carrier)
    (c : ℝ → X.carrier) : Prop where
  zero : c 0 = m
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ c (Ioo (-1) 1)
  injOn : InjOn c (Ioo (-1) 1)
  image_mem_nhds : c '' Ioo (-1) 1 ∈ 𝓝 m
  pointsToSide : X.PointsToSide (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c 0 (1 : ℝ)) true
  field : ∀ s ∈ Ioo (-1) 1, v (c s) = (κ * s) • mfderiv 𝓘(ℝ, ℝ) (𝓡 1) c s (1 : ℝ)

/-- The inverse of a coordinate is a curve of this kind. -/
theorem exists_isMarkCurve {v : (x : X.carrier) → TangentSpace (𝓡 1) x} {κ : ℝ} {m : X.carrier}
    (hm : m ∈ X.mark) {φ : X.carrier → ℝ} (hφ : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ m)
    (h0 : φ m = 0) (hf : X.disorientation.fringe m hm = {w | 0 < mvfderiv (𝓡 1) φ m w})
    {K : Set X.carrier} (hK : K ∈ 𝓝 m) (hv : ∀ x ∈ K, mvfderiv (𝓡 1) φ x (v x) = κ * φ x) :
    ∃ c, IsMarkCurve v κ m c ∧ MapsTo c (Ioo (-1) 1) K := by
  obtain ⟨Φ, hmΦ, hΦ⟩ := hφ
  have h1 : (0 : ℝ) ∈ Φ.target := by
    rw [← h0, hΦ hmΦ]
    exact Φ.map_source hmΦ
  have h2 : Φ.symm 0 = m := by
    rw [← h0, hΦ hmΦ]
    exact Φ.left_inv hmΦ
  have h3 : ContinuousAt Φ.symm 0 :=
    (Φ.symm.contMDiffOn.continuousOn).continuousAt (Φ.open_target.mem_nhds h1)
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.1 ((Φ.open_target.eventually_mem h1).and
    (h3.eventually (by rwa [h2])) : ∀ᶠ s in 𝓝 0, s ∈ Φ.target ∧ Φ.symm s ∈ K)
  have h4 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : δ * s ∈ Φ.target ∧ Φ.symm (δ * s) ∈ K := by
    refine hδK ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 hs)
  have h5 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : Φ.symm (δ * s) ∈ Φ.source :=
    Φ.symm.map_source (h4 hs).1
  have h6 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : φ (Φ.symm (δ * s)) = δ * s :=
    (hΦ (h5 hs)).trans (Φ.right_inv (h4 hs).1)
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => Φ.symm (δ * s)) (Ioo (-1) 1) :=
    Φ.symm.contMDiffOn.comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn
      fun s hs => (h4 hs).1
  have h7 {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : mvfderiv (𝓡 1) φ (Φ.symm (δ * s))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s => Φ.symm (δ * s)) s (1 : ℝ)) = δ := by
    have hd : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ (Φ.symm (δ * s)) := ⟨Φ, h5 hs, hΦ⟩
    have hs' := isOpen_Ioo.mem_nhds hs
    have h8 := (hd.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((hc.contMDiffAt hs').mdifferentiableAt (by simp)).hasMFDerivAt
    have h9 : HasDerivAt (φ ∘ fun s => Φ.symm (δ * s)) δ s := by
      refine HasDerivAt.congr_of_eventuallyEq (f := fun s => δ * s) ?_ ?_
      · simpa using (hasDerivAt_id s).const_mul δ
      · filter_upwards [hs'] with s hs using h6 hs
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (hasMFDerivAt_unique h8 h9.hasFDerivAt.hasMFDerivAt)).trans (one_smul ℝ δ)
  refine ⟨fun s => Φ.symm (δ * s), ⟨by rw [mul_zero, h2], hc, fun s hs s' hs' h => ?_, ?_, ?_,
    fun s hs => ?_⟩, fun s hs => (h4 hs).2⟩
  · exact mul_left_cancel₀ hδ.ne' ((h6 hs).symm.trans ((congrArg φ h).trans (h6 hs')))
  · have h8 : ContinuousAt Φ m :=
      Φ.contMDiffOn.continuousOn.continuousAt (Φ.open_source.mem_nhds hmΦ)
    have h9 : Φ m = 0 := (hΦ hmΦ).symm.trans h0
    filter_upwards [Φ.open_source.mem_nhds hmΦ, h8.eventually (Metric.ball_mem_nhds _ hδ)] with
      x hx hxδ
    refine ⟨Φ x / δ, abs_lt.1 ?_, ?_⟩
    · rw [abs_div, abs_of_pos hδ, div_lt_one hδ]
      simpa [h9] using hxδ
    · exact (congrArg Φ.symm (mul_div_cancel₀ _ hδ.ne')).trans (Φ.left_inv hx)
  · have h8 : ∀ {x : X.carrier} (w : TangentSpace (𝓡 1) x), x = m → 0 < mvfderiv (𝓡 1) φ x w →
        X.PointsToSide x w true := by
      rintro _ w rfl hw
      exact ⟨hm, hf ▸ hw⟩
    refine h8 _ (by rw [mul_zero, h2]) ?_
    rw [h7 (by simp)]
    exact hδ
  · have hd : IsLocalDiffeomorphAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ (Φ.symm (δ * s)) := ⟨Φ, h5 hs, hΦ⟩
    refine (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine (hv _ (h4 hs).2).trans (Eq.trans ?_ (map_smul (mvfderiv (𝓡 1) φ _) _ _).symm)
    rw [h7 hs, h6 hs, smul_eq_mul]
    ring

/-- **Positive fields**: there is a smooth vector field which is positive off the marks and vanishes
at the marks, in a coordinate like `κ s ∂/∂s`. -/
theorem exists_positiveField : ∃ v : (x : X.carrier) → TangentSpace (𝓡 1) x,
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞ (fun x => (⟨x, v x⟩ : TangentBundle (𝓡 1) X.carrier)) ∧
      (∀ x ∉ X.mark, X.IsPositive x (v x)) ∧ ∃ (κ : X.mark → ℝ) (c : X.mark → ℝ → X.carrier),
        (∀ m, κ m = 1 ∨ κ m = -1) ∧ (∀ m, IsMarkCurve v (κ m) m (c m)) ∧
          ∀ m m', ∀ s ∈ Ioo (-1) 1, ∀ s' ∈ Ioo (-1) 1, c m s = c m' s' → m = m' := by
  choose φ hφ h0 hf κ hκ hpos using fun m : X.mark => X.exists_coordinate_of_mem m.2
  let W (m : X.mark) (x : X.carrier) : TangentSpace (𝓡 1) x :=
    VectorField.mpullback (𝓡 1) 𝓘(ℝ, ℝ) (φ m) (fun s => κ m * s) x
  -- disjoint neighbourhoods of the marks, with smaller closed ones
  obtain ⟨U, hU, hUU⟩ := X.finite_mark.t2_separation
  have hO (m : X.mark) : ∃ O, IsOpen O ∧ m.1 ∈ O ∧ O ⊆ U m ∧ ∀ x ∈ O,
      (x ≠ m → x ∉ X.mark ∧ X.IsPositive x (W m x)) ∧ ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞
        (fun x => (⟨x, W m x⟩ : TangentBundle (𝓡 1) X.carrier)) x ∧
          mvfderiv (𝓡 1) (φ m) x (W m x) = κ m * φ m x := by
    have h1 : ∀ᶠ x in 𝓝 m.1, x ∈ U m ∧ (x ≠ m → x ∉ X.mark ∧ X.IsPositive x (W m x)) ∧
        ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞ (fun x => (⟨x, W m x⟩ : TangentBundle (𝓡 1) X.carrier))
          x ∧ mvfderiv (𝓡 1) (φ m) x (W m x) = κ m * φ m x := by
      filter_upwards [(hU m).2.mem_nhds (hU m).1, eventually_nhdsWithin_iff.1 (hpos m),
        X.eventually_mpullback (hφ m) (contDiff_const.mul contDiff_id (𝕜 := ℝ))] with x hx hx' hW
      refine ⟨hx, fun hxm => ⟨(hx' hxm).1, ((hx' hxm).2.2 _).2 ?_⟩, hW⟩
      exact (mul_self_pos.2 (mul_ne_zero (by rcases hκ m with h | h <;> simp [h])
        (hx' hxm).2.1)).trans_eq (congrArg (κ m * φ m x * ·) hW.2).symm
    obtain ⟨O, h2, h3, h4⟩ := eventually_nhds_iff.1 h1
    exact ⟨O, h3, h4, fun x hx => (h2 x hx).1, fun x hx => (h2 x hx).2⟩
  choose O hOo hmO hOU hO using hO
  choose K hK hKc hKO using fun m : X.mark =>
    exists_mem_nhds_isClosed_subset ((hOo m).mem_nhds (hmO m))
  have hOK {m m' : X.mark} {x : X.carrier} (hx : x ∈ O m) (hx' : x ∈ K m') : m = m' :=
    Subtype.ext (hUU.elim_set m.2 m'.2 x (hOU m hx) (hOU m' (hKO m' hx')))
  let t (x : X.carrier) : Set (TangentSpace (𝓡 1) x) :=
    {w | (x ∉ X.mark → X.IsPositive x w) ∧ ∀ m, x ∈ K m → w = W m x}
  have ht (x : X.carrier) : Convex ℝ (t x) := fun w hw w' hw' a b ha hb hab =>
    ⟨fun hx => X.convex_isPositive hx (hw.1 hx) (hw'.1 hx) ha hb hab, fun m hx => by
      rw [hw.2 m hx, hw'.2 m hx, ← add_smul, hab, one_smul]⟩
  have hloc (x₀ : X.carrier) : ∃ V ∈ 𝓝 x₀, ∃ w : (x : X.carrier) → TangentSpace (𝓡 1) x,
      ContMDiffOn (𝓡 1) (𝓡 1).tangent ∞ (fun x => (⟨x, w x⟩ : TangentBundle (𝓡 1) X.carrier)) V ∧
        ∀ x ∈ V, w x ∈ t x := by
    by_cases hx₀ : ∃ m, x₀ ∈ O m
    · obtain ⟨m, hm⟩ := hx₀
      refine ⟨O m, (hOo m).mem_nhds hm, W m, fun x hx => (hO m x hx).2.1.contMDiffWithinAt,
        fun x hx => ⟨fun hxm => ((hO m x hx).1 fun h => hxm (h ▸ m.2)).2, fun m' hx' => ?_⟩⟩
      rw [hOK hx hx']
    · have := X.finite_mark.to_subtype
      obtain ⟨ψ, hψ, σ, hσ, h1⟩ := X.exists_coordinate_of_notMem fun h => hx₀ ⟨⟨x₀, h⟩, hmO _⟩
      have h2 : ∀ᶠ x in 𝓝 x₀, ∀ m, x ∉ K m := eventually_all.2 fun m =>
        (hKc m).isOpen_compl.mem_nhds fun h => hx₀ ⟨m, hKO m h⟩
      have h3 := X.eventually_mpullback hψ (contDiff_const (c := σ))
      refine ⟨_, h1.and (h2.and h3), _, fun x hx => hx.2.2.1.contMDiffWithinAt, fun x hx =>
        ⟨fun _ => (hx.1.2 _).2 ?_, fun m hm => absurd hm (hx.2.1 m)⟩⟩
      rw [hx.2.2.2]
      rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 1) (n := ⊤)
    (TangentSpace (𝓡 1) (M := X.carrier)) t ht hloc
  refine ⟨v, v.contMDiff, fun x => (hv x).1, κ, ?_⟩
  choose c hc hcK using fun m : X.mark => X.exists_isMarkCurve (v := v) (κ := κ m) m.2 (hφ m) (h0 m)
    (hf m) (hK m) fun x hx => by
      rw [(hv x).2 m hx]
      exact (hO m x (hKO m hx)).2.2
  exact ⟨c, hκ, hc, fun m m' s hs s' hs' h => hOK (hKO m (hcK m hs)) (h ▸ hcK m' hs')⟩

end ClarkMorrisonWalker.DisorientedCurve
