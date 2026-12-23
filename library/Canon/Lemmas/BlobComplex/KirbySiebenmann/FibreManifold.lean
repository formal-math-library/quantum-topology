/-
The fibre product over the periodic map of the plane is a manifold over a torus.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Basic
import Canon.Lemmas.BlobComplex.KirbySiebenmann.FibreProduct
import Canon.Lemmas.BlobComplex.KirbySiebenmann.PlugMap
import Canon.Lemmas.BlobComplex.KirbySiebenmann.StraightZeros

/-!
# The fibre product as a manifold over a torus

The fibre product of a flat projection and `plugMap p n` is a piecewise-linear manifold: near a pair
of points with equal values either the first map is a coordinate, or the second one has a local
inverse.

## Main results

* `KirbySiebenmann.isTorusManifold_fibreProduct`
* `KirbySiebenmann.mem_fibreProduct_iff`: the part of the fibre product over a strip.
-/

open Set Filter Topology PLTopology

namespace KirbySiebenmann

section Germs

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {φ : F → F} {u : E}
  {c : F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem isPLOn_fst (s : Set (E × F)) : IsPLOn (fun z : E × F => z.1) s :=
  isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E F).toContinuousAffineMap s

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem isPLOn_snd (s : Set (E × F)) : IsPLOn (fun z : E × F => z.2) s :=
  isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ E F).toContinuousAffineMap s

/-- The set of pairs with equal values is a manifold where the first map is a coordinate. -/
theorem sameGerm_of_hasStraightSection (h : f u = φ c) (hf : ∃ U ∈ 𝓝 u, IsPLOn f U)
    (hφ : ∃ U ∈ 𝓝 c, IsPLOn φ U) (hs : HasStraightSection f u) :
    SameGerm {q : E × F | f q.1 = φ q.2} (u, c) univ (0 : E) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨U, hU, hf⟩ := hf
  obtain ⟨V, hV, hφ⟩ := hφ
  have hg : IsPLOn (fun z : E × F => f z.1 - φ z.2) (U ×ˢ V) :=
    (hf.comp (isPLOn_fst _) fun z hz => hz.1).sub (hφ.comp (isPLOn_snd _) fun z hz => hz.2)
  have ht : Tendsto (fun y : (E × F) × F => (y.1.1, y.2)) (𝓝 ((u, c), 0)) (𝓝 (u, 0)) := by
    have : Continuous fun y : (E × F) × F => (y.1.1, y.2) := by fun_prop
    exact this.tendsto ((u, c), 0)
  have hz : {q : E × F | f q.1 = φ q.2} = {q | f q.1 - φ q.2 = 0} :=
    Set.ext fun q => sub_eq_zero.symm
  rw [hz]
  refine sameGerm_of_section (s := LinearMap.inl ℝ E F ∘ₗ s) ⟨_, prod_mem_nhds hU hV, hg⟩
    (sub_eq_zero.2 h) ?_ (by simp)
  filter_upwards [ht.eventually hs] with y hy
  simp [hy]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The set of pairs with equal values is a manifold where the second map has a local inverse. -/
theorem sameGerm_of_isGermIso {ψ : F → F} (h : f u = φ c) (hf : ∃ U ∈ 𝓝 u, IsPLOn f U)
    (hφ : IsGermIso φ ψ univ c univ (φ c)) :
    SameGerm {q : E × F | f q.1 = φ q.2} (u, c) univ u := by
  have hfc : Tendsto f (𝓝 u) (𝓝 (φ c)) := by
    obtain ⟨U, hU, hf⟩ := hf
    exact h ▸ (hf.1.continuousAt hU).tendsto
  have h1 := hφ.left_inv
  have h2 := hφ.right_inv
  obtain ⟨V, hV, hψ⟩ := hφ.right_affine
  rw [nhdsWithin_univ] at h1 h2 hV
  refine ⟨Prod.fst, fun x => (x, ψ (f x)), .of_affine h rfl ⟨univ, univ_mem,
    isPLOn_fst univ⟩ ?_ ?_ ?_⟩
  · obtain ⟨U, hU, hf⟩ := hf
    exact ⟨_, inter_mem hU (hfc hV), (isPLOn_id _).prodMk
      (hψ.comp (hf.mono inter_subset_left) fun x hx => hx.2)⟩
  · filter_upwards [continuousAt_snd.eventually h1] with z hz hzQ
    exact ⟨mem_univ _, Prod.ext rfl ((congrArg ψ hzQ).trans hz.2)⟩
  · filter_upwards [hfc.eventually h2] with x hx _
    exact ⟨hx.2.symm, rfl⟩

end Germs

section Projection

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- Near a point far out the map is the projection. -/
theorem hasStraightSection_of_far {R : ℝ} (hR : ∀ a z, (∃ i, 1 ≤ |a i|) ∨ R ≤ ‖z‖ → f (a, z) = z)
    {x : (Fin 3 → ℝ) × (Fin 2 → ℝ)} (hx : (∃ i, 1 < |x.1 i|) ∨ R < ‖x.2‖) :
    HasStraightSection f x := by
  have h : ∀ᶠ y in 𝓝 x, (∃ i, 1 < |y.1 i|) ∨ R < ‖y.2‖ := by
    rcases hx with ⟨i, hi⟩ | hx
    · have : Continuous fun y : (Fin 3 → ℝ) × (Fin 2 → ℝ) => |y.1 i| := by fun_prop
      filter_upwards [this.continuousAt.eventually (lt_mem_nhds hi)] with y hy using .inl ⟨i, hy⟩
    · filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hx)] with y hy using .inr hy
  have h' : ∀ᶠ y in 𝓝 x, f y = y.2 := h.mono fun y hy =>
    hR y.1 y.2 (hy.imp (fun ⟨i, hi⟩ => ⟨i, hi.le⟩) le_of_lt)
  refine ⟨LinearMap.inr ℝ _ _, ?_⟩
  have h1 : Tendsto (fun y : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) =>
      y.1 + LinearMap.inr ℝ (Fin 3 → ℝ) (Fin 2 → ℝ) y.2) (𝓝 (x, 0)) (𝓝 x) := by
    have : Continuous fun y : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) =>
        y.1 + LinearMap.inr ℝ (Fin 3 → ℝ) (Fin 2 → ℝ) y.2 :=
      continuous_fst.add (continuous_const.prodMk continuous_snd)
    simpa [Prod.mk_zero_zero] using this.tendsto (x, 0)
  filter_upwards [h1.eventually h', continuousAt_fst.eventually h'] with y h2 h3
  rw [h2, h3]
  rfl

private theorem isOpen_setOf_hasStraightSection {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    IsOpen {x | HasStraightSection f x} := by
  refine isOpen_iff_mem_nhds.2 fun x ⟨s, hs⟩ => ?_
  have : Tendsto (fun y : E => (y, (0 : F))) (𝓝 x) (𝓝 (x, 0)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  filter_upwards [this.eventually (eventually_eventually_nhds.2 hs)] with y hy using ⟨s, hy⟩

/-- Large values of the map are those of the projection. -/
theorem IsFlatProjection.exists_radius (hf : IsFlatProjection f) : ∃ R > 0,
    (∀ a z, (∃ i, 1 ≤ |a i|) ∨ R ≤ ‖z‖ → f (a, z) = z) ∧ ∀ a z, ‖z‖ < R → ‖f (a, z)‖ < R := by
  obtain ⟨R, hR⟩ := hf.exists_eq
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) 1).prod
    (isCompact_closedBall (0 : Fin 2 → ℝ) R)).exists_bound_of_continuousOn
      hf.continuous.continuousOn
  refine ⟨max (max R C) 0 + 1, by positivity, fun a z h => hR a z (h.imp_right fun h => ?_),
    fun a z hz => ?_⟩
  · exact (le_max_left R C).trans ((le_max_left _ 0).trans (by linarith))
  · by_cases h : (∃ i, 1 ≤ |a i|) ∨ R ≤ ‖z‖
    · rwa [hR a z h]
    · push Not at h
      refine (hC (a, z) ⟨?_, ?_⟩).trans_lt ?_
      · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
          (h.1 i).le)
      · exact mem_closedBall_zero_iff.2 h.2.le
      · linarith [le_max_right R C, le_max_left (max R C) 0]

/-- The map is a coordinate near every point with a small value. -/
theorem IsFlatProjection.exists_hasStraightSection (hf : IsFlatProjection f) :
    ∃ ε > 0, ∀ x, ‖f x‖ < ε → HasStraightSection f x := by
  obtain ⟨R, -, hR, -⟩ := hf.exists_radius
  have hK : IsCompact ((Metric.closedBall (0 : Fin 3 → ℝ) 1 ×ˢ
      Metric.closedBall (0 : Fin 2 → ℝ) R) \ {x | HasStraightSection f x}) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
      (isOpen_setOf_hasStraightSection f)
  have hfar (x) (hx : ¬ HasStraightSection f x) : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 ×ˢ
      Metric.closedBall (0 : Fin 2 → ℝ) R := by
    by_contra h
    refine hx (hasStraightSection_of_far hR ?_)
    by_contra! h'
    exact h ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 h'.1),
      mem_closedBall_zero_iff.2 h'.2⟩
  rcases (Metric.closedBall (0 : Fin 3 → ℝ) 1 ×ˢ Metric.closedBall (0 : Fin 2 → ℝ) R \
      {x | HasStraightSection f x}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    by_contra hx
    exact h.le ⟨hfar x hx, hx⟩
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn h hf.continuous.norm.continuousOn
    refine ⟨‖f y‖, norm_pos_iff.2 fun h0 => hy.2 (hf.hasStraightSection y h0), fun x hx => ?_⟩
    by_contra h'
    exact hx.not_ge (hmin ⟨hfar x h', h'⟩)

end Projection

section Manifold

variable {f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ} {φ : (Fin 2 → ℝ) → Fin 2 → ℝ}

/-- The fibre product is locally the set of pairs with equal values. -/
theorem sameGerm_fibreProduct (hφ : ∀ t, ∃ U ∈ 𝓝 t, IsPLOn φ U) {p : (Fin 5 → ℝ) × (Fin 2 → ℝ)}
    (hp : p ∈ fibreProduct f φ) :
    SameGerm (fibreProduct f φ) p {q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) | f q.1 = φ q.2}
      ((![p.1 0, p.1 1, p.1 4], φ ![p.1 2, p.1 3] + p.2), ![p.1 2, p.1 3]) := by
  have h2 (s : Fin 2 → ℝ) : ![s 0, s 1] = s := by ext i; fin_cases i <;> rfl
  have h3 (s : Fin 3 → ℝ) : ![s 0, s 1, s 2] = s := by ext i; fin_cases i <;> rfl
  refine ⟨fun p => ((![p.1 0, p.1 1, p.1 4], φ ![p.1 2, p.1 3] + p.2), ![p.1 2, p.1 3]),
    fun q => (![q.1.1 0, q.1.1 1, q.2 0, q.2 1, q.1.1 2], q.1.2 - φ q.2),
    .of_affine hp rfl ?_ ?_ (.of_forall fun z hz => ⟨hz, ?_⟩) (.of_forall fun q hq => ⟨?_, ?_⟩)⟩
  · obtain ⟨U, hU, hφ⟩ := hφ ![p.1 2, p.1 3]
    let V : Set ((Fin 5 → ℝ) × (Fin 2 → ℝ)) := {z | ![z.1 2, z.1 3] ∈ U}
    have hi (i) : IsPLOn (fun z : (Fin 5 → ℝ) × (Fin 2 → ℝ) => z.1 i) V :=
      (isPLOn_apply i univ).comp (isPLOn_fst V) fun _ _ => mem_univ _
    have h23 : IsPLOn (fun z : (Fin 5 → ℝ) × (Fin 2 → ℝ) => ![z.1 2, z.1 3]) V :=
      isPLOn_pi fun i => by fin_cases i; exacts [hi 2, hi 3]
    have h014 : IsPLOn (fun z : (Fin 5 → ℝ) × (Fin 2 → ℝ) => ![z.1 0, z.1 1, z.1 4]) V :=
      isPLOn_pi fun i => by fin_cases i; exacts [hi 0, hi 1, hi 4]
    have hc : Continuous fun z : (Fin 5 → ℝ) × (Fin 2 → ℝ) => ![z.1 2, z.1 3] := by fun_prop
    exact ⟨V, hc.continuousAt hU, (h014.prodMk ((hφ.comp h23 fun z hz => hz).add
      (isPLOn_snd V))).prodMk h23⟩
  · obtain ⟨U, hU, hφ⟩ := hφ ![p.1 2, p.1 3]
    let V : Set (((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ)) := {q | q.2 ∈ U}
    have h1 : IsPLOn (fun q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => q.1) V := isPLOn_fst V
    have h0 (i) : IsPLOn (fun q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => q.1.1 i) V :=
      ((isPLOn_apply i univ).comp (isPLOn_fst univ) fun _ _ => mem_univ _).comp h1
        fun _ _ => mem_univ _
    have h2 (i) : IsPLOn (fun q : ((Fin 3 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) => q.2 i) V :=
      (isPLOn_apply i univ).comp (isPLOn_snd V) fun _ _ => mem_univ _
    exact ⟨V, continuousAt_snd hU, (isPLOn_pi fun i => by
        fin_cases i; exacts [h0 0, h0 1, h2 0, h2 1, h0 2]).prodMk
      (((isPLOn_snd univ).comp h1 fun _ _ => mem_univ _).sub
        (hφ.comp (isPLOn_snd V) fun q hq => hq))⟩
  · refine Prod.ext ?_ (add_sub_cancel_left _ _)
    ext i
    fin_cases i <;> rfl
  · have h : f q.1 = φ q.2 := hq
    simpa [fibreProduct, h2, h3] using h
  · simp [h2, h3]

/-- **The fibre product is a manifold over a torus**, if the small values of `plugMap p n` are so
small, and its large values so large, that `f` is a coordinate there. -/
theorem isTorusManifold_fibreProduct (hf : IsFlatProjection f) {ε R p n : ℝ}
    (hε : ∀ x, ‖f x‖ < ε → HasStraightSection f x)
    (hR : ∀ a z, (∃ i, 1 ≤ |a i|) ∨ R ≤ ‖z‖ → f (a, z) = z) (hR' : ∀ a z, ‖z‖ < R → ‖f (a, z)‖ < R)
    (hp : 0 < p) (hn : p < n) (hpε : p / 5 < ε) (hnR : R < (p + n) / 10) :
    IsTorusManifold (fibreProduct f (plugMap p n)) where
  add_mem q hq i m hi := by
    have hq' : f _ = _ := hq
    rcases hi with rfl | rfl
    · have h : plugMap p n ![q.1 2 + m, q.1 3] = plugMap p n ![q.1 2, q.1 3] := by
        rw [← plugMap_add p n ![q.1 2, q.1 3] ![m, 0]]
        congr 1
        ext i
        fin_cases i <;> simp
      simpa [fibreProduct, h] using hq'
    · have h : plugMap p n ![q.1 2, q.1 3 + m] = plugMap p n ![q.1 2, q.1 3] := by
        rw [← plugMap_add p n ![q.1 2, q.1 3] ![0, m]]
        congr 1
        ext i
        fin_cases i <;> simp
      simpa [fibreProduct, h] using hq'
  mem_iff x v hx := by
    have h : ∃ i, 1 ≤ |(![x 0, x 1, x 4] : Fin 3 → ℝ) i| := by
      rcases hx with h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
    refine Eq.congr_left (hR _ _ (.inl h)) |>.trans ?_
    exact add_eq_left
  isClosed := by
    have h := continuous_plugMap p n
    exact isClosed_eq (hf.continuous.comp (by fun_prop)) (by fun_prop)
  exists_norm_le := by
    obtain ⟨C, hC⟩ := exists_norm_plugMap_le p n
    refine ⟨max R 0 + C, fun q hq => ?_⟩
    have h0 := hC ![q.1 2, q.1 3]
    rcases le_or_gt R ‖plugMap p n ![q.1 2, q.1 3] + q.2‖ with h | h
    · have h1 : plugMap p n ![q.1 2, q.1 3] + q.2 = plugMap p n ![q.1 2, q.1 3] :=
        (hR _ _ (.inr h)).symm.trans hq
      rw [add_eq_left.1 h1, norm_zero]
      exact add_nonneg (le_max_right _ _) ((norm_nonneg _).trans h0)
    · have h1 := norm_sub_le (plugMap p n ![q.1 2, q.1 3] + q.2) (plugMap p n ![q.1 2, q.1 3])
      rw [add_sub_cancel_left] at h1
      linarith [le_max_left R 0]
  sameGerm q hq := by
    have hsel (x) : ∃ U ∈ 𝓝 x, IsPLOn f U := by
      obtain ⟨U, hU, h⟩ := hf.selection x
      exact ⟨U, hU, hf.continuous.continuousOn, h⟩
    have hφ := exists_isPLOn_plugMap p n
    have hdim : Module.finrank ℝ (Fin 5 → ℝ) = Module.finrank ℝ ((Fin 3 → ℝ) × (Fin 2 → ℝ)) := by
      simp
    refine (sameGerm_fibreProduct hφ hq).trans ?_
    rcases norm_plugMap_or_exists_isGermIso hp hn ![q.1 2, q.1 3] with h | h | ⟨ψ, h⟩
    · exact (sameGerm_of_hasStraightSection hq (hsel _) (hφ _)
        (hε _ (by rw [hq]; exact h.trans_lt hpε))).trans (sameGerm_univ _ hdim)
    · refine (sameGerm_of_hasStraightSection hq (hsel _) (hφ _)
        (hasStraightSection_of_far hR (.inr ?_))).trans (sameGerm_univ _ hdim)
      have hq' : f _ = _ := hq
      have h1 : R ≤ ‖plugMap p n ![q.1 2, q.1 3] + q.2‖ := by
        by_contra! h1
        have := hR' ![q.1 0, q.1 1, q.1 4] _ h1
        rw [hq', h] at this
        linarith
      rwa [← hR ![q.1 0, q.1 1, q.1 4] _ (.inr h1), hq', h]
    · exact (sameGerm_of_isGermIso hq (hsel _) h).trans (sameGerm_univ _ hdim)

/-- Between the lattice lines the fibre product is the set of zeros of `f` times a plane. -/
theorem mem_fibreProduct_iff (p n : ℝ) {x : Fin 5 → ℝ} {v : Fin 2 → ℝ}
    (hx : |x 3 - 1 / 2| < 1 / 10) :
    (x, v) ∈ fibreProduct f (plugMap p n) ↔ f (![x 0, x 1, x 4], v) = 0 := by
  have h : plugMap p n ![x 2, x 3] = 0 := by
    refine plugMap_eq_zero (i := 1) ?_
    change 3 / 10 ≤ |x 3 - round (x 3)|
    rcases le_or_gt (round (x 3)) 0 with h | h
    · have : (round (x 3) : ℝ) ≤ 0 := by exact_mod_cast h
      grind
    · have : (1 : ℝ) ≤ round (x 3) := by exact_mod_cast h
      grind
  simp [fibreProduct, h]

end Manifold

end KirbySiebenmann
