/-
Holomorphic parametrisations of the unordered pairs of points of the torus.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairImage
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairLocal
import Canon.Lemmas.FloerAnalysis.NICE.RegularSlots
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart

/-!
# The map of the pairs in parameters

Two points of the torus lie in one angle chart, so near every unordered pair the pairs are
parametrised holomorphically: by two lifts where the points differ, and by the sum of the lifts
and the square of half their difference in general.  In these parameters the map of the pairs is
the blend near a pole and the coordinate away from the poles, with bijective derivative, which is
complex linear where the cut-off is constant.

## Main results

* `FloerAnalysis.PairBlend.exists_parameter`: the parameters and the map in them.
-/

open Filter Topology Set Metric Complex HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.PairBlend

open FloerAnalysis.Stab FloerAnalysis.PairFunction

/-- A pair with a point in the band of the cut-off. -/
def HasBandPoint (l r : ℝ) (P : SymmetricProductSpace AngleTorus (1 + 1)) : Prop :=
  ∃ y ∈ points P, r ≤ l / ‖centredLift y‖ ∧ l / ‖centredLift y‖ ≤ 2 * r

/-- A map of the model space with bijective derivative is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    {x : E} (hf : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) (hb : Function.Bijective (fderiv ℝ f x)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hf.mono fun _ hy => hy.contMDiffAt)
    (by rwa [mfderiv_eq_fderiv])

/-- Two points of the circle avoid the point opposite to a third. -/
theorem exists_mem_angleChart_source (u v : Circle) :
    ∃ g : Circle, u ∈ (AngleTorus.angleChart g).source ∧ v ∈ (AngleTorus.angleChart g).source := by
  have hbad : ∀ (w g : Circle), w ∉ (AngleTorus.angleChart g).source → (g : ℂ) = -(w : ℂ) := by
    intro w g hw
    rw [AngleTorus.mem_angleChart_source, Complex.mem_slitPlane_iff_arg] at hw
    have ha : ((w / g : Circle) : ℂ).arg = π := by
      by_contra hne
      exact hw ⟨hne, Circle.coe_ne_zero _⟩
    have he : (w / g : Circle) = Circle.exp π := by rw [← ha, Circle.exp_arg]
    have := congrArg (fun z : Circle => (z : ℂ)) he
    simp only [Circle.coe_div, Circle.coe_exp, Complex.exp_pi_mul_I] at this
    rw [div_eq_iff (Circle.coe_ne_zero g)] at this
    linear_combination this
  by_contra! hno
  have hc : ∀ g : Circle, (g : ℂ) = -(u : ℂ) ∨ (g : ℂ) = -(v : ℂ) := fun g => by
    by_cases h1 : u ∈ (AngleTorus.angleChart g).source
    · exact Or.inr (hbad v g (hno g h1))
    · exact Or.inl (hbad u g h1)
  have hne : ∀ a b : ℝ, -π < a → a ≤ π → -π < b → b ≤ π → a ≠ b →
      (Circle.exp a : ℂ) ≠ Circle.exp b := fun a b a1 a2 b1 b2 hab h =>
    hab (by
      have := congrArg Complex.arg h
      rwa [Circle.arg_exp a1 a2, Circle.arg_exp b1 b2] at this)
  have hpi := Real.pi_gt_three
  have h01 := hne 0 1 (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
  have h02 := hne 0 2 (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
  have h12 := hne 1 2 (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
  rcases hc (Circle.exp 0) with a | a <;> rcases hc (Circle.exp 1) with b | b <;>
    rcases hc (Circle.exp 2) with c | c <;>
    first
      | exact h01 (a.trans b.symm)
      | exact h02 (a.trans c.symm)
      | exact h12 (b.trans c.symm)

/-- One chart of the torus holds two given points, and its inverse is the centred projection
after a translation. -/
theorem exists_chart_pair (a b : AngleTorus) :
    ∃ (φ : OpenPartialHomeomorph AngleTorus ℂ) (k : ℂ), φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus ∧
      a ∈ φ.source ∧ b ∈ φ.source ∧ ∀ z, φ.symm z = centredProj (z + k) := by
  obtain ⟨g₁, h₁, h₁'⟩ := exists_mem_angleChart_source a.1 b.1
  obtain ⟨g₂, h₂, h₂'⟩ := exists_mem_angleChart_source a.2 b.2
  refine ⟨AngleTorus.chart (AngleTorus.mk g₁ g₂), ((g₁ : ℂ).arg : ℂ) + ((g₂ : ℂ).arg : ℂ) * I -
    (π + π * I), IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (AngleTorus.mk g₁ g₂), ⟨h₁, h₂⟩,
    ⟨h₁', h₂'⟩, fun z => ?_⟩
  rw [centredProj, add_assoc, sub_add_cancel]
  exact AngleTorus.chart_symm_eq_proj _ z

/-- The coordinate depends on the pair modulo the periods. -/
theorem coordinate_congr {s s' η η' : ℂ} (hs : s ∉ torusPeriods.lattice)
    (hη : η ∉ torusPeriods.lattice) (h₁ : η - s ∉ torusPeriods.lattice)
    (ds : s' - s ∈ torusPeriods.lattice) (dη : η' - η ∈ torusPeriods.lattice) :
    coordinate torusPeriods s' η' = coordinate torusPeriods s η := by
  have hη' : η' ∉ torusPeriods.lattice := fun h => hη (by simpa using sub_mem h dη)
  have h₁' : η' - s ∉ torusPeriods.lattice := fun h => h₁ (by
    have := sub_mem h dη
    rwa [show η' - s - (η' - η) = η - s by ring] at this)
  calc coordinate torusPeriods s' η'
      = coordinate torusPeriods (s + (⟨_, ds⟩ : torusPeriods.lattice)) η' := by simp
    _ = coordinate torusPeriods s η' := coordinate_add_coe_left hs hη' h₁' _
    _ = coordinate torusPeriods s (η + (⟨_, dη⟩ : torusPeriods.lattice)) := by simp
    _ = coordinate torusPeriods s η := coordinate_add_coe _ _ _ _

/-- The derivative of a parametrisation through a chart of the pairs: bijective and complex
linear. -/
theorem parameter_properties {φ : OpenPartialHomeomorph AngleTorus ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus) {f : ℂ × ℂ → Fin (1 + 1) → ℂ}
    (hf : ContDiff ℂ ω f) {w : ℂ × ℂ} (hw : f w ∈ (chart φ).target)
    (hb : Function.Bijective (fderiv ℂ f w)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ ((chart φ).symm ∘ f) w ∧
      ∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ((chart φ).symm ∘ f) w (I • v) =
        I • (show Fin (1 + 1) → ℂ from
          mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ((chart φ).symm ∘ f) w v) := by
  have hmem := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Fin (1 + 1) → ℂ)) (n := ∞)
    (chart_mem_atlas_symmetricProduct (d := 1 + 1) hφ)
  have hmemc := IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, Fin (1 + 1) → ℂ)) (n := ω)
    (chart_mem_atlas_symmetricProduct (d := 1 + 1) hφ)
  have hd : HasFDerivAt f ((fderiv ℂ f w).restrictScalars ℝ) w :=
    ((hf.differentiable (by simp)) w).hasFDerivAt.restrictScalars ℝ
  have hfl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ f w :=
    isLocalDiffeomorphAt_of_fderiv
      (Eventually.of_forall fun y => ((hf.restrict_scalars ℝ).of_le le_top).contDiffAt)
      (by rw [hd.fderiv]; exact hb)
  have hsl : IsLocalDiffeomorphAt 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞
      (chart φ).symm (f w) :=
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn (chart φ).symm
      (contMDiffOn_symm_of_mem_maximalAtlas hmem) (contMDiffOn_of_mem_maximalAtlas hmem) hw
  refine ⟨hfl.comp _ _ hsl, fun v => ?_⟩
  have hc : MDifferentiableAt 𝓘(ℂ, Fin (1 + 1) → ℂ) 𝓘(ℂ, Fin (1 + 1) → ℂ) (chart φ).symm (f w) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hmemc).contMDiffAt
      ((chart φ).open_target.mem_nhds hw)).mdifferentiableAt (by simp)
  have key : ∀ u : ℂ × ℂ,
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ((chart φ).symm ∘ f) w u =
        mfderiv 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) (chart φ).symm (f w)
          (fderiv ℂ f w u) := fun u => by
    rw [mfderiv_comp w (hsl.contMDiffAt.mdifferentiableAt (by simp)) hd.hasMFDerivAt.mdifferentiableAt,
      hd.hasMFDerivAt.mfderiv]
    rfl
  rw [key, key, map_smul]
  exact HeegaardFloer.ModuliTransport.mfderiv_real_smul_I hc _

variable {B ε M l r : ℝ} {β : ℂ → ℝ} (h : IsPairScale B ε M l r β) {C : Set AngleTorus}
  (hCo : IsOpen C) (hC : ∀ y ∈ C, centredLift y ∈ offLattice torusPeriods 2)
include h hCo hC

/-- **Near a pole the map is the blend of two lifts.** -/
theorem exists_parameter_near {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C) (h0 : ‖centredLift (p 0)‖ < ε) :
    ∃ (w : ℂ × ℂ) (j : ℂ × ℂ → SymmetricProductSpace AngleTorus (1 + 1)) (g : ℂ × ℂ → ℂ × ℂ),
      j w = SymmetricProductSpace.mk p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ j w ∧
      (∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w (I • v) =
        I • (show Fin (1 + 1) → ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w v)) ∧
      pairMap l ε β ∘ j =ᶠ[𝓝 w] (fun z => (z.1, centredProj z.2)) ∘ g ∧
      (∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z) ∧ Function.Bijective (fderiv ℝ g w) ∧
      (¬HasBandPoint l r (SymmetricProductSpace.mk p) → DifferentiableAt ℂ g w) := by
  obtain ⟨-, -, hl⟩ := squeezeSum_mk hC hp
  obtain ⟨h1, he1, -⟩ := far_of_near h hC hp h0
  obtain ⟨φ, k, hφ, ha, hb, hk⟩ := exists_chart_pair (p 0) (p 1)
  set x₀ := centredLift (p 0) with hx₀
  set e := centredLift (p 1) with he
  set c₀ := x₀ - φ (p 0) with hc₀
  set c₁ := e - φ (p 1) with hc₁
  have hshift : ∀ (y : AngleTorus), y ∈ φ.source → ∀ z : ℂ,
      φ.symm z = centredProj (z + (centredLift y - φ y)) := by
    intro y hy z
    rw [hk]
    refine (centredProj_eq_iff _ _).2 ?_
    have := (centredProj_eq_iff (φ y + k) (centredLift y)).1
      (by rw [← hk, φ.left_inv hy, centredProj_centredLift])
    convert this using 1
    ring
  set f : ℂ × ℂ → Fin (1 + 1) → ℂ := fun z =>
    coefficients (fun x : ℂ => x) (SymmetricProductSpace.mk ![z.1 - c₀, z.2 - c₁]) with hfdef
  set j : ℂ × ℂ → SymmetricProductSpace AngleTorus (1 + 1) := (chart φ).symm ∘ f with hjdef
  have hj : ∀ z : ℂ × ℂ, j z = SymmetricProductSpace.mk ![centredProj z.1, centredProj z.2] := by
    intro z
    show ofCoefficients φ.symm (coefficients (fun x : ℂ => x) _) = _
    rw [ofCoefficients_eq_map, ofCoefficients_coefficients, map_mk, map_mk]
    refine congrArg _ (funext fun i => ?_)
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · show φ.symm (z.1 - c₀) = centredProj z.1
      rw [hshift _ ha, ← hx₀, sub_add_cancel]
    · show φ.symm (z.2 - c₁) = centredProj z.2
      rw [hshift _ hb, ← he, sub_add_cancel]
  have hne : φ (p 0) ≠ φ (p 1) := fun hh => by
    rw [hx₀, φ.injOn ha hb hh, ← he] at h0
    linarith [h.range.le_quarter]
  set L : ℂ × ℂ →L[ℂ] Fin (1 + 1) → ℂ :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.fst ℂ ℂ ℂ, ContinuousLinearMap.snd ℂ ℂ ℂ] with hL
  set T : ℂ × ℂ → Fin (1 + 1) → ℂ := fun z => L z - ![c₀, c₁] with hT
  have hTeq : ∀ z : ℂ × ℂ, T z = ![z.1 - c₀, z.2 - c₁] := fun z => funext fun i => by
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [hT, hL] <;> rfl
  have hw₀ : T (x₀, e) = ![φ (p 0), φ (p 1)] := by rw [hTeq]; simp [hc₀, hc₁]
  have hV : ContDiff ℂ ω fun u : Fin (1 + 1) → ℂ =>
      coefficients (fun x : ℂ => x) (SymmetricProductSpace.mk u) :=
    NICE.contDiff_coefficients_id_mk
  have hfT : f = (fun u => coefficients (fun x : ℂ => x) (SymmetricProductSpace.mk u)) ∘ T := by
    funext z
    simp [hfdef, hTeq]
  have hTd : HasFDerivAt T L (x₀, e) := L.hasFDerivAt.sub_const _
  have hfb : Function.Bijective (fderiv ℂ f (x₀, e)) := by
    rw [hfT, (((hV.differentiable (by simp)) _).hasFDerivAt.comp _ hTd).fderiv]
    have hinj := injective_fderiv_coefficients_id_mk (w := T (x₀, e)) (by
      rw [hw₀]
      intro a b hab
      rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl <;>
        rcases Fin.exists_fin_two.1 ⟨b, rfl⟩ with rfl | rfl <;>
        simp_all)
    have hLinj : Function.Injective L := fun u v huv => Prod.ext
      (by simpa [hL] using congrFun huv 0) (by simpa [hL] using congrFun huv 1)
    refine ⟨hinj.comp hLinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℂ (fun u => coefficients (fun x : ℂ => x) (SymmetricProductSpace.mk u))
        (T (x₀, e))).comp L).toLinearMap) (by simp)).1 (hinj.comp hLinj)
  have htgt : f (x₀, e) ∈ (chart φ).target := by
    intro z hz
    rw [hfT, Function.comp_apply, hw₀, roots_monicPolynomial_coefficients, points_mk] at hz
    simp only [Multiset.map_coe, List.map_ofFn, Multiset.mem_coe, List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    exacts [φ.map_source ha, φ.map_source hb]
  obtain ⟨hjl, hjI⟩ := parameter_properties hφ
    (by rw [hfT]; exact hV.comp (L.contDiff.sub contDiff_const)) htgt hfb
  have hjw : j (x₀, e) = SymmetricProductSpace.mk p := by
    rw [hj, hx₀, he, centredProj_centredLift, centredProj_centredLift]
    exact congrArg _ (funext fun i => by
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> rfl)
  set g : ℂ × ℂ → ℂ × ℂ := fun z => blend torusPeriods l β ((l : ℂ) / z.1, z.2) with hg
  have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.pos.ne'
  have hx0 : x₀ ≠ 0 := norm_pos_iff.1 (h.pos.trans (hl 0))
  have hnear : ∀ᶠ z : ℂ × ℂ in 𝓝 (x₀, e), z.1 ≠ 0 ∧ ‖z.1‖ < ε ∧
      z.2 + (β ((l : ℂ) / z.1) : ℂ) * z.1 ∈ offLattice torusPeriods (1 / 2) := by
    filter_upwards [continuousAt_fst.eventually_ne hx0,
      continuous_fst.norm.continuousAt.eventually (eventually_lt_nhds (b := ε) h0),
      continuousAt_snd.eventually (ball_mem_nhds e (by norm_num : (0 : ℝ) < 1 / 4))] with z z0 z1 z2
    refine ⟨z0, z1, offLattice_mono (by norm_num : (1 : ℝ) / 2 ≤ 1 - (1 / 2))
      (mem_offLattice_of_norm_sub_le he1 ?_)⟩
    have hb1 : ‖(β (l / z.1) : ℂ) * z.1‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.cutoff.mem_Icc _).1]
      calc β (l / z.1) * ‖z.1‖ ≤ 1 * (1 / 4) := by
            gcongr
            exacts [(h.cutoff.mem_Icc _).2, z1.le.trans h.range.le_quarter]
        _ = 1 / 4 := one_mul _
    rw [dist_eq_norm] at z2
    calc ‖z.2 + β (l / z.1) * z.1 - e‖ ≤ ‖z.2 - e‖ + ‖(β (l / z.1) : ℂ) * z.1‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hR : ∀ z : ℂ × ℂ, z.1 ≠ 0 → ‖z.1‖ < ε →
      z.2 + β (l / z.1) * z.1 ∈ offLattice torusPeriods (1 / 2) →
      AnalyticAt ℂ (fun q : ℂ × ℂ => remainder torusPeriods q.1 q.2)
        (z.2 + β (l / z.1) * (l / (l / z.1)), l / (l / z.1)) := fun z z0 z1 z2 => by
    rw [div_div_cancel₀ hl0]
    exact h.range.analyticAt _ z2 _ z1.le
  refine ⟨(x₀, e), j, g, hjw, hjl, hjI, ?_, ?_, ?_, fun hband => ?_⟩
  · have hd : ∀ᶠ z in 𝓝 (x₀, e), j z ∈ neckPairs l β C :=
      hjl.contMDiffAt.continuousAt.eventually
        ((isOpen_neckPairs h hCo).mem_nhds
          (show j (x₀, e) ∈ _ by rw [hjw]; exact hp))
    filter_upwards [hd, hnear] with z hz hz'
    obtain ⟨z0, z1, -⟩ := hz'
    rw [hj] at hz
    have hlift : centredLift (centredProj z.1) = z.1 := centredLift_centredProj
      (z1.trans (by linarith [h.range.le_quarter, Real.pi_gt_three]))
    show pairMap l ε β (j z) = ((g z).1, centredProj (g z).2)
    rw [hj, pairMap_eq_blend h hC hz (by simpa [hlift] using z1)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hlift]
    exact torusBlend_centredProj l β _ _
  · filter_upwards [hnear] with z ⟨z0, z1, z2⟩
    have hinv : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) z := by
      simp only [div_eq_mul_inv]
      exact (contDiffAt_const.mul (contDiffAt_fst.inv z0)).prodMk contDiffAt_snd
    exact ContDiffAt.comp (g := blend torusPeriods l β) (f := fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) z
      (contDiffAt_blend h.cutoff.contDiff.contDiffAt (div_ne_zero hl0 z0) (hR z z0 z1 z2)) hinv
  · obtain ⟨z0, z1, z2⟩ := hnear.self_of_nhds
    have hζ : (l : ℂ) / x₀ ≠ 0 := div_ne_zero hl0 hx0
    have hsmall : l ≤ ε * ‖(l : ℂ) / x₀‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le, ← mul_div_assoc,
        le_div_iff₀ (norm_pos_iff.2 hx0), mul_comm ε]
      exact mul_le_mul_of_nonneg_left h0.le h.pos.le
    obtain ⟨-, -, D, -, hD, hDle⟩ := h.range.close l β _ e h.pos hζ hsmall he1
      (h.cutoff.mem_Icc _) (h.differentiableAt_cutoff _).1 (h.differentiableAt_cutoff _).2
    have hdiv : HasDerivAt (fun a : ℂ => (l : ℂ) / a) (-(l : ℂ) / x₀ ^ 2) x₀ :=
      ((hasDerivAt_const x₀ (l : ℂ)).fun_div (hasDerivAt_id x₀) hx0).congr_deriv (by simp)
    set S : ℂ × ℂ →L[ℝ] ℂ × ℂ := ((-(l : ℂ) / x₀ ^ 2) • ContinuousLinearMap.id ℝ ℂ).prodMap
      (ContinuousLinearMap.id ℝ ℂ) with hS
    have hin : HasFDerivAt (fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) S (x₀, e) := by
      refine (HasFDerivAt.prodMk ((hdiv.hasFDerivAt.restrictScalars ℝ).comp (x₀, e) hasFDerivAt_fst)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (x₀, e)))).congr_fderiv ?_
      ext v <;> simp [hS, mul_comm]
    have hgd : HasFDerivAt g ((ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) ∘SL S) (x₀, e) :=
      HasFDerivAt.comp (g := blend torusPeriods l β)
        (f := fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) (x₀, e) hD hin
    rw [hgd.fderiv]
    have hDb : Function.Bijective (ContinuousLinearMap.id ℝ (ℂ × ℂ) + D) := by
      simpa using bijective_id_add_smul (norm_pos_iff.2 hζ) (by norm_num) (right_mem_Icc.2 zero_le_one)
        hDle
    have hd0 : -(l : ℂ) / x₀ ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hl0) (pow_ne_zero _ hx0)
    have hSb : Function.Bijective S := by
      refine ⟨fun u v huv => ?_, fun u => ⟨((-(l : ℂ) / x₀ ^ 2)⁻¹ * u.1, u.2), ?_⟩⟩
      · obtain ⟨a, b⟩ := Prod.mk.inj (show ((-(l : ℂ) / x₀ ^ 2) * u.1, u.2) =
            ((-(l : ℂ) / x₀ ^ 2) * v.1, v.2) from huv)
        exact Prod.ext (mul_left_cancel₀ hd0 a) b
      · exact Prod.ext (mul_inv_cancel_left₀ hd0 _) rfl
    exact hDb.comp hSb
  · obtain ⟨z0, z1, z2⟩ := hnear.self_of_nhds
    have hn : ‖(l : ℂ) / x₀‖ = l / ‖x₀‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.pos.le]
    have hno : ‖(l : ℂ) / x₀‖ < r ∨ 2 * r < ‖(l : ℂ) / x₀‖ := by
      by_contra! hh
      exact hband ⟨p 0, mem_points_mk.2 ⟨0, rfl⟩, hn ▸ hh.1, hn ▸ hh.2⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᶠ z in 𝓝 ((l : ℂ) / x₀), β z = c := by
      rcases hno with hh | hh
      · exact ⟨1, (continuous_norm.continuousAt.eventually (eventually_lt_nhds hh)).mono
          fun z hz => h.cutoff.eq_one z hz.le⟩
      · exact ⟨0, (continuous_norm.continuousAt.eventually (eventually_gt_nhds hh)).mono
          fun z hz => h.cutoff.eq_zero z hz.le⟩
    have hdiv : DifferentiableAt ℂ (fun q : ℂ × ℂ => (l : ℂ) / q.1) (x₀, e) := by
      simp only [div_eq_mul_inv]
      exact (differentiableAt_fst (𝕜 := ℂ) (p := ((x₀, e) : ℂ × ℂ))).fun_inv hx0 |>.const_mul _
    have hin : DifferentiableAt ℂ (fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) (x₀, e) :=
      hdiv.prodMk differentiableAt_snd
    refine DifferentiableAt.comp (g := blend torusPeriods l β)
      (f := fun q : ℂ × ℂ => ((l : ℂ) / q.1, q.2)) (x₀, e) ?_ hin
    refine differentiableAt_blend hc (div_ne_zero hl0 hx0) ?_
    show AnalyticAt ℂ _ (e + c * ((l : ℂ) / (l / x₀)), (l : ℂ) / (l / x₀))
    rw [← hc.self_of_nhds]
    exact hR (x₀, e) z0 z1 z2

/-- **Away from the poles the map is the coordinate in the sum and the square of half the
difference.** -/
theorem exists_parameter_far {p : Fin (1 + 1) → AngleTorus}
    (hp : SymmetricProductSpace.mk p ∈ neckPairs l β C)
    (hfar : ∀ i, ε ≤ ‖centredLift (p i)‖) :
    ∃ (w : ℂ × ℂ) (j : ℂ × ℂ → SymmetricProductSpace AngleTorus (1 + 1)) (g : ℂ × ℂ → ℂ × ℂ),
      j w = SymmetricProductSpace.mk p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ j w ∧
      (∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w (I • v) =
        I • (show Fin (1 + 1) → ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w v)) ∧
      pairMap l ε β ∘ j =ᶠ[𝓝 w] (fun z => (z.1, centredProj z.2)) ∘ g ∧
      (∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z) ∧ Function.Bijective (fderiv ℝ g w) ∧
      DifferentiableAt ℂ g w := by
  obtain ⟨φ, k, hφ, ha, hb, hk⟩ := exists_chart_pair (p 0) (p 1)
  have hper : ∀ y : AngleTorus, y ∈ φ.source →
      φ y + k - centredLift y ∈ torusPeriods.lattice := fun y hy =>
    (centredProj_eq_iff _ _).1 (by rw [centredProj_centredLift, ← hk, φ.left_inv hy])
  have hlr : ∀ i, l / r ≤ ‖centredLift (p i)‖ := fun i => by
    linarith [hfar i, h.div_le, h.range.pos]
  obtain ⟨-, hs, hl⟩ := squeezeSum_mk hC hp
  rw [squeezeLift_of_le h (hlr 0), squeezeLift_of_le h (hlr 1)] at hs
  have hs0 := notMem_of_mem_offLattice two_pos hs
  have hne : ∀ i, centredLift (p i) ∉ torusPeriods.lattice := fun i =>
    centredLift_notMem (norm_pos_iff.1 (h.pos.trans (hl i)))
  set x₀ := φ (p 0) + k with hx₀
  set x₁ := φ (p 1) + k with hx₁
  set s := x₀ + x₁ with hsdef
  set t := (x₀ - x₁) / 2 with htdef
  have hm0 := hper _ ha
  have hm1 := hper _ hb
  have hsL : s ∉ torusPeriods.lattice := fun hh => hs0 (by
    have := sub_mem hh (add_mem hm0 hm1)
    convert this using 1
    rw [hsdef, hx₀, hx₁]; ring)
  have h1 : s / 2 + t ∉ torusPeriods.lattice := fun hh => hne 0 (by
    have := sub_mem hh hm0
    convert this using 1
    rw [htdef, hsdef, hx₀]; ring)
  have h2 : t - s / 2 ∉ torusPeriods.lattice := fun hh => hne 1 (by
    have := sub_mem (neg_mem hh) hm1
    convert this using 1
    rw [htdef, hsdef, hx₁]; ring)
  have h3 : t = 0 ∨ t + t ∉ torusPeriods.lattice := by
    by_cases heq : p 0 = p 1
    · exact Or.inl (by rw [htdef, hx₀, hx₁, heq]; simp)
    · refine Or.inr fun hh => heq ?_
      have : centredProj x₁ = centredProj x₀ := (centredProj_eq_iff _ _).2 (by
        convert hh using 1; rw [htdef]; ring)
      rw [hx₀, hx₁, ← hk, ← hk, φ.left_inv ha, φ.left_inv hb] at this
      exact this.symm
  obtain ⟨Φ, hΦ, hΦeq, hΦd⟩ := exists_pair_descent hsL h1 h2 h3
  set f : ℂ × ℂ → Fin (1 + 1) → ℂ :=
    fun z => ![z.2 ^ 2 / 4 - z.1 - k * z.2 + k ^ 2, 2 * k - z.2] with hf
  have hfval : ∀ a b : ℂ, f (((a - b) / 2) ^ 2, a + b) =
      coefficients (fun x : ℂ => x) (SymmetricProductSpace.mk ![a - k, b - k]) := by
    intro a b
    funext i
    rw [coefficients_mk, Fin.prod_univ_two]
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · simp [hf, Polynomial.coeff_zero_eq_eval_zero]
      ring
    · simp [hf, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ,
        Polynomial.coeff_X, Polynomial.coeff_C]
      ring
  have hfi : Function.Injective f := by
    intro u v huv
    have e1 := congrFun huv 1
    have e0 := congrFun huv 0
    simp [hf] at e1 e0
    refine Prod.ext ?_ e1
    rw [e1] at e0
    linear_combination -e0
  have hfc : ContDiff ℂ ω f := by
    refine contDiff_pi.2 fun i => ?_
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp only [hf, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  set w : ℂ × ℂ := (t ^ 2, s) with hw
  have hfw : f w = chart φ (SymmetricProductSpace.mk p) := by
    rw [hw, htdef, hsdef, hfval]
    show _ = coefficients φ (SymmetricProductSpace.mk p)
    rw [NICE.coefficients_mk_eq φ p]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [hx₀, hx₁]
  have hsrc : SymmetricProductSpace.mk p ∈ (chart φ).source := fun y hy => by
    obtain ⟨i, rfl⟩ := mem_points_mk.1 hy
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> assumption
  have hfd : Function.Bijective (fderiv ℂ f w) := by
    have hd : HasFDerivAt f (ContinuousLinearMap.pi ![(w.2 / 2 - k) •
        ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ,
        -ContinuousLinearMap.snd ℂ ℂ ℂ]) w := by
      refine hasFDerivAt_pi'.2 fun i => ?_
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · refine ((((hasFDerivAt_snd (𝕜 := ℂ) (p := w)).pow 2).mul_const ((4 : ℂ)⁻¹)).sub
          (hasFDerivAt_fst (𝕜 := ℂ)) |>.sub ((hasFDerivAt_snd (𝕜 := ℂ)).const_mul k) |>.add_const
            (k ^ 2)).congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        · ext <;> simp
          ring
        · simp [hf, div_eq_mul_inv]
      · refine ((hasFDerivAt_snd (𝕜 := ℂ) (p := w)).const_sub (2 * k)).congr_fderiv ?_
          |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
        · ext <;> simp
        · simp [hf]
    rw [hd.fderiv]
    have hinj : Function.Injective (ContinuousLinearMap.pi ![(w.2 / 2 - k) •
        ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ,
        -ContinuousLinearMap.snd ℂ ℂ ℂ]) := by
      intro u v huv
      have e1 := congrFun huv 1
      have e0 := congrFun huv 0
      simp at e1 e0
      refine Prod.ext ?_ e1
      rw [e1] at e0
      linear_combination -e0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (ContinuousLinearMap.pi ![(w.2 / 2 - k) •
        ContinuousLinearMap.snd ℂ ℂ ℂ - ContinuousLinearMap.fst ℂ ℂ ℂ,
        -ContinuousLinearMap.snd ℂ ℂ ℂ]).toLinearMap) (by simp)).1 hinj⟩
  obtain ⟨hjl, hjI⟩ := parameter_properties hφ hfc (hfw ▸ (chart φ).map_source hsrc) hfd
  set j := (chart (d := 1 + 1) φ).symm ∘ f with hjdef
  have hjw : j w = SymmetricProductSpace.mk p := by
    rw [hjdef, Function.comp_apply, hfw, (chart φ).left_inv hsrc]
  set g : ℂ × ℂ → ℂ × ℂ := fun z => ((l : ℂ) * Φ (z.2, z.1), z.2) with hg
  have hΦw : AnalyticAt ℂ Φ (w.2, w.1) := hΦ
  have hga : AnalyticAt ℂ g w :=
    (analyticAt_const.mul (AnalyticAt.comp (g := Φ) (f := fun z : ℂ × ℂ => (z.2, z.1)) hΦw
      (analyticAt_snd.prod analyticAt_fst))).prod analyticAt_snd
  refine ⟨w, j, g, hjw, hjl, hjI, ?_, ?_, ?_, hga.differentiableAt⟩
  · have hP : Tendsto j (𝓝 w) (𝓝 (SymmetricProductSpace.mk p)) := by
      rw [← hjw]; exact hjl.contMDiffAt.continuousAt
    have hmap : 𝓝 (SymmetricProductSpace.mk p : SymmetricProductSpace AngleTorus (1 + 1)) ≤
        Filter.map SymmetricProductSpace.mk (𝓝 p) := isOpenMap_mk.nhds_le p
    have hev : ∀ᶠ q in 𝓝 p, q 0 ∈ φ.source ∧ q 1 ∈ φ.source ∧ (∀ i, l / r ≤ ‖centredLift (q i)‖) ∧
        (SymmetricProductSpace.mk q : SymmetricProductSpace AngleTorus (1 + 1)) ∈ neckPairs l β C ∧
        coordinate torusPeriods (φ (q 0) + k + (φ (q 1) + k))
          ((φ (q 0) + k + (φ (q 1) + k)) / 2 + (φ (q 0) + k - (φ (q 1) + k)) / 2) =
          Φ (φ (q 0) + k + (φ (q 1) + k), ((φ (q 0) + k - (φ (q 1) + k)) / 2) ^ 2) := by
      have hlt : l / r < 1 / 8 := by linarith [h.div_le, h.range.le_quarter, h.range.pos]
      have hopen : ∀ i, ∀ᶠ q in 𝓝 p, l / r ≤ ‖centredLift ((q : Fin (1 + 1) → AngleTorus) i)‖ := by
        intro i
        filter_upwards [(continuous_apply i).continuousAt.eventually
          ((isClosed_norm_centredLift_le (a := l / r) (by linarith)).isOpen_compl.mem_nhds
            (show ¬‖centredLift (p i)‖ ≤ l / r by linarith [hfar i, h.div_le, h.range.pos]))]
          with q hq
        exact (not_le.1 hq).le
      have hc0 : ContinuousAt (fun q : Fin (1 + 1) → AngleTorus => φ (q 0) + k) p :=
        (ContinuousAt.comp (g := φ) (f := fun q : Fin (1 + 1) → AngleTorus => q 0) (x := p)
          (φ.continuousAt ha) (continuous_apply 0).continuousAt).add continuousAt_const
      have hc1 : ContinuousAt (fun q : Fin (1 + 1) → AngleTorus => φ (q 1) + k) p :=
        (ContinuousAt.comp (g := φ) (f := fun q : Fin (1 + 1) → AngleTorus => q 1) (x := p)
          (φ.continuousAt hb) (continuous_apply 1).continuousAt).add continuousAt_const
      filter_upwards [(continuous_apply 0).continuousAt.eventually (φ.open_source.mem_nhds ha),
        (continuous_apply 1).continuousAt.eventually (φ.open_source.mem_nhds hb),
        eventually_all.2 hopen,
        mk.continuous.continuousAt.eventually ((isOpen_neckPairs h hCo).mem_nhds hp),
        ((hc0.add hc1).prodMk ((hc0.sub hc1).div_const 2)).eventually hΦeq] with q a b c d e'
      exact ⟨a, b, c, d, e'⟩
    have htj : ∀ᶠ z in 𝓝 w, f z ∈ (chart φ).target :=
      hfc.continuous.continuousAt.eventually
        ((chart φ).open_target.mem_nhds (hfw ▸ (chart φ).map_source hsrc))
    filter_upwards [hP.eventually (Filter.eventually_of_mem
      (hmap (Filter.image_mem_map hev)) fun P hP => hP), htj] with z hz hzt
    obtain ⟨q, ⟨hq0, hq1, hqf, hqd, hqΦ⟩, hqz⟩ := hz
    set a := φ (q 0) + k
    set b := φ (q 1) + k
    have hcz : z = (((a - b) / 2) ^ 2, a + b) := hfi (by
      have h0 : chart φ (j z) = f z := (chart φ).right_inv hzt
      rw [← h0, ← hqz, hfval]
      show coefficients φ (SymmetricProductSpace.mk q) = _
      rw [NICE.coefficients_mk_eq φ q]
      refine congrArg _ (congrArg _ (funext fun i => ?_))
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> simp [a, b])
    show pairMap l ε β (j z) = ((g z).1, centredProj (g z).2)
    rw [← hqz, pairMap_eq_coordinate h hC hqd hqf]
    obtain ⟨-, hsq, hlq⟩ := squeezeSum_mk hC hqd
    rw [squeezeLift_of_le h (hqf 0), squeezeLift_of_le h (hqf 1)] at hsq
    have hd0 := hper _ hq0
    have hd1 := hper _ hq1
    have hdsum : a + b - (centredLift (q 0) + centredLift (q 1)) ∈ torusPeriods.lattice := by
      have := add_mem hd0 hd1
      convert this using 1
      ring
    have hnq : ∀ i, centredLift (q i) ∉ torusPeriods.lattice := fun i =>
      centredLift_notMem (norm_pos_iff.1 (h.pos.trans (hlq i)))
    refine Prod.ext ?_ ?_
    · show _ = (l : ℂ) * Φ (z.2, z.1)
      rw [hcz, ← hqΦ, show (a + b) / 2 + (a - b) / 2 = a by ring,
        coordinate_congr (notMem_of_mem_offLattice two_pos hsq) (hnq 0)
          (by rw [sub_add_cancel_left]; exact fun hh => hnq 1 (neg_mem_iff.1 hh)) hdsum hd0]
    · show centredProj _ = centredProj z.2
      rw [hcz]
      exact (centredProj_eq_iff _ _).2 hdsum
  · filter_upwards [hga.eventually_analyticAt] with z hz
    exact (hz.contDiffAt.restrict_scalars ℝ)
  · rw [(hga.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    set A := fderiv ℂ g w with hA
    show Function.Bijective A
    have hΦd' : fderiv ℂ Φ (w.2, w.1) (0, 1) ≠ 0 := by
      have := hΦw.differentiableAt.hasFDerivAt.comp_hasDerivAt w.1
        ((hasDerivAt_const w.1 w.2).prodMk (hasDerivAt_id w.1))
      have hd2 : deriv (fun u => Φ (s, u)) (t ^ 2) = fderiv ℂ Φ (w.2, w.1) (0, 1) := this.deriv
      exact hd2 ▸ hΦd
    have hval : ∀ v : ℂ × ℂ, A v = ((l : ℂ) * fderiv ℂ Φ (w.2, w.1) (v.2, v.1), v.2) := by
      intro v
      have hswap : HasFDerivAt (fun z : ℂ × ℂ => (z.2, z.1))
          ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) w :=
        (hasFDerivAt_snd (𝕜 := ℂ)).prodMk (hasFDerivAt_fst (𝕜 := ℂ))
      have hgd : HasFDerivAt g _ w :=
        ((hΦw.differentiableAt.hasFDerivAt.comp w hswap).const_mul (l : ℂ)).prodMk
          (hasFDerivAt_snd (𝕜 := ℂ))
      rw [hA, hgd.fderiv]
      simp
    have hinj : Function.Injective A := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hval] at hv
      obtain ⟨e0, e1⟩ := Prod.mk_eq_zero.1 hv
      have e0' := (mul_eq_zero.1 e0).resolve_left (Complex.ofReal_ne_zero.2 h.pos.ne')
      rw [show ((v.2, v.1) : ℂ × ℂ) = v.1 • ((0, 1) : ℂ × ℂ) from
        Prod.ext (by simp [e1]) (by simp), map_smul, smul_eq_zero] at e0'
      exact Prod.ext (e0'.resolve_right hΦd') e1
    exact ⟨hinj, LinearMap.injective_iff_surjective (f := A.toLinearMap) |>.1 hinj⟩

/-- **Every pair has parameters.** -/
theorem exists_parameter {P : SymmetricProductSpace AngleTorus (1 + 1)}
    (hP : P ∈ neckPairs l β C) :
    ∃ (w : ℂ × ℂ) (j : ℂ × ℂ → SymmetricProductSpace AngleTorus (1 + 1)) (g : ℂ × ℂ → ℂ × ℂ),
      j w = P ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) ∞ j w ∧
      (∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w (I • v) =
        I • (show Fin (1 + 1) → ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, Fin (1 + 1) → ℂ) j w v)) ∧
      pairMap l ε β ∘ j =ᶠ[𝓝 w] (fun z => (z.1, centredProj z.2)) ∘ g ∧
      (∀ᶠ z in 𝓝 w, ContDiffAt ℝ ∞ g z) ∧ Function.Bijective (fderiv ℝ g w) ∧
      (¬HasBandPoint l r P → DifferentiableAt ℂ g w) := by
  obtain ⟨p, rfl, hp | hp⟩ := exists_near_or_far ε P
  · exact exists_parameter_near h hCo hC hP hp
  · obtain ⟨w, j, g, a, b, c, d, e, f, g'⟩ := exists_parameter_far h hCo hC hP hp
    exact ⟨w, j, g, a, b, c, d, e, f, fun _ => g'⟩

end FloerAnalysis.PairBlend
