/-
Maps of the plane followed by the comparison map of a trivialised family: lifts and homotopy.
-/
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedFamily
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.DiffeoMultiplicity
import Canon.Lemmas.FloerAnalysis.EN.Bound

/-!
# The comparison map along discs

For a map `u` of the plane into `Sym^d(S)` the map `comparisonMap h Φ a ∘ u` records the points
of the surface that `u` passes through at the parameter `a`.  Where these are distinct it lifts
smoothly, and `du` is the image of the derivative of the lift by that of `tupleMap h Φ a`.  For
parameters in a ball around the base it is homotopic to `u` through Whitney discs, as it is the
identity off `W`.

## Main results

* `FloerAnalysis.exists_isLocalLift_comparisonMap`: the lift.
* `FloerAnalysis.planeDeriv_apply_of_pullbackPath`: the map followed by `Φ a` is holomorphic where
  `u` solves the pulled back equation.
* `FloerAnalysis.IsTrivialisedFamily.exists_homotopicWith_comparisonMap`: the homotopy.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.ModuliTransport Set Filter Function Metric SymmetricProductSpace

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [Nonempty S] in
/-- A curve of tuples with smooth entries is differentiable, with derivative entry by entry. -/
theorem mdifferentiableAt_tuple_curve {P : ℂ → Fin d → S} {z : ℂ}
    (hP : ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P y k) z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) (tupleModel d) P z ∧
      ∀ (ξ : ℂ) (k : Fin d), (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℂ) (tupleModel d) P z ξ) k =
        derivAt (fun y => P y k) z ξ := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (tupleModel d) P z := by
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    refine (contMDiffAt_iff_target (I' := tupleModel d)).2
      ⟨continuousAt_pi.2 fun k => (hP k).continuousAt, ?_⟩
    refine contMDiffAt_pi_space.2 fun k => ?_
    exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (x := P z k)).comp z (hP k)
  refine ⟨hd, fun ξ k => ?_⟩
  have hproj : MDifferentiableAt (tupleModel d) 𝓘(ℝ, ℂ) (fun f : Fin d → S => f k) (P z) :=
    ((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
      (M := fun _ : Fin d => S) k) (P z)).mdifferentiableAt (by simp)
  have h1 := ContinuousLinearMap.ext_iff.1 (mfderiv_comp z hproj hd) ξ
  exact (mfderiv_tuple_apply k (P z) _).symm.trans h1.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → Type*}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (T a) d}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Where the comparison value of a smooth map has distinct points it lifts smoothly, and the
derivative of the map is the image of that of the lift by `tupleMap h Φ a`. -/
theorem exists_isLocalLift_comparisonMap (a : E) {u : ℂ → SymmetricProductSpace S d} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ u Ω) {z : ℂ} (hz : z ∈ Ω)
    {p : Fin d → S} (hp : mk p = comparisonMap h Φ a (u z)) (hinj : Injective p) :
    ∃ W P, z ∈ W ∧ IsLocalLift (fun y => comparisonMap h Φ a (u y)) W P ∧ P z = p ∧
      ∀ y ∈ W, ∀ ξ : ℂ,
        mfderiv (tupleModel d) 𝓘(ℝ, Fin d → ℂ) (tupleMap h Φ a) (P y)
          (fun k => derivAt (fun y => P y k) y ξ) = planeDeriv u y ξ := by
  set v : ℂ → SymmetricProductSpace (T a) d := fun y => Φ a (u y) with hv
  have hvs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ v Ω := (Φ a).contMDiff.comp_contMDiffOn hu
  have hq : mk (fun k => h a (p k)) = v z := by
    show _ = Φ a (u z)
    rw [← map_comparisonMap (h := h) a (u z), ← hp, SymmetricProductSpace.map_mk]
    rfl
  obtain ⟨W, Q, hW, hzW, hWΩ, hQz, hQs, hQ, hQd, -⟩ :=
    exists_smoothLift hΩ hvs hz hq ((h a).injective.comp hinj)
  set P : ℂ → Fin d → S := fun y k => (h a).symm (Q y k) with hP
  have hPQ : ∀ y k, h a (P y k) = Q y k := fun y k => (h a).apply_symm_apply _
  have hPs : ∀ y ∈ W, ∀ k, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y => P y k) y := fun y hy k =>
    ((h a).symm.contMDiff _).comp y (((hQs k) y hy).contMDiffAt (hW.mem_nhds hy))
  have hmkP : ∀ y ∈ W, mk (P y) = comparisonMap h Φ a (u y) := fun y hy => by
    rw [comparisonMap, show Φ a (u y) = mk (Q y) from (hQ y hy).1.symm,
      SymmetricProductSpace.map_mk]
    rfl
  refine ⟨W, P, hzW, ⟨hW, fun y hy => ⟨hmkP y hy,
    (h a).symm.injective.comp (hQ y hy).2, fun k => (hPs y hy k).mdifferentiableAt (by simp),
      fun ξ => ?_⟩⟩, ?_, fun y hy ξ => ?_⟩
  · have hev : (fun y => comparisonMap h Φ a (u y)) =ᶠ[𝓝 y] fun y => mk (P y) := by
      filter_upwards [hW.mem_nhds hy] with t ht
      exact (hmkP t ht).symm
    obtain ⟨hPd, hPk⟩ := mdifferentiableAt_tuple_curve (hPs y hy)
    have hmk' : MDifferentiableAt (tupleModel d) 𝓘(ℝ, Fin d → ℂ)
        (mk : (Fin d → S) → SymmetricProductSpace S d) (P y) :=
      (contMDiff_mk_real _).mdifferentiableAt one_ne_zero
    rw [planeDeriv, hev.mfderiv_eq]
    refine Eq.trans ?_ (ContinuousLinearMap.ext_iff.1 (mfderiv_comp y hmk' hPd) ξ).symm
    exact congrArg (mkDeriv (P y)) (funext fun k => (hPk ξ k).symm)
  · exact funext fun k => by rw [hP]; simp only; rw [hQz, (h a).symm_apply_apply]
  · have hθ : tupleMap h Φ a (P y) = u y := tupleMap_eq_of_comparisonMap (hmkP y hy).symm
    refine ModuliTransport.mfderiv_injective (Φ a) _ ?_
    rw [mfderiv_apply_tupleMap, hθ]
    have hcomp : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (u y) (planeDeriv u y ξ) =
        planeDeriv v y ξ :=
      (ContinuousLinearMap.ext_iff.1 (mfderiv_comp y ((Φ a).mdifferentiable (by simp) _)
        (((hu y (hWΩ hy)).contMDiffAt (hΩ.mem_nhds (hWΩ hy))).mdifferentiableAt (by simp))) ξ).symm
    erw [hcomp, ← hQd y hy ξ]
    refine (congrArg (fun q => mkDeriv q _) (funext (hPQ y))).trans (congrArg (mkDeriv (Q y)) ?_)
    funext k
    have hk := ContinuousLinearMap.ext_iff.1 (mfderiv_comp y
      ((h a).mdifferentiable (by simp) (P y k)) ((hPs y hy k).mdifferentiableAt (by simp))) ξ
    rw [show ((h a) ∘ fun y => P y k) = fun y => Q y k from funext fun t => hPQ t k] at hk
    exact hk.symm

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A map of the plane that solves the equation of the pulled back complex structure at a point
goes to a map with complex linear derivative there. -/
theorem planeDeriv_apply_of_pullbackPath (a : E) {u : ℂ → SymmetricProductSpace S d} {z : ℂ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u z) {s : ℝ}
    (heq : planeDeriv u z Complex.I =
      pullbackPath (Φ a) (complexStructurePath (SymmetricProductSpace (T a) d)) s (u z)
        (planeDeriv u z 1)) :
    planeDeriv (fun y => Φ a (u y)) z Complex.I =
      Complex.I • planeDeriv (fun y => Φ a (u y)) z 1 := by
  have hcomp : ∀ ξ : ℂ, planeDeriv (fun y => Φ a (u y)) z ξ = (show Fin d → ℂ from
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ a) (u z) (planeDeriv u z ξ)) := fun ξ =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_comp z ((Φ a).mdifferentiable (by simp) _) hu) ξ
  rw [hcomp, hcomp, heq]
  exact intertwines_pullbackPath (Φ a) _ s (u z) (planeDeriv u z 1)

namespace IsTrivialisedFamily

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {a₀ a : E} {r : ℝ} {W : Set (SymmetricProductSpace S d)}
  (hF : IsTrivialisedFamily h Φ g g' U a₀ W)

include hF

/-- The diffeomorphisms of the surfaces keep the orientation. -/
theorem isOrientationPreservingOn (ha : a ∈ U) (hg : IsInvariantI g) :
    IsOrientationPreservingOn (h a) univ := fun x _ => by
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h a) x with hL
  have h1 : (g' a).inner (h a x) (Complex.I * L 1) (L Complex.I) =
      g.inner x (Complex.I * 1) Complex.I := hF.area_eq a ha x 1 Complex.I
  have h2 := inner_I_mul_eq (g := g' a) (hF.invariant a ha) (h a x) (L 1) (L Complex.I)
  have h3 := inner_I_mul_eq (g := g) hg x 1 Complex.I
  refine lt_of_lt_of_eq ?_ (det_eq_im_conj_mul L).symm
  refine pos_of_mul_pos_right (lt_of_lt_of_eq ?_ (h2.symm.trans (h1.trans h3)).symm)
    (inner_one_pos _).le
  exact mul_pos (inner_one_pos x) (by simp)

variable [CompactSpace S]

/-- **The homotopy.**  For a parameter in a ball in `U` around the base, the comparison map
carries a Whitney disc of sets off `W` to a Whitney disc that is homotopic to it. -/
theorem exists_homotopicWith_comparisonMap (hr : ball a₀ r ⊆ U) (ha : a ∈ ball a₀ r)
    {A B : Set (SymmetricProductSpace S d)} (hAW : Disjoint A W) (hBW : Disjoint B W)
    {x y : SymmetricProductSpace S d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hu : IsWhitneyDisk A B x y u) :
    ∃ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      (∀ z, w z = comparisonMap h Φ a (u z)) ∧ IsWhitneyDisk A B x y w ∧
      ContinuousMap.HomotopicWith u w (IsWhitneyDisk A B x y) := by
  have hT : CompactSpace (SymmetricProductSpace S d) :=
    ⟨by rw [← mk_surjective.range_eq]; exact isCompact_range SymmetricProductSpace.mk.continuous⟩
  set γ : unitInterval → E := fun s => a₀ + (s : ℝ) • (a - a₀) with hγdef
  have hγc : Continuous γ := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hγB : ∀ s, γ s ∈ ball a₀ r := fun s => by
    rw [mem_ball, dist_eq_norm, hγdef, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg s.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2)
      (by rwa [← dist_eq_norm])
  set F : unitInterval × SymmetricProductSpace S d → unitInterval × SymmetricProductSpace S d :=
    fun q => (q.1, (Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) q.2)) with hFdef
  have hFc : Continuous F := by
    refine continuous_fst.prodMk ?_
    refine ((IsOpenQuotientMap.id (X := unitInterval)).prodMap
      (isOpenQuotientMap_mk (S := S) (d := d))).isQuotientMap.continuous_iff.2 ?_
    have hc : Continuous fun q : unitInterval × (Fin d → S) => tupleMap h Φ (γ q.1) q.2 :=
      hF.contMDiffOn_tupleMap.continuousOn.comp_continuous
        ((hγc.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨hr (hγB q.1), mem_univ _⟩
    refine hc.congr fun q => ?_
    show tupleMap h Φ (γ q.1) q.2 =
      (Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) (SymmetricProductSpace.mk q.2))
    rw [SymmetricProductSpace.map_mk]
    rfl
  have hΦ : ∀ (b : E) (x : SymmetricProductSpace S d),
      (Φ b).symm (SymmetricProductSpace.map (h b) (comparisonMap h Φ b x)) = x := fun b x => by
    rw [map_comparisonMap, Diffeomorph.symm_apply_apply]
  let e : unitInterval × SymmetricProductSpace S d ≃ unitInterval × SymmetricProductSpace S d :=
    { toFun := F
      invFun := fun q => (q.1, comparisonMap h Φ (γ q.1) q.2)
      left_inv := fun q => Prod.ext rfl (by
        obtain ⟨p, hp⟩ := mk_surjective q.2
        show comparisonMap h Φ (γ q.1)
          ((Φ (γ q.1)).symm (SymmetricProductSpace.map (h (γ q.1)) q.2)) = q.2
        rw [← hp, SymmetricProductSpace.map_mk]
        exact comparisonMap_tupleMap (γ q.1) p)
      right_inv := fun q => Prod.ext rfl (hΦ _ _) }
  set H : C(unitInterval × closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
    ⟨fun q => comparisonMap h Φ (γ q.1) (u q.2), continuous_snd.comp
      ((Continuous.homeoOfEquivCompactToT2 (f := e) hFc).symm.continuous.comp
        (continuous_fst.prodMk (u.continuous.comp continuous_snd)))⟩ with hH
  have hfix : ∀ s, ∀ q ∈ A ∪ B, comparisonMap h Φ (γ s) q = q := fun s q hq =>
    hF.comparisonMap_of_notMem (hr (hγB s)) fun hqW => hq.elim
      (fun h' => disjoint_left.1 hAW h' hqW) fun h' => disjoint_left.1 hBW h' hqW
  obtain ⟨hx, hy, hA, hB⟩ := hu
  have hxA : x ∈ A := hx ⟨-Complex.I, by simp⟩ rfl ▸ hA ⟨-Complex.I, by simp⟩ (by simp) (by simp)
  have hyA : y ∈ A := hy ⟨Complex.I, by simp⟩ rfl ▸ hA ⟨Complex.I, by simp⟩ (by simp) (by simp)
  have hW : ∀ s, IsWhitneyDisk A B x y (H.curry s) := fun s => by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hre => ?_, fun z hz hre => ?_⟩
    · show comparisonMap h Φ (γ s) (u z) = x
      rw [hx z hz, hfix s x (Or.inl hxA)]
    · show comparisonMap h Φ (γ s) (u z) = y
      rw [hy z hz, hfix s y (Or.inl hyA)]
    · show comparisonMap h Φ (γ s) (u z) ∈ A
      rw [hfix s _ (Or.inl (hA z hz hre))]
      exact hA z hz hre
    · show comparisonMap h Φ (γ s) (u z) ∈ B
      rw [hfix s _ (Or.inr (hB z hz hre))]
      exact hB z hz hre
  refine ⟨H.curry 1, fun z => ?_, hW 1, ⟨{
    toContinuousMap := H
    map_zero_left := fun z => ?_
    map_one_left := fun _ => rfl
    prop' := hW }⟩⟩
  · show comparisonMap h Φ (γ 1) (u z) = _
    simp [hγdef]
  · show comparisonMap h Φ (γ 0) (u z) = u z
    simpa [hγdef] using hF.comparisonMap_base _

end IsTrivialisedFamily

end FloerAnalysis
