/-
Functions of the two points of a curve in the disc of the coordinate.
-/
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.LINK.FreePairFunctions
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PointEnergy
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Holomorphic functions of the two points in the disc

A continuous symmetric function of the two values in the disc is continuous along a curve that
keeps exactly two points there.  Where the curve lifts, its derivative is that of the function
along the two entries.  So on a curve of a free neck model the product is holomorphic, and so is
the twisted sum where the product is of the order of `t ^ 40`; finitely many repeated times are
removable.

## Main results

* `FloerAnalysis.Link.differentiableOn_discValues_comp`: the general statement.
* `FloerAnalysis.Link.IsFreeNeckModel.differentiableOn_discProd`: the product.
* `FloerAnalysis.Link.IsFreeNeckModel.differentiableOn_discPairSum`: the twisted sum.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}
  {c : BoundaryCoordinates X 1} {δ : ℝ} {g : Multiset ℂ → ℂ} {G : ℂ × ℂ → ℂ}

omit [RiemannSurface X] in
open Classical in
/-- Two entries are in the disc when two points are. -/
theorem exists_pair_mem {p : Fin (d + 1) → X}
    (h : (points (SymmetricProductSpace.mk p)).countP (· ∈ coordDisc c δ) = 2) :
    ∃ i j, i ≠ j ∧ p i ∈ coordDisc c δ ∧ p j ∈ coordDisc c δ ∧
      ∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc c δ := by
  rw [points_mk, ← Fin.univ_val_map, Multiset.countP_map, ← Finset.filter_val] at h
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.1
    (h : (Finset.univ.filter fun n => p n ∈ coordDisc c δ).card = 2)
  have hmem : ∀ n, p n ∈ coordDisc c δ ↔ n = i ∨ n = j := fun n => by
    simpa using Finset.ext_iff.1 he n
  exact ⟨i, j, hij, (hmem i).2 (Or.inl rfl), (hmem j).2 (Or.inr rfl),
    fun n hni hnj hn => ((hmem n).1 hn).elim hni hnj⟩

omit [RiemannSurface X] in
/-- An entry that is outside the closed disc, or inside, stays so. -/
theorem eventually_mem_coordDisc_iff {p₀ : Fin (d + 1) → X}
    (hfr : ∀ n, p₀ n ∈ coordDisc c δ ∨ p₀ n ∉ closure (coordDisc c δ)) :
    ∀ᶠ p in 𝓝 p₀, ∀ n, p n ∈ coordDisc c δ ↔ p₀ n ∈ coordDisc c δ := by
  refine eventually_all.2 fun n => ?_
  rcases hfr n with hn | hn
  · filter_upwards [(continuous_apply n).continuousAt.eventually
      ((isOpen_coordDisc c δ).mem_nhds hn)] with p hp using iff_of_true hp hn
  · filter_upwards [(continuous_apply n).continuousAt.eventually
      (isClosed_closure.isOpen_compl.mem_nhds hn)] with p hp using
        iff_of_false (fun h => hp (subset_closure h)) fun h => hn (subset_closure h)

omit [RiemannSurface X] in
open Classical in
/-- A symmetric continuous function of the two values is continuous at a tuple with two points in
the disc and none on its boundary. -/
theorem continuousAt_discValues_comp (hg : ∀ a b, g {a, b} = G (a, b))
    {y : SymmetricProductSpace X (d + 1)}
    (h2 : (points y).countP (· ∈ coordDisc c δ) = 2)
    (hfr : ∀ a ∈ points y, a ∈ coordDisc c δ ∨ a ∉ closure (coordDisc c δ))
    (hG : ∀ a ∈ discValues c δ y, ∀ b ∈ discValues c δ y, ContinuousAt G (a, b)) :
    ContinuousAt (fun y => g (discValues c δ y)) y := by
  obtain ⟨p, rfl⟩ := mk_surjective y
  obtain ⟨i, j, hij, hi, hj, hout⟩ := exists_pair_mem h2
  have hev : (fun p' => g (discValues c δ (SymmetricProductSpace.mk p'))) =ᶠ[𝓝 p]
      fun p' => G (c.coord 0 (p' i), c.coord 0 (p' j)) := by
    filter_upwards [eventually_mem_coordDisc_iff
      fun n => hfr _ (mem_points_mk.2 ⟨n, rfl⟩)] with p' hp'
    rw [discValues_mk hij ((hp' i).2 hi) ((hp' j).2 hj)
      fun n h1 h2 h => hout n h1 h2 ((hp' n).1 h), hg]
  have hval : ∀ n, p n ∈ coordDisc c δ →
      c.coord 0 (p n) ∈ discValues c δ (SymmetricProductSpace.mk p) := fun n hn =>
    Multiset.mem_map.2 ⟨p n, Multiset.mem_filter.2 ⟨mem_points_mk.2 ⟨n, rfl⟩, hn⟩, rfl⟩
  have hpair : ContinuousAt (fun p' : Fin (d + 1) → X => (c.coord 0 (p' i), c.coord 0 (p' j))) p :=
    (((c.coord 0).continuousAt hi.1).comp (f := fun p' : Fin (d + 1) → X => p' i)
      (continuous_apply i).continuousAt).prodMk
    (((c.coord 0).continuousAt hj.1).comp (f := fun p' : Fin (d + 1) → X => p' j)
      (continuous_apply j).continuousAt)
  have hcomp : ContinuousAt
      ((fun y => g (discValues c δ y)) ∘ SymmetricProductSpace.mk) p :=
    ((hG _ (hval i hi) _ (hval j hj)).comp
      (f := fun p' : Fin (d + 1) → X => (c.coord 0 (p' i), c.coord 0 (p' j))) hpair).congr
        hev.symm
  have hmap : map (SymmetricProductSpace.mk : (Fin (d + 1) → X) → _) (𝓝 p) =
      𝓝 (SymmetricProductSpace.mk p) :=
    le_antisymm (SymmetricProductSpace.mk.continuous.tendsto p)
      (SymmetricProductSpace.isOpenMap_mk.nhds_le p)
  rw [ContinuousAt, ← hmap, tendsto_map'_iff]
  exact hcomp

variable [Nonempty X] {u : ℂ → SymmetricProductSpace X (d + 1)} {Ω : Set ℂ}

/-- **Functions of the two values along a curve.**  Let a curve keep two points in the disc and
none on its boundary, with finitely many repeated times, and let a symmetric function, real
differentiable at its values, have complex linear derivative along its lifts.  Then it is
holomorphic along the curve. -/
theorem differentiableOn_discValues_comp (hg : ∀ a b, g {a, b} = G (a, b)) (hΩ : IsOpen Ω)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ u Ω)
    (hfin : {w ∈ Ω | ¬ (points (u w)).Nodup}.Finite)
    (h2 : ∀ w ∈ Ω, ∀ [DecidablePred (· ∈ coordDisc c δ)],
      (points (u w)).countP (· ∈ coordDisc c δ) = 2)
    (hfr : ∀ w ∈ Ω, ∀ a ∈ points (u w), a ∈ coordDisc c δ ∨ a ∉ closure (coordDisc c δ))
    (hG : ∀ w ∈ Ω, ∀ a ∈ discValues c δ (u w), ∀ b ∈ discValues c δ (u w),
      DifferentiableAt ℝ G (a, b))
    (hCR : ∀ w ∈ Ω, ∀ (p : Fin (d + 1) → X) (a b : Fin (d + 1) → ℂ) (i j : Fin (d + 1)),
      IsVectorLift u w p a b → i ≠ j → p i ∈ coordDisc c δ → p j ∈ coordDisc c δ →
      (∀ n, n ≠ i → n ≠ j → p n ∉ coordDisc c δ) →
      fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))
          (Stab.planeDeriv (c.coord 0) (p i) (b i), Stab.planeDeriv (c.coord 0) (p j) (b j)) =
        Complex.I * fderiv ℝ G (c.coord 0 (p i), c.coord 0 (p j))
          (Stab.planeDeriv (c.coord 0) (p i) (a i), Stab.planeDeriv (c.coord 0) (p j) (a j))) :
    DifferentiableOn ℂ (fun w => g (discValues c δ (u w))) Ω := by
  classical
  have hc : ContinuousOn (fun w => g (discValues c δ (u w))) Ω := fun w hw =>
    (continuousAt_discValues_comp hg (h2 w hw) (hfr w hw)
      fun a ha b hb => (hG w hw a ha b hb).continuousAt).comp_continuousWithinAt
        (hu.continuousOn w hw)
  intro w hw
  suffices hoff : ∀ z ∈ Ω, z ∉ {y ∈ Ω | ¬ (points (u y)).Nodup} →
      DifferentiableAt ℂ (fun w => g (discValues c δ (u w))) z by
    have hcl : IsClosed ({y ∈ Ω | ¬ (points (u y)).Nodup} \ {w}) :=
      (hfin.subset Set.diff_subset).isClosed
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (hc.continuousAt (hΩ.mem_nhds hw))).differentiableAt.differentiableWithinAt
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds hw),
      mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds fun h => h.2 rfl),
      self_mem_nhdsWithin] with z hz hzS hzw
    exact hoff z hz fun h => hzS ⟨h, hzw⟩
  intro z hz hzn
  have hn : (points (u z)).Nodup := not_not.1 fun h => hzn ⟨hz, h⟩
  obtain ⟨W, Q, hzW, hQ⟩ := exists_isLocalLift hΩ hu hz hn
  obtain ⟨hmk, hinj, hmd, hd⟩ := hQ.2 z hzW
  have hl : IsVectorLift u z (Q z) (fun n => derivAt (fun y => Q y n) z 1)
      (fun n => derivAt (fun y => Q y n) z Complex.I) := ⟨hmk, hinj, hd 1, hd Complex.I⟩
  obtain ⟨i, j, hij, hi, hj, hout⟩ := exists_pair_mem (p := Q z) (c := c) (δ := δ)
    (by rw [hmk]; exact h2 z hz)
  have hQc : ContinuousAt Q z := continuousAt_pi.2 fun n => (hmd n).continuousAt
  have hev : (fun y => g (discValues c δ (u y))) =ᶠ[𝓝 z]
      fun y => G (c.coord 0 (Q y i), c.coord 0 (Q y j)) := by
    filter_upwards [hQ.1.mem_nhds hzW, hQc.eventually (eventually_mem_coordDisc_iff fun n =>
      hfr z hz _ (hmk ▸ mem_points_mk.2 ⟨n, rfl⟩))] with y hy hy'
    rw [← (hQ.2 y hy).1, discValues_mk hij ((hy' i).2 hi) ((hy' j).2 hj)
      fun n h1 h2 h => hout n h1 h2 ((hy' n).1 h), hg]
  have hder : ∀ n, Q z n ∈ (c.coord 0).source → HasFDerivAt (fun y => c.coord 0 (Q y n))
      ((Stab.planeDeriv (c.coord 0) (Q z n) : ℂ →L[ℝ] ℂ).comp
        (derivAt (fun y => Q y n) z)) z := fun n hn =>
    hasMFDerivAt_iff_hasFDerivAt.1
      (((mdifferentiable_real_of_mem_maximalAtlas (c.coord_mem 0)).mdifferentiableAt
        hn).hasMFDerivAt.comp z (hmd n).hasMFDerivAt)
  have hval : ∀ n, Q z n ∈ coordDisc c δ →
      c.coord 0 (Q z n) ∈ discValues c δ (u z) := fun n hn => by
    rw [← hmk]
    exact Multiset.mem_map.2 ⟨Q z n, Multiset.mem_filter.2 ⟨mem_points_mk.2 ⟨n, rfl⟩, hn⟩, rfl⟩
  have hF := ((hG z hz _ (hval i hi) _ (hval j hj)).hasFDerivAt.comp z
    ((hder i hi.1).prodMk (hder j hj.1))).congr_of_eventuallyEq hev
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩
  rw [hF.fderiv, smul_eq_mul]
  exact hCR z hz (Q z) _ _ i j hl hij hi hj hout

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η t : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {h : IsFreeScale τ (t ^ 40)}
  {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {v : ℂ → SymmetricProductSpace P.D.Surface (P.D.d + 1)}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (hδ : t ^ 6 ≤ δ) (hδ2 : δ ≤ 2)
  (hΩ : IsOpen Ω) (hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) ∞ v Ω)
  (hfin : {w ∈ Ω | ¬ (points (v w)).Nodup}.Finite)
  (h2 : ∀ w ∈ Ω, ∀ [DecidablePred (· ∈ coordDisc S.coord δ)],
    (points (v w)).countP (· ∈ coordDisc S.coord δ) = 2)
  (hfr : ∀ w ∈ Ω, ∀ a ∈ points (v w),
    a ∈ coordDisc S.coord δ ∨ a ∉ closure (coordDisc S.coord δ))
  (hre : ∀ w ∈ Ω, w.re ∈ Icc (0 : ℝ) 1)
  (heq : ∀ w ∈ Ω, ∀ (p : Fin (P.D.d + 1) → P.D.Surface) (a b : Fin (P.D.d + 1) → ℂ),
    IsVectorLift v w p a b → J' w.re (SymmetricProductSpace.mk p) (mkDeriv p a) = mkDeriv p b)

include hM hδ hδ2 hΩ hv hfin h2 hfr hre heq

/-- **The product is holomorphic.** -/
theorem IsFreeNeckModel.differentiableOn_discProd :
    DifferentiableOn ℂ (fun w => (discValues S.coord δ (v w)).prod) Ω := by
  have hd : ∀ q : ℂ × ℂ, HasFDerivAt (fun q : ℂ × ℂ => q.1 * q.2)
      (q.1 • ContinuousLinearMap.snd ℝ ℂ ℂ + q.2 • ContinuousLinearMap.fst ℝ ℂ ℂ) q := fun q =>
    hasFDerivAt_fst.mul hasFDerivAt_snd
  refine differentiableOn_discValues_comp (g := Multiset.prod) (G := fun q => q.1 * q.2)
    (fun a b => by simp) hΩ hv hfin h2 hfr (fun w _ a _ b _ => (hd (a, b)).differentiableAt)
    fun w hw p a b i j hl hij hi hj hout => ?_
  obtain ⟨-, hprod⟩ := hM.apply_pair (hre w hw) hδ hδ2 hij hi hj hout hl.2.1
    (heq w hw p a b hl)
  simp only [(hd _).fderiv, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  exact hprod

open Classical in
/-- **The twisted sum is holomorphic** where the product is between `C₁` and `C₂` times `t ^ 40`
and the other points with the centre form tuples of `O`. -/
theorem IsFreeNeckModel.differentiableOn_discPairSum
    (hO : ∀ w ∈ Ω, ∀ x : SymmetricProductSpace P.D.Surface P.D.d,
      points x = S.coord.point 0 ::ₘ (points (v w)).filter (· ∉ coordDisc S.coord δ) → x ∈ O)
    {C₁ C₂ : ℝ} (hC₁ : 2 * t ≤ C₁) (hC₂ : t * C₂ ≤ 1)
    (hlo : ∀ w ∈ Ω, C₁ * t ^ 40 ≤ ‖(discValues S.coord δ (v w)).prod‖)
    (hhi : ∀ w ∈ Ω, ‖(discValues S.coord δ (v w)).prod‖ ≤ C₂ * t ^ 40) :
    DifferentiableOn ℂ (fun w => pairSum β (discValues S.coord δ (v w))) Ω := by
  refine differentiableOn_discValues_comp (g := pairSum β)
    (G := fun q => pairSum β {q.1, q.2}) (fun a b => rfl) hΩ hv hfin h2 hfr
    (fun w hw a ha b hb => ?_) fun w hw p a b i j hl hij hi hj hout => ?_
  · have hcut : ∀ x : ℂ, DifferentiableAt ℝ (fun x : ℂ => β ‖x‖) x := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · refine (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [ball_mem_nhds (0 : ℂ) (pow_pos hM.pos 10)] with y hy
        exact hM.beta_one _ (mem_ball_zero_iff.1 hy).le
      · exact (hM.contDiff_beta.differentiable (by simp) _).comp x
          (differentiableAt_id.norm ℝ hx)
    have he : (fun q : ℂ × ℂ => pairSum β {q.1, q.2}) =
        fun q => (β ‖q.2‖ : ℂ) * q.1 + (β ‖q.1‖ : ℂ) * q.2 := funext fun q => pairSum_pair β _ _
    rw [he]
    exact ((Complex.ofRealCLM.differentiableAt.comp _ ((hcut b).comp (a, b) differentiableAt_snd)).mul
      differentiableAt_fst).add
      ((Complex.ofRealCLM.differentiableAt.comp _ ((hcut a).comp (a, b) differentiableAt_fst)).mul
      differentiableAt_snd)
  · have hval : discValues S.coord δ (v w) = {S.coord.coord 0 (p i), S.coord.coord 0 (p j)} :=
      hl.1 ▸ discValues_mk hij hi hj hout
    have hprod : (discValues S.coord δ (v w)).prod =
        S.coord.coord 0 (p i) * S.coord.coord 0 (p j) := by rw [hval]; simp
    exact hM.apply_pairSum (hre w hw) hδ hδ2 hij hi hj hout hl.2.1
      (fun x hx => hO w hw x (hl.1 ▸ hx)) hC₁ hC₂ (hprod ▸ hlo w hw) (hprod ▸ hhi w hw)
      (heq w hw p a b hl)

end FloerAnalysis.Link

end
