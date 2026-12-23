/-
A point of the surface at which countably many holomorphic discs cross the divisor transversally.
-/
import Canon.Lemmas.FloerAnalysis.EN.Bound
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.Lemmas.FloerAnalysis.REG.StripDisc
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.HolomorphicIn
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# A regular point for countably many discs

Away from the diagonal a smooth disc lifts locally to tuples of maps into the surface, and it
meets the diagonal at finitely many points if it is holomorphic near it.  By Sard's theorem for
maps between surfaces, almost every point of the surface is a value of no entry at a critical
point and lies on no tuple of the diagonal that the disc takes.  Off the curves all crossings of
the divisor of such a point are transverse, so their number is at least the multiplicity of the
class.  So in every nonempty open set one point is counted enough by countably many discs at
once.

## Main results

* `FloerAnalysis.Bubble.isChartNull_image_of_det_eq_zero`: critical values are null.
* `FloerAnalysis.Bubble.exists_mem_forall_regular`: a common regular point of maps of the disc.
* `FloerAnalysis.Bubble.exists_mem_forall_le_ncard_preimage`: the point.
-/

open Set Filter Metric MeasureTheory
open HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The values of a map of the plane into a surface at points where its derivative is singular
form a null set. -/
theorem isChartNull_image_of_det_eq_zero {f : ℂ → S} {s : Set ℂ}
    (hf : ∀ z ∈ s, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (h0 : ∀ z ∈ s, (derivAt f z).det = 0) : IsChartNull (f '' s) := by
  intro c
  set φ := chartAt ℂ c
  have hd : ∀ z ∈ {z ∈ s | f z ∈ φ.source}, ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => φ (f z)) L z ∧ L.det = 0 := by
    rintro z ⟨hz, hzφ⟩
    set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (f z) with hB
    refine ⟨B.comp (derivAt f z), hasMFDerivAt_iff_hasFDerivAt.1
      ((((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hzφ).hasMFDerivAt).comp z
        (hf z hz).hasMFDerivAt), ?_⟩
    have h : (derivAt f z : ℂ →ₗ[ℝ] ℂ).det = 0 := h0 z hz
    change ((B : ℂ →ₗ[ℝ] ℂ).comp (derivAt f z : ℂ →ₗ[ℝ] ℂ)).det = 0
    rw [LinearMap.det_comp, h, mul_zero]
  choose! L hL hL0 using hd
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun z hz => (hL z hz).hasFDerivWithinAt) hL0)
  rintro _ ⟨_, ⟨⟨z, hz, rfl⟩, hzφ⟩, rfl⟩
  exact ⟨z, ⟨hz, hzφ⟩, rfl⟩

variable [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}
  {V : Set (SymmetricProductSpace S d)}

/-- For a map of the disc holomorphic near the diagonal and off it on the circle, all points of
the surface outside a null set are met, in the open disc, only off the diagonal and on regular
points of the entries of local lifts. -/
theorem exists_isChartNull_forall_regular (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → (points (diskExtension u z)).Nodup) (hhol : IsHolomorphicIn V u) :
    ∃ E : Set S, IsChartNull E ∧ ∀ p ∉ E, ∀ z ∈ ball (0 : ℂ) 1,
      p ∈ points (diskExtension u z) → ∃ W P k, z ∈ W ∧ IsLocalLift (diskExtension u) W P ∧
        P z k = p ∧ (derivAt (fun z => P z k) z).det ≠ 0 := by
  set f := diskExtension u with hf
  set Z : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ¬ (points (f z)).Nodup}
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f (ball 0 1) := hhol.contMDiffOn
  obtain ⟨W, P, hWP, hcover⟩ := exists_countable_lifts (u := f) (T := ball (0 : ℂ) 1 \ Z)
    fun z hz => exists_isLocalLift isOpen_ball hsm hz.1 (not_not.1 fun h => hz.2 ⟨hz.1, h⟩)
  set C : ℕ × Fin d → Set ℂ := fun n =>
    {z ∈ W n.1 | (derivAt (fun z => P n.1 z n.2) z).det = 0}
  refine ⟨(⋃ z ∈ Z, {p : S | p ∈ points (f z)}) ∪
      ⋃ n : ℕ × Fin d, (fun z => P n.1 z n.2) '' C n,
    (isChartNull_of_countable ((finite_diagonalPreimage_of_nodup_sphere hV hdiag hbd hsm
      hhol.equation).countable.biUnion
      fun z _ => (Multiset.finite_toSet _).countable)).union (isChartNull_iUnion fun n =>
      isChartNull_image_of_det_eq_zero (fun z hz => ((hWP n.1).2 z hz.1).2.2.1 n.2)
        fun z hz => hz.2), fun p hp z hz hpz => ?_⟩
  simp only [mem_union, mem_iUnion, not_or, not_exists, mem_image] at hp
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hcover ⟨hz, fun hzZ => hp.1 z hzZ hpz⟩)
  obtain ⟨k, hk⟩ := mem_points_mk.1 (((hWP n).2 z hn).1.symm ▸ hpz : p ∈ points (mk (P n z)))
  exact ⟨W n, P n, k, hn, hWP n, hk, fun h => hp.2 (n, k) z ⟨⟨hn, h⟩, hk⟩⟩

/-- Where a point is met inside the disc only and at regular points only, some multiplicity of the
map there is at most the number of times that it is met. -/
theorem exists_hasMultiplicity_le_ncard_of_forall_regular {p : S}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hin : ∀ z ∈ closedBall (0 : ℂ) 1, p ∈ points (diskExtension u z) → z ∈ ball (0 : ℂ) 1)
    (hreg : ∀ z ∈ ball (0 : ℂ) 1, p ∈ points (diskExtension u z) →
      ∃ W P k, z ∈ W ∧ IsLocalLift (diskExtension u) W P ∧ P z k = p ∧
        (derivAt (fun z => P z k) z).det ≠ 0) :
    ∃ m : ℤ, HasMultiplicity SymmetricProductSpace.mk p u m ∧
      m ≤ ({z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard : ℤ) := by
  classical
  set f := diskExtension u
  set B : Set ℂ := {z ∈ ball (0 : ℂ) 1 | p ∈ points (f z)} with hB
  have hBc : IsCompact B := by
    rw [show B = closedBall (0 : ℂ) 1 ∩ f ⁻¹' {x | p ∈ points x} from Subset.antisymm
      (fun z hz => ⟨ball_subset_closedBall hz.1, hz.2⟩) fun z hz => ⟨hin z hz.1 hz.2, hz.2⟩]
    exact (isCompact_closedBall _ _).of_isClosed_subset
      ((MultiplicityUnique.continuousOn_diskExtension u).preimage_isClosed_of_isClosed
        isClosed_closedBall (isClosed_setOf_mem_points p)) inter_subset_left
  have hBfin : B.Finite := by
    refine hBc.finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro z hz
    obtain ⟨W, P, k, hzW, hP, hk, hdet⟩ := hreg z hz.1 hz.2
    rw [inf_principal_eq_bot]
    filter_upwards [eventually_forall_ne (hP.2 z hzW).2.2.1 (hP.2 z hzW).2.1 hk hdet,
      mem_nhdsWithin_of_mem_nhds (hP.1.mem_nhds hzW)] with z' hz' hz'W hz'B
    obtain ⟨k', hk'⟩ := mem_points_mk.1 ((hP.2 z' hz'W).1.symm ▸ hz'B.2 : p ∈ points (mk (P z')))
    exact hz' k' hk'
  set ε : ℂ → ℤ := fun z => if ∃ W P k, z ∈ W ∧ IsLocalLift f W P ∧ P z k = p ∧
    0 < (derivAt (fun w => P w k) z).det then 1 else -1 with hε
  refine ⟨_, hasMultiplicity_of_crossings (F := hBfin.toFinset) (ε := ε) hin
    (fun z => hBfin.mem_toFinset.symm) fun z hz => ?_, ?_⟩
  · obtain ⟨hzb, hzp⟩ := hBfin.mem_toFinset.1 hz
    refine ⟨by rw [hε]; dsimp only; split_ifs <;> simp, ?_⟩
    simp only [hε]
    split_ifs with h
    · obtain ⟨W, P, k, hzW, hP, hk, hdet⟩ := h
      exact ⟨W, P, k, hzW, hP, hk, by simpa using hdet⟩
    · obtain ⟨W, P, k, hzW, hP, hk, hdet⟩ := hreg z hzb hzp
      refine ⟨W, P, k, hzW, hP, hk, ?_⟩
      have hneg : (derivAt (fun w => P w k) z).det < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h' => h ⟨W, P, k, hzW, hP, hk, h'⟩) hdet
      push_cast
      linarith
  · refine (Finset.sum_le_card_nsmul _ ε 1 fun z _ => ?_).trans ?_
    · rw [hε]
      dsimp only
      split_ifs <;> simp
    · rw [nsmul_one, ncard_eq_toFinset_card _ hBfin]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A map of the disc meets a divisor in the open disc as often as its strip form in the open
strip. -/
theorem ncard_setOf_mem_points_stripForm (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (p : S) :
    {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard =
      {z ∈ ball (0 : ℂ) 1 | p ∈ points (diskExtension u z)}.ncard := by
  set f := diskExtension u
  set B : Set ℂ := {z ∈ ball (0 : ℂ) 1 | p ∈ points (f z)}
  set F : ℝ × ℝ → ℂ := fun z => stripMap (Complex.equivRealProdCLM.symm z)
  set A := {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}
  have hre : ∀ z ∈ A, (Complex.equivRealProdCLM.symm z).re ∈ Ioo (0 : ℝ) 1 := fun z hz => by
    rw [StripDisc.re_equivRealProdCLM_symm]
    exact hz.1.1
  have himg : F '' A = B := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨StripDisc.stripMap_mem_ball (hre z hz), ?_⟩
      have := hz.2
      rwa [StripDisc.stripForm_eq] at this
    · rintro ⟨hwb, hwp⟩
      have hw := mem_ball_zero_iff.1 hwb
      have hFw : F (Complex.equivRealProdCLM (stripInv w)) = w := by
        simp only [F, ContinuousLinearEquiv.symm_apply_apply]
        exact HeegaardFloer.stripMap_stripInv hw
      refine ⟨_, ⟨⟨⟨HeegaardFloer.re_stripInv_pos hw, HeegaardFloer.re_stripInv_lt_one hw⟩,
        mem_univ _⟩, ?_⟩, hFw⟩
      rw [StripDisc.stripForm_eq]
      exact (congrArg (fun t => p ∈ points (f t)) hFw).mpr hwp
  have hinj : InjOn F A := fun z hz z' hz' h => by
    refine Complex.equivRealProdCLM.symm.injective ?_
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hre z hz)),
      ← stripInv_stripMap (Ioo_subset_Icc_self (hre z' hz'))]
    exact congrArg stripInv h
  rw [← himg, hinj.ncard_image]

/-- Where a point off the curves is met only at regular points, a disc meets its divisor in the
open strip at least as often as the multiplicity of its class. -/
theorem le_ncard_preimage_of_forall_regular {p : S} (hp : p ∉ ⋃ k, a k ∪ b k)
    {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : IsWhitneyDisk (torus a) (torus b) x y u) (hcls : Quot.mk _ ⟨u, hwd⟩ = φ)
    (hreg : ∀ z ∈ ball (0 : ℂ) 1, p ∈ points (diskExtension u z) →
      ∃ W P k, z ∈ W ∧ IsLocalLift (diskExtension u) W P ∧ P z k = p ∧
        (derivAt (fun z => P z k) z).det ≠ 0)
    {n : ℤ} (hn : HasClassMultiplicity SymmetricProductSpace.mk a b p φ n) :
    n ≤ ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u z)}.ncard : ℤ) := by
  obtain ⟨m, hm, hle⟩ := exists_hasMultiplicity_le_ncard_of_forall_regular
    (fun z hz h => mem_ball_of_mem_points hwd hp hz h) hreg
  rw [ncard_setOf_mem_points_stripForm, DiagramClasses.hasClassMultiplicity_unique
    (fun l h => hp (mem_iUnion.2 ⟨l, Or.inl h⟩)) (fun l h => hp (mem_iUnion.2 ⟨l, Or.inr h⟩))
    hn ⟨u, hwd, hcls, hm⟩]
  exact hle

/-- **A common regular point.**  For countably many maps of the disc that are holomorphic near
the diagonal and off it on the circle, a nonempty open set has a point that all of them meet at
regular points only. -/
theorem exists_mem_forall_regular {ι : Type*} [Countable ι] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    {P : Set S} (hPo : IsOpen P) (hPne : P.Nonempty)
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hbd : ∀ i, ∀ z : ℂ, ‖z‖ = 1 → (points (diskExtension (u i) z)).Nodup)
    (hhol : ∀ i, IsHolomorphicIn V (u i)) :
    ∃ p ∈ P, ∀ i, ∀ z ∈ ball (0 : ℂ) 1, p ∈ points (diskExtension (u i) z) →
      ∃ W Q k, z ∈ W ∧ IsLocalLift (diskExtension (u i)) W Q ∧ Q z k = p ∧
        (derivAt (fun z => Q z k) z).det ≠ 0 := by
  choose E hE hreg using fun i => exists_isChartNull_forall_regular hV hdiag (hbd i) (hhol i)
  obtain ⟨p, hpP, hpE⟩ : ∃ p ∈ P, ∀ i, p ∉ E i := by
    by_contra hno
    push Not at hno
    obtain ⟨c, hc⟩ := hPne
    refine ((((chartAt ℂ c).isOpen_image_of_subset_source (hPo.inter (chartAt ℂ c).open_source)
      inter_subset_right)).measure_pos volume (Set.Nonempty.image _
      ⟨c, hc, mem_chart_source ℂ c⟩)).ne' (measure_mono_null ?_ (isChartNull_iUnion hE c))
    exact image_mono fun q hq => ⟨mem_iUnion.2 (hno q hq.1), hq.2⟩
  exact ⟨p, hpP, fun i => hreg i p (hpE i)⟩

/-- **A regular point.**  For countably many discs that are holomorphic near the diagonal, a
nonempty open set of points off the curves has a point whose divisor each disc meets in the open
strip at least as often as the multiplicity of its class. -/
theorem exists_mem_forall_le_ncard_preimage {ι : Type*} [Countable ι] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (hT : Disjoint V (torus a ∪ torus b)) {P : Set S} (hPo : IsOpen P) (hPne : P.Nonempty)
    (hPab : ∀ p ∈ P, ∀ k, p ∉ a k ∧ p ∉ b k)
    {x y : ι → SymmetricProductSpace S d}
    {φ : ∀ i, WhitneyClass (torus a) (torus b) (x i) (y i)}
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hwd : ∀ i, IsWhitneyDisk (torus a) (torus b) (x i) (y i) (u i))
    (hcls : ∀ i, Quot.mk _ ⟨u i, hwd i⟩ = φ i) (hhol : ∀ i, IsHolomorphicIn V (u i)) :
    ∃ p ∈ P, ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b p (φ i) n →
      n ≤ ({z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm (u i) z)}.ncard : ℤ) := by
  obtain ⟨p, hpP, hreg⟩ := exists_mem_forall_regular hV hdiag hPo hPne (u := u) (fun i z hz => by
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine nodup_points_of_notMem hdiag fun hzV => disjoint_left.1 hT hzV ?_
    rw [diskExtension, dif_pos hzb]
    rcases le_total 0 z.re with hre | hre
    · exact Or.inl ((hwd i).2.2.1 ⟨z, hzb⟩ hz hre)
    · exact Or.inr ((hwd i).2.2.2 ⟨z, hzb⟩ hz hre)) hhol
  refine ⟨p, hpP, fun i n hn => le_ncard_preimage_of_forall_regular ?_ (hwd i) (hcls i)
    (hreg i) hn⟩
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact hPab p hpP

end FloerAnalysis.Bubble
