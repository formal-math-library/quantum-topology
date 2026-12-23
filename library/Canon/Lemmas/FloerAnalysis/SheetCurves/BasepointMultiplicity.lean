/-
The multiplicity at the basepoint of a holomorphic disc in the symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemoveStrand
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMultiplicity
import Canon.Lemmas.FloerAnalysis.SheetCurves.PlaneOrder
import Canon.Lemmas.FloerAnalysis.SheetCurves.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Mathlib.Analysis.Complex.Hadamard

/-!
# The multiplicity at the basepoint

A holomorphic curve over the strip consists of the points of a holomorphic disc in the symmetric
product and of copies of the surface. The points of the curve over the basepoint are counted by the
multiplicity of the disc and the number of copies.

## Main results

* `FloerAnalysis.MeetsPlaneAt.exists_eq_add`: the multiplicity at one parameter.
* `FloerAnalysis.exists_hasClassMultiplicity`: the sum over the strip.
-/

open Complex Filter HeegaardFloer Manifold3 Metric Set SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold

noncomputable section

namespace FloerAnalysis

/-- The map of the strip onto the disc is a bijection. -/
theorem bijOn_stripMap : BijOn stripMap (verticalStrip 0 1) (ball 0 1) :=
  InvOn.bijOn (f' := stripInv) ⟨fun _ hζ => stripInv_stripMap (Ioo_subset_Icc_self hζ),
    fun _ hw => stripMap_stripInv (mem_ball_zero_iff.1 hw)⟩
    (fun _ hζ => mem_ball_zero_iff.2 (norm_stripMap_lt hζ.1 hζ.2))
    fun _ hw => ⟨re_stripInv_pos (mem_ball_zero_iff.1 hw), re_stripInv_lt_one
      (mem_ball_zero_iff.1 hw)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {N : ℂ → S → ℕ∞} {q : ℂ × S} {m : ℕ} {φ : OpenPartialHomeomorph S ℂ}

/-- The function of a curve in another coordinate of the surface. -/
theorem MeetsPlaneAt.exists_of_mem_maximalAtlas (h : MeetsPlaneAt N q m)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ φ.source) :
    ∃ f : ℂ × ℂ → ℂ, AnalyticAt ℂ f (q.1, φ q.2) ∧
      analyticOrderAt (fun σ => f (σ, φ q.2)) q.1 = m ∧
      ∀ᶠ x in 𝓝 (q.1, φ q.2), N x.1 (φ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2 := by
  obtain ⟨κ, hκ, hqκ, f, hf, hm, hN⟩ := h
  have hU := (φ.symm ≫ₕ κ).open_source.mem_nhds (ChartChange.apply_mem_source hq hqκ)
  have hT {w : ℂ} (hw : w ∈ (φ.symm ≫ₕ κ).source) : AnalyticAt ℂ (κ ∘ φ.symm) w :=
    ((ChartChange.contDiffOn hφ hκ).contDiffAt ((φ.symm ≫ₕ κ).open_source.mem_nhds hw)).analyticAt
  have hT0 : (κ ∘ φ.symm) (φ q.2) = κ q.2 := by simp [φ.left_inv hq]
  have hT1 {w : ℂ} (hw : w ∈ (φ.symm ≫ₕ κ).source) : deriv (κ ∘ φ.symm) w ≠ 0 := by
    have h1 := ChartChange.deriv_ne_zero hφ hκ (φ.map_target hw.1) hw.2
    rwa [φ.right_inv hw.1] at h1
  refine ⟨fun x => f (x.1, κ (φ.symm x.2)), ?_, ?_, ?_⟩
  · refine AnalyticAt.comp_of_eq (f := fun x : ℂ × ℂ => (x.1, κ (φ.symm x.2))) hf
      (analyticAt_fst.prod ?_) (Prod.ext rfl hT0)
    exact AnalyticAt.comp_of_eq (g := κ ∘ φ.symm) (f := Prod.snd) (hT (mem_of_mem_nhds hU))
      analyticAt_snd rfl
  · simpa [φ.left_inv hq] using hm
  · have h1 : Tendsto (fun x : ℂ × ℂ => (x.1, κ (φ.symm x.2))) (𝓝 (q.1, φ q.2))
        (𝓝 (q.1, κ q.2)) := by
      refine (continuousAt_fst.prodMk (ContinuousAt.comp_of_eq (g := κ ∘ φ.symm) (f := Prod.snd)
        (hT (mem_of_mem_nhds hU)).continuousAt continuousAt_snd rfl)).tendsto.trans_eq ?_
      exact congrArg _ (Prod.ext rfl hT0)
    filter_upwards [h1.eventually hN, continuousAt_snd.preimage_mem_nhds hU] with x h2 h3
    rw [show κ.symm (κ (φ.symm x.2)) = φ.symm x.2 from κ.left_inv h3.2] at h2
    rw [h2]
    exact (analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => f (x.1, w)) (hT h3) (hT1 h3)).symm

/-- **The multiplicities of two curves** that are equal off one parameter. They differ by a number
that is not zero if only the first curve contains the copy of the surface over this parameter. -/
theorem MeetsPlaneAt.exists_eq_add {N' : ℂ → S → ℕ∞} {m' : ℕ} (h : MeetsPlaneAt N q m)
    (h' : MeetsPlaneAt N' q m') (hN : ∀ᶠ σ in 𝓝[≠] q.1, ∀ p, N' σ p = N σ p)
    (hq : N' q.1 q.2 ≠ ⊤) : ∃ k : ℕ, m = k + m' ∧ (k = 0 → N q.1 q.2 ≠ ⊤) := by
  obtain ⟨φ, hφ, hqφ, H, hH, hm', hHN⟩ := h'
  obtain ⟨f, hf, hm, hfN⟩ := h.exists_of_mem_maximalAtlas hφ hqφ
  have h1 := hfN.self_of_nhds
  have h2 := hHN.self_of_nhds
  rw [φ.left_inv hqφ] at h1 h2
  obtain ⟨k, hk, hk0⟩ := exists_analyticOrderAt_eq_add hf hm hH (h2 ▸ hq) (by
    filter_upwards [hfN, hHN, (continuous_fst.tendsto (q.1, φ q.2)).eventually
      (eventually_nhdsWithin_iff.1 hN)] with x h3 h4 h5 h6
    rw [← h3, ← h4, h5 h6])
  rw [hm'] at hk
  exact ⟨k, by exact_mod_cast hk, fun h => h1 ▸ hk0 h⟩

open Classical in
/-- **The multiplicity at the basepoint** of a holomorphic disc and the number of whole pages are
the number of points of the curve over the basepoint. -/
theorem exists_hasClassMultiplicity [Nonempty S] [CompactSpace S] [ConnectedSpace S] {g : ℕ}
    {a b : Fin g → Circle → S} {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u)
    (huh : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (h : ∀ ζ ∈ verticalStrip 0 1, ∀ p, IsSheetCurveAt N (ζ, p))
    (hN : ∀ ζ ∈ verticalStrip 0 1, (∀ p, N ζ p ≠ ⊤) → ∀ p,
      ((points (stripForm u (ζ.re, ζ.im))).count p : ℕ∞) = N ζ p) {z : S}
    (hza : z ∉ circleSet a) (hzb : z ∉ circleSet b) {m : ℂ → ℕ}
    (hm : ∀ ζ ∈ verticalStrip 0 1, MeetsPlaneAt N (ζ, z) (m ζ))
    (hmf : {ζ ∈ verticalStrip 0 1 | m ζ ≠ 0}.Finite) :
    ∃ n p : ℕ, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
        (fun j => range (b j)) z (Quot.mk _ ⟨u, hu⟩) n ∧
      n + p = ∑ᶠ ζ ∈ verticalStrip 0 1, m ζ ∧
      (p = 0 → ∀ ζ ∈ verticalStrip 0 1, ∀ q, N ζ q ≠ ⊤) := by
  have hza' (k) : z ∉ range (a k) := fun h => hza (mem_iUnion.2 ⟨k, h⟩)
  have hzb' (k) : z ∉ range (b k) := fun h => hzb (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hza' hzb' (Quot.mk _ ⟨u, hu⟩)
  obtain ⟨o, ho, hsum⟩ := ((CLS.hasClassMultiplicity_iff_hasWindingAt hza' hzb' hu).1
    hn).exists_meetsPlaneAt fun w hw => (GenericCurves.isHolomorphicDisk_complexStructurePath_iff.1
      huh).contMDiffAt (isOpen_ball.mem_nhds hw)
  have key (ζ : ℂ) (hζ : ζ ∈ verticalStrip 0 1) :
      ∃ k : ℕ, m ζ = k + o (stripMap ζ) ∧ (k = 0 → ∀ q, N ζ q ≠ ⊤) := by
    obtain ⟨d, t, -, ht, ht₀⟩ := exists_tuple_of_isSheetCurveAt (h ζ hζ)
    obtain ⟨h1, h2⟩ := analyticAt_stripMap hζ
    obtain ⟨k, hk, hk0⟩ := (hm ζ hζ).exists_eq_add ((ho _ (mem_ball_zero_iff.2
      (norm_stripMap_lt hζ.1 hζ.2))).comp h1 h2 (Eventually.of_forall fun σ => rfl)) (by
        filter_upwards [ht, nhdsWithin_le_nhds
          ((isOpen_Ioo.preimage continuous_re).mem_nhds hζ)] with σ h1 h2 p
        have h3 := hN σ h2 (fun q => h1 q ▸ ENat.natCast_ne_top _) p
        rwa [stripForm, re_add_im] at h3) (ENat.natCast_ne_top _)
    exact ⟨k, hk, fun h1 q => ht₀ ⟨z, hk0 h1⟩ q ▸ ENat.natCast_ne_top _⟩
  choose! k hko hk using key
  have hsub {f : ℂ → ℕ} (hf : ∀ ζ ∈ verticalStrip 0 1, f ζ ≤ m ζ) :
      (verticalStrip 0 1 ∩ Function.support f).Finite :=
    hmf.subset fun ζ hζ => ⟨hζ.1, fun h => hζ.2 (Nat.le_zero.1 (h ▸ hf ζ hζ.1))⟩
  have hkf := hsub fun ζ hζ => (hko ζ hζ).ge.trans' (Nat.le_add_right _ _)
  refine ⟨∑ᶠ w ∈ ball (0 : ℂ) 1, o w, ∑ᶠ ζ ∈ verticalStrip 0 1, k ζ, hsum ▸ hn, ?_,
    fun hp ζ hζ => hk ζ hζ (by_contra fun h1 => ?_)⟩
  · rw [finsum_mem_congr rfl hko, finsum_mem_add_distrib' hkf
      (hsub fun ζ hζ => (hko ζ hζ).ge.trans' (Nat.le_add_left _ _)), add_comm,
      finsum_mem_eq_of_bijOn stripMap bijOn_stripMap fun _ _ => rfl]
  · rw [finsum_mem_eq_sum k hkf, Finset.sum_eq_zero_iff] at hp
    exact h1 (hp ζ (hkf.mem_toFinset.2 ⟨hζ, h1⟩))

end FloerAnalysis
