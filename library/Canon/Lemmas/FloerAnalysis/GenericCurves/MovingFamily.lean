/-
Families of diffeomorphisms of a symmetric product that move one torus of a diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.ContainingData
import Canon.Lemmas.FloerAnalysis.EN.DiagonalLifts
import Canon.Lemmas.FloerAnalysis.GenericCurves.MotionSum
import Canon.Lemmas.FloerAnalysis.GenericCurves.PulledBackFamily
import Canon.Lemmas.FloerAnalysis.GenericCurves.ShiftProduct
import Canon.Lemmas.FloerAnalysis.GenericCurves.SmallFamily
import Canon.Lemmas.FloerAnalysis.GenericCurves.SmoothSum
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The moving family of a diagram

The sums of motions of the surface of a diagram near flat crossings are cut off near the tuples
with a repeated point.  For small coefficients they give diffeomorphisms of the symmetric product,
and the complex structures pulled back by these are nearly symmetric.

## Main results

* `FloerAnalysis.GenericCurves.exists_isMotionSum`: the sums of motions.
* `FloerAnalysis.GenericCurves.exists_isMovingFamily`: the family.
-/

open FarFloer FarFloer.Based.TR Filter HeegaardFloer HeegaardFloer.ModuliTransport Metric Set
open SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {n : ℕ} {a b : Fin n → Circle → D.Surface}
  {φ : OpenPartialHomeomorph D.Surface ℂ}

/-- **Sums of motions** near flat crossings exist. -/
theorem exists_isMotionSum (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) : ∃ w Λ, IsMotionSum a b φ w Λ := by
  have : Countable (crossings a b) := (hφ.finite_crossings ha hb).countable.to_subtype
  obtain ⟨w, hw, Λ, hΛ, hsum, hnorm⟩ := exists_smooth_family
    (b := fun i : crossings a b × ℤˣ × ℕ => motion (φ i.1) i.2.1 i.2.2)
    (fun i => (Complex.ofRealCLM.contDiff.comp (bump.contDiff.comp (by fun_prop))).mul
      contDiff_const)
    (fun i => .intro (isCompact_closedBall (φ i.1) (5 / 8)) fun z hz =>
      motion_eq_zero_of_le_norm (not_le.1 (mem_closedBall_iff_norm.not.1 hz)).le)
    one_half_pos
  exact ⟨w, Λ, hw, hΛ, hsum, fun z => (hnorm z).2⟩

/-- A smooth function on the symmetric product that is one near the tori and vanishes near the
closure of the open set of the data. -/
theorem exists_cutoff (A : Based.AnalyticData D) :
    ∃ κ : SymmetricProductSpace D.Surface D.d → ℝ, ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, ℝ) ∞ κ ∧
      (∀ s, κ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s ∈ tsupport κ, s ∉ closure A.nearDiagonal) ∧
      ∀ s ∈ lowerTorus D ∪ upperTorus D, κ s = 1 := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨κ, h0, h1, hκ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, Fin D.d → ℂ)
    (n := ⊤) isClosed_closure Based.isClosed_tori A.disjoint_closure
  exact ⟨κ, κ.contMDiff, hκ, fun s hs hs' => notMem_tsupport_iff_eventuallyEq.2
    (eventually_nhdsSet_iff_forall.1 h0 s hs') hs, fun s hs => h1.self_of_nhdsSet s hs⟩

/-- The complex structure pulled back by a small diffeomorphism which is the identity near the open
set of the data is a path of nearly symmetric structures. -/
theorem eventually_isPath_pullbackPath (A : Based.AnalyticData D) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : IsOpen U) (hU0 : 0 ∈ U)
    {Θ : P → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
    (hΘ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun a : P × SymmetricProductSpace D.Surface D.d => Θ a.1 a.2) (U ×ˢ univ))
    (h0 : ∀ s, Θ 0 s = s) (hV : ∀ c ∈ U, ∀ s ∈ A.nearDiagonal, Θ c s = s) :
    ∀ᶠ c in 𝓝 0, A.IsPath (pullbackPath (Θ c)
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))) := by
  have hopen : IsOpen A.nearDiagonal := A.isData.2.2.1
  have htame := eventually_tames_path (K := fun c => pullbackPath (Θ c)
    (complexStructurePath (SymmetricProductSpace D.Surface D.d))) hU hU0 hopen A.diagonal_subset
    A.metric (contDiffOn_coefficients_pullbackPath hU hΘ) fun s hs p hp v w hv hw =>
      A.isPath_complexStructurePath.2.2 s hs p hp v w hv (hw.trans
        (pullbackPath_apply_of_eventuallyEq (Eventually.of_forall h0) _ s _))
  filter_upwards [hU.mem_nhds hU0, htame] with c hc htame
  refine ⟨isAlmostComplexPath_of_intertwines (intertwines_pullbackPath (Θ c) _).symm
    A.isPath_complexStructurePath.1, fun s _ x hx v => ?_, htame⟩
  refine (pullbackPath_apply_of_eventuallyEq ?_ _ s v).trans rfl
  filter_upwards [hopen.mem_nhds hx] with y hy using hV c hc y hy

/-- **The moving family.**  For small coefficients the sums of motions near flat crossings come
with diffeomorphisms of the symmetric product that move the lower torus in the same way, fix the
upper torus, and carry nearly symmetric paths to the complex structure. -/
theorem exists_isMovingFamily (A : Based.AnalyticData D) (hφ : IsFlat a b φ)
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hDb : ∀ i, D.upper i ∈ range b) {w : crossings a b × ℤˣ × ℕ → ℝ}
    {Λ : ℂ → Parameters a b →L[ℝ] ℂ} (hΛ : IsMotionSum a b φ w Λ) :
    ∃ U Θ G, IsMovingFamily A φ Λ U Θ G := by
  classical
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : ConnectedSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.connectedSpace SymmetricProductSpace.mk.continuous
  obtain ⟨κ, hκ, hκ1, hκV, hκT⟩ := exists_cutoff A
  let F : Parameters a b → SymmetricProductSpace D.Surface D.d →
      SymmetricProductSpace D.Surface D.d := fun c s =>
    SymmetricProductSpace.map (shift φ fun z => κ s * Λ z c) s
  have hF : ContMDiffOn (𝓘(ℝ, Parameters a b).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun p : Parameters a b × SymmetricProductSpace D.Surface D.d => F p.1 p.2)
      (ball 0 1 ×ˢ univ) :=
    contMDiffOn_map_shift hφ.mem_maximalAtlas hκ hκ1 (fun s hs =>
      nodup_points_of_notMem A.diagonal_subset fun h => hκV s hs (subset_closure h)) hΛ.contDiff
      (hΛ.hasCompactSupport hφ ha hb) (hΛ.tsupport_subset hφ ha hb) hΛ.norm_fderiv_le
  have hshift : ∀ {h : ℂ → ℂ} {p : D.Surface}, (p ∈ φ.source → h (φ p) = 0) →
      shift φ h p = p := fun {h p} hp => by
    by_cases hs : p ∈ φ.source
    · rw [shift, if_pos hs, hp hs, add_zero, φ.left_inv hs]
    · exact if_neg hs
  have hfix : ∀ {c s}, (∀ p ∈ points s, p ∈ φ.source → κ s * Λ (φ p) c = 0) → F c s = s :=
    fun h => (map_congr fun p hp => hshift (h p hp)).trans (map_id' _)
  have hF0 : ∀ s, F 0 s = s := fun s => hfix fun p _ _ => by rw [map_zero, mul_zero]
  have hdiff := eventually_exists_diffeomorph (ball_mem_nhds 0 one_pos) hF hF0
  obtain ⟨U₁, hU₁, hU₁o, h0⟩ := _root_.eventually_nhds_iff.1 (hdiff.and (ball_mem_nhds 0 one_pos))
  have : Nonempty (SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d) :=
    ⟨.refl _ _ _⟩
  choose! Θ hΘ using fun c hc => (hU₁ c hc).1
  have hΘs : ContMDiffOn (𝓘(ℝ, Parameters a b).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun p : Parameters a b × SymmetricProductSpace D.Surface D.d => Θ p.1 p.2)
      (U₁ ×ˢ univ) :=
    (hF.mono (prod_mono_left fun c hc => (hU₁ c hc).2)).congr fun p hp =>
      congrFun (hΘ p.1 hp.1) p.2
  let K : Parameters a b → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) := fun c => pullbackPath (Θ c) (complexStructurePath _)
  have hpath : ∀ᶠ c in 𝓝 0, A.IsPath (K c) :=
    eventually_isPath_pullbackPath A hU₁o h0 hΘs
      (fun s => (congrFun (hΘ 0 h0) s).trans (hF0 s)) fun c hc s hs =>
        (congrFun (hΘ c hc) s).trans (hfix fun p _ _ => by
          rw [image_eq_zero_of_notMem_tsupport fun h => hκV s h (subset_closure hs),
            Complex.ofReal_zero, zero_mul])
  obtain ⟨U, hU, hUo, h0'⟩ := _root_.eventually_nhds_iff.1 (hpath.and (hU₁o.mem_nhds h0))
  have : Nonempty A.PathsOf := ⟨⟨_, A.isPath_complexStructurePath⟩⟩
  choose! G hG using fun c hc => (⟨⟨K c, (hU c hc).1⟩, rfl⟩ : ∃ G : A.PathsOf, G.1 = K c)
  refine ⟨U, Θ, G, hUo, h0', fun c hc => (hU₁ c (hU c hc).2).2, fun c hc s hs => ?_,
    fun c hc s hs => ?_, fun c hc s => ⟨κ s, hκ1 s, congrFun (hΘ c (hU c hc).2) s⟩,
    hΘs.mono (prod_mono_left fun c hc => (hU c hc).2), fun c hc => ?_, fun x₀ => ?_⟩
  · refine (congrFun (hΘ c (hU c hc).2) s).trans ?_
    simp only [F, hκT s (.inl hs), Complex.ofReal_one, one_mul]
  · refine (congrFun (hΘ c (hU c hc).2) s).trans (hfix fun p hp hpφ => ?_)
    obtain ⟨q, hq, rfl⟩ := hs
    rw [points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
    obtain ⟨k, rfl⟩ := hp
    obtain ⟨i, hi⟩ := hDb k
    rw [hΛ.apply_eq_zero_of_mem hφ (mem_iUnion.2 ⟨i, hi ▸ hq k⟩) hpφ,
      zero_apply, mul_zero]
  · rw [hG c hc]
    exact intertwines_pullbackPath (Θ c) _
  · refine ((contDiffOn_coefficients_pullbackPath hU₁o hΘs x₀).mono
      (prod_mono_left fun c hc => (hU c hc).2)).congr fun p hp => ?_
    rw [hG p.1 hp.1]

end FloerAnalysis.GenericCurves
