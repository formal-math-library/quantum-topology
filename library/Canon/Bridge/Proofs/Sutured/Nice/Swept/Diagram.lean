/-
The field of a balanced diagram and a surface in normal position over it.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Swept.Exit
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Lemmas.Sutured.Decomposition.Move
import Canon.Lemmas.Sutured.Decomposition.Outer.AdaptedTrajectory
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram

/-!
# The field of a diagram

The field and height of a balanced diagram rise between the ends, and no trajectory stays at an
extreme height: there only the edges of the annuli are places where the height may rest, and the
field is across them.  A decomposing surface in normal position over the diagram is crossed by the
trajectories through the interior of its region.

## Main results

* `Sutured.Nice.isHeightField_diagram`, `Sutured.Nice.isLevel_diagram`.
* `Sutured.Nice.crossed_of_isAdaptedTo`, `Sutured.Nice.crossed_neg_of_isAdaptedTo`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured.Nice

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- No trajectory of the field of a diagram stays at an extreme height. -/
theorem exists_abs_height_lt (D : BalancedDiagram γ) {c : ℝ → M} {a b : ℝ} (hab : a < b)
    (hc : IsMIntegralCurveOn c D.field (Icc a b)) :
    ∃ s ∈ Icc a b, |D.height (c s)| < 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hw, hf, -, -, -, -, ⟨hb, -, -, -⟩, hinc, hbd⟩ := D.isGradientLike
  have hone : ∀ s ∈ Icc a b, |D.height (c s)| = 1 := fun s hs =>
    le_antisymm (abs_le.2 (hb _)) (hcon s hs)
  -- at an inner time the point is on an edge
  have hedge : ∀ s ∈ Ioo a b, c s ∈ γ.annuli ∩ (γ.rPlus ∪ γ.rMinus) := fun s hs => by
    have hat := hc.isMIntegralCurveAt (Icc_mem_nhds hs.1 hs.2)
    have hd : HasDerivAt (fun s => D.height (c s))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c s) (D.field (c s))) s :=
      Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hf _).mdifferentiableAt (by simp))
        hat.hasMFDerivAt
    have hw0 : D.field (c s) ≠ 0 := fun h0 =>
      (D.isGradientLike.abs_lt_one_of_zero h0).ne (hone s (Ioo_subset_Icc_self hs))
    have hzero : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c s) (D.field (c s))) = 0 := by
      rcases (abs_eq zero_le_one).1 (hone s (Ioo_subset_Icc_self hs)) with e | e
      · exact (show IsLocalMax (fun u => D.height (c u)) s from Eventually.of_forall fun u =>
          (hb (c u)).2.trans e.ge).hasDerivAt_eq_zero hd
      · exact (show IsLocalMin (fun u => D.height (c u)) s from Eventually.of_forall fun u =>
          e.le.trans (hb (c u)).1).hasDerivAt_eq_zero hd
    by_contra hne
    refine (hinc (c s) ?_ hw0).ne' hzero
    rintro ⟨i, z, he | he⟩ <;> refine hne ?_ <;> rw [he]
    · exact ⟨(SuturedManifold.collar_mem_annuli_iff i _).2 (by norm_num),
        Or.inr ((γ.mem_rMinus_iff i _).2 le_rfl)⟩
    · exact ⟨(SuturedManifold.collar_mem_annuli_iff i _).2 (by norm_num),
        Or.inl ((γ.mem_rPlus_iff i _).2 le_rfl)⟩
  -- a reparametrised piece is a smooth curve along the edges
  set s₀ := (a + b) / 2
  set δ := (b - a) / 4
  have hδ : 0 < δ := by simp only [δ]; linarith
  set ψ : ℝ → ℝ := fun u => s₀ + δ * (Real.arctan u / (Real.pi / 2))
  have hψs : ContDiff ℝ ∞ ψ :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.div_const _))
  have hψI : ∀ u, ψ u ∈ Ioo a b := fun u => by
    have h1 := Real.arctan_lt_pi_div_two u
    have h2 := Real.neg_pi_div_two_lt_arctan u
    have hπ : 0 < Real.pi / 2 := by positivity
    have h3 : |Real.arctan u / (Real.pi / 2)| < 1 := by
      rw [abs_div, abs_of_pos hπ, div_lt_one hπ]
      exact abs_lt.2 ⟨h2, h1⟩
    obtain ⟨h4, h5⟩ := abs_lt.1 h3
    simp only [ψ, s₀, δ, mem_Ioo]
    constructor <;> nlinarith
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (c ∘ ψ) := fun u =>
    (Manifold.contMDiffAt_of_isMIntegralCurveAt (n := ⊤)
      (hc.isMIntegralCurveAt (Icc_mem_nhds (hψI u).1 (hψI u).2)) (hw _)).comp u
      (hψs.contMDiff u)
  obtain ⟨ha0, hr0⟩ := hedge _ (hψI 0)
  obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 ha0
  obtain ⟨r, hr⟩ := γ.exists_smul_of_curve_mem_edges hcs (fun u => hedge _ (hψI u)) he
  obtain ⟨k, hk, hkv⟩ := (hbd _).2.2 i z t ht he
  -- the velocity is a positive multiple of the field
  have hψd : HasDerivAt ψ (δ * (1 / (1 + (0 : ℝ) ^ 2) / (Real.pi / 2))) 0 :=
    (((Real.hasDerivAt_arctan 0).div_const _).const_mul δ).const_add s₀
  set m := δ * (1 / (1 + (0 : ℝ) ^ 2) / (Real.pi / 2))
  have hm : 0 < m := by positivity
  have hvel : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (c ∘ ψ) 0 (1 : ℝ)) =
      m • (show EuclideanSpace ℝ (Fin 3) from D.field (c (ψ 0))) := by
    rw [((hc.isMIntegralCurveAt (Icc_mem_nhds (hψI 0).1 (hψI 0).2)).hasMFDerivAt.comp 0
      hψd.hasFDerivAt.hasMFDerivAt).mfderiv]
    show (ContinuousLinearMap.toSpanSingleton ℝ m (1 : ℝ)) •
      (show EuclideanSpace ℝ (Fin 3) from D.field (c (ψ 0))) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hvel, show (show EuclideanSpace ℝ (Fin 3) from D.field (c (ψ 0))) = _ from hkv, smul_smul]
    at hr
  refine SuturedManifold.mfderiv_collar_vertical_ne_smul (γ := γ) i z t ((m * k)⁻¹ * r) ?_
  rw [mul_smul, ← hr, smul_smul, inv_mul_cancel₀ (mul_pos hm hk).ne', one_smul]

/-- The field and height of a diagram rise between the ends. -/
theorem isHeightField_diagram (D : BalancedDiagram γ) : IsHeightField D.field D.height where
  contMDiff_field := D.isGradientLike.1
  contMDiff_height := D.isGradientLike.2.1
  mem_Icc := D.isGradientLike.2.2.2.2.2.2.1.1
  exists_flow s hs hs1 := by
    obtain ⟨v, Θ, hΘ, hv, hv0⟩ := D.isGradientLike.exists_heightFlow D.tori_eq_empty hs hs1
      fun q => D.isGradientLike.abs_lt_one_of_zero
    exact ⟨v, Θ, hΘ, hv, fun q hq => (hv0 q).trans (or_iff_right hq.not_ge)⟩
  ne_zero q hq h0 := by
    obtain ⟨-, -, -, hzero, hlow, hup, -⟩ := D.isGradientLike
    rcases (hzero q).1 h0 with ⟨k, rfl⟩ | ⟨k, rfl⟩
    exacts [(hlow k).2.ne hq, (hup k).2.ne' hq]
  exists_abs_lt _ _ _ hab hc := exists_abs_height_lt D hab hc

/-- The surface of a diagram is the middle level. -/
theorem isLevel_diagram (D : BalancedDiagram γ) : IsLevel D.inclusion D.height :=
  ⟨D.isEmbedding, D.range_inclusion⟩

/-- A decomposing surface is the closure of its interior points. -/
theorem carrier_subset_closure (S : DecomposingSurface γ) :
    S.carrier ⊆ closure (S.carrier ∩ (𝓡∂ 3).interior M) := by
  rintro _ ⟨⟨x, t⟩, rfl, rfl⟩
  exact map_mem_closure (f := fun y => S.tube (y, 0))
    (S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const))
    (((𝓡∂ 2).dense_interior (M := S.Surface)) x)
    fun y hy => ⟨⟨(y, 0), rfl, rfl⟩, (S.tube_mem_interior_iff y).2 hy⟩

variable {D : BalancedDiagram γ} {C : SurfaceCut D.Surface} {S : DecomposingSurface γ}
  {O : Set D.Surface}

/-- A surface in normal position whose crossings over `O` are below the level. -/
theorem crossed_of_isAdaptedTo (ha : D.IsAdaptedTo C S)
    (hO : ∀ p ∈ interior C.region ∩ O, ∀ a ∈ D.trajectory p,
      a.2 ∈ S.carrier ∩ (𝓡∂ 3).interior M → a.1 < 0) :
    Crossed D.field D.height D.inclusion S.carrier (interior C.region) O where
  field := isHeightField_diagram D
  level := isLevel_diagram D
  dense := carrier_subset_closure S
  exists_path := ha.exists_trajectory
  time_neg p hp t q hq hS := hO p hp (t, q) hq hS

/-- A surface in normal position whose crossings over `O` are above the level, seen from the
other side. -/
theorem crossed_neg_of_isAdaptedTo (ha : D.IsAdaptedTo C S)
    (hO : ∀ p ∈ interior C.region ∩ O, ∀ a ∈ D.trajectory p,
      a.2 ∈ S.carrier ∩ (𝓡∂ 3).interior M → 0 < a.1) :
    Crossed (fun q => -D.field q) (fun q => -D.height q) D.inclusion S.carrier
      (interior C.region) O where
  field := (isHeightField_diagram D).neg
  level := (isLevel_diagram D).neg
  dense := carrier_subset_closure S
  exists_path q hq := by
    obtain ⟨p, hp, t, ht⟩ := ha.exists_trajectory q hq
    exact ⟨p, hp, -t, mem_path_neg.2 (by rw [neg_neg]; exact ht)⟩
  time_neg p hp t q hq hS := by
    have := hO p hp (-t, q) (mem_path_neg.1 hq) hS
    simpa using this

end Sutured.Nice
