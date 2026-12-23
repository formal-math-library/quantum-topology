import Canon.CobordismSingularities.Collar.Proofs.SliceLink
import Canon.CobordismSingularities.Proofs.Excision.ConfigModels
import Canon.CobordismSingularities.Proofs.Excision.Frames
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.Locality
import Canon.CobordismSingularities.Proofs.Excision.Product
import Canon.CobordismSingularities.Proofs.Excision.StratumFrames
import Canon.Lemmas.Bordism.Higher.Cup
import Mathlib.Analysis.Calculus.Implicit

/-!
# The fibres of a band over its collar

In a band the doubled stratum `j` of a member over one point of the collar is the double of the
stratum `j` of one link, a manifold of dimension `k - j`, and at all its points the projection to
the collar takes the tangent space onto the span of one frame, of dimension `n - k`.

## Main definitions

* `CobordismSingularities.Excision.collarKeep k M n`: the projection to the collar.

## Main results

* `CobordismSingularities.Excision.exists_collar_tangents`: the image of the tangent spaces.
* `CobordismSingularities.Excision.exists_bandFibre`: the manifold in a fibre.
-/

open Set Filter Module Canon Canon.Bordism
open HigherBord (extendZero)
open CobordismLow.Opens (fieldBord value)
open CobordismSingularities.Generic
open CobordismSingularities.Collar (LinkPiece IsSymmetric)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow CobordismLow.Generic

attribute [local simp] chartDrop_chartIncl

/-- A smooth submanifold has at each point a parametrisation with injective derivative. -/
theorem exists_strictParam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {S : Set E} (hS : HigherBord.IsSubmanifold d S) {x : E}
    (hx : x ∈ S) : ∃ (φ : (Fin d → ℝ) → E) (φ' : (Fin d → ℝ) →L[ℝ] E), φ 0 = x ∧
      Function.Injective φ' ∧ HasStrictFDerivAt φ φ' 0 ∧ ∀ᶠ u in 𝓝 0, φ u ∈ S := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, hc, hF, hsurj, U, hU, hxU, hSU⟩ := hS x hx
  have hF' : HasStrictFDerivAt F (fderiv ℝ F x) x := hF.contDiffAt.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ F x).range = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker : finrank ℝ (fderiv ℝ F x).ker = d := by
    have h := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F x).toLinearMap
    rw [show LinearMap.range (fderiv ℝ F x).toLinearMap = ⊤ from hr, finrank_top,
      finrank_fin_fun] at h
    change c + finrank ℝ (fderiv ℝ F x).ker = _ at h
    omega
  let e : (Fin d → ℝ) ≃L[ℝ] (fderiv ℝ F x).ker :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hker, finrank_fin_fun])
  have hFx : F x = 0 := (hSU ▸ ⟨hx, hxU⟩ : x ∈ F ⁻¹' {0} ∩ U).1
  let φ := fun u ↦ hF'.implicitFunction F _ hr (F x) (e u)
  have hφ : HasStrictFDerivAt φ ((fderiv ℝ F x).ker.subtypeL.comp e.toContinuousLinearMap) 0 :=
    HasStrictFDerivAt.comp 0 (by rw [map_zero]; exact hF'.to_implicitFunction hr)
      e.toContinuousLinearMap.hasStrictFDerivAt
  have h₀ : φ 0 = x := by simp [φ]
  refine ⟨φ, _, h₀, fun a b h ↦ e.injective (Subtype.ext h), hφ, ?_⟩
  have hF₀ : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), F (φ u) = F x := by
    have ht : Tendsto (fun u ↦ (F x, e u)) (𝓝 0) (𝓝 (F x, 0)) := by
      simpa using (tendsto_const_nhds (x := F x)).prodMk_nhds (e.continuous.tendsto 0)
    exact ht.eventually (hF'.map_implicitFunction_eq hr)
  filter_upwards [hF₀, hφ.continuousAt.eventually_mem (hU.mem_nhds (h₀.symm ▸ hxU))] with u hu huU
  exact (hSU.symm ▸ (⟨hu.trans hFx, huU⟩ : φ u ∈ F ⁻¹' {0} ∩ U) : φ u ∈ S ∩ U).1

variable {n k M : ℕ}

/-- The coordinates and times of a point of a double kept by a collar of the top stratum. -/
def collarKeep (k M n : ℕ) : ((Fin M → ℝ) × (Fin n → ℝ)) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦
        (fun p ↦ if (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p then z.1 p else 0, z.2)
      map_add' := fun z z' ↦ by
        refine Prod.ext (funext fun p ↦ ?_) rfl
        by_cases h : (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p <;> simp [h]
      map_smul' := fun a z ↦ by
        refine Prod.ext (funext fun p ↦ ?_) rfl
        by_cases h : (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p <;> simp [h] }

/-- The collar keeps the first radial coordinate and those of the top level, and clears the others.
-/
@[simp]
theorem collarKeep_fst (z : (Fin M → ℝ) × (Fin n → ℝ)) (p : Fin M) :
    (collarKeep k M n z).1 p =
      if (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p then z.1 p else 0 :=
  rfl

/-- The collar keeps the times. -/
@[simp]
theorem collarKeep_snd (z : (Fin M → ℝ) × (Fin n → ℝ)) : (collarKeep k M n z).2 = z.2 := rfl

/-- The coordinates of a collar. -/
theorem mem_collarCoords_iff {q : ℕ} :
    q ∈ collarCoords k ↔ q = 0 ∨ InLevel (k + 1) (k + 1) q :=
  or_congr Iff.rfl mem_stratumCoords_iff_inLevel

/-- Projecting twice is projecting once. -/
theorem collarKeep_collarKeep (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    collarKeep k M n (collarKeep k M n z) = collarKeep k M n z := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  by_cases h : (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p <;> simp [h]

/-- Negating commutes with the projection to the collar. -/
theorem collarKeep_signFlip (sg : Fin M → ℝ) (z : (Fin M → ℝ) × (Fin n → ℝ)) :
    collarKeep k M n (signFlip n sg z) = signFlip n sg (collarKeep k M n z) := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  by_cases h : (p : ℕ) = 0 ∨ InLevel (k + 1) (k + 1) p <;> simp [h]

/-- The signs folding points over one point of the collar agree on it. -/
theorem signFlip_foldSigns_eq {y z : (Fin M → ℝ) × (Fin n → ℝ)}
    (h : collarKeep k M n y = collarKeep k M n z) (v : (Fin M → ℝ) × (Fin n → ℝ)) :
    signFlip n (foldSigns (k + 1) y.1) (collarKeep k M n v) =
      signFlip n (foldSigns (k + 1) z.1) (collarKeep k M n v) := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  simp only [signFlip_fst, collarKeep_fst]
  split
  · next hp =>
    have he := congrFun (congrArg Prod.fst h :) p
    simp only [collarKeep_fst, if_pos hp] at he
    rcases hp with hp | ⟨hlt, -⟩ | ⟨hge, -⟩
    · simp [foldSigns, he]
    · simp [foldSigns, he]
    · simp [foldSigns, he]
  · rw [mul_zero, mul_zero]

variable {X : SingularityShape n (k + 1)} {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (bandType X)) m K a}
  {s : Canon.TopologicalSimplex a.len} {W : Set (Fin n → ℝ)} {j : ℕ}
  {z : (Fin M → ℝ) × (Fin n → ℝ)}

variable (s) in
/-- The point of a member at the coordinates of a stratum. -/
private abbrev stratumPoint (j : ℕ) (z : (Fin M → ℝ) × (Fin n → ℝ)) : Point n a.len :=
  inclPoint (n + 2 + M) (chartBase n j M + chartIncl n M z, s)

/-- The coordinates of the double of the point. -/
theorem coordPart_stratumPoint (j : ℕ) :
    coordPart n (stratumPoint s j z).1.1 = extendZero M z.1 := by
  simp [stratumPoint, coordPart_inclPoint, map_add]

/-- Its point of the collar. -/
theorem collarPoint_stratumPoint (j : ℕ) : collarPoint k (stratumPoint s j z) =
    (((collarCoords k).indicator (fold 1 (extendZero M z.1)), z.2), s) := by
  refine Prod.ext (Prod.ext ?_ (by simp [collarPoint, stratumPoint, inclPoint])) rfl
  show indicator _ (fold 1 (coordPart n _)) = _
  rw [coordPart_stratumPoint]

/-- Points kept alike by a collar lie over one point of it. -/
theorem collarPoint_stratumPoint_congr {y : (Fin M → ℝ) × (Fin n → ℝ)} (j : ℕ)
    (h : collarKeep k M n y = collarKeep k M n z) :
    collarPoint k (stratumPoint s j y) = collarPoint k (stratumPoint s j z) := by
  rw [collarPoint_stratumPoint, collarPoint_stratumPoint]
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) (congrArg Prod.snd h :)) rfl
  by_cases hq : q ∈ collarCoords k
  · simp only [indicator_of_mem hq, fold]
    have hxy : extendZero M y.1 q = extendZero M z.1 q := by
      unfold extendZero
      split
      · next hlt =>
        have he := congrFun (congrArg Prod.fst h :) ⟨q, hlt⟩
        simpa [collarKeep_fst, mem_collarCoords_iff.1 hq] using he
      · rfl
    split <;> rw [hxy]
  · simp [indicator_of_notMem hq]

/-- Negating radials keeps the point of the collar. -/
theorem collarPoint_stratumPoint_signFlip {sg : Fin M → ℝ} (hsg : IsRadialSigns (k + 1) sg)
    (j : ℕ) :
    collarPoint k (stratumPoint s j (signFlip n sg z)) = collarPoint k (stratumPoint s j z) := by
  rw [collarPoint_stratumPoint, collarPoint_stratumPoint]
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  by_cases hq : q ∈ collarCoords k
  · simp only [indicator_of_mem hq, fold, extendZero]
    by_cases hlt : q < M
    · simp only [dif_pos hlt, signFlip_fst]
      split
      · rcases (hsg ⟨q, hlt⟩).1 with e | e <;> simp [e]
      · next h1 =>
        rw [(hsg ⟨q, hlt⟩).2 (by
          rcases mem_collarCoords_iff.1 hq with h | ⟨h₁, h₂⟩ | ⟨h₁, -⟩
          · omega
          · omega
          · exact h₁), one_mul]
    · simp [hlt]
  · simp [indicator_of_notMem hq]

variable (hb : IsBand σ) (hc : IsConfig (forgetBand σ)) (hk : k < n)
  (hN : IsChartBound σ.family (n + 2 + M))

include hc hk hN

/-- In the orthant the vectors of the frame are tangent to the stratum, as a basis. -/
theorem exists_frame_tangent (hW : IsOpen W)
    (hz : z ∈ configStratum (forgetBand σ) W s j) (hj : j ≤ k)
    (hpos : ∀ p : Fin M, (p : ℕ) < k + 1 → 0 ≤ z.1 p) :
    ∃ w : Fin (n - j) → (Fin M → ℝ) × (Fin n → ℝ),
      (∀ d, w d ∈ tangentSpan (configStratum (forgetBand σ) W s j) z ∧
        inclLinear n M (w d) =
          (value (forgetBand σ) ⟨stratumPoint s j z, hz.2⟩).2 (d.castLE (Nat.sub_le _ _))) ∧
      LinearIndependent ℝ w := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  have hjn : j ≤ n := by omega
  let p : Point n a.len := inclPoint M (z, s)
  have hplace : placePoint j p = stratumPoint s j z :=
    (inclPoint_chartBase_add (j := j) (q := (z, s))).symm
  have hp : p ∈ doublePart (forgetBand σ) β j := by
    show placePoint j p ∈ (forgetBand σ).family.part β
    rw [hplace]
    exact hβ
  have hpq : ∀ q < k + 1 - j, 0 ≤ p.1.1 q := fun q hq ↦ by
    show 0 ≤ (inclPoint M (z, s)).1.1 q
    simp only [inclPoint]
    split
    · exact hpos _ (show q < k + 1 by omega)
    · exact le_rfl
  obtain ⟨hinj, hrange⟩ := (hc β).range_frameMap hjn hp hpq
  have hN' : ∀ p' ∈ doublePart (forgetBand σ) β j, ∀ q, M ≤ q → p'.1.1 q = 0 := fun p' hp' q hq ↦ by
    simpa [placePoint, placeCoord] using
      hN.zero _ (σ.family.mem_total_of_mem_part (β := β) hp') (n + 2 + q) (by omega)
  rw [verticalTangent_inclPoint hN' (z, s)] at hrange
  set V := doubleValue (forgetBand σ) j
    ⟨p, (forgetBand σ).family.mem_total_of_mem_part hp⟩
  have hV : V = value (forgetBand σ) ⟨stratumPoint s j z, hz.2⟩ :=
    congrArg (value (forgetBand σ)) (Subtype.ext hplace)
  have hle : Submodule.span ℝ (tangentConeAt ℝ
      {v | (v, s) ∈ inclPoint M ⁻¹' doublePart (forgetBand σ) β j} z) ≤
      tangentSpan (configStratum (forgetBand σ) W s j) z := by
    refine Submodule.span_mono ?_
    rw [← tangentConeAt_inter_nhds (t := Prod.snd ⁻¹' W)
      ((hW.preimage continuous_snd).mem_nhds hz.1)]
    refine tangentConeAt_mono fun v hv ↦ ⟨hv.2, ?_⟩
    rw [inclPoint_chartBase_add (q := (v, s))]
    exact (forgetBand σ).family.mem_total_of_mem_part (β := β) hv.1
  have hmem : ∀ d : Fin (n - j), ∃ w ∈ tangentSpan (configStratum (forgetBand σ) W s j) z,
      inclLinear n M w = V.2 (d.castLE (Nat.sub_le n j)) := fun d ↦ by
    have h : frameMap j V (EuclideanSpace.single d (1 : ℝ)) ∈ LinearMap.range
        (frameMap j V).toLinearMap := ⟨_, rfl⟩
    rw [hrange, frameMap_single] at h
    obtain ⟨w, hw, he⟩ := h
    exact ⟨w, hle hw, he⟩
  choose w hw he using hmem
  refine ⟨w, fun d ↦ ⟨hw d, hV ▸ he d⟩, LinearIndependent.of_comp (inclLinear n M).toLinearMap ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg d
  have h : frameMap j V (WithLp.toLp 2 g) = 0 := by
    rw [frameMap_apply]
    simpa [he] using hg
  exact congrArg (fun v : EuclideanSpace ℝ (Fin (n - j)) ↦ v d)
    (hinj (h.trans (map_zero _).symm))

omit hk hN in
/-- The value at a point of the stratum `j` has codimension `j`. -/
theorem codim_value_stratumPoint (hz : z ∈ configStratum (forgetBand σ) W s j) :
    codim (value σ ⟨stratumPoint s j z, hz.2⟩).1 = j := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  exact codim_eq_of_mem (hc β).toHasStrata hβ

omit hN in
/-- Negating radials keeps a stratum. -/
theorem signFlip_mem_configStratum {sg : Fin M → ℝ} (hsg : IsRadialSigns (k + 1) sg)
    (hz : z ∈ configStratum (forgetBand σ) W s j) :
    signFlip n sg z ∈ configStratum (forgetBand σ) W s j := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hz.2
  exact ⟨by simpa using hz.1,
    σ.family.mem_total_of_mem_part (exists_signFlip hc.hasStrata (by omega) hsg hβ).choose⟩

omit hk hN in
/-- A point over the point `P` of the collar with the product of the link at `x` and the frame `f`
has the folded coordinates of a point of the link and its vectors. -/
theorem exists_link_of_mem_band {P : Point n a.len} {x : X.Label (Fin.last k).succ}
    {f : Fin n → Ambient n} (hj : j ≤ k)
    (hall : ∀ q : σ.family.total, collarPoint k q.1 = P → codim (value σ q).1 ≤ k →
      foldedPoint q.1 (value σ q).1 ∈ productSet x {(P, f)})
    (hz : z ∈ configStratum (forgetBand σ) W s j)
    (hP : collarPoint k (stratumPoint s j z) = P) :
    ∃ zE ∈ X.link (Fin.last k) x ⟨j, Nat.lt_succ_iff.2 hj⟩,
      fold (k + 1 - j) (extendZero M z.1) = linkEmb (k + 1) k zE.1.1.1 + P.1.1 ∧
      ∀ d : Fin (n - j), IsLinkVector x ⟨j, Nat.lt_succ_iff.2 hj⟩ zE.1.1 f d
        ((value σ ⟨stratumPoint s j z, hz.2⟩).1.2 (d.castLE (Nat.sub_le _ _))) := by
  have hcod := codim_value_stratumPoint hc hz
  obtain ⟨w, rfl, j₁, zE, hE, h₁, h₂, h₃⟩ :=
    hall ⟨stratumPoint s j z, hz.2⟩ hP (hcod.trans_le hj)
  obtain rfl : j₁ = ⟨j, Nat.lt_succ_iff.2 hj⟩ := Fin.ext <| by
    have h : codim (value σ ⟨stratumPoint s j z, hz.2⟩).1 = (j₁ : ℕ) := by
      show ((((value σ ⟨stratumPoint s j z, hz.2⟩).1).1.ofTopology.1 : Fin (k + 2)) : ℕ) = j₁
      rw [show (value σ ⟨stratumPoint s j z, hz.2⟩).1.1.ofTopology = _ from h₂]
      rfl
    exact h.symm.trans hcod
  refine ⟨zE, hE, ?_, fun d ↦ ?_⟩
  · have h := congrArg (fun q : Point n a.len ↦ q.1.1) h₁
    simpa [foldedPoint, foldedCoord, coordPart_stratumPoint, hcod] using h
  · have h := h₃ (d.castLE (Nat.sub_le _ _))
    rw [dif_pos (show ((d.castLE (Nat.sub_le _ _) : Fin n) : ℕ) < n - j from d.isLt)] at h
    exact h

/-- The collar frame at a folded point is independent and tangent to the stratum. -/
theorem exists_collarFrame_tangent (hlink : ∀ x, X.IsLink (Fin.last k) x) (hW : IsOpen W)
    {P : Point n a.len} {x : X.Label (Fin.last k).succ} {f : Fin n → Ambient n} (hj : j ≤ k)
    (hall : ∀ q : σ.family.total, collarPoint k q.1 = P → codim (value σ q).1 ≤ k →
      foldedPoint q.1 (value σ q).1 ∈ productSet x {(P, f)})
    (lin : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] (Fin M → ℝ) × (Fin n → ℝ))
    (hlin : ∀ u, lin u = projLinear n M (collarComb hk f u))
    (hz : z ∈ configStratum (forgetBand σ) W s j)
    (hpos : ∀ p : Fin M, (p : ℕ) < k + 1 → 0 ≤ z.1 p)
    (hP : collarPoint k (stratumPoint s j z) = P) :
    Function.Injective lin ∧
      ∀ u, lin u ∈ tangentSpan (configStratum (forgetBand σ) W s j) z := by
  obtain ⟨zE, hE, -, hvec⟩ := exists_link_of_mem_band hc hj hall hz hP
  obtain ⟨w, hw, hwi⟩ := exists_frame_tangent hc hk hN hW hz hj hpos
  obtain ⟨r, LP, hLP⟩ := Collar.exists_linkPiece_link X (Fin.last k) x (hlink x) hk
    ⟨j, Nat.lt_succ_iff.2 hj⟩
  obtain ⟨C, hC, hCf⟩ := exists_collarFrame_coeff LP
    (S := {w | (∀ a : Fin n, (a : ℕ) < k → w.2.1 a = 1 / 2) ∧
      w.2 ∈ HigherBord.boxFamily (linkIntervals n k)}) hLP hk ⟨zE, hE, rfl⟩
  have hcomb : ∀ u, lin u = ∑ d, C u d • w d := fun u ↦ by
    rw [hlin, hCf f _ hvec u, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [map_smul]
    exact congrArg (C u d • ·) ((congrArg _ (hw d).2).symm.trans (projLinear_inclLinear _))
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ hC ?_, fun u ↦ ?_⟩
  · rw [hcomb] at hu
    rw [map_zero]
    exact PiLp.ext (Fintype.linearIndependent_iff.1 hwi _ hu)
  · rw [hcomb]
    exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (hw d).1

include hb

/-- **The image of the tangent spaces.** Over one point of the collar they project onto a space
of dimension `n - k` which does not depend on the point. -/
theorem exists_collar_tangents (hlink : ∀ x, X.IsLink (Fin.last k) x) (hW : IsOpen W) (hj : j ≤ k)
    (h0 : 0 < M) (hz : z ∈ configStratum (forgetBand σ) W s j) (hr : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    ∃ Q : Submodule ℝ ((Fin M → ℝ) × (Fin n → ℝ)), finrank ℝ Q = n - k ∧
      ∀ y ∈ configStratum (forgetBand σ) W s j, collarKeep k M n y = collarKeep k M n z →
        Q ≤ (tangentSpan (configStratum (forgetBand σ) W s j) y).map
            (collarKeep k M n).toLinearMap := by
  obtain ⟨x, f, hf, hall, -⟩ := hb.product ⟨stratumPoint s j z, hz.2⟩
    ((codim_value_stratumPoint hc hz).trans_le hj) (by
      rw [← sq_le_one_iff_abs_le_one, coordPart_stratumPoint]
      simpa [extendZero, h0] using hr)
  let lin : EuclideanSpace ℝ (Fin (n - (k + 1) + 1)) →ₗ[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
    (projLinear n M).toLinearMap ∘ₗ
      { toFun := collarComb hk f
        map_add' := fun u v ↦ by simp [collarComb, add_smul, Finset.sum_add_distrib]
        map_smul' := fun b u ↦ by simp [collarComb, Finset.smul_sum, smul_smul] }
  have hkeep : ∀ u, collarKeep k M n (lin u) = lin u := fun u ↦ by
    refine Prod.ext (funext fun p ↦ ?_) rfl
    rw [collarKeep_fst]
    split
    · rfl
    · next hp =>
      refine Eq.symm ?_
      show (collarComb hk f u).1 p = 0
      simp [collarComb, Prod.fst_sum,
        fun q ↦ (hf q).1 (p : ℕ) (mem_collarCoords_iff.not.2 hp)]
  have hall' : ∀ q : σ.family.total, collarPoint k q.1 = collarPoint k (stratumPoint s j z) →
      codim (value σ q).1 ≤ k → foldedPoint q.1 (value σ q).1 ∈
        productSet x {(collarPoint k (stratumPoint s j z), f)} := fun q hq hle ↦ (hall q hq hle).1
  have hframe : ∀ {y}, y ∈ configStratum (forgetBand σ) W s j →
      (∀ p : Fin M, (p : ℕ) < k + 1 → 0 ≤ y.1 p) →
      collarPoint k (stratumPoint s j y) = collarPoint k (stratumPoint s j z) →
      Function.Injective lin ∧
        ∀ u, lin u ∈ tangentSpan (configStratum (forgetBand σ) W s j) y :=
    exists_collarFrame_tangent hc hk hN hlink hW hj hall' lin (fun _ ↦ rfl)
  refine ⟨(LinearMap.range lin).map (signFlip n (foldSigns (k + 1) z.1)).toLinearMap, ?_,
    fun y hy hyz ↦ ?_⟩
  · obtain ⟨hinj, -⟩ := hframe
      (signFlip_mem_configStratum hc hk (isRadialSigns_foldSigns z.1) hz)
      (fun p hp ↦ by simpa using foldSigns_mul_nonneg z.1 hp)
      (collarPoint_stratumPoint_signFlip (isRadialSigns_foldSigns z.1) j)
    rw [← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
      (Function.LeftInverse.injective
        (signFlip_signFlip (n := n) (isRadialSigns_foldSigns (k := k + 1) z.1))) _),
      LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
    omega
  · set sg := foldSigns (k + 1) y.1
    have hsg : IsRadialSigns (k + 1) sg := isRadialSigns_foldSigns y.1
    obtain ⟨-, hmem⟩ := hframe (signFlip_mem_configStratum hc hk hsg hy)
      (fun p hp ↦ by simpa [sg] using foldSigns_mul_nonneg y.1 hp)
      ((collarPoint_stratumPoint_signFlip hsg j).trans (collarPoint_stratumPoint_congr j hyz))
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    refine ⟨signFlip n sg (lin u), ?_, ?_⟩
    · have h := map_mem_tangentSpan (signFlip n sg)
        (fun v hv ↦ signFlip_mem_configStratum hc hk hsg hv) (hmem u)
      rwa [signFlip_signFlip hsg] at h
    · show collarKeep k M n (signFlip n sg (lin u)) = signFlip n _ (lin u)
      rw [collarKeep_signFlip, ← hkeep u, collarKeep_collarKeep, signFlip_foldSigns_eq hyz]

omit hb hk in
/-- A link point over a point of the collar, put in the coordinates of the double, lies in the
stratum; its coordinates outside these vanish. -/
theorem mem_configStratum_of_link {P : Point n a.len} {x : X.Label (Fin.last k).succ}
    {f : Fin n → Ambient n} (hkn : k < n) (hj : j ≤ k) {r : ℕ}
    (hex : ∀ w ∈ productSet x {(P, f)}, ∃ q : σ.family.total,
      collarPoint k q.1 = P ∧ foldedPoint q.1 (value σ q).1 = w)
    (LP : LinkPiece (EuclideanSpace ℝ (Fin (n - j))) (Bundle.Trivial (WithDiscreteTopology
        (X.Label ((⟨j, Nat.lt_succ_iff.2 hj⟩ : Fin (k + 1)).castLE
          (Nat.succ_le_succ (Fin.last k).isLt.le)))) (EuclideanSpace ℝ (Fin (n - j))))
      r (k - j) (k - j) (n - (k + 1)))
    {S : Set (HigherBord.TotalInf n 0)}
    (hLP : X.link (Fin.last k) x ⟨j, Nat.lt_succ_iff.2 hj⟩ = LP.graph k ∩ {z | z.1.1 ∈ S})
    (hS : ∀ g : ℕ → ℝ, ∀ w ∈ S, (g, w.2) ∈ S)
    {zE : StratumGraph n j _ 0} (hE : zE ∈ X.link (Fin.last k) x ⟨j, Nat.lt_succ_iff.2 hj⟩)
    {m : HigherBord.Total r 0 0} (hm : m ∈ LP.toPBord.M)
    (hmpos : ∀ t : Fin r, (t : ℕ) < k - j → 0 ≤ m.1 t)
    (hP : collarPoint k (stratumPoint s j z) = P) (hzW : z.2 ∈ W)
    (hcoord : ∀ p : Fin M, (p : ℕ) ∉ collarCoords k →
      fold (k + 1 - j) (extendZero M z.1) p = linkEmb (k + 1) k (extendZero r m.1) p) :
    z ∈ configStratum (forgetBand σ) W s j ∧
      ∀ t : Fin r, M ≤ linkCoord (k + 1) k t → m.1 t = 0 := by
  let q' : Collar.orthantBundle LP.toPBord.M (k - j) :=
    ⟨(m, 0), ⟨hm, Submodule.zero_mem _⟩, hmpos⟩
  let zE' : StratumGraph n j _ 0 :=
    (((extendZero r m.1, zE.1.1.2),
      (extendZero r (0 : Fin r → ℝ),
        Collar.slots k (0 : EuclideanSpace ℝ (Fin (n - (k + 1) + 1))))), LP.total q' 0)
  have hE' : zE' ∈ X.link (Fin.last k) x ⟨j, Nat.lt_succ_iff.2 hj⟩ := by
    rw [hLP] at hE ⊢
    exact ⟨⟨q', 0, rfl, rfl, rfl, rfl⟩, hS _ _ hE.2⟩
  let j' : Fin (k + 1) := ⟨j, Nat.lt_succ_iff.2 hj⟩
  choose v hv using fun d : Fin (n - (j' : ℕ)) ↦
    (existsUnique_isLinkVector (j := j') LP hLP hkn ⟨zE', hE', rfl⟩ f d).exists
  obtain ⟨q₀, -, hq₀⟩ := hex (((linkEmb (k + 1) k (extendZero r m.1) + P.1.1, P.1.2), P.2),
    (WithTopology.toTopology ⊥
      ⟨(⟨j, Nat.lt_succ_iff.2 hj⟩ : Fin (k + 1)).castSucc, zE'.2.proj.ofTopology⟩,
      fun d ↦ if hd : (d : ℕ) < n - j then v ⟨d, hd⟩ else 0))
    ⟨(P, f), rfl, j', zE', hE', rfl, rfl, fun d ↦ by
      show if hd : (d : ℕ) < n - j then _ else _ = (0 : Ambient n)
      split
      · next hd => simp only [dif_pos hd]; exact hv _
      · next hd => simp only [dif_neg hd]⟩
  obtain ⟨⟨v₀, s₀⟩, hv₀⟩ : ∃ w, inclPoint (n + 2 + M) w = q₀.1 :=
    exists_inclPoint (hN.zero _ q₀.2)
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q₀.2
  rw [← hv₀] at hβ
  have hval : value (forgetBand σ) ⟨_, σ.family.mem_total_of_mem_part hβ⟩ =
      (value σ q₀).1 := congrArg (value (forgetBand σ)) (Subtype.ext hv₀)
  have hcq : codim (value σ q₀).1 = j := by
    rw [show (value σ q₀).1 = _ from congrArg Prod.snd hq₀]
    rfl
  subst hP
  obtain rfl : s = s₀ := by
    have h := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.2) hq₀
    rw [← hv₀] at h
    exact h.symm
  have htime : v₀.2 = z.2 := by
    have h := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.2) hq₀
    rw [← hv₀] at h
    exact h.trans (congrArg (fun w : Point n a.len ↦ w.1.2)
      (collarPoint_stratumPoint (k := k) (s := s) (z := z) j) :)
  have hcoords : fold (k + 1 - j) (extendZero M (chartDrop n M v₀).1) =
      linkEmb (k + 1) k (extendZero r m.1) +
        (collarCoords k).indicator (fold 1 (extendZero M z.1)) := by
    have h := congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) hq₀
    simp only [foldedPoint, foldedCoord, hcq] at h
    rwa [← hv₀, coordPart_inclPoint, collarPoint_stratumPoint] at h
  have hout : ∀ p, M ≤ p → linkEmb (k + 1) k (extendZero r m.1) p = 0 := fun p hp ↦ by
    have h := congrFun hcoords p
    rw [Pi.add_apply] at h
    by_cases hc' : p ∈ collarCoords k
    · exact linkEmb_apply_of_mem_collarCoords _ hc'
    · rw [indicator_of_notMem hc', add_zero] at h
      rw [← h]
      simp [fold, extendZero, not_lt.2 hp]
  obtain ⟨hmem, -⟩ := (hc β).exists_of_fold hβ (v' := chartBase n j M + chartIncl n M z)
    (by simp [htime])
    (by rw [hval, hcq]; exact isStandIn_chartBase (by omega) _)
    (by
      rw [hval, hcq, map_add, chartDrop_chartBase, zero_add, chartDrop_chartIncl, hcoords]
      funext p
      rw [Pi.add_apply]
      by_cases hp : p ∈ collarCoords k
      · rw [linkEmb_apply_of_mem_collarCoords _ hp, zero_add, indicator_of_mem hp]
        unfold fold
        rcases mem_collarCoords_iff.1 hp with h | ⟨h, h'⟩ | ⟨h, -⟩
        · rw [if_pos (by omega), if_pos (by omega)]
        · omega
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [indicator_of_notMem hp, add_zero]
        by_cases hlt : p < M
        · exact hcoord ⟨p, hlt⟩ hp
        · rw [hout p (not_lt.1 hlt)]
          simp [fold, extendZero, hlt])
  refine ⟨⟨hzW, σ.family.mem_total_of_mem_part hmem⟩, fun t ht ↦ ?_⟩
  have h := hout _ ht
  rwa [linkEmb_apply_linkCoord k.le_succ, Generic.extendZero_val] at h

/-- **The fibres of a band.** Through each point of a stratum within the band passes a manifold of
dimension `k - j` in the stratum over one point of the collar. -/
theorem exists_bandFibre (hlink : ∀ x, X.IsLink (Fin.last k) x) (hj : j ≤ k) (h0 : 0 < M)
    (hz : z ∈ configStratum (forgetBand σ) W s j) (hr : z.1 ⟨0, h0⟩ ^ 2 ≤ 1) :
    ∃ (γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ))
      (γ' : (Fin (k - j) → ℝ) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ)), γ 0 = z ∧
      Function.Injective γ' ∧ HasStrictFDerivAt γ γ' 0 ∧
      ∀ᶠ u in 𝓝 0, γ u ∈ configStratum (forgetBand σ) W s j ∧
        collarKeep k M n (γ u) = collarKeep k M n z := by
  obtain ⟨x, f, -, hall, hex⟩ := hb.product ⟨stratumPoint s j z, hz.2⟩
    ((codim_value_stratumPoint hc hz).trans_le hj) (by
      rw [← sq_le_one_iff_abs_le_one, coordPart_stratumPoint]
      simpa [extendZero, h0] using hr)
  obtain ⟨zE, hE, hfold, -⟩ :=
    exists_link_of_mem_band hc hj (fun q hq hle ↦ (hall q hq hle).1) hz rfl
  obtain ⟨r, LP, hLP⟩ := Collar.exists_linkPiece_link X (Fin.last k) x (hlink x) hk
    ⟨j, Nat.lt_succ_iff.2 hj⟩
  have hE₀ := hE
  rw [hLP] at hE
  obtain ⟨⟨q, -, hq₁, -⟩, -⟩ := hE
  set P := collarPoint k (stratumPoint s j z) with hP
  have hnot : ∀ t, linkCoord (k + 1) k t ∉ collarCoords k := fun t ht ↦ by
    have h := linkEmb_apply_linkCoord k.le_succ (fun _ ↦ (1 : ℝ)) t
    rw [linkEmb_apply_of_mem_collarCoords _ ht] at h
    exact zero_ne_one h
  have hP0 : ∀ p ∉ collarCoords k, P.1.1 p = 0 := fun p hp ↦ indicator_of_notMem hp _
  have hcoord : ∀ t, linkCoord (k + 1) k t < k + 1 - j ↔ t < k - j := fun t ↦ by
    by_cases ht : t < k
    · rw [linkCoord_of_lt ht]
      omega
    · rw [linkCoord_of_le (not_lt.1 ht)]
      omega
  let pull : ((Fin M → ℝ) × (Fin n → ℝ)) →L[ℝ] Fin r → ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v t ↦ extendZero M v.1 (linkCoord (k + 1) k t)
      map_add' := fun v w ↦ funext fun t ↦ by simp [extendZero]; split <;> simp
      map_smul' := fun b v ↦ funext fun t ↦ by simp [extendZero] }
  have habs : ∀ t : Fin r,
      |pull z t| = |q.1.1.1 t| ∧ (k - j ≤ (t : ℕ) → pull z t = q.1.1.1 t) := fun t ↦ by
    have h := congrFun hfold (linkCoord (k + 1) k t)
    rw [Pi.add_apply, linkEmb_apply_linkCoord k.le_succ, hP0 _ (hnot t), add_zero, hq₁,
      Generic.extendZero_val] at h
    simp only [fold, hcoord] at h
    split_ifs at h with ht
    · exact ⟨by rw [abs_of_nonneg (q.2.2 t ht), ← h]; rfl, fun hle ↦ absurd ht hle.not_gt⟩
    · exact ⟨congrArg abs h, fun _ ↦ h⟩
  have hm := mem_of_abs_eq LP.isSymmetric q.2.1.1 (pull z) (fun t ht ↦ (habs t).2 ht)
    fun t ↦ (habs t).1
  obtain ⟨φ, φ', hφ₀, hφ'inj, hφ, hφM⟩ :=
    exists_strictParam LP.toPBord.isSubmanifold_base
      (x := (pull z, q.1.1.2.1))
      (show (pull z, q.1.1.2.1, HigherBord.ExtSimplex.vertex 0) ∈ LP.toPBord.M by
        rw [← HigherBord.ExtSimplex.eq_vertex_zero q.1.1.2.2]; exact hm)
  let place : ((Fin r → ℝ) × (Fin 0 → ℝ)) →L[ℝ] (Fin M → ℝ) × (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (fun p ↦ linkEmb (k + 1) k (extendZero r v.1) p, 0)
        map_add' := fun v w ↦ by
          have h : extendZero r (v + w).1 = extendZero r v.1 + extendZero r w.1 :=
            funext fun t ↦ by simp [extendZero]; split <;> simp
          refine Prod.ext (funext fun p ↦ ?_) (add_zero _).symm
          simp only [h, linkEmb_add k.le_succ]
          rfl
        map_smul' := fun b v ↦ by
          have h : extendZero r (b • v).1 = b • extendZero r v.1 :=
            funext fun t ↦ by simp [extendZero]
          refine Prod.ext (funext fun p ↦ ?_) (smul_zero _).symm
          show linkEmb (k + 1) k (extendZero r (b • v).1) p = _
          rw [h]
          exact congrFun (Collar.push_smul (linkCoord_injective k.le_succ) b (extendZero r v.1))
            (p : ℕ) }
  let γ : (Fin (k - j) → ℝ) → (Fin M → ℝ) × (Fin n → ℝ) := fun u ↦
    collarKeep k M n z + place (φ u)
  have hkeep : ∀ u, collarKeep k M n (γ u) = collarKeep k M n z := fun u ↦ by
    have h : collarKeep k M n (place (φ u)) = 0 := by
      refine Prod.ext (funext fun p ↦ ?_) rfl
      rw [collarKeep_fst]
      split
      · next hp => exact linkEmb_apply_of_mem_collarCoords _ (mem_collarCoords_iff.2 hp)
      · rfl
    simp [γ, h, collarKeep_collarKeep]
  have hγ₁ : ∀ u (p : Fin M), (p : ℕ) ∉ collarCoords k →
      (γ u).1 p = linkEmb (k + 1) k (extendZero r (φ u).1) p := fun u p hp ↦ by
    simp [γ, place, mem_collarCoords_iff.not.1 hp]
  have hmem : ∀ᶠ u in 𝓝 0, γ u ∈ configStratum (forgetBand σ) W s j ∧
      pull (γ u) = (φ u).1 := by
    filter_upwards [hφM] with u hu
    let fu : Fin r → ℝ := fun t ↦ if (t : ℕ) < k - j then |(φ u).1 t| else (φ u).1 t
    have hfu := mem_of_abs_eq LP.isSymmetric hu fu (fun t ht ↦ if_neg ht.not_gt) fun t ↦ by
      by_cases ht : (t : ℕ) < k - j <;> simp [fu, ht]
    obtain ⟨hγu, hvan⟩ := mem_configStratum_of_link (z := γ u) (W := W) hc hN hk hj hex LP
      (S := {w | (∀ a : Fin n, (a : ℕ) < k → w.2.1 a = 1 / 2) ∧
        w.2 ∈ HigherBord.boxFamily (linkIntervals n k)})
      hLP (fun g w hw ↦ hw) hE₀ hfu (fun t ht ↦ by simp [fu, ht])
      (collarPoint_stratumPoint_congr j (hkeep u))
      (by simpa [γ, place] using hz.1) fun p hp ↦ by
        simp only [fold, Generic.extendZero_val, hγ₁ u p hp]
        by_cases ht : ∃ t, linkCoord (k + 1) k t = p
        · obtain ⟨t, ht⟩ := ht
          rw [← ht]
          simp only [hcoord, linkEmb_apply_linkCoord k.le_succ]
          by_cases htr : t < r
          · simp [extendZero, htr, fu]
          · simp [extendZero, htr]
        · push Not at ht
          simp [CobordismSingularities.linkEmb_eq_zero ht]
    refine ⟨hγu, funext fun t ↦ ?_⟩
    show extendZero M (γ u).1 (linkCoord (k + 1) k t) = (φ u).1 t
    unfold extendZero
    split
    · rw [hγ₁ u _ (hnot t), linkEmb_apply_linkCoord k.le_succ]
      simp [extendZero]
    · next hlt =>
      have h := hvan t (not_lt.1 hlt)
      simp only [fu] at h
      split at h
      · exact (abs_eq_zero.1 h).symm
      · exact h.symm
  have hγ₀ : γ 0 = z := by
    refine Prod.ext (funext fun p ↦ ?_) (by simp [γ, place])
    by_cases hp : (p : ℕ) ∈ collarCoords k
    · have h := congrFun (congrArg Prod.fst (hkeep 0) :) p
      simpa [collarKeep_fst, mem_collarCoords_iff.1 hp] using h
    rw [hγ₁ 0 p hp, hφ₀]
    by_cases ht : ∃ t, linkCoord (k + 1) k t = p
    · obtain ⟨t, ht⟩ := ht
      rw [← ht, linkEmb_apply_linkCoord k.le_succ]
      by_cases htr : t < r
      · simp [extendZero, htr, pull, ht]
      · have h := congrFun hfold (linkCoord (k + 1) k t)
        rw [Pi.add_apply, linkEmb_apply_linkCoord k.le_succ, hP0 _ (hnot t), add_zero, hq₁,
          ht] at h
        simp only [extendZero, dif_neg htr] at h ⊢
        simp only [fold, extendZero, dif_pos p.isLt] at h
        split at h
        · exact (abs_eq_zero.1 h).symm
        · exact h.symm
    · push Not at ht
      rw [CobordismSingularities.linkEmb_eq_zero ht]
      have h := congrFun hfold p
      rw [Pi.add_apply, CobordismSingularities.linkEmb_eq_zero ht, zero_add, hP0 p hp] at h
      simp only [fold, Generic.extendZero_val] at h
      split at h
      · exact (abs_eq_zero.1 h).symm
      · exact h.symm
  have hγ : HasStrictFDerivAt γ (place.comp φ') 0 :=
    ((place.hasStrictFDerivAt.comp 0 hφ).const_add (collarKeep k M n z) :)
  refine ⟨γ, _, hγ₀, (injective_iff_map_eq_zero _).2 fun u hu ↦ hφ'inj ?_, hγ,
    hmem.mono fun u hu ↦ ⟨hu.1, hkeep u⟩⟩
  have h : pull.comp (place.comp φ') = (ContinuousLinearMap.fst ℝ _ _).comp φ' :=
    (pull.hasFDerivAt.comp 0 hγ.hasFDerivAt).unique
      ((((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).comp 0 hφ.hasFDerivAt).congr_of_eventuallyEq
        (hmem.mono fun u hu ↦ hu.2))
  rw [map_zero]
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  refine (DFunLike.congr_fun h u).symm.trans ?_
  show pull ((place.comp φ') u) = 0
  rw [hu, map_zero]

end CobordismSingularities.Excision
