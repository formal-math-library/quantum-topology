/-
A boundary pair whose field keeps the slices of a product neighbourhood.
-/
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.Manifold.SupportedConj
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.Move
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Fields along the slices near the boundary

Let the slices of the product neighbourhood of a decomposing surface be vertical in the collars.
The boundary conditions on a field are convex, so the slab component of a field with these
conditions can be taken away: on `R±` along the fibres, on which the height is constant there,
near the edges along a vector on which the differential of the height vanishes, and on the annuli
there is none.

## Main results

* `Manifold.exists_inwardSection`: an inward field on a compact manifold with boundary.
* `Sutured.DecomposingSurface.exists_boundaryHeight_slices`: the pair.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Manifold

/-- A compact manifold with boundary has a smooth field that points inwards on the boundary. -/
theorem exists_inwardSection {n : ℕ} [NeZero n] (F : Type*) [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ChartedSpace (EuclideanHalfSpace n) F] [IsManifold (𝓡∂ n) ∞ F] :
    ∃ ξ : ∀ x : F, TangentSpace (𝓡∂ n) x,
      ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun x => (⟨x, ξ x⟩ : TangentBundle (𝓡∂ n) F)) ∧
      ∀ x ∈ (𝓡∂ n).boundary F, 0 < (show EuclideanSpace ℝ (Fin n) from ξ x) 0 := by
  obtain ⟨Ψ, hΨ, hΨ0, hpos⟩ := exists_inwardPush (n := n) (F := F)
  refine ⟨fun x => mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (halfLineMk 0, x)
    ((halfLineInward, 0) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)), ?_,
    fun x hx => hpos x hx⟩
  refine (((hΨ.contMDiff_tangentMap (m := ∞) le_rfl).comp
    contMDiff_halfLineInward_prod).comp
      ((contMDiff_const (c := halfLineMk 0)).prodMk contMDiff_id)).congr fun x => ?_
  show (⟨x, _⟩ : TangentBundle (𝓡∂ n) F) = tangentMap ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ _
  exact Bundle.TotalSpace.ext (hΨ0 x).symm HEq.rfl

end Manifold

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- At an extremum the differential vanishes along a vector whose chart line stays in the
model. -/
theorem mfderiv_apply_eq_zero_of_isLocalExtr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] {g : P → ℝ} {p : P} (hg : IsLocalMax g p ∨ IsLocalMin g p)
    (hd : MDifferentiableAt I 𝓘(ℝ, ℝ) g p) {u : E}
    (hu : ∀ r : ℝ, extChartAt I p p + r • u ∈ range I) :
    mfderiv I 𝓘(ℝ, ℝ) g p u = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] ℝ, HasMFDerivAt I 𝓘(ℝ, ℝ) g p D := ⟨_, hd.hasMFDerivAt⟩
  rw [hD.mfderiv]
  show D u = 0
  set z := extChartAt I p p
  have hL : HasFDerivAt (fun r : ℝ => z + r • u)
      (ContinuousLinearMap.toSpanSingleton ℝ u) 0 :=
    ((ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt).const_add z
  have hz : z + (0 : ℝ) • u = z := by simp
  have hcomp : HasDerivAt (fun r : ℝ => g ((extChartAt I p).symm (z + r • u))) (D u) 0 := by
    have h2 : HasFDerivWithinAt (writtenInExtChartAt I 𝓘(ℝ, ℝ) p g) D (range I)
        ((fun r : ℝ => z + r • u) 0) := by
      show HasFDerivWithinAt _ D _ (z + (0 : ℝ) • u)
      rw [hz]
      exact hD.2
    have h3 : HasFDerivAt (fun r : ℝ => g ((extChartAt I p).symm (z + r • u)))
        (D.comp (ContinuousLinearMap.toSpanSingleton ℝ u)) 0 :=
      (HasFDerivWithinAt.comp (g := writtenInExtChartAt I 𝓘(ℝ, ℝ) p g) (0 : ℝ) h2
        hL.hasFDerivWithinAt (fun r _ => hu r)).hasFDerivAt
        (univ_mem : (univ : Set ℝ) ∈ 𝓝 0)
    have h4 := h3.hasDerivAt
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply_one] at h4
  have hlim : Tendsto (fun r : ℝ => (extChartAt I p).symm (z + r • u)) (𝓝 0) (𝓝 p) := by
    have h := (continuousAt_extChartAt_symm (I := I) p).comp_of_eq hL.continuousAt hz
    rw [ContinuousAt] at h
    simpa [hz, z, Function.comp_def] using h
  have hp0 : (extChartAt I p).symm (z + (0 : ℝ) • u) = p := by simp [z]
  rcases hg with h | h
  · refine IsLocalMax.hasDerivAt_eq_zero ?_ hcomp
    filter_upwards [hlim.eventually h] with r hr
    exact le_of_le_of_eq hr (congrArg g hp0).symm
  · refine IsLocalMin.hasDerivAt_eq_zero ?_ hcomp
    filter_upwards [hlim.eventually h] with r hr
    exact le_of_eq_of_le (congrArg g hp0) hr

namespace DecomposingSurface

/-- Up to height two in the collars the slices of the product neighbourhood of height less than
`c₀` are vertical. -/
def HasVerticalSlices (S : DecomposingSurface γ) (c₀ : ℝ) : Prop :=
  ∀ i z, ∀ t ∈ Icc (-2 : ℝ) 2, ∀ p, |p.2| < c₀ → S.tube p = γ.collar i (z, t) →
    ∀ t' ∈ Icc (-2 : ℝ) 2, ∀ p', |p'.2| < c₀ → S.tube p' = γ.collar i (z, t') → p.2 = p'.2

variable (S : DecomposingSurface γ)

/-- The product neighbourhood is a local diffeomorphism. -/
theorem isLocalDiffeomorph_tube :
    IsLocalDiffeomorph ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ S.tube :=
  Manifold.isLocalDiffeomorph_of_isOpenEmbedding S.isDecomposingTube.1 S.isDecomposingTube.2.1
    S.isDecomposingTube.2.2.1

/-- At an extremum of a function on the product over the boundary the differential vanishes as
soon as it does along the fibre and along one direction leaving the boundary. -/
theorem mfderiv_eq_zero_of_inward {S : DecomposingSurface γ} {f : M → ℝ} {x : S.Surface} {s : ℝ}
    (hx : x ∈ (𝓡∂ 2).boundary S.Surface) (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f (S.tube (x, s)))
    (hext : IsLocalMax (f ∘ S.tube) (x, s) ∨ IsLocalMin (f ∘ S.tube) (x, s))
    {e : EuclideanSpace ℝ (Fin 2)}
    (he : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ S.tube) (x, s)
      ((e, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0)
    (hs : mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ S.tube) (x, s)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0)
    (he0 : e 0 ≠ 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (S.tube (x, s)) = 0 := by
  obtain ⟨hts, -, htd, -, -, -, -⟩ := S.isDecomposingTube
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (S.tube (x, s))
  show L = 0
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, s)
  have hd := (hts (x, s)).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hfd := hf.mdifferentiableAt (by simp)
  have hLD : ∀ u, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (f ∘ S.tube) (x, s) u = L (D u) :=
    fun u => mfderiv_comp_apply (x, s) hfd hd u
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨⟨v, r⟩, rfl⟩ := (htd (x, s)).2 u
  have hsplit : ((v, r) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (v - (v 0 / e 0) • e, 0) + (v 0 / e 0) • (e, 0) + r • (0, 1) := by simp
  show L (D (v, r)) = 0
  rw [hsplit, map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
    show L (D (e, 0)) = 0 from (hLD _).symm.trans he,
    show L (D (0, 1)) = 0 from (hLD _).symm.trans hs, smul_zero, smul_zero, add_zero, add_zero]
  refine (hLD _).symm.trans (mfderiv_apply_eq_zero_of_isLocalExtr hext (hfd.comp _ hd) fun t => ?_)
  rw [extChartAt_prod, modelWithCorners_prod_coe, range_prodMap,
    range_modelWithCornersEuclideanHalfSpace]
  refine ⟨?_, by simp⟩
  show 0 ≤ (extChartAt (𝓡∂ 2) x x + t • (v - (v 0 / e 0) • e)) 0
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.smul_apply]
  simp only [smul_eq_mul]
  rw [div_mul_cancel₀ _ he0, sub_self, mul_zero, add_zero]
  exact ((chartAt (EuclideanHalfSpace 2) x) x).2

/-- The velocity across an annulus is tangent to vertical slices. -/
theorem HasVerticalSlices.snd_eq_zero_of_vertical {c₀ : ℝ} (hv : S.HasVerticalSlices c₀)
    {p : S.Surface × ℝ} (hp : |p.2| < c₀) {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hpe : S.tube p = γ.collar i (z, t))
    {a : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p}
    (ha : (show EuclideanSpace ℝ (Fin 3) from
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p a) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)) :
    (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 = 0 := by
  have hloc := S.isLocalDiffeomorph_tube p
  set L := hloc.localInverse
  have hcs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s : ℝ => γ.collar i (z, s) :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hev : ∀ᶠ s in 𝓝 t, (L (γ.collar i (z, s))).2 = p.2 := by
    have h1 : ∀ᶠ r in 𝓝 (γ.collar i (z, t)), r ∈ L.source ∧ |(L r).2| < c₀ := by
      rw [← hpe]
      refine Filter.Eventually.and (L.open_source.mem_nhds hloc.localInverse_mem_source)
        ((continuous_abs.comp continuous_snd).continuousAt.comp
          hloc.localInverse_contMDiffAt.continuousAt |>.eventually (gt_mem_nhds ?_))
      show |(L (S.tube p)).2| < c₀
      rw [show L (S.tube p) = p from hloc.localInverse_left_inv hloc.localInverse_mem_target]
      exact hp
    have h2 : ∀ᶠ s in 𝓝 t, s ∈ Icc (-2 : ℝ) 2 :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    filter_upwards [hcs.continuous.continuousAt.eventually h1, h2] with s hs hs2
    exact (hv i z t ⟨by linarith [ht.1], by linarith [ht.2]⟩ p hp hpe s hs2 _ hs.2
      (hloc.localInverse_right_inv hs.1)).symm
  have hL : MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p) :=
    hloc.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  have hid : mfderiv (𝓡∂ 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) L (S.tube p)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p a) = a := by
    rw [← mfderiv_comp_apply p hL (hloc.contMDiffAt.mdifferentiableAt (by simp)),
      hloc.localInverse_eventuallyEq_left.mfderiv_eq, mfderiv_id]
    rfl
  rw [hpe] at hL hid
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((Prod.snd ∘ L) ∘ fun s => γ.collar i (z, s)) t (1 : ℝ) =
      0 := by
    rw [(show ((Prod.snd ∘ L) ∘ fun s => γ.collar i (z, s)) =ᶠ[𝓝 t] fun _ => p.2 from
      hev).mfderiv_eq, mfderiv_const]
    rfl
  have h4 := mfderiv_comp_apply t
    ((mdifferentiableAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))).comp _ hL)
    (hcs t |>.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [h3, mfderiv_comp_apply _ (mdifferentiableAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))) hL,
    mfderiv_snd] at h4
  refine (congrArg (fun u : EuclideanSpace ℝ (Fin 2) × ℝ => u.2)
    (hid.symm.trans (congrArg _ ha))).trans ?_
  exact h4.symm

/-- Near the boundary there are a height and a field with the boundary behaviour of a balanced
diagram, the field along the slices of a thin slab. -/
theorem exists_boundaryHeight_slices (hT : γ.tori = ∅) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hv : S.HasVerticalSlices c₀) :
    ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (U : Set M) (c₁ : ℝ),
      IsOpen U ∧ (𝓡∂ 3).boundary M ⊆ U ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ((∀ q ∈ γ.rMinus, f q = -1) ∧ (∀ q ∈ γ.rPlus, f q = 1) ∧ ∀ i z, f (γ.suture i z) = 0) ∧
      (∀ q, f q ∈ Icc (-1 : ℝ) 1) ∧
      (∀ q ∈ (𝓡∂ 3).interior M, f q ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ q, γ.IsBoundaryVector q (w q)) ∧
      (∀ q ∈ U, w q ≠ 0 ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q ≠ 0) ∧
      (∀ q ∈ U, q ∉ γ.edges → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      0 < c₁ ∧ c₁ ≤ c₀ ∧
      ∀ p, |p.2| < c₁ → ∀ a,
        mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p a = w (S.tube p) →
          (show EuclideanSpace ℝ (Fin 2) × ℝ from a).2 = 0 := by
  obtain ⟨f, w₀, U₀, hU₀, hU₀b, hf, hw₀, hval, hle, hlt, hbv, hne, hinc⟩ :=
    γ.exists_boundaryHeight hT
  obtain ⟨hts, hte, htd, htb, -, htf, -⟩ := S.isDecomposingTube
  have hloc := S.isLocalDiffeomorph_tube
  have : T2Space S.Surface :=
    T2Space.of_injective_continuous (f := fun x : S.Surface => S.tube (x, 0))
      (fun a b e => congrArg Prod.fst (hte.injective e))
      (hts.continuous.comp (continuous_id.prodMk continuous_const))
  let J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  obtain ⟨ξ, hξ, hξpos⟩ := Manifold.exists_inwardSection (n := 2) S.Surface
  -- the two fields of the product and the derivatives of the height along them
  let I₀ : ∀ p : S.Surface × ℝ, TangentSpace J p := fun p =>
    ((ξ p.1, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)
  let Y : ∀ p : S.Surface × ℝ, TangentSpace J p := fun _ =>
    ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hI₀ : ContMDiff J J.tangent ∞ fun p => (⟨p, I₀ p⟩ : TangentBundle J (S.Surface × ℝ)) :=
    contMDiff_equivTangentBundleProd_symm.comp ((hξ.comp contMDiff_fst).prodMk
      ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_snd))
  have hone : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent ∞
      fun s : ℝ => (⟨s, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have hY : ContMDiff J J.tangent ∞ fun p => (⟨p, Y p⟩ : TangentBundle J (S.Surface × ℝ)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2))).comp contMDiff_fst).prodMk
        (hone.comp contMDiff_snd))
  let G : S.Surface × ℝ → ℝ := f ∘ S.tube
  have hG : ContMDiff J 𝓘(ℝ, ℝ) ∞ G := hf.comp hts
  let gY : S.Surface × ℝ → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) G p (Y p)
  let gI : S.Surface × ℝ → ℝ := fun p => mfderiv J 𝓘(ℝ, ℝ) G p (I₀ p)
  have hgY : ContMDiff J 𝓘(ℝ, ℝ) ∞ gY :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hG hY.contMDiffOn)
  have hgI : ContMDiff J 𝓘(ℝ, ℝ) ∞ gI :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hG hI₀.contMDiffOn)
  have hGd : ∀ p u, (show ℝ from mfderiv J 𝓘(ℝ, ℝ) G p u) =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (S.tube p) (mfderiv J (𝓡∂ 3) S.tube p u) := fun p u =>
    mfderiv_comp_apply p ((hf _).mdifferentiableAt (by simp))
      ((hts p).mdifferentiableAt (by simp)) u
  -- tangential directions over the edge
  have hY0 : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ s : ℝ,
      (show EuclideanSpace ℝ (Fin 3) from mfderiv J (𝓡∂ 3) S.tube (x, s) (Y (x, s))) 0 = 0 := by
    intro x hx s
    have h := Manifold.mfderiv_apply_zero_eq_zero (j := fun r : ℝ => S.tube (x, r)) (x := s)
      (((hts (x, s)).mdifferentiableAt (by simp)).comp s
        ((mdifferentiableAt_const (c := x)).prodMk mdifferentiableAt_id))
      BoundarylessManifold.isInteriorPoint ((htb (x, s)).2 hx) (1 : ℝ)
    have h2 := mfderiv_comp_apply s ((hts (x, s)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := x)).prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := s)))
      (1 : ℝ)
    rw [mfderiv_prod_right] at h2
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h2.symm).trans h
  have hconst : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ s : ℝ, |s| < 1 →
      S.tube (x, s) ∈ γ.rPlus ∪ γ.rMinus → gY (x, s) = 0 := by
    intro x hx s hs hR
    have hmem : ∀ᶠ r in 𝓝 s, r ∈ Icc (-1 : ℝ) 1 :=
      Icc_mem_nhds (abs_lt.1 hs).1 (abs_lt.1 hs).2
    have hsI : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 hs.le
    have hc : (fun r : ℝ => G (x, r)) =ᶠ[𝓝 s] fun _ => G (x, s) := by
      filter_upwards [hmem] with r hr
      rcases hR with h | h
      · exact (hval.2.1 _ ((htf x hx r hr).1.2 ((htf x hx s hsI).1.1 h))).trans
          (hval.2.1 _ h).symm
      · exact (hval.1 _ ((htf x hx r hr).2.1.2 ((htf x hx s hsI).2.1.1 h))).trans
          (hval.1 _ h).symm
    have h := mfderiv_comp_apply s ((hG (x, s)).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := x)).prodMk (mdifferentiableAt_id (I := 𝓘(ℝ, ℝ)) (x := s)))
      (1 : ℝ)
    rw [mfderiv_prod_right] at h
    refine h.symm.trans ?_
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r => G (x, r)) s (1 : ℝ) = 0
    rw [hc.mfderiv_eq, mfderiv_const]
    rfl
  -- over the edges the height changes along the inward field
  set Ed : Set (S.Surface × ℝ) := S.tube ⁻¹' γ.edges ∩ {p | |p.2| ≤ 1 / 2}
  have hedb : ∀ q ∈ γ.edges, q ∈ (𝓡∂ 3).boundary M ∧ q ∈ γ.rPlus ∪ γ.rMinus := by
    rintro q ⟨i, z, rfl | rfl⟩
    · exact ⟨γ.collar_subset i (mem_range_self _),
        Or.inr ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)⟩
    · exact ⟨γ.collar_subset i (mem_range_self _),
        Or.inl ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)⟩
  have hEdI : ∀ p ∈ Ed, gI p ≠ 0 := by
    rintro ⟨x, s⟩ ⟨he, hs⟩ h0
    obtain ⟨hqb, hqR⟩ := hedb _ he
    have hx : x ∈ (𝓡∂ 2).boundary S.Surface := (htb (x, s)).1 hqb
    have hd0 : gY (x, s) = 0 :=
      hconst x hx s (lt_of_le_of_lt (show |s| ≤ 1 / 2 from hs) (by norm_num)) hqR
    refine (hne _ (hU₀b hqb)).2 ?_
    refine mfderiv_eq_zero_of_inward hx (hf _) ?_ h0 hd0 (hξpos x hx).ne'
    rcases hqR with h | h
    · exact Or.inl (.of_forall fun r => (hle _).2.trans (hval.2.1 _ h).ge)
    · exact Or.inr (.of_forall fun r => (hval.1 _ h).le.trans (hle _).1)
  have hedc : IsClosed γ.edges := by
    have : γ.edges = ⋃ i, γ.collar i '' (univ ×ˢ {-1, 1}) := by
      ext q
      simp only [SuturedManifold.edges, mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists,
        mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, z, h | h⟩
        · exact ⟨i, z, -1, Or.inl rfl, h.symm⟩
        · exact ⟨i, z, 1, Or.inr rfl, h.symm⟩
      · rintro ⟨i, z, t, rfl | rfl, h⟩
        · exact ⟨i, z, Or.inl h.symm⟩
        · exact ⟨i, z, Or.inr h.symm⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun i =>
      ((isCompact_univ.prod (toFinite _).isCompact).image
        (γ.collar i).contMDiff.continuous).isClosed
  have hEdc : IsClosed Ed :=
    (hedc.preimage hts.continuous).inter (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨u, huo, hEu, hu0⟩ := normal_exists_closure_subset hEdc
    (isOpen_ne_fun hgI.continuous continuous_const) hEdI
  obtain ⟨lam, hlam, hlam0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior J (n := ⊤) hEdc
    (hEu.trans (interior_maximal subset_closure huo))
  let μ : S.Surface × ℝ → ℝ := fun p => lam p * gY p / gI p
  have hμ : ContMDiff J 𝓘(ℝ, ℝ) ∞ μ := by
    intro p
    by_cases hp : p ∈ tsupport lam
    · exact ((lam.contMDiff p).mul (hgY p)).div₀ (hgI p) (hu0
        (closure_minimal (fun r hr => of_not_not fun h => Function.mem_support.1 hr (hlam0 r h))
          isClosed_closure hp))
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hp).mono fun r hr => by
          simp [μ, show lam r = 0 from hr])
  -- the slab component of the field and the change
  set c₁ := min c₀ (1 / 2) / 2
  have hc₁ : 0 < c₁ := half_pos (lt_min hc₀ (by norm_num))
  have hc₁' : 2 * c₁ ≤ c₀ ∧ 2 * c₁ ≤ 1 / 2 := by
    constructor <;> simp only [c₁] <;> linarith [min_le_left c₀ (1 / 2), min_le_right c₀ (1 / 2)]
  let χb : ContDiffBump (0 : ℝ) := ⟨c₁, 2 * c₁, hc₁, by linarith⟩
  let χ : ℝ → ℝ := χb
  have hχ : ContDiff ℝ ∞ χ := χb.contDiff
  have hχ1 : ∀ r, |r| ≤ c₁ → χ r = 1 := fun r hr =>
    χb.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hr)
  have hχ0 : ∀ r, 2 * c₁ ≤ |r| → χ r = 0 := fun r hr => χb.zero_of_le_dist (by simpa using hr)
  let τ : M → ℝ := extend S.tube (fun p => χ p.2 * p.2) 0
  have hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ :=
    Manifold.contMDiff_extend_zero hloc hte.injective
      ((hχ.contMDiff.comp contMDiff_snd).mul contMDiff_snd)
      (isCompact_univ.prod (isCompact_Icc (a := -(2 * c₁)) (b := 2 * c₁))) fun p hp => by
        rw [hχ0 _ (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩)), zero_mul]
  let b : S.Surface × ℝ → ℝ := fun p =>
    χ p.2 * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (S.tube p) (w₀ (S.tube p)))
  let V : ∀ p : S.Surface × ℝ, TangentSpace J p := fun p => b p • (μ p • I₀ p - Y p)
  have hb : ContMDiff J 𝓘(ℝ, ℝ) ∞ b :=
    (hχ.contMDiff.comp contMDiff_snd).mul
      ((contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hτ hw₀.contMDiffOn)).comp hts)
  have hV : ContMDiff J J.tangent ∞ fun p => (⟨p, V p⟩ : TangentBundle J (S.Surface × ℝ)) :=
    hb.smul_section ((hμ.smul_section hI₀).sub_section hY)
  have hKV : ∀ p ∉ (univ : Set S.Surface) ×ˢ Icc (-(2 * c₁)) (2 * c₁), V p = 0 := fun p hp => by
    have hb0 : b p = 0 :=
      mul_eq_zero_of_left (hχ0 _ (le_of_lt (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩))) _
    simp only [V, hb0, zero_smul]
  let K : ∀ q : M, TangentSpace (𝓡∂ 3) q := Manifold.pushFieldZero S.tube V
  let w : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => w₀ q + K q
  have hKt : ∀ p, K (S.tube p) = mfderiv J (𝓡∂ 3) S.tube p (V p) := fun p =>
    Manifold.pushFieldZero_apply hte.injective V p
  have hK0 : ∀ q ∉ range S.tube, K q = 0 := fun q hq =>
    Manifold.pushFieldZero_of_notMem_range V hq
  have hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M)) :=
    hw₀.add_section (Manifold.contMDiff_pushFieldZero hloc hte.injective hV
      (isCompact_univ.prod isCompact_Icc) hKV)
  have hτd : ∀ p u, |p.2| < c₁ ∨ (show EuclideanSpace ℝ (Fin 2) × ℝ from u).2 = 0 →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (S.tube p) (mfderiv J (𝓡∂ 3) S.tube p u)) =
        (show EuclideanSpace ℝ (Fin 2) × ℝ from u).2 := by
    intro p u hu
    let h1 : ℝ → ℝ := fun r => χ r * r
    have hh : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h1 p.2 :=
      ((hχ.mul contDiff_id).differentiable (by simp) _).mdifferentiableAt
    refine (mfderiv_comp_apply p ((hτ _).mdifferentiableAt (by simp))
      ((hts p).mdifferentiableAt (by simp)) u).symm.trans ?_
    rw [show τ ∘ S.tube = h1 ∘ Prod.snd from
        funext fun r => by simp [τ, h1, hte.injective.extend_apply],
      mfderiv_comp p hh mdifferentiableAt_snd, mfderiv_snd]
    show (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h1 p.2) (show EuclideanSpace ℝ (Fin 2) × ℝ from u).2 = _
    rcases hu with hu | hu
    · have h2 : h1 =ᶠ[𝓝 p.2] id := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with r hr
        simp [h1, hχ1 r (le_of_lt hr)]
      rw [h2.mfderiv_eq, mfderiv_id]
      rfl
    · rw [hu]
      exact map_zero _
  -- on the boundary: none in the annuli, along the fibres elsewhere
  have hbd : ∀ x ∈ (𝓡∂ 2).boundary S.Surface, ∀ s, b (x, s) = 0 ∨
      gY (x, s) = 0 ∧ S.tube (x, s) ∉ γ.annuli := by
    intro x hx s
    by_cases hs : 2 * c₁ ≤ |s|
    · exact Or.inl (mul_eq_zero_of_left (hχ0 s hs) _)
    rw [not_le] at hs
    by_cases hA : S.tube (x, s) ∈ γ.annuli
    · refine Or.inl (mul_eq_zero_of_right _ ?_)
      obtain ⟨i, ⟨z, t⟩, ht, hq⟩ := mem_iUnion.1 hA
      obtain ⟨r, hr, hreq⟩ := (hbv (S.tube (x, s))).2.2 i z t ht hq
      obtain ⟨a, ha⟩ := (htd (x, s)).2
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun u : ℝ => γ.collar i (z, u)) t (1 : ℝ))
      have h2 := hv.snd_eq_zero_of_vertical S (by linarith [hc₁'.1] : |(x, s).2| < c₀) ht hq.symm ha
      have h3 : w₀ (S.tube (x, s)) = r • mfderiv J (𝓡∂ 3) S.tube (x, s) a := by
        rw [ha]; exact hreq
      rw [h3, map_smul]
      exact smul_eq_zero_of_right r ((hτd (x, s) a (Or.inr h2)).trans h2)
    · refine Or.inr ⟨hconst x hx s (by linarith [hc₁'.2]) ?_, hA⟩
      rcases SuturedManifold.mem_rPlus_or_rMinus_or_annuli hT ((htb (x, s)).2 hx) with (h | h) | h
      exacts [Or.inl h, Or.inr h, absurd h hA]
  let Df : M → ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)
  let DK : M → ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (K q)
  have hDf : ∀ q, Df q = (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w₀ q)) + DK q := fun q =>
    map_add (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q) _ _
  have hDKt : ∀ p, DK (S.tube p) = b p * (μ p * gI p - gY p) := fun p => by
    show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (S.tube p) (K (S.tube p))) = _
    rw [hKt, ← hGd p (V p)]
    simp only [V, map_smul, map_sub, gI, gY]
    rfl
  have hDKb : ∀ q ∈ (𝓡∂ 3).boundary M, DK q = 0 := by
    intro q hq
    by_cases h : q ∈ range S.tube
    · obtain ⟨⟨x, s⟩, rfl⟩ := h
      rw [hDKt]
      rcases hbd x ((htb (x, s)).1 hq) s with h | ⟨h, -⟩
      · exact mul_eq_zero_of_left h _
      · simp [μ, h]
    · simp [DK, hK0 q h]
      rfl
  have hKb : ∀ q, q ∈ (𝓡∂ 3).boundary M → ((q ∈ γ.annuli → K q = 0) ∧
      (show EuclideanSpace ℝ (Fin 3) from K q) 0 = 0) := by
    intro q hq
    by_cases h : q ∈ range S.tube
    · obtain ⟨⟨x, s⟩, rfl⟩ := h
      have hx := (htb (x, s)).1 hq
      rw [hKt]
      rcases hbd x hx s with h | ⟨h, hA⟩
      · simp [V, h]
        rfl
      · refine ⟨fun h' => absurd h' hA, ?_⟩
        have hμ0 : μ (x, s) = 0 := by simp [μ, h]
        simp only [V, hμ0, zero_smul, zero_sub, map_smul, map_neg]
        show (b (x, s) • -(show EuclideanSpace ℝ (Fin 3) from
          mfderiv J (𝓡∂ 3) S.tube (x, s) (Y (x, s)))) 0 = 0
        rw [PiLp.smul_apply, PiLp.neg_apply, hY0 x hx s]
        simp
    · rw [hK0 q h]
      exact ⟨fun _ => rfl, by simp; rfl⟩
  have hwbv : ∀ q, γ.IsBoundaryVector q (w q) := by
    intro q
    by_cases hq : q ∈ (𝓡∂ 3).boundary M
    swap
    · refine ⟨fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl h.1)))) hq,
        fun h => absurd (γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr h.1)))) hq,
        fun i z t _ h => absurd (h ▸ γ.collar_subset i (mem_range_self (z, t))) hq⟩
    obtain ⟨hKa, hK00⟩ := hKb q hq
    have h0 : (show EuclideanSpace ℝ (Fin 3) from w q) 0 =
        (show EuclideanSpace ℝ (Fin 3) from w₀ q) 0 := by
      show (show EuclideanSpace ℝ (Fin 3) from w₀ q) 0 +
        (show EuclideanSpace ℝ (Fin 3) from K q) 0 = _
      rw [hK00, add_zero]
    refine ⟨fun h => ?_, fun h => ?_, fun i z t ht h => ?_⟩
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hq, ?_⟩
      exact h0.symm ▸ ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbv q).1 h)).2
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hq, ?_⟩
      have h' := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 ((hbv q).2.1 h)).2
      show -((show EuclideanSpace ℝ (Fin 3) from w q) 0) < 0
      rw [h0]
      exact h'
    · have hK : w q = w₀ q := by
        show w₀ q + K q = _
        rw [hKa (mem_iUnion.2 ⟨i, (z, t), ht, h⟩), add_zero]
      rw [hK]
      exact (hbv q).2.2 i z t ht h
  set U : Set M := U₀ ∩ ({q | 0 < Df q} ∪ interior {q | DK q = 0})
  have hDfc : Continuous Df :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field hf hw.contMDiffOn)).continuous
  have hUb : (𝓡∂ 3).boundary M ⊆ U := by
    intro q hq
    refine ⟨hU₀b hq, ?_⟩
    by_cases he : q ∈ γ.edges
    swap
    · exact Or.inl (by
        show 0 < Df q
        rw [hDf, hDKb q hq, add_zero]
        exact hinc q (hU₀b hq) he)
    refine Or.inr (mem_interior_iff_mem_nhds.2 ?_)
    by_cases hKq : q ∈ S.tube '' ((univ : Set S.Surface) ×ˢ Icc (-(2 * c₁)) (2 * c₁))
    · obtain ⟨p, hp, rfl⟩ := hKq
      have hpE : p ∈ Ed := ⟨he, le_trans (abs_le.2 hp.2) hc₁'.2⟩
      have h1 : ∀ᶠ r in 𝓝 p, μ r * gI r - gY r = 0 := by
        filter_upwards [hlam.filter_mono (nhds_le_nhdsSet hpE),
          (isOpen_ne_fun hgI.continuous continuous_const).mem_nhds (hEdI p hpE)] with r hr hr'
        simp only [μ, hr, one_mul]
        rw [div_mul_cancel₀ _ hr', sub_self]
      refine mem_of_superset (hte.isOpenMap.image_mem_nhds h1) ?_
      rintro _ ⟨r, hr, rfl⟩
      show DK (S.tube r) = 0
      rw [hDKt, hr, mul_zero]
    · filter_upwards [((isCompact_univ.prod isCompact_Icc).image
        hts.continuous).isClosed.isOpen_compl.mem_nhds hKq] with r hr
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f r (K r)) = 0
      by_cases h : r ∈ range S.tube
      · obtain ⟨p, rfl⟩ := h
        rw [hKt, hKV p fun hp => hr (mem_image_of_mem _ hp), map_zero, map_zero]
        rfl
      · rw [hK0 r h, map_zero]
        rfl
  have hpos : ∀ q ∈ U, q ∉ γ.edges → 0 < Df q := by
    intro q hq he
    rcases hq.2 with h | h
    · exact h
    · rw [hDf, show DK q = 0 from (interior_subset h : q ∈ {q | DK q = 0}), add_zero]
      exact hinc q hq.1 he
  refine ⟨f, w, U, c₁, hU₀.inter ((isOpen_lt continuous_const hDfc).union isOpen_interior), hUb,
    hf, hw, hval, hle, hlt, hwbv, fun q hq => ⟨?_, (hne q hq.1).2⟩, hpos, hc₁,
    by linarith [hc₁'.1], ?_⟩
  · by_cases he : q ∈ γ.edges
    · obtain ⟨i, z, t, ht, h⟩ : ∃ i z, ∃ t ∈ Icc (-1 : ℝ) 1, q = γ.collar i (z, t) := by
        obtain ⟨i, z, h | h⟩ := he
        exacts [⟨i, z, -1, by norm_num, h⟩, ⟨i, z, 1, by norm_num, h⟩]
      obtain ⟨r, hr, hreq⟩ := (hwbv q).2.2 i z t ht h.symm
      subst h
      exact fun h0 => γ.mfderiv_collar_vertical_ne_zero i z t
        ((smul_eq_zero.1 (hreq.symm.trans h0)).resolve_left hr.ne')
    · intro h0
      have := hpos q hq he
      simp only [Df, h0, map_zero] at this
      exact lt_irrefl _ this
  · intro p hp a ha
    obtain ⟨a₀, ha₀⟩ := (htd p).2 (w₀ (S.tube p))
    have ha₁ : a = a₀ + V p := by
      refine (htd p).1 ?_
      rw [ha, map_add, ha₀, ← hKt]
    have hb₀ : b p = (show EuclideanSpace ℝ (Fin 2) × ℝ from a₀).2 := by
      show χ p.2 * _ = _
      rw [hχ1 _ hp.le, one_mul, ← ha₀]
      exact hτd p a₀ (Or.inl hp)
    rw [ha₁]
    show (show EuclideanSpace ℝ (Fin 2) × ℝ from a₀).2 + b p * (μ p * 0 - 1) = 0
    rw [← hb₀]
    ring

end DecomposingSurface

end Sutured
