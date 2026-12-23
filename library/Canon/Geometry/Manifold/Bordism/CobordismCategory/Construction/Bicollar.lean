import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Collar
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Bicollars: collaring the seam of a glued cobordism on both sides

Let `W` be obtained by gluing cobordisms `W₁` and `W₂` along a closed manifold `Y`. The image of
`Y` in `W`, called the seam, is a closed hypersurface with two sides that avoids the boundary.
We construct a collar `Y × ℝ → W` of it sending `Y × (-∞, 0]` to `W₁` and `Y × [0, ∞)` to `W₂`,
and show that each half is a collar of the corresponding end of its piece.

## Outline of the argument

* Local coordinates. By the inverse function theorem, a point of the seam has a neighbourhood
  with coordinates `(r, t)`, where `t` vanishes exactly on the seam and `r` is a retraction to it.
  In a small box the sets `t > 0` and `t < 0` are connected and disjoint from the seam, hence each
  is contained in a single piece. Since `dt ≠ 0`, the two pieces are distinct.
* Globalisation. The signed coordinates are added up with a partition of unity in `W`; the
  retractions are averaged likewise in a Euclidean space that has `Y` as a neighbourhood retract.
  The resulting function `τ` has positive derivative along vectors pointing into `W₂`, so
  `(R, τ)` is a local diffeomorphism at the seam. The collar comes from a tube around `Y × {0}`
  inside its image.
* Halves. Seen inside its own piece, each half of the collar is a local diffeomorphism onto
  `Y × [0, ∞)`, by the version of the inverse function theorem for manifolds with boundary.

## Main result

* `BordismConstruction.SeamCollar.bicollarNE`: every nonempty seam admits a two-sided collar.
-/

noncomputable section

open Set Topology Manifold
open ClosedOrientedManifold Filter
open scoped Manifold ContDiff

universe u

local notation "𝓑" d:max => ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)
local notation "ℍ" d:max => ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)

/-- The vector space on which the product of a `d`-manifold and an interval is modelled. -/
private abbrev Vec (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)

namespace BordismConstruction
namespace SeamCollar

open Function (Bijective Injective)

variable {n : ℕ}

/-! ### Injectivity and surjectivity of differentials -/

section Differential

variable {E₁ E₂ E₃ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂}
  {K : ModelWithCorners ℝ E₃ H₃}
  {X₁ X₂ X₃ : Type*}
  [TopologicalSpace X₁] [ChartedSpace H₁ X₁]
  [TopologicalSpace X₂] [ChartedSpace H₂ X₂]
  [TopologicalSpace X₃] [ChartedSpace H₃ X₃]

/-- If `g ∘ f` agrees near `x` with a map whose differential at `x` is injective, then the
differential of `f` at `x` is injective. -/
theorem injective_mfderiv_of_comp
    {f : X₁ → X₂} {g : X₂ → X₃} {h : X₁ → X₃} {x : X₁}
    (dg : MDifferentiableAt J K g (f x)) (df : MDifferentiableAt I J f x)
    (near : g ∘ f =ᶠ[𝓝 x] h) (inj : Injective (mfderiv I K h x)) :
    Injective (mfderiv I J f x) := by
  refine fun a b hab => inj ?_
  rw [← near.mfderiv_eq, mfderiv_comp x dg df]
  exact congrArg (mfderiv J K g (f x)) hab

end Differential

/-- The differential of a smooth embedding of a closed manifold into a manifold with boundary is
injective at every point. -/
theorem injective_mfderiv_embedding (ret : Retract.{u} n) {Z : ClosedOrientedManifold.{u} n}
    {X : Type u} [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
    {i : Z → X} (emb : IsSmoothEmbedding (𝓡 n) (𝓑 n) ∞ i) (p : Z) :
    Injective (mfderiv (𝓡 n) (𝓑 n) i p) := by
  obtain ⟨N, e, U, ρ, smoothE, openU, memU, retE, locExt⟩ := ret Z
  -- The Euclidean embedding `e` has a smooth left inverse, so it is immersed.
  have immE : Injective (mfderiv (𝓡 n) (𝓡 N) e p) := by
    obtain ⟨r, agree, smoothR⟩ := locExt p
    refine injective_mfderiv_of_comp (K := 𝓡 n) (g := r) (h := id)
      ((smoothR.contMDiffAt (openU.mem_nhds (memU p))).mdifferentiableAt (by simp))
      (smoothE.contMDiffAt.mdifferentiableAt (by simp))
      (Eventually.of_forall fun a => (agree ⟨e a, memU a⟩).trans (retE a)) ?_
    rw [mfderiv_id]
    exact fun _ _ same => same
  -- Near `p`, the map `e` factors through `i`.
  obtain ⟨V, nhdsV, q, smoothQ, factor⟩ := Collaring.exists_local_ext n Z emb smoothE p
  refine injective_mfderiv_of_comp (K := 𝓡 N) (g := q) (h := e)
    ((smoothQ.contMDiffAt nhdsV).mdifferentiableAt (by simp))
    (emb.isImmersion.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) ?_ immE
  filter_upwards [emb.isEmbedding.continuous.continuousAt.preimage_mem_nhds nhdsV] with a ha
  exact factor a ha

/-- For a map between manifolds of the same dimension `n + 1`, a differential that is injective is
also surjective. -/
theorem surjective_of_injective_tangent {X X' : Type*}
    [TopologicalSpace X] [ChartedSpace (ℍ n) X]
    [TopologicalSpace X'] [ChartedSpace (ℍ n) X']
    {j : X → X'} {z : X} (inj : Injective (mfderiv (𝓑 n) (𝓑 n) j z)) :
    Function.Surjective <| mfderiv (𝓑 n) (𝓑 n) j z := by
  let L : Vec n →ₗ[ℝ] Vec n := (mfderiv (𝓑 n) (𝓑 n) j z).toLinearMap
  have injL : Injective L := inj
  have surjL : Function.Surjective L := LinearMap.surjective_of_injective (f := L) injL
  exact surjL

/-! ### Shrinking the line to an interval -/

/-- A diffeomorphism from the line to the interval `(-r, r)`. It serves to reparametrise a tube
of radius `r` by all of `Y × ℝ`. -/
def squeeze (r : ℝ) : OpenPartialHomeomorph ℝ ℝ :=
  OpenPartialHomeomorph.univBall 0 r

/-- An explicit expression for `squeeze r`. -/
theorem squeeze_apply {r : ℝ} (hr : 0 < r) (a : ℝ) :
    squeeze r a = r * ((√(1 + a ^ 2))⁻¹ * a) := by
  simp [squeeze, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall,
    OpenPartialHomeomorph.unitBallBall, hr]

/-- The value of `squeeze r` is nonnegative exactly at nonnegative numbers. -/
theorem squeeze_nonneg_iff {r : ℝ} (hr : 0 < r) (a : ℝ) : 0 ≤ squeeze r a ↔ 0 ≤ a := by
  have factor : 0 < r * (√(1 + a ^ 2))⁻¹ :=
    mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  rw [squeeze_apply hr, ← mul_assoc, mul_nonneg_iff_of_pos_left factor]

/-- The value of `squeeze r` is nonpositive exactly at nonpositive numbers. -/
theorem squeeze_nonpos_iff {r : ℝ} (hr : 0 < r) (a : ℝ) : squeeze r a ≤ 0 ↔ a ≤ 0 := by
  have odd : squeeze r (-a) = -squeeze r a := by simp [squeeze_apply hr]
  exact neg_nonneg.symm.trans (by rw [← odd, squeeze_nonneg_iff hr, neg_nonneg])

/-! ### Basic properties of the seam -/

section Seam

variable {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} n}
  {W₁ : Cobordism Y₀ Y₁} {W₂ : Cobordism Y₁ Y₂} {W : Cobordism Y₀ Y₂}
  {j₁ : W₁.W → W.W} {j₂ : W₂.W → W.W}

/-- The map from the common end `Y₁` to the glued cobordism whose image is the seam. -/
def seam (V : Cobordism Y₀ Y₁) (i : V.W → W.W) (p : Y₁) : W.W :=
  i (V.inclOut p)

/-- The seam can equally be computed through the incoming end of `W₂`. -/
theorem seam_eq (glue : Glued n W₁ W₂ W j₁ j₂) (p : Y₁) :
    seam W₁ j₁ p = j₂ (W₂.inclIn p) := by
  rcases glue with ⟨-, -, -, -, -, -, -, -, -, -, ends, -, -⟩
  exact congrFun ends p

/-- The map `seam` is smooth. -/
theorem contMDiff_seam (glue : Glued n W₁ W₂ W j₁ j₂) :
    ContMDiff (𝓡 n) (𝓑 n) ∞ (seam W₁ j₁) := by
  have smoothOut := W₁.isSmoothEmbedding_inclOut.isImmersion.contMDiff
  exact glue.1.comp smoothOut

/-- The map `seam` is injective. -/
theorem injective_seam (glue : Glued n W₁ W₂ W j₁ j₂) : Injective (seam W₁ j₁) :=
  fun _ _ same =>
    W₁.isSmoothEmbedding_inclOut.isEmbedding.injective (glue.2.1.injective same)

/-- The seam is a closed subset of the glued cobordism. -/
theorem isClosed_range_seam (glue : Glued n W₁ W₂ W j₁ j₂) :
    IsClosed (range (seam W₁ j₁)) := by
  have cpt : IsCompact (range (seam W₁ j₁)) := isCompact_range (contMDiff_seam glue).continuous
  exact cpt.isClosed

/-- The intersection of the two pieces is the seam. -/
theorem range_inter_range (glue : Glued n W₁ W₂ W j₁ j₂) :
    range j₁ ∩ range j₂ = range (seam W₁ j₁) :=
  glue.2.2.2.2.2.2.2.2.2.1

/-- No point of the seam is a boundary point of the glued cobordism. -/
theorem seam_mem_interior (glue : Glued n W₁ W₂ W j₁ j₂) (p : Y₁) :
    seam W₁ j₁ p ∈ (𝓑 n).interior W.W := by
  have other := seam_eq glue p
  obtain ⟨-, emb₁, -, -, emb₂, -, -, -, -, -, -, inEnd, outEnd⟩ := glue
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← W.range_union, ← inEnd, ← outEnd]
  rintro (⟨a, ha⟩ | ⟨b, hb⟩)
  · exact Set.disjoint_left.1 W₁.disjoint_range (mem_range_self a)
      ⟨p, Eq.symm (emb₁.injective ha)⟩
  · exact Set.disjoint_left.1 W₂.disjoint_range (mem_range_self p)
      ⟨b, emb₂.injective (hb.trans other)⟩

/-- The differential of `seam` is injective at every point. -/
theorem injective_mfderiv_seam (ret : Retract.{u} n) (glue : Glued n W₁ W₂ W j₁ j₂) (p : Y₁) :
    Injective (mfderiv (𝓡 n) (𝓑 n) (seam W₁ j₁) p) := by
  have injOut := injective_mfderiv_embedding ret W₁.isSmoothEmbedding_inclOut p
  have smoothOut := W₁.isSmoothEmbedding_inclOut.isImmersion.contMDiff
  have chain := mfderiv_comp p (glue.1.contMDiffAt.mdifferentiableAt (by simp))
    (smoothOut.contMDiffAt.mdifferentiableAt (by simp))
  have split : mfderiv (𝓡 n) (𝓑 n) (seam W₁ j₁) p = _ := chain
  rw [split]
  exact (glue.2.2.1 _).comp injOut

/-! ### Parametrising a neighbourhood of a seam point -/

/-- Every point `k b₀` of the seam `k` has a neighbourhood parametrised by a neighbourhood of
`(b₀, 0)` in `Y₁ × ℝ`, with the seam at height `0`. In a chart `χ` at `k b₀` the parametrisation
is `(b, t) ↦ χ (k b) + t • v`, where `v` is a vector not tangent to the seam. -/
theorem exists_seam_param (ret : Retract.{u} n) (glue : Glued n W₁ W₂ W j₁ j₂) (b₀ : Y₁) :
    ∃ (Q : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞) (O : Set (Y₁ × ℝ)),
      IsOpen O ∧ O ⊆ Q.source ∧ (b₀, 0) ∈ O ∧ ∀ b, (b, 0) ∈ O → Q (b, 0) = seam W₁ j₁ b := by
  have smoothK := contMDiff_seam glue
  set k := seam W₁ j₁
  set χ := extChartAt (𝓑 n) (k b₀)
  -- The chart is smooth on its source, with bijective differential at the centre.
  have smoothχ : ∀ x ∈ χ.source, ContMDiffAt (𝓑 n) 𝓘(ℝ, Vec n) ∞ χ x := fun x hx =>
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)
  have bijχ : Bijective (mfderiv (𝓑 n) 𝓘(ℝ, Vec n) χ (k b₀)) :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓑 n) (k b₀))).bijective
  -- The differential `D` of the seam read in the chart.
  have diffK : MDifferentiableAt (𝓡 n) (𝓑 n) k b₀ :=
    smoothK.contMDiffAt.mdifferentiableAt (by simp)
  have derivχk : HasMFDerivAt (𝓡 n) 𝓘(ℝ, Vec n) (χ ∘ k) b₀
      ((mfderiv (𝓑 n) 𝓘(ℝ, Vec n) χ (k b₀)).comp (mfderiv (𝓡 n) (𝓑 n) k b₀)) :=
    ((smoothχ _ (mem_extChartAt_source _)).mdifferentiableAt (by simp)).hasMFDerivAt.comp b₀
      diffK.hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] Vec n :=
    (mfderiv (𝓑 n) 𝓘(ℝ, Vec n) χ (k b₀)).comp (mfderiv (𝓡 n) (𝓑 n) k b₀)
  have injD : Injective D := bijχ.1.comp (injective_mfderiv_seam ret glue b₀)
  -- For dimension reasons some vector `v` is transverse to the seam.
  obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range D.toLinearMap := by
    by_contra full
    push Not at full
    have rank : Module.finrank ℝ (LinearMap.range D.toLinearMap) = n := by
      rw [LinearMap.finrank_range_of_inj injD, finrank_euclideanSpace_fin]
    rw [LinearMap.range_eq_top.2 fun x => full x, finrank_top, Module.finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at rank
    omega
  -- The map `push` that translates the seam in the direction `v`, and the set where it is smooth.
  set dom : Set (Y₁ × ℝ) := {q | k q.1 ∈ χ.source}
  have openDom : IsOpen dom :=
    (isOpen_extChartAt_source (k b₀)).preimage (smoothK.continuous.comp continuous_fst)
  have memDom : (b₀, (0 : ℝ)) ∈ dom := mem_extChartAt_source (I := 𝓑 n) (k b₀)
  set push : Y₁ × ℝ → Vec n := fun q => χ (k q.1) + q.2 • v
  have pushZero : ∀ b : Y₁, push (b, 0) = χ (k b) := fun b => by simp [push]
  have smoothPush : ∀ q ∈ dom, ContMDiffAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, Vec n) ∞ push q :=
    fun q hq => ((smoothχ _ hq).comp q ((smoothK.comp contMDiff_fst) q)).add
      ((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_snd q)
  set dpush : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] Vec n :=
    D.comp (ContinuousLinearMap.fst ℝ _ ℝ) + (ContinuousLinearMap.snd ℝ _ ℝ).smulRight v
  have derivPush : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, Vec n) push (b₀, (0 : ℝ)) dpush := by
    have along := derivχk.comp (b₀, (0 : ℝ)) (hasMFDerivAt_fst (I' := 𝓘(ℝ)) (b₀, (0 : ℝ)))
    have across : HasMFDerivAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, Vec n)
        (fun q : Y₁ × ℝ => q.2 • v) (b₀, 0)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).smulRight v) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasMFDerivAt.comp (b₀, (0 : ℝ))
        (hasMFDerivAt_snd (b₀, (0 : ℝ)))
    have total := along.add across
    exact total
  have injDpush : Injective dpush := by
    refine (injective_iff_map_eq_zero dpush).2 ?_
    rintro ⟨a, c⟩ hac
    have vanish : D a + c • v = 0 := hac
    have hc : c = 0 := by
      by_contra hne
      refine hv ⟨-(c⁻¹ • a), ?_⟩
      show D (-(c⁻¹ • a)) = v
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left vanish, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    rw [hc, zero_smul, add_zero] at vanish
    have ha : a = 0 := injD (vanish.trans (map_zero D).symm)
    exact Prod.ext ha hc
  have bijPush : Bijective (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, Vec n) push (b₀, (0 : ℝ))) := by
    rw [derivPush.mfderiv]
    exact ⟨injDpush, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := dpush.toLinearMap) (by simp)).1 injDpush⟩
  -- Both `push` and the chart are local diffeomorphisms; compose one with the inverse of the other.
  obtain ⟨β, memβ, eqβ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (by simp) (x := k b₀) (seam_mem_interior glue b₀)
    (Filter.eventually_of_mem (extChartAt_source_mem_nhds (k b₀)) smoothχ) bijχ
  obtain ⟨α, memα, eqα⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
    (n := ∞) (by simp) (x := (b₀, (0 : ℝ))) BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (openDom.mem_nhds memDom) smoothPush) bijPush
  let comb := α.toOpenPartialHomeomorph.trans β.symm.toOpenPartialHomeomorph
  let Q : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞ :=
    { toPartialEquiv := comb.toPartialEquiv
      open_source := comb.open_source
      open_target := comb.open_target
      contMDiffOn_toFun := β.symm.contMDiffOn_toFun.comp
        (α.contMDiffOn_toFun.mono inter_subset_left) fun x hx => hx.2
      contMDiffOn_invFun := α.contMDiffOn_invFun.comp
        (β.contMDiffOn_toFun.mono inter_subset_left) fun x hx => hx.2 }
  have meet : α (b₀, 0) = β (k b₀) := by
    rw [← eqα memα, ← eqβ memβ]
    exact pushZero b₀
  have memQ : (b₀, (0 : ℝ)) ∈ Q.source :=
    ⟨memα, show α (b₀, 0) ∈ β.target by rw [meet]; exact β.map_source memβ⟩
  have baseQ : Q (b₀, 0) = k b₀ := by
    show β.symm (α (b₀, 0)) = k b₀
    rw [meet]
    exact β.toPartialEquiv.left_inv memβ
  -- Restrict to the points where the chart can compare `Q` with the seam.
  refine ⟨Q, (Q.source ∩ Q ⁻¹' χ.source) ∩ dom,
    (Q.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage Q.open_source
      (isOpen_extChartAt_source (k b₀))).inter openDom, fun x hx => hx.1.1,
    ⟨⟨memQ, show Q (b₀, 0) ∈ χ.source by rw [baseQ]; exact mem_extChartAt_source _⟩,
      memDom⟩, ?_⟩
  rintro b ⟨⟨hbQ, hbχ⟩, hbDom⟩
  refine χ.injOn hbχ hbDom ?_
  have inTarget : α (b, 0) ∈ β.target := hbQ.2
  have inSource : β.symm (α (b, 0)) ∈ β.source := β.toPartialEquiv.map_target inTarget
  have cancel : β (β.symm (α (b, 0))) = α (b, 0) := β.toPartialEquiv.right_inv inTarget
  show χ (β.symm (α (b, 0))) = χ (k b)
  rw [eqβ inSource, cancel, ← eqα hbQ.1]
  exact pushZero b

/-- Suppose `f` vanishes on the image under `j` of a neighbourhood of `z`, where `j` includes a piece
and `z` may lie on the boundary. Then `f` has zero differential at `j z`. -/
theorem mfderiv_eq_zero_of_vanishing {A B : Type*}
    [TopologicalSpace A] [ChartedSpace (ℍ n) A] [TopologicalSpace B] [ChartedSpace (ℍ n) B]
    {j : A → B} {f : B → ℝ} {z : A}
    (dj : MDifferentiableAt (𝓑 n) (𝓑 n) j z)
    (inj : Injective (mfderiv (𝓑 n) (𝓑 n) j z))
    (df : MDifferentiableAt (𝓑 n) 𝓘(ℝ) f (j z))
    (flat : f ∘ j =ᶠ[𝓝 z] fun _ => 0) :
    mfderiv (𝓑 n) 𝓘(ℝ) f (j z) = 0 := by
  have chain := flat.mfderiv_eq (I := 𝓑 n) (I' := 𝓘(ℝ))
  rw [mfderiv_comp z df dj, mfderiv_const] at chain
  apply ContinuousLinearMap.ext
  intro b
  rcases surjective_of_injective_tangent inj b with ⟨a, rfl⟩
  exact congrArg (fun T => T a) chain

/-- Near each of its points the seam has a retraction `ρ` and a signed height `h`. The height is
zero on the seam with nonzero differential, nonpositive on `W₁` and nonnegative on `W₂`. -/
theorem exists_signed_coordinates (ret : Retract.{u} n) (glue : Glued n W₁ W₂ W j₁ j₂)
    (b₀ : Y₁) :
    ∃ (N : Set W.W) (ρ : W.W → Y₁) (h : W.W → ℝ),
      IsOpen N ∧ seam W₁ j₁ b₀ ∈ N ∧
      ContMDiffOn (𝓑 n) (𝓡 n) ∞ ρ N ∧
      ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ h N ∧
      (∀ b, seam W₁ j₁ b ∈ N →
        ρ (seam W₁ j₁ b) = b ∧
        h (seam W₁ j₁ b) = 0 ∧ mfderiv (𝓑 n) 𝓘(ℝ) h (seam W₁ j₁ b) ≠ 0) ∧
      (∀ w ∈ N, w ∈ range j₁ → h w ≤ 0) ∧
      ∀ w ∈ N, w ∈ range j₂ → 0 ≤ h w := by
  obtain ⟨Q, O, openO, subO, memO, onSeam⟩ := exists_seam_param ret glue b₀
  have injK := injective_seam glue
  have smoothK := contMDiff_seam glue
  have other := seam_eq glue
  have meet := range_inter_range glue
  obtain ⟨smooth₁, emb₁, imm₁, smooth₂, emb₂, imm₂, -, -, cover, -, -, -, -⟩ := glue
  set k := seam W₁ j₁
  have contQ : ContinuousOn Q Q.source := Q.toOpenPartialHomeomorph.continuousOn
  -- The part `bad` of the seam lies outside the parametrisation; it is closed, so discard it.
  have contZero : Continuous fun b : Y₁ => (b, (0 : ℝ)) := by fun_prop
  set seen : Set Y₁ := (fun b : Y₁ => (b, (0 : ℝ))) ⁻¹' O
  have openSeen : IsOpen seen := openO.preimage contZero
  set bad : Set W.W := k '' seenᶜ
  have closedBad : IsClosed bad := by
    have cpt : IsCompact seenᶜ := openSeen.isClosed_compl.isCompact
    exact (cpt.image smoothK.continuous).isClosed
  have openGood : IsOpen (O ∩ Q ⁻¹' badᶜ) :=
    (contQ.mono subO).isOpen_inter_preimage openO closedBad.isOpen_compl
  have memGood : (b₀, (0 : ℝ)) ∈ O ∩ Q ⁻¹' badᶜ := by
    refine ⟨memO, ?_⟩
    rintro ⟨b, unseen, hb⟩
    have same : b = b₀ := injK (hb.trans (onSeam b₀ memO))
    rw [same] at unseen
    exact unseen memO
  -- What remains contains a box around `(b₀, 0)` whose base `C` is connected.
  obtain ⟨base, heights, openBase, openHeights, memBase, memHeights, subBox⟩ :=
    isOpen_prod_iff.1 openGood b₀ 0 memGood
  obtain ⟨ε, posε, subε⟩ := Metric.isOpen_iff.1 openHeights 0 memHeights
  haveI locConn : LocallyConnectedSpace Y₁ :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) _
  set C := connectedComponentIn base b₀
  have openC : IsOpen C := openBase.connectedComponentIn
  set box : Set (Y₁ × ℝ) := C ×ˢ Metric.ball (0 : ℝ) ε
  have boxGood : box ⊆ O ∩ Q ⁻¹' badᶜ := fun q hq =>
    subBox ⟨connectedComponentIn_subset base b₀ hq.1, subε hq.2⟩
  have openBox : IsOpen box := openC.prod Metric.isOpen_ball
  have boxQ : box ⊆ Q.source := fun q hq => subO (boxGood hq).1
  have undo : ∀ q ∈ box, Q.symm (Q q) = q := fun q hq =>
    Q.toPartialEquiv.left_inv (boxQ hq)
  have centre : (b₀, (0 : ℝ)) ∈ box :=
    mk_mem_prod (mem_connectedComponentIn memBase) (Metric.mem_ball_self posε)
  set N := Q '' box
  have openN : IsOpen N :=
    Q.toOpenPartialHomeomorph.isOpen_image_of_subset_source openBox boxQ
  have memN : k b₀ ∈ N := by
    rw [← onSeam b₀ memO]
    exact mem_image_of_mem Q centre
  have heightZero : ∀ b, k b ∈ N → (b, (0 : ℝ)) ∈ box := by
    rintro b ⟨q, hq, hqb⟩
    have hb : (b, (0 : ℝ)) ∈ O := by
      by_contra unseen
      exact (boxGood hq).2 ⟨b, unseen, hqb.symm⟩
    have sameQ : Q q = Q (b, 0) := hqb.trans (onSeam b hb).symm
    have same : q = (b, 0) := Q.toPartialEquiv.injOn (boxQ hq) (subO hb) sameQ
    rwa [same] at hq
  have subTarget : N ⊆ Q.target := by
    rintro _ ⟨q, inBox, rfl⟩
    have inSource := boxQ inBox
    exact Q.toPartialEquiv.map_source inSource
  -- Inverting the parametrisation yields the retraction `ρ` and the height `τ`.
  have smoothInv : ContMDiffOn (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ Q.symm N :=
    Q.symm.contMDiffOn.mono subTarget
  set ρ : W.W → Y₁ := fun w => (Q.symm w).1
  set τ : W.W → ℝ := fun w => (Q.symm w).2
  have ρQ : ∀ q ∈ box, ρ (Q q) = q.1 := fun q hq => congrArg Prod.fst (undo q hq)
  have τQ : ∀ q ∈ box, τ (Q q) = q.2 := fun q hq => congrArg Prod.snd (undo q hq)
  have smoothρ : ContMDiffOn (𝓑 n) (𝓡 n) ∞ ρ N :=
    contMDiff_fst.comp_contMDiffOn smoothInv
  have smoothτ : ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ τ N :=
    contMDiff_snd.comp_contMDiffOn smoothInv
  have diffτ : ∀ b, k b ∈ N → MDifferentiableAt (𝓑 n) 𝓘(ℝ) τ (k b) := fun b hb =>
    (smoothτ.contMDiffAt (openN.mem_nhds hb)).mdifferentiableAt (by simp)
  have onK : ∀ b, k b ∈ N → ρ (k b) = b ∧ τ (k b) = 0 := by
    intro b hb
    have inBox := heightZero b hb
    rw [← onSeam b (boxGood inBox).1]
    exact ⟨ρQ _ inBox, τQ _ inBox⟩
  have slope : ∀ b, k b ∈ N → mfderiv (𝓑 n) 𝓘(ℝ) τ (k b) ≠ 0 := by
    intro b hb flat
    have inBox := heightZero b hb
    have hbQ : Q (b, 0) = k b := onSeam b (boxGood inBox).1
    have diffQ : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) Q (b, 0) :=
      Q.mdifferentiableAt (by simp) (boxQ inBox)
    have diffτQ : MDifferentiableAt (𝓑 n) 𝓘(ℝ) τ (Q (b, 0)) := by
      rw [hbQ]
      exact diffτ b hb
    have proj : τ ∘ Q =ᶠ[𝓝 (b, (0 : ℝ))] Prod.snd := by
      filter_upwards [openBox.mem_nhds inBox] with q hq using τQ q hq
    have chain := proj.mfderiv_eq (I := (𝓡 n).prod 𝓘(ℝ)) (I' := 𝓘(ℝ))
    rw [mfderiv_comp _ diffτQ diffQ, mfderiv_snd, hbQ, flat] at chain
    have collapse : (0 : ℝ) = 1 :=
      congrArg (fun T : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] ℝ => T (0, 1)) chain
    exact zero_ne_one collapse
  -- Slabs of the box at nonzero heights are connected and miss the seam: one piece contains each.
  have onePiece : ∀ c : Set ℝ, Convex ℝ c → (0 : ℝ) ∉ c →
      N ∩ τ ⁻¹' c ⊆ range j₁ ∨ N ∩ τ ⁻¹' c ⊆ range j₂ := by
    intro c convC notC
    have slab : N ∩ τ ⁻¹' c = Q '' (C ×ˢ (Metric.ball (0 : ℝ) ε ∩ c)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨q, hq, rfl⟩, hqc⟩
        have level : τ (Q q) ∈ c := hqc
        rw [τQ q hq] at level
        exact ⟨q, ⟨hq.1, hq.2, level⟩, rfl⟩
      · rintro _ ⟨q, ⟨inC, inBall, level⟩, rfl⟩
        have hq : q ∈ box := ⟨inC, inBall⟩
        exact ⟨mem_image_of_mem Q hq, show τ (Q q) ∈ c by rw [τQ q hq]; exact level⟩
    have conn : IsPreconnected (N ∩ τ ⁻¹' c) := by
      rw [slab]
      have conn₁ : IsPreconnected C := isPreconnected_connectedComponentIn
      have conn₂ : IsPreconnected (Metric.ball (0 : ℝ) ε ∩ c) :=
        ((convex_ball 0 ε).inter convC).isPreconnected
      exact (conn₁.prod conn₂).image Q (contQ.mono fun q hq => boxQ ⟨hq.1, hq.2.1⟩)
    have covered : N ∩ τ ⁻¹' c ⊆ range j₁ ∪ range j₂ := by
      rw [cover]
      exact subset_univ _
    refine isPreconnected_iff_subset_of_disjoint_closed.1 conn _ _
      emb₁.isClosed_range emb₂.isClosed_range covered ?_
    rw [meet, eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨hb, hbc⟩, b, rfl⟩
    have level : τ (k b) ∈ c := hbc
    rw [(onK b hb).2] at level
    exact notC level
  -- In `N`, height zero means lying on the seam, that is, in both pieces.
  have zeroSet : ∀ w ∈ N, τ w = 0 → w ∈ range k := by
    rintro _ ⟨⟨b, s⟩, inBox, rfl⟩ level
    have hs : s = 0 := (τQ _ inBox).symm.trans level
    subst hs
    exact ⟨b, (onSeam b (boxGood inBox).1).symm⟩
  have crossing : ∀ w ∈ N, w ∈ range j₁ → w ∈ range j₂ → τ w = 0 := by
    intro w hw in₁ in₂
    have onBoth : w ∈ range k := by
      rw [← meet]
      exact ⟨in₁, in₂⟩
    obtain ⟨b, rfl⟩ := onBoth
    exact (onK b hw).2
  have fill : ∀ A : Set W.W, range k ⊆ A →
      N ∩ τ ⁻¹' Ioi 0 ⊆ A → N ∩ τ ⁻¹' Iio 0 ⊆ A → N ⊆ A := by
    intro A middle above below w hw
    obtain neg | zero | pos := lt_trichotomy (τ w) 0
    · exact below ⟨hw, neg⟩
    · exact middle (zeroSet w hw zero)
    · exact above ⟨hw, pos⟩
  -- If one piece contained `N`, the height would vanish on the other, contradicting `slope`.
  have not₂ : ¬ N ⊆ range j₂ := by
    intro all
    have near : j₁ ⁻¹' N ∈ 𝓝 (W₁.inclOut b₀) :=
      (openN.preimage smooth₁.continuous).mem_nhds memN
    refine slope b₀ memN (mfderiv_eq_zero_of_vanishing (j := j₁) (z := W₁.inclOut b₀)
      (smooth₁.contMDiffAt.mdifferentiableAt (by simp)) (imm₁ _) (diffτ b₀ memN) ?_)
    filter_upwards [near] with a ha using crossing (j₁ a) ha (mem_range_self a) (all ha)
  have not₁ : ¬ N ⊆ range j₁ := by
    intro all
    have steep := slope b₀ memN
    have diffAt := diffτ b₀ memN
    have memAt := memN
    rw [other b₀] at steep diffAt memAt
    have near : j₂ ⁻¹' N ∈ 𝓝 (W₂.inclIn b₀) :=
      (openN.preimage smooth₂.continuous).mem_nhds memAt
    refine steep (mfderiv_eq_zero_of_vanishing (j := j₂) (z := W₂.inclIn b₀)
      (smooth₂.contMDiffAt.mdifferentiableAt (by simp)) (imm₂ _) diffAt ?_)
    filter_upwards [near] with a ha using crossing (j₂ a) ha (all ha) (mem_range_self a)
  have seam₁ : range k ⊆ range j₁ := by
    rintro _ ⟨b, rfl⟩
    exact ⟨W₁.inclOut b, rfl⟩
  have seam₂ : range k ⊆ range j₂ := by
    rintro _ ⟨b, rfl⟩
    exact ⟨W₂.inclIn b, (other b).symm⟩
  have signs : ∀ f : W.W → ℝ, (∀ w ∈ N, τ w = 0 → f w = 0) →
      (∀ w ∈ N, f w < 0 → w ∈ range j₁) →
      (∀ w ∈ N, 0 < f w → w ∈ range j₂) →
      (∀ w ∈ N, w ∈ range j₁ → f w ≤ 0) ∧ ∀ w ∈ N, w ∈ range j₂ → 0 ≤ f w := by
    intro f zero neg pos
    constructor
    · intro w hw in₁
      by_contra fails
      have above : 0 < f w := not_le.1 fails
      exact above.ne' (zero w hw (crossing w hw in₁ (pos w hw above)))
    · intro w hw in₂
      by_contra fails
      have below : f w < 0 := not_le.1 fails
      exact below.ne (zero w hw (crossing w hw (neg w hw below) in₂))
  -- Hence the halves of `N` belong to different pieces, and `τ` or `-τ` has the required signs.
  rcases onePiece (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with above | above
  · have below : N ∩ τ ⁻¹' Iio 0 ⊆ range j₂ :=
      (onePiece (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ))).resolve_left
        fun wrong => not₁ (fill _ seam₁ above wrong)
    obtain ⟨le₁, ge₂⟩ := signs (fun w => -τ w) (fun w _ hw => by simp [hw])
      (fun w hw neg => above ⟨hw, neg_lt_zero.1 neg⟩)
      (fun w hw pos => below ⟨hw, neg_pos.1 pos⟩)
    refine ⟨N, ρ, fun w => -τ w, openN, memN, smoothρ, smoothτ.neg, fun b hb =>
      ⟨(onK b hb).1, by simp [(onK b hb).2], fun flat => slope b hb ?_⟩, le₁, ge₂⟩
    have derivNeg := (diffτ b hb).hasMFDerivAt.neg
    have vanish : -mfderiv (𝓑 n) 𝓘(ℝ) τ (k b) = 0 := derivNeg.mfderiv.symm.trans flat
    exact neg_eq_zero.1 vanish
  · have below : N ∩ τ ⁻¹' Iio 0 ⊆ range j₁ :=
      (onePiece (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ))).resolve_right
        fun wrong => not₂ (fill _ seam₂ above wrong)
    refine ⟨N, ρ, τ, openN, memN, smoothρ, smoothτ, fun b hb =>
      ⟨(onK b hb).1, (onK b hb).2, slope b hb⟩, ?_⟩
    exact signs τ (fun _ _ hw => hw) (fun w hw neg => below ⟨hw, neg⟩)
      (fun w hw pos => above ⟨hw, pos⟩)

/-! ### From local to global coordinates -/

/-- Some open neighbourhood of the seam retracts smoothly onto it. -/
theorem exists_retraction (ret : Retract.{u} n) (glue : Glued n W₁ W₂ W j₁ j₂)
    [Nonempty Y₁] :
    ∃ (N : Set W.W) (ρ : W.W → Y₁),
      IsOpen N ∧ (∀ b, seam W₁ j₁ b ∈ N) ∧
      ContMDiffOn (𝓑 n) (𝓡 n) ∞ ρ N ∧
      ∀ b, ρ (seam W₁ j₁ b) = b := by
  obtain ⟨d, e, U, back, smoothE, openU, memU, retE, locExt⟩ := ret Y₁
  obtain ⟨r, agree, smoothR⟩ := locExt (Classical.arbitrary Y₁)
  set k := seam W₁ j₁
  -- We look for a smooth map to Euclidean space that is prescribed on the seam only.
  let goal : W.W → Set (EuclideanSpace ℝ (Fin d)) := fun w => {v | ∀ b, k b = w → v = e b}
  have convGoal : ∀ w, Convex ℝ (goal w) := by
    intro w x hx y hy s t _ _ sum b hb
    rw [hx b hb, hy b hb, ← add_smul, sum, one_smul]
  obtain ⟨F, memF⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (n := (⊤ : ℕ∞)) (𝓑 n) convGoal (fun w => by
      by_cases hw : w ∈ range k
      · obtain ⟨b₀, rfl⟩ := hw
        obtain ⟨N, ρ, τ, openN, memN, smoothρ, -, onK, -⟩ :=
          exists_signed_coordinates ret glue b₀
        refine ⟨N, openN.mem_nhds memN, e ∘ ρ, smoothE.comp_contMDiffOn smoothρ, ?_⟩
        intro v hv b hb
        subst hb
        exact congrArg e (onK b hv).1
      · refine ⟨(range k)ᶜ, (isClosed_range_seam glue).isOpen_compl.mem_nhds hw,
          fun _ => 0, contMDiffOn_const, ?_⟩
        intro v off b hb
        exact (off ⟨b, hb⟩).elim)
  have valueF (b : Y₁) : F (k b) = e b := memF (k b) b rfl
  -- Follow this map by the retraction of the Euclidean neighbourhood `U`.
  refine ⟨F ⁻¹' U, fun w => r (F w), openU.preimage F.contMDiff.continuous, fun b => ?_,
    smoothR.comp F.contMDiff.contMDiffOn fun _ hw => hw, fun b => ?_⟩
  · show F (k b) ∈ U
    rw [valueF b]
    exact memU b
  · calc
      r (F (k b)) = r (e b) := congrArg r (valueF b)
      _ = b := (agree ⟨e b, memU b⟩).trans (retE b)

/-- There is a smooth function on the whole of `W` whose sign separates the pieces: it is `≤ 0` on
`W₁` and `≥ 0` on `W₂`, and along the seam it is zero and has nonzero differential. -/
theorem exists_signed_function (ret : Retract.{u} n)
    (glue : Glued n W₁ W₂ W j₁ j₂) :
    ∃ h : W.W → ℝ,
      ContMDiff (𝓑 n) 𝓘(ℝ) ∞ h ∧
      (∀ b, h (seam W₁ j₁ b) = 0 ∧
        mfderiv (𝓑 n) 𝓘(ℝ) h (seam W₁ j₁ b) ≠ 0) ∧
      (∀ w ∈ range j₁, h w ≤ 0) ∧
      ∀ w ∈ range j₂, 0 ≤ h w := by
  have other := seam_eq glue
  set k := seam W₁ j₁
  -- Near the seam we take signed coordinates, and away from it the zero function.
  have localSol : ∀ p : W.W, ∃ (N : Set W.W) (h : W.W → ℝ),
      IsOpen N ∧ p ∈ N ∧ ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ h N ∧
      (∀ b, k b ∈ N → h (k b) = 0 ∧
        mfderiv (𝓑 n) 𝓘(ℝ) h (k b) ≠ 0) ∧
      (∀ w ∈ N, w ∈ range j₁ → h w ≤ 0) ∧
      ∀ w ∈ N, w ∈ range j₂ → 0 ≤ h w := by
    intro p
    by_cases onSeam : p ∈ range k
    · obtain ⟨b₀, rfl⟩ := onSeam
      obtain ⟨N, _, h, openN, memN, _, smoothH, onK, sgn⟩ :=
        exists_signed_coordinates ret glue b₀
      exact ⟨N, h, openN, memN, smoothH, fun b hb => (onK b hb).2, sgn⟩
    · have away : ∀ b, k b ∉ (range k)ᶜ := fun b hb => hb ⟨b, rfl⟩
      refine ⟨(range k)ᶜ, fun _ => (0 : ℝ), ?_, onSeam, contMDiffOn_const, ?_, ?_, ?_⟩
      · exact (isClosed_range_seam glue).isOpen_compl
      · exact fun b hb => (away b hb).elim
      · exact fun _ _ _ => le_rfl
      · exact fun _ _ _ => le_rfl
  choose N loc openN memN smoothLoc zeroLoc neg pos using localSol
  have diffLoc (i : W.W) (b : Y₁) (hb : k b ∈ N i) :
      MDifferentiableAt (𝓑 n) 𝓘(ℝ) (loc i) (k b) := by
    have smoothAt := (smoothLoc i).contMDiffAt ((openN i).mem_nhds hb)
    exact smoothAt.mdifferentiableAt (by simp)
  obtain ⟨-, -, -, smooth₂, -, imm₂, -⟩ := glue
  -- The vector `inward b` points from the seam into `W₂`; every local solution increases along it.
  let inward (b : Y₁) : Vec n :=
    mfderiv (𝓑 n) (𝓑 n) j₂ (W₂.inclIn b)
      ((0, EuclideanSpace.single 0 1) : Vec n)
  let slope (b : Y₁) (i : W.W) : Vec n →L[ℝ] ℝ :=
    mfderiv (𝓑 n) 𝓘(ℝ) (loc i) (k b)
  have climb : ∀ b i, k b ∈ N i → 0 < slope b i (inward b) := by
    intro b i hb
    have diffAt := diffLoc i b hb
    obtain ⟨level, steep⟩ := zeroLoc i b hb
    have memAt := hb
    rw [other b] at diffAt level steep memAt
    have diffJ : MDifferentiableAt (𝓑 n) (𝓑 n) j₂ (W₂.inclIn b) :=
      smooth₂.mdifferentiableAt (by simp)
    have near : j₂ ⁻¹' N i ∈ 𝓝 (W₂.inclIn b) :=
      smooth₂.continuous.continuousAt.preimage_mem_nhds ((openN i).mem_nhds memAt)
    refine lt_of_lt_of_eq (tau_deriv_pos n
      (diffAt.hasMFDerivAt.comp (W₂.inclIn b) diffJ.hasMFDerivAt) ?_ ?_ ?_) ?_
    · exact level
    · filter_upwards [near] with a ha
      exact pos i (j₂ a) ha (mem_range_self a)
    · intro flat
      refine steep (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨a, rfl⟩ := surjective_of_injective_tangent (imm₂ (W₂.inclIn b)) v
      exact congrArg (fun A => A a) flat
    · show _ = mfderiv (𝓑 n) 𝓘(ℝ) (loc i) (k b) (inward b)
      rw [other b]
      rfl
  -- A partition of unity adds the local solutions up.
  obtain ⟨bump, sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓑 n)
    isClosed_univ N openN fun p _ => mem_iUnion.2 ⟨p, memN p⟩
  have patch : ∀ p : W.W, ∃ S : Finset W.W,
      ((fun w => ∑ᶠ i, bump i w • loc i w) =ᶠ[𝓝 p]
        (fun w => ∑ i ∈ S, bump i w * loc i w)) ∧
      (∑ i ∈ S, bump i p = 1) ∧ ∀ i ∈ S, p ∈ N i := by
    intro p
    obtain ⟨S, O, nearO, inN, supp⟩ :=
      bump.toPartitionOfUnity.exists_finset_nhds_support_subset
        sub.toPartitionOfUnity openN p
    have hp : p ∈ O := mem_of_mem_nhds nearO
    refine ⟨S, ?_, ?_, fun i hi => mem_iInter₂.1 (inN hp) i hi⟩
    · filter_upwards [nearO] with w hw
      exact finsum_eq_sum_of_support_subset _ <|
        (Function.support_smul_subset_left _ _).trans (supp w hw)
    · calc
        ∑ i ∈ S, bump i p = ∑ᶠ i, bump i p :=
          (finsum_eq_sum_of_support_subset _ (supp p hp)).symm
        _ = 1 := bump.sum_eq_one (mem_univ p)
  have value (p : W.W) : ∃ S : Finset W.W,
      (∑ᶠ i, bump i p • loc i p = ∑ i ∈ S, bump i p * loc i p) ∧
        ∀ i ∈ S, p ∈ N i := by
    obtain ⟨S, agree, -, inN⟩ := patch p
    exact ⟨S, agree.eq_of_nhds, inN⟩
  refine ⟨fun w => ∑ᶠ i, bump i w • loc i w, ?_, fun b => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact bump.contMDiff_finsum_smul fun i w hw =>
      (smoothLoc i).contMDiffAt ((openN i).mem_nhds (sub i hw))
  · obtain ⟨S, total, inN⟩ := value (k b)
    refine total.trans (Finset.sum_eq_zero fun i hi => ?_)
    rw [(zeroLoc i b (inN i hi)).1, mul_zero]
  · obtain ⟨S, agree, sumOne, inN⟩ := patch (k b)
    have diffBump (i : W.W) : MDifferentiableAt (𝓑 n) 𝓘(ℝ) (bump i) (k b) :=
      (bump i).contMDiff.mdifferentiableAt (by simp)
    have derivSum := tau_hasMFDerivAt_sum n S (fun i => bump i) loc (k b)
      (fun i => mfderiv (𝓑 n) 𝓘(ℝ) (bump i) (k b))
      (fun i => mfderiv (𝓑 n) 𝓘(ℝ) (loc i) (k b))
      (fun i _ => (diffBump i).hasMFDerivAt)
      (fun i hi => (diffLoc i b (inN i hi)).hasMFDerivAt)
      (fun i hi => (zeroLoc i b (inN i hi)).1)
    have total := derivSum.congr_of_eventuallyEq (agree.trans
      (Eventually.of_forall fun w => by simp [Finset.sum_apply]))
    rw [total.mfderiv]
    intro flat
    have vanish : ∑ i ∈ S, bump i (k b) * slope b i (inward b) = 0 := by
      have applied : (∑ i ∈ S, bump i (k b) • slope b i) (inward b) = 0 :=
        congrArg (fun A : Vec n →L[ℝ] ℝ => A (inward b)) flat
      simpa [smul_apply, sum_apply] using applied
    -- All summands are nonnegative, so all weights would vanish.
    have terms : ∀ i ∈ S, 0 ≤ bump i (k b) * slope b i (inward b) := fun i hi =>
      mul_nonneg (bump.nonneg i (k b)) (climb b i (inN i hi)).le
    have allZero : ∑ i ∈ S, bump i (k b) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have prodZero : bump i (k b) * slope b i (inward b) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg terms).1 vanish i hi
      exact (mul_eq_zero.1 prodZero).resolve_right (climb b i (inN i hi)).ne'
    exact one_ne_zero (sumOne.symm.trans allZero)
  · intro w hw
    obtain ⟨S, total, inN⟩ := value w
    have sumNeg : ∑ i ∈ S, bump i w * loc i w ≤ 0 :=
      Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos
        (bump.nonneg i w) (neg i w (inN i hi) hw)
    exact total.le.trans sumNeg
  · intro w hw
    obtain ⟨S, total, inN⟩ := value w
    have sumPos : 0 ≤ ∑ i ∈ S, bump i w * loc i w :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (bump.nonneg i w) (pos i w (inN i hi) hw)
    exact sumPos.trans total.ge

/-- The seam has a two-sided collar `Y₁ × ℝ → W`, in which the first piece is cut out by `s ≤ 0`
and the second by `0 ≤ s`. -/
theorem exists_bicollar (ret : Retract.{u} n)
    (glue : Glued n W₁ W₂ W j₁ j₂) [Nonempty Y₁] :
    ∃ c : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞,
      c.source = univ ∧
      c.target ⊆ (𝓑 n).interior W.W ∧
      (∀ b, c (b, 0) = seam W₁ j₁ b) ∧
      ∀ b s, (c (b, s) ∈ range j₁ ↔ s ≤ 0) ∧
        (c (b, s) ∈ range j₂ ↔ 0 ≤ s) := by
  have smoothK := contMDiff_seam glue
  have interK := seam_mem_interior glue
  have meet := range_inter_range glue
  obtain ⟨τ, smoothτ, onK, le₁, ge₂⟩ := exists_signed_function ret glue
  obtain ⟨N, ρ, openN, memN, smoothρ, ρK⟩ := exists_retraction ret glue
  obtain ⟨-, -, -, -, -, -, -, -, cover, -⟩ := glue
  set k := seam W₁ j₁
  set chart : W.W → Y₁ × ℝ := fun w => (ρ w, τ w) with chartDef
  have chartK (b : Y₁) : chart (k b) = (b, 0) := by
    show (ρ (k b), τ (k b)) = (b, 0)
    rw [ρK b, (onK b).1]
  have smoothChart : ContMDiffOn (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart N :=
    smoothρ.prodMk smoothτ.contMDiffOn
  -- Along the seam, retraction and signed function together form a local diffeomorphism.
  have locDiffeo : ∀ b,
      IsLocalDiffeomorphAt (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart (k b) := by
    intro b
    have nearK : N ∈ 𝓝 (k b) := openN.mem_nhds (memN b)
    have diffρ : MDifferentiableAt (𝓑 n) (𝓡 n) ρ (k b) :=
      (smoothρ.contMDiffAt nearK).mdifferentiableAt (by simp)
    have diffτ : MDifferentiableAt (𝓑 n) 𝓘(ℝ) τ (k b) :=
      smoothτ.mdifferentiableAt (by simp)
    have diffK : MDifferentiableAt (𝓡 n) (𝓑 n) k b :=
      smoothK.mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Vec n :=
      (mfderiv (𝓡 n) (𝓑 n) k b).toLinearMap
    let P : Vec n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (mfderiv (𝓑 n) (𝓡 n) ρ (k b)).toLinearMap
    let T : Vec n →ₗ[ℝ] ℝ :=
      (mfderiv (𝓑 n) 𝓘(ℝ) τ (k b)).toLinearMap
    have PA : ∀ v, P (A v) = v := by
      intro v
      have chain := mfderiv_comp b diffρ diffK
      have identity : ρ ∘ k = id := funext ρK
      rw [identity, mfderiv_id] at chain
      exact (congrArg (fun L => L v) chain).symm
    have TA : ∀ v, T (A v) = 0 := by
      intro v
      have chain := mfderiv_comp b diffτ diffK
      have zeroComp : τ ∘ k = fun _ => (0 : ℝ) := funext fun a => (onK a).1
      rw [zeroComp, mfderiv_const] at chain
      exact (congrArg (fun L => L v) chain).symm
    have steep : T ≠ 0 := by
      intro flat
      refine (onK b).2 (ContinuousLinearMap.ext fun v => ?_)
      exact LinearMap.congr_fun flat v
    have inj : Injective (P.prod T) :=
      Collaring.injective_prod_of_retract A P T (by simp) PA TA steep
    have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := P.prod T) (by simp)).1 inj
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (interK b) (eventually_of_mem nearK fun w hw =>
        smoothChart.contMDiffAt (openN.mem_nhds hw)) ?_
    rw [chartDef, mfderiv_prodMk diffρ diffτ]
    exact ⟨inj, surj⟩
  have someW : Nonempty W.W := Nonempty.intro (k (Classical.arbitrary Y₁))
  -- The seam is compact and `chart` is injective on it, hence also on a neighbourhood `M`.
  have injSeam : (range k).InjOn chart := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ same
    rw [chartK a, chartK b] at same
    have ab : a = b := congrArg Prod.fst same
    rw [ab]
  have contSeam : ∀ w ∈ range k, ContinuousAt chart w := by
    rintro _ ⟨b, rfl⟩
    exact (locDiffeo b).contMDiffAt.continuousAt
  have injNear : ∀ w ∈ range k, ∃ U ∈ 𝓝 w, InjOn chart U := by
    rintro _ ⟨b, rfl⟩
    obtain ⟨Φ, inΦ, agree⟩ := locDiffeo b
    refine ⟨Φ.source, Φ.open_source.mem_nhds inΦ, fun x hx y hy same => ?_⟩
    exact Φ.toPartialEquiv.injOn hx hy
      ((agree hx).symm.trans (same.trans (agree hy)))
  obtain ⟨T, openT, seamT, injT⟩ := injSeam.exists_isOpen_superset
    (isCompact_range smoothK.continuous) contSeam injNear
  have openInt : IsOpen ((𝓑 n).interior W.W) :=
    (𝓑 n).isOpen_interior (n := ∞) (by simp)
  have openGood :
      IsOpen {w | IsLocalDiffeomorphAt (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart w} := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    obtain ⟨Φ, inΦ, agree⟩ := hw
    filter_upwards [Φ.open_source.mem_nhds inΦ] with x hx
    exact ⟨Φ, hx, agree⟩
  set M : Set W.W := T ∩ ((𝓑 n).interior W.W ∩
    {w | IsLocalDiffeomorphAt (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart w})
  have openM : IsOpen M := openT.inter (openInt.inter openGood)
  have memM (b : Y₁) : k b ∈ M :=
    ⟨seamT (mem_range_self b), interK b, locDiffeo b⟩
  have injM : InjOn chart M := injT.mono fun _ hw => hw.1
  have diffeoM : ∀ w ∈ M,
      IsLocalDiffeomorphAt (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart w :=
    fun _ hw => hw.2.2
  -- Within `M`, the pieces are distinguished by the sign of `τ`.
  have zeroSet : ∀ w ∈ M, τ w = 0 → w ∈ range j₁ ∩ range j₂ := by
    intro w hw level
    have same : chart (k (ρ w)) = chart w :=
      (chartK (ρ w)).trans (Prod.ext rfl level.symm)
    rw [meet]
    exact ⟨ρ w, injM (memM (ρ w)) hw same⟩
  have sides : ∀ w ∈ M,
      (w ∈ range j₁ ↔ τ w ≤ 0) ∧ (w ∈ range j₂ ↔ 0 ≤ τ w) := by
    intro w hw
    have either : w ∈ range j₁ ∨ w ∈ range j₂ := by
      have covered : w ∈ range j₁ ∪ range j₂ := by
        rw [cover]
        exact mem_univ w
      exact covered
    constructor
    · refine ⟨le₁ w, fun below => either.elim id fun in₂ => ?_⟩
      exact (zeroSet w hw (le_antisymm below (ge₂ w in₂))).1
    · refine ⟨ge₂ w, fun above => either.elim (fun in₁ => ?_) id⟩
      exact (zeroSet w hw (le_antisymm (le₁ w in₁) above)).2
  -- The inverse of `chart` is defined on a tube around `Y₁ × {0}`, which we stretch to `Y₁ × ℝ`.
  obtain ⟨back, openImg, smoothBack, backM, chartBack, backChart, smoothM⟩ :=
    Collaring.exists_inverse openM injM diffeoM
  have zeroSlice : (univ : Set Y₁) ×ˢ ({0} : Set ℝ) ⊆ chart '' M := by
    rintro ⟨b, s⟩ ⟨-, hs⟩
    obtain rfl : s = 0 := hs
    exact ⟨k b, memM b, chartK b⟩
  obtain ⟨A, B, -, openB, fullA, zeroB, tube⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton openImg zeroSlice
  have zeroMem : (0 : ℝ) ∈ B := zeroB (mem_singleton _)
  obtain ⟨ε, posε, ballB⟩ := Metric.mem_nhds_iff.1 (openB.mem_nhds zeroMem)
  have sourceAll (s : ℝ) : s ∈ (squeeze ε).source := by simp [squeeze]
  have targetBall : (squeeze ε).target = Metric.ball (0 : ℝ) ε := by
    rw [squeeze, OpenPartialHomeomorph.univBall_target _ posε]
  have inBall (s : ℝ) : squeeze ε s ∈ Metric.ball (0 : ℝ) ε := by
    rw [← targetBall]
    exact (squeeze ε).map_source (sourceAll s)
  have hits (q : Y₁ × ℝ) : (q.1, squeeze ε q.2) ∈ chart '' M :=
    tube (mk_mem_prod (fullA (mem_univ q.1)) (ballB (inBall q.2)))
  let fwd : Y₁ × ℝ → W.W := fun q => back (q.1, squeeze ε q.2)
  let bwd : W.W → Y₁ × ℝ := fun w => ((chart w).1, (squeeze ε).symm (τ w))
  let D : Set W.W := M ∩ τ ⁻¹' Metric.ball 0 ε
  have baseFwd (q : Y₁ × ℝ) : (chart (fwd q)).1 = q.1 := by
    have base := congrArg Prod.fst (chartBack _ (hits q))
    exact base
  have heightFwd (q : Y₁ × ℝ) : τ (fwd q) = squeeze ε q.2 :=
    congrArg Prod.snd (chartBack _ (hits q))
  have landD (q : Y₁ × ℝ) : fwd q ∈ D := by
    refine ⟨backM (hits q), ?_⟩
    show τ (fwd q) ∈ Metric.ball (0 : ℝ) ε
    rw [heightFwd q]
    exact inBall q.2
  have leftInv (q : Y₁ × ℝ) : bwd (fwd q) = q := by
    refine Prod.ext (baseFwd q) ?_
    calc
      (squeeze ε).symm (τ (fwd q)) = (squeeze ε).symm (squeeze ε q.2) := by
        rw [heightFwd q]
      _ = q.2 := (squeeze ε).left_inv (sourceAll q.2)
  have rightInv : ∀ w ∈ D, fwd (bwd w) = w := by
    intro w hw
    have heightIn : τ w ∈ (squeeze ε).target := by
      rw [targetBall]
      exact hw.2
    have same : ((chart w).1, squeeze ε ((squeeze ε).symm (τ w))) = chart w :=
      Prod.ext rfl ((squeeze ε).right_inv heightIn)
    exact (congrArg back same).trans (backChart w hw.1)
  have openD : IsOpen D :=
    openM.inter (Metric.isOpen_ball.preimage smoothτ.continuous)
  have smoothSqueeze : ContDiff ℝ ∞ (squeeze ε) :=
    OpenPartialHomeomorph.contDiff_univBall
  have smoothUnsqueeze : ContDiffOn ℝ ∞ (squeeze ε).symm (Metric.ball 0 ε) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  have smoothFwd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) ∞ fwd := by
    have shrink : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) ((𝓡 n).prod 𝓘(ℝ)) ∞
        (fun q : Y₁ × ℝ => (q.1, squeeze ε q.2)) :=
      contMDiff_fst.prodMk (smoothSqueeze.contMDiff.comp contMDiff_snd)
    exact smoothBack.comp_contMDiff shrink hits
  have smoothBwd : ContMDiffOn (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ bwd D := by
    have smoothD : ContMDiffOn (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ chart D :=
      smoothM.mono fun _ hw => hw.1
    refine (contMDiff_fst.comp_contMDiffOn smoothD).prodMk
      (smoothUnsqueeze.contMDiffOn.comp smoothτ.contMDiffOn ?_)
    exact fun _ hw => hw.2
  let collar : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y₁ × ℝ) W.W ∞ :=
    { toFun := fwd
      invFun := bwd
      source := univ
      target := D
      map_source' := fun q _ => landD q
      map_target' := fun w _ => mem_univ (bwd w)
      left_inv' := fun q _ => leftInv q
      right_inv' := fun w hw => rightInv w hw
      open_source := isOpen_univ
      open_target := openD
      contMDiffOn_toFun := smoothFwd.contMDiffOn
      contMDiffOn_invFun := smoothBwd }
  have inside : D ⊆ (𝓑 n).interior W.W := fun _ hw => hw.1.2.1
  have zeroFwd (b : Y₁) : fwd (b, 0) = k b := by
    have centre : squeeze ε 0 = (0 : ℝ) := by
      rw [squeeze, OpenPartialHomeomorph.univBall_apply_zero]
    calc
      fwd (b, 0) = back (b, squeeze ε 0) := rfl
      _ = back (chart (k b)) := by rw [centre, chartK b]
      _ = k b := backChart (k b) (memM b)
  have sidesFwd (b : Y₁) (s : ℝ) :
      (fwd (b, s) ∈ range j₁ ↔ s ≤ 0) ∧ (fwd (b, s) ∈ range j₂ ↔ 0 ≤ s) := by
    have sgn := sides (fwd (b, s)) (landD (b, s)).1
    rw [heightFwd (b, s)] at sgn
    exact ⟨sgn.1.trans (squeeze_nonpos_iff posε s),
      sgn.2.trans (squeeze_nonneg_iff posε s)⟩
  exact ⟨collar, rfl, inside, zeroFwd, sidesFwd⟩

end Seam

/-! ### Each half is a collar of an end -/

/-- Let `β` be a two-sided collar in `Q`, and let `i : P → Q` cover exactly its half `0 ≤ σ * t`,
where `σ = ±1`. Read in `P`, this half is a collar of the end of `P` parametrised by `e`. -/
theorem exists_collar_of_half
    (invert : LocalDiffeo.{u} n)
    {Y : ClosedOrientedManifold.{u} n} [Nonempty Y]
    {P Q : Type u}
    [TopologicalSpace P] [ChartedSpace (ℍ n) P] [IsManifold (𝓑 n) ∞ P]
    [TopologicalSpace Q] [ChartedSpace (ℍ n) Q]
    {i : P → Q} (smoothI : ContMDiff (𝓑 n) (𝓑 n) ∞ i)
    (injI : Injective i)
    (immI : ∀ p, Injective (mfderiv (𝓑 n) (𝓑 n) i p))
    {e : Y → P}
    (β : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓑 n) (Y × ℝ) Q ∞)
    (full : β.source = univ)
    {σ : ℝ} (sq : σ * σ = 1)
    (half : ∀ y t, β (y, t) ∈ range i ↔ 0 ≤ σ * t)
    (base : ∀ y, β (y, 0) = i (e y))
    (bdry : ∀ p, i p ∈ β.target → (p ∈ (𝓑 n).boundary P ↔ p ∈ range e)) :
    ∃ c, IsCollar n e c ∧ ∀ y t, 0 ≤ σ * t → β (y, t) = i (c (y, hp t)) := by
  have someP : Nonempty P := Nonempty.map e inferInstance
  -- Multiplying by `σ` is an involution, and gives the absolute value on the chosen half-line.
  have undo (t : ℝ) : σ * (σ * t) = t :=
    calc
      σ * (σ * t) = σ * σ * t := (mul_assoc σ σ t).symm
      _ = t := by rw [sq, one_mul]
  have nonzero : σ ≠ 0 := fun zero => by simp [zero] at sq
  have unit : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 sq with pos | neg
    · simp [pos]
    · simp [neg]
  have size (t : ℝ) (ht : 0 ≤ σ * t) : σ * t = |t| := by
    rw [← abs_of_nonneg ht, abs_mul, unit, one_mul]
  have rebuild (x : EuclideanHalfSpace 1) : Collaring.hq (x.1 0) = x := by
    refine Subtype.ext ?_
    rw [Collaring.hq_val x.2]
    ext k
    fin_cases k
    simp
  have agree (t : ℝ) (ht : 0 ≤ σ * t) : Collaring.hq (σ * t) = hp t := by
    refine Subtype.ext ?_
    rw [Collaring.hq_val ht, size t ht]
    ext k
    fin_cases k
    simp [hp]
  -- The two-sided collar is defined everywhere.
  have everywhere (q : Y × ℝ) : q ∈ β.source := by
    rw [full]
    exact mem_univ q
  have leftInv (q : Y × ℝ) : β.symm (β q) = q :=
    β.toPartialEquiv.left_inv (everywhere q)
  have lands (q : Y × ℝ) : β q ∈ β.target :=
    β.toPartialEquiv.map_source (everywhere q)
  -- On the open set `D` of points of `P` in the collar, `pull` reads off their coordinates.
  let D : Set P := i ⁻¹' β.target
  let pull : P → Y × ℝ := fun p => β.symm (i p)
  let height : P → ℝ := fun p => σ * (pull p).2
  let coord : P → Y × EuclideanHalfSpace 1 :=
    fun p => ((pull p).1, Collaring.hq (height p))
  have openD : IsOpen D := β.open_target.preimage smoothI.continuous
  have pushPull : ∀ p ∈ D, β (pull p) = i p :=
    fun _ inD => β.toPartialEquiv.right_inv inD
  have nonneg : ∀ p ∈ D, 0 ≤ height p := by
    intro p inD
    refine (half (pull p).1 (pull p).2).1 ?_
    exact ⟨p, (pushPull p inD).symm⟩
  have linear : ContDiff ℝ ∞ fun t : ℝ => σ * t :=
    contDiff_const.mul contDiff_id
  have smoothPull : ContMDiffOn (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ pull D :=
    β.symm.contMDiffOn.comp smoothI.contMDiffOn fun _ inD => inD
  have smoothHeight : ContMDiffOn (𝓑 n) 𝓘(ℝ) ∞ height D :=
    linear.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn smoothPull)
  have smoothCoord : ContMDiffOn (𝓑 n) (𝓑 n) ∞ coord D :=
    (contMDiff_fst.comp_contMDiffOn smoothPull).prodMk
      (Collaring.contMDiffOn_hq n smoothHeight nonneg)
  have lastCoord : ∀ p ∈ D, (coord p).2.1 0 = height p := by
    intro p inD
    change (Collaring.hq (height p)).1 0 = height p
    simp [Collaring.hq_val (nonneg p inD)]
  -- The smooth map `signed` puts the sign back, so that `pull` factors through `coord`.
  let signed : Y × EuclideanHalfSpace 1 → Y × ℝ := fun q => (q.1, σ * q.2.1 0)
  have smoothEntry :
      ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun x : EuclideanHalfSpace 1 => x.1 0) := by
    have composite :=
      (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff.contMDiff.comp
          ((𝓡∂ 1).contMDiff (n := ∞))
    exact composite
  have smoothSigned : ContMDiff (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ signed := by
    have toHalf : ContMDiff (𝓑 n) (𝓡∂ 1) ∞
        (Prod.snd : Y × EuclideanHalfSpace 1 → EuclideanHalfSpace 1) := contMDiff_snd
    have toLine : ContMDiff (𝓑 n) 𝓘(ℝ) ∞
        (fun q : Y × EuclideanHalfSpace 1 => σ * q.2.1 0) :=
      linear.contMDiff.comp (smoothEntry.comp toHalf)
    exact contMDiff_fst.prodMk toLine
  have recover : ∀ p ∈ D, signed (coord p) = pull p := by
    intro p inD
    have second : σ * (coord p).2.1 0 = (pull p).2 := by
      rw [lastCoord p inD]
      exact undo (pull p).2
    exact Prod.ext rfl second
  have injCoord : InjOn coord D := by
    intro a inA b inB same
    refine injI ?_
    calc
      i a = β (signed (coord a)) := by rw [recover a inA, pushPull a inA]
      _ = β (signed (coord b)) := by rw [same]
      _ = i b := by rw [recover b inB, pushPull b inB]
  -- The chosen half of the collar is covered by `D`.
  have reach : ∀ (y : Y) (t : ℝ), 0 ≤ σ * t →
      ∃ p ∈ D, i p = β (y, t) ∧ coord p = (y, Collaring.hq (σ * t)) := by
    intro y t ht
    obtain ⟨p, atP⟩ := (half y t).2 ht
    have inD : p ∈ D := by
      change i p ∈ β.target
      rw [atP]
      exact lands (y, t)
    have pulled : pull p = (y, t) := by
      change β.symm (i p) = (y, t)
      rw [atP, leftInv]
    have value := congrArg (fun q : Y × ℝ => (q.1, Collaring.hq (σ * q.2))) pulled
    exact ⟨p, inD, atP, value⟩
  have atEnd : ∀ p ∈ D, p ∈ range e ↔ height p = 0 := by
    intro p inD
    constructor
    · rintro ⟨y, rfl⟩
      have pulled : pull (e y) = (y, 0) := by
        change β.symm (i (e y)) = (y, 0)
        rw [← base y, leftInv]
      change σ * (pull (e y)).2 = 0
      rw [pulled]
      exact mul_zero σ
    · intro level
      have product : σ * (pull p).2 = 0 := level
      have zero : (pull p).2 = 0 := (mul_eq_zero.1 product).resolve_left nonzero
      have flat : ((pull p).1, (0 : ℝ)) = pull p := Prod.ext rfl zero.symm
      refine ⟨(pull p).1, injI ?_⟩
      calc
        i (e (pull p).1) = β ((pull p).1, 0) := (base _).symm
        _ = β (pull p) := by rw [flat]
        _ = i p := pushPull p inD
  -- `coord` is immersed and respects boundaries, hence is a local diffeomorphism.
  have locDiffeo : ∀ p ∈ D, IsLocalDiffeomorphAt (𝓑 n) (𝓑 n) ∞ coord p := by
    intro p inD
    have nearD : D ∈ 𝓝 p := openD.mem_nhds inD
    have diffBack :
        IsLocalDiffeomorphAt (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) ∞ β.symm (i p) :=
      β.symm.isLocalDiffeomorphAt _ _ _ inD
    have diffI : MDifferentiableAt (𝓑 n) (𝓑 n) i p :=
      smoothI.mdifferentiableAt (by simp)
    have injPull :
        Injective (mfderiv (𝓑 n) ((𝓡 n).prod 𝓘(ℝ)) (β.symm ∘ i) p) := by
      rw [mfderiv_comp p (diffBack.mdifferentiableAt (by simp)) diffI]
      exact (diffBack.mfderivToContinuousLinearEquiv (by simp)).injective.comp (immI p)
    have immersed : Injective (mfderiv (𝓑 n) (𝓑 n) coord p) :=
      injective_mfderiv_of_comp (K := (𝓡 n).prod 𝓘(ℝ)) (g := signed) (h := β.symm ∘ i)
        (smoothSigned.mdifferentiableAt (by simp))
        ((smoothCoord.contMDiffAt nearD).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem nearD fun w inW => recover w inW) injPull
    refine invert P _ coord D p openD inD smoothCoord immersed fun w inW => ?_
    have last := lastCoord w inW
    rw [bdry w inW, atEnd w inW, ModelWithCorners.boundary_of_boundaryless_left]
    constructor
    · intro level
      exact ⟨trivial, (Collaring.mem_boundary_halfSpace _).2 (last.trans level)⟩
    · intro inB
      exact last.symm.trans ((Collaring.mem_boundary_halfSpace _).1 inB.2)
  obtain ⟨back, -, smoothBack, backD, coordBack, backCoord, smoothOnD⟩ :=
    Collaring.exists_inverse openD injCoord locDiffeo
  have covered (q : Y × EuclideanHalfSpace 1) : q ∈ coord '' D := by
    have above : 0 ≤ σ * (σ * q.2.1 0) := by
      rw [undo]
      exact q.2.2
    obtain ⟨p, inD, -, value⟩ := reach q.1 (σ * q.2.1 0) above
    refine ⟨p, inD, value.trans (Prod.ext rfl ?_)⟩
    change Collaring.hq (σ * (σ * q.2.1 0)) = q.2
    rw [undo]
    exact rebuild q.2
  have onHalf (y : Y) (t : ℝ) (ht : 0 ≤ σ * t) :
      i (back (y, Collaring.hq (σ * t))) = β (y, t) := by
    obtain ⟨p, inD, atP, value⟩ := reach y t ht
    calc
      i (back (y, Collaring.hq (σ * t))) = i (back (coord p)) := by rw [value]
      _ = i p := congrArg i (backCoord p inD)
      _ = β (y, t) := atP
  have start (y : Y) : back (y, 0) = e y := by
    have atZero := onHalf y 0 (by simp)
    rw [mul_zero, Collaring.hq_zero] at atZero
    exact injI (atZero.trans (base y))
  refine ⟨{ toFun := back
            invFun := coord
            source := univ
            target := D
            map_source' := fun q _ => backD (covered q)
            map_target' := fun p _ => mem_univ (coord p)
            left_inv' := fun q _ => coordBack q (covered q)
            right_inv' := fun p inD => backCoord p inD
            open_source := isOpen_univ
            open_target := openD
            contMDiffOn_toFun := smoothBack.mono fun q _ => covered q
            contMDiffOn_invFun := smoothOnD }, ⟨rfl, fun y => ?_⟩, fun y t ht => ?_⟩
  · exact start y
  · change β (y, t) = i (back (y, hp t))
    rw [← agree t ht]
    exact (onHalf y t ht).symm

/-- The seam of two cobordisms glued along a nonempty manifold admits a two-sided collar, and each
half of it is a collar of the glued end of the corresponding piece. -/
theorem bicollarNE
    (invert : LocalDiffeo.{u} n) (ret : Retract.{u} n) :
    BicollarNE.{u} n := by
  intro A S B P Q X i j someS glued
  have seam := seam_eq glued
  obtain ⟨β, full, inner, start, sides⟩ := exists_bicollar ret glued
  obtain ⟨smoothI, embI, immI, smoothJ, embJ, immJ, -, -, -, -, -, inEq, outEq⟩ := glued
  -- Lying in the interior, the collar meets neither end of `X`.
  have avoid : ∀ x ∈ β.target, x ∉ range X.inclIn ∪ range X.inclOut := by
    intro x inT onEnd
    have onBoundary : x ∈ (𝓑 n).boundary X.W := by
      rw [← X.range_union]
      exact onEnd
    have off : x ∈ ((𝓑 n).boundary X.W)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact inner inT
    exact off onBoundary
  -- The negative half lies in `P`, where it only meets the outgoing end.
  have below (y : S) (t : ℝ) : β (y, t) ∈ range i ↔ 0 ≤ (-1 : ℝ) * t :=
    (sides y t).1.trans (by constructor <;> intro ht <;> linarith)
  have endP : ∀ p, i p ∈ β.target →
      (p ∈ (𝓑 n).boundary P.W ↔ p ∈ range P.inclOut) := by
    intro p inT
    rw [← P.range_union]
    constructor
    · rintro (⟨a, rfl⟩ | there)
      · have same : X.inclIn a = i (P.inclIn a) := by
          rw [← inEq]
          rfl
        exact (avoid _ inT (Or.inl ⟨a, same⟩)).elim
      · exact there
    · exact Or.inr
  -- The positive half lies in `Q`, where it only meets the incoming end.
  have above (y : S) (t : ℝ) : β (y, t) ∈ range j ↔ 0 ≤ (1 : ℝ) * t :=
    (sides y t).2.trans (by simp)
  have endQ : ∀ q, j q ∈ β.target →
      (q ∈ (𝓑 n).boundary Q.W ↔ q ∈ range Q.inclIn) := by
    intro q inT
    rw [← Q.range_union]
    constructor
    · rintro (there | ⟨b, rfl⟩)
      · exact there
      · have same : X.inclOut b = j (Q.inclOut b) := by
          rw [← outEq]
          rfl
        exact (avoid _ inT (Or.inr ⟨b, same⟩)).elim
    · exact Or.inl
  obtain ⟨c, collarC, onC⟩ :=
    exists_collar_of_half invert smoothI embI.injective immI (e := P.inclOut)
      β full (by norm_num) below start endP
  obtain ⟨d, collarD, onD⟩ :=
    exists_collar_of_half invert smoothJ embJ.injective immJ (e := Q.inclIn)
      β full (by norm_num) above (fun y => (start y).trans (seam y)) endQ
  exact ⟨β, c, d, full, collarC, collarD, fun y t =>
    ⟨fun ht => onC y t (by linarith), fun ht => onD y t (by linarith)⟩⟩

end SeamCollar
end BordismConstruction
