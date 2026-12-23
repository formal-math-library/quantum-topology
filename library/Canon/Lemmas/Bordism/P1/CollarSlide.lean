/-
Moving a p₁-structure along a collar.
-/
import Canon.Lemmas.Bordism.P1.Pullback
import Canon.Lemmas.Bordism.P1Cylinder
import Canon.Lemmas.Manifold.CollarTwist

/-!
# Moving a `p₁`-structure along a collar

Let `c : [0, ∞) × Y → W` be a collar.  Functions `κ` and `μ > 0` of the height give a map of the
tangent bundle of `W`: a tangent vector over the collar moves from height `t` to height `κ t`, with
its vertical coordinate multiplied by `μ t`.  When `κ t = t` and `μ t = 1` at the boundary and far
out, a `p₁`-structure pulls back along this map to one that is homotopic to it relative to the
boundary.

## Main definitions

* `Manifold.collarSlide`: the map of the tangent bundle.

## Main results

* `Manifold.P1Lift.exists_homotopic_collarSlide`
* `Manifold.tangentMap_collarTwist`: the differential of a self-map of `W` that moves a collar.
-/

open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- A map to the half line has the differential of its coordinate. -/
theorem mfderiv_halfLine {b : W → EuclideanHalfSpace 1} {x : W}
    (hb : MDifferentiableAt I (𝓡∂ 1) b x) (u : TangentSpace I x) :
    mfderiv I (𝓡∂ 1) b x u =
      EuclideanSpace.single (0 : Fin 1) (mvfderiv I (fun x => halfLineCoord (b x)) x u) := by
  have h := DFunLike.congr_fun
    ((BordismB.P1Cylinder.hasMFDerivAt_halfLineCoord (b x)).comp x hb.hasMFDerivAt).mfderiv u
  refine PiLp.ext fun i => ?_
  rw [Subsingleton.elim i 0]
  refine Eq.trans h.symm ?_
  simp
  rfl

/-- A map on the tangent bundle of the target of a local diffeomorphism at `p` is continuous over
the image of `p` when its composition with the differential is continuous over `p`. -/
private theorem continuousAt_of_comp_tangentMap [IsManifold J 1 Y] [IsManifold I 1 W]
    {Z : Type*} [TopologicalSpace Z] {f : Y → W} {p : Y} {n : WithTop ℕ∞}
    (hf : IsLocalDiffeomorphAt J I n f p) (hn : 1 ≤ n) {g : TangentBundle I W → Z}
    (hg : ∀ u : TangentBundle J Y, u.proj = p → ContinuousAt (fun u => g (tangentMap J I f u)) u)
    {v : TangentBundle I W} (hv : v.proj = f p) : ContinuousAt g v := by
  obtain ⟨Φ, hp, hΦ⟩ := hf
  have hvt : v.proj ∈ Φ.target := by
    rw [hv, hΦ hp]
    exact Φ.map_source hp
  have hop : IsOpen {u : TangentBundle I W | u.proj ∈ Φ.target} :=
    Φ.open_target.preimage (FiberBundle.continuous_proj E (TangentSpace I))
  have hd : ∀ y ∈ Φ.target, MDifferentiableAt I J Φ.invFun y := fun y hy =>
    ((Φ.contMDiffOn_invFun.of_le hn).contMDiffAt (Φ.open_target.mem_nhds hy)).mdifferentiableAt
      one_ne_zero
  have hc : ContinuousOn (tangentMap I J Φ.invFun)
      {u : TangentBundle I W | u.proj ∈ Φ.target} := by
    refine ((Φ.contMDiffOn_invFun.of_le hn).continuousOn_tangentMapWithin le_rfl
      Φ.open_target.uniqueMDiffOn).congr fun u hu => ?_
    exact (tangentMapWithin_eq_tangentMap (Φ.open_target.uniqueMDiffOn _ hu) (hd _ hu)).symm
  have hinv : ∀ u : TangentBundle I W, u.proj ∈ Φ.target →
      tangentMap J I f (tangentMap I J Φ.invFun u) = u := by
    intro u hu
    have hs : Φ.invFun u.proj ∈ Φ.source := Φ.map_target hu
    have hfd : MDifferentiableAt J I f (Φ.invFun u.proj) :=
      (((Φ.contMDiffOn_toFun.of_le hn).contMDiffAt
        (Φ.open_source.mem_nhds hs)).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
          (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hs))
    have he : f ∘ Φ.invFun =ᶠ[𝓝 u.proj] id := by
      filter_upwards [Φ.open_target.mem_nhds hu] with y hy
      exact (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    have h := ((hasMFDerivAt_id (I := I) u.proj).congr_of_eventuallyEq he).mfderiv
    refine (tangentMap_comp_at u hfd (hd _ hu)).symm.trans ?_
    exact Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq (DFunLike.congr_fun h u.2))
  have hp' : (tangentMap I J Φ.invFun v).proj = p :=
    (congrArg Φ.invFun (hv.trans (hΦ hp))).trans (Φ.left_inv hp)
  have hΨ : ContinuousAt (tangentMap I J Φ.invFun) v := hc.continuousAt (hop.mem_nhds hvt)
  refine ((hg _ hp').comp hΨ).congr ?_
  filter_upwards [hop.mem_nhds hvt] with u hu
  exact congrArg g (hinv u hu)

section TangentMap

variable {n : WithTop ℕ∞} {c : Y → W} (hc : IsLocalDiffeomorph J I n c)
include hc

/-- The tangent vectors over the image of a local diffeomorphism come from its source. -/
theorem exists_tangentMap_eq (hn : n ≠ 0) {v : TangentBundle I W} (hv : v.proj ∈ range c) :
    ∃ u, tangentMap J I c u = v := by
  obtain ⟨x, v⟩ := v
  obtain ⟨p, rfl⟩ := hv
  obtain ⟨u, hu⟩ := ((hc p).mfderivToContinuousLinearEquiv hn).surjective v
  exact ⟨⟨p, u⟩, congrArg _ hu⟩

/-- The differential of an injective local diffeomorphism is injective on tangent vectors. -/
theorem injective_tangentMap (hn : n ≠ 0) (hinj : Injective c) : Injective (tangentMap J I c) := by
  rintro ⟨x, v⟩ ⟨y, w⟩ h
  obtain rfl : x = y := hinj (congrArg Bundle.TotalSpace.proj h)
  exact congrArg _ (((hc x).mfderivToContinuousLinearEquiv hn).injective
    (eq_of_heq (Bundle.TotalSpace.mk.inj h).2))

/-- The differential of an injective local diffeomorphism is an open map. -/
theorem isOpenMap_tangentMap [IsManifold J 1 Y] [IsManifold I 1 W] (hn : 1 ≤ n)
    (hinj : Injective c) : IsOpenMap (tangentMap J I c) := by
  intro U hU
  refine isOpen_iff_continuous_mem.2 (continuous_iff_continuousAt.2 fun v => ?_)
  by_cases hv : v.proj ∈ range c
  · obtain ⟨x, hx⟩ := hv
    refine continuousAt_of_comp_tangentMap (hc x) hn (fun u _ => ?_) hx.symm
    exact ((isOpen_iff_continuous_mem.1 hU).congr fun u =>
      propext ((injective_tangentMap hc (by positivity) hinj).mem_set_image).symm).continuousAt
  · have : ¬ v ∈ tangentMap J I c '' U := by
      rintro ⟨u, -, rfl⟩
      exact hv ⟨u.proj, rfl⟩
    simp [ContinuousAt, this]

end TangentMap

/-- The tangent vector of a half-open cylinder over `Y` at height `a` with the coordinates of `u`,
the vertical one multiplied by `m`. -/
def cylinderSlide (a m : ℝ) (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) :=
  ⟨(halfLineMk a, u.proj.2), (m • u.2.1, u.2.2)⟩

/-- The second of two slides decides on the height, and the factors multiply. -/
theorem cylinderSlide_cylinderSlide (a m b n : ℝ)
    (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    cylinderSlide a m (cylinderSlide b n u) = cylinderSlide a (m * n) u :=
  congrArg (Bundle.TotalSpace.mk _) (Prod.ext (smul_smul m n u.2.1) rfl)

/-- The slide to the height of the vector with factor `1` is trivial. -/
theorem cylinderSlide_self (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    cylinderSlide (halfLineCoord u.proj.1) 1 u = u :=
  Bundle.TotalSpace.ext (Prod.ext (halfLineMk_coord _) rfl)
    (heq_of_eq (Prod.ext (one_smul ℝ u.2.1) rfl))

/-- The differential of a map to a half-open cylinder. -/
theorem tangentMap_halfLineMk {τ : W → ℝ} {π : W → Y} (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτ₀ : ∀ x, 0 ≤ τ x) (hπ : ContMDiff I J ∞ π) (v : TangentBundle I W) :
    tangentMap I ((𝓡∂ 1).prod J) (fun x => (halfLineMk (τ x), π x)) v =
      ⟨(halfLineMk (τ v.proj), π v.proj), (EuclideanSpace.single (0 : Fin 1)
        (mvfderiv I τ v.proj v.2), mfderiv I J π v.proj v.2)⟩ := by
  have h := (contMDiff_halfLineMk_comp hτ hτ₀).mdifferentiable (by simp) v.proj
  refine congrArg (Bundle.TotalSpace.mk _) ?_
  rw [mfderiv_prodMk h (hπ.mdifferentiable (by simp) v.proj)]
  refine Prod.ext ((mfderiv_halfLine h v.2).trans ?_) rfl
  simp only [halfLineCoord_mk_of_nonneg (hτ₀ _)]
  rfl

/-- The differential of a self-map of a half-open cylinder in the vertical direction. -/
theorem tangentMap_halfLineMap {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ₀ : ∀ t, 0 ≤ t → 0 ≤ σ t)
    (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    tangentMap ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
        (fun p : EuclideanHalfSpace 1 × Y => (halfLineMap σ p.1, p.2)) u =
      cylinderSlide (σ (halfLineCoord u.proj.1)) (deriv σ (halfLineCoord u.proj.1)) u := by
  refine (tangentMap_halfLineMk (τ := fun p : EuclideanHalfSpace 1 × Y => σ (halfLineCoord p.1))
    (hσ.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst))
    (fun p => hσ₀ _ (halfLineCoord_nonneg _)) contMDiff_snd u).trans ?_
  have hd := (hσ.differentiable (by simp) (halfLineCoord u.proj.1)).hasDerivAt
  have h := (hd.hasFDerivAt.hasMFDerivAt.comp u.proj
    ((BordismB.P1Cylinder.hasMFDerivAt_halfLineCoord u.proj.1).comp u.proj
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := J) u.proj))).mfderiv
  refine congrArg (Bundle.TotalSpace.mk _) (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · rw [Subsingleton.elim i 0]
    exact (PiLp.single_apply ..).trans ((if_pos rfl).trans
      ((DFunLike.congr_fun h u.2).trans (mul_comm (u.2.1 0) _)))
  · exact DFunLike.congr_fun mfderiv_snd u.2

variable (I J) in
/-- The map of the tangent bundle of `W` that moves the tangent vectors over a collar `c` from the
height `t` to the height `κ t`, multiplies their vertical coordinate by `μ t` and fixes all other
tangent vectors. -/
def collarSlide (c : EuclideanHalfSpace 1 × Y → W) (κ μ : ℝ → ℝ) :
    TangentBundle I W → TangentBundle I W :=
  extend (tangentMap ((𝓡∂ 1).prod J) I c) (fun u => tangentMap ((𝓡∂ 1).prod J) I c
    (cylinderSlide (κ (halfLineCoord u.proj.1)) (μ (halfLineCoord u.proj.1)) u)) id

section Collar

variable {c : EuclideanHalfSpace 1 × Y → W} (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
  (hinj : Injective c)

/-- Tangent vectors off the collar stay. -/
theorem collarSlide_of_notMem (κ μ : ℝ → ℝ) {v : TangentBundle I W} (hv : v.proj ∉ range c) :
    collarSlide I J c κ μ v = v := by
  refine extend_apply' _ _ _ ?_
  rintro ⟨u, rfl⟩
  exact hv ⟨u.proj, rfl⟩

include hc hinj

/-- The differential of the self-map of `W` that moves a collar. -/
theorem tangentMap_collarTwist [T2Space W] [CompactSpace Y] {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ₀ : ∀ t, 0 ≤ t → 0 ≤ σ t) {R : ℝ} (hσR : ∀ t, R ≤ t → σ t = t)
    (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    tangentMap I I (collarTwist c σ) (tangentMap ((𝓡∂ 1).prod J) I c u) =
      tangentMap ((𝓡∂ 1).prod J) I c
        (cylinderSlide (σ (halfLineCoord u.proj.1)) (deriv σ (halfLineCoord u.proj.1)) u) := by
  rw [← tangentMap_halfLineMap hσ hσ₀, ← tangentMap_comp_at, ← tangentMap_comp_at]
  · refine congrArg (fun f => tangentMap ((𝓡∂ 1).prod J) I f u) (funext fun p => ?_)
    exact collarTwist_apply hinj σ p
  · exact hc.mdifferentiable (by simp) _
  · exact ((contMDiff_halfLineMap hσ hσ₀).prodMap contMDiff_id).mdifferentiable (by simp) _
  · exact (contMDiff_collarTwist hc hinj hσ hσ₀ hσR).mdifferentiable (by simp) _
  · exact hc.mdifferentiable (by simp) _

/-- The slide of a tangent vector of the collar. -/
theorem collarSlide_tangentMap (κ μ : ℝ → ℝ)
    (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    collarSlide I J c κ μ (tangentMap ((𝓡∂ 1).prod J) I c u) = tangentMap ((𝓡∂ 1).prod J) I c
      (cylinderSlide (κ (halfLineCoord u.proj.1)) (μ (halfLineCoord u.proj.1)) u) :=
  (injective_tangentMap hc (by simp) hinj).extend_apply _ _ _

/-- Slides of tangent vectors that have been moved before. -/
theorem collarSlide_cylinderSlide (κ μ : ℝ → ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℝ)
    (u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)) :
    collarSlide I J c κ μ (tangentMap ((𝓡∂ 1).prod J) I c (cylinderSlide b n u)) =
      tangentMap ((𝓡∂ 1).prod J) I c (cylinderSlide (κ b) (μ b * n) u) := by
  have h : halfLineCoord (cylinderSlide b n u).proj.1 = b := halfLineCoord_mk_of_nonneg hb
  rw [collarSlide_tangentMap hc hinj, h, cylinderSlide_cylinderSlide]

/-- A slide that is trivial at the height of a vector fixes it. -/
theorem collarSlide_tangentMap_of_eq {κ μ : ℝ → ℝ}
    {u : TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y)}
    (hκ : κ (halfLineCoord u.proj.1) = halfLineCoord u.proj.1)
    (hμ : μ (halfLineCoord u.proj.1) = 1) :
    collarSlide I J c κ μ (tangentMap ((𝓡∂ 1).prod J) I c u) =
      tangentMap ((𝓡∂ 1).prod J) I c u := by
  rw [collarSlide_tangentMap hc hinj, hκ, hμ, cylinderSlide_self]

variable [IsManifold J 1 Y] [IsManifold I 1 W]

omit hc hinj [IsManifold I 1 W] in
/-- Slides in a half-open cylinder depend continuously on the height, the factor and the vector. -/
theorem continuous_cylinderSlide : Continuous
    fun q : (ℝ × ℝ) × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) =>
      cylinderSlide q.1.1 q.1.2 q.2 := by
  have h : Continuous fun q : (ℝ × ℝ) × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) =>
      equivTangentBundleProd (𝓡∂ 1) (EuclideanHalfSpace 1) J Y q.2 :=
    (contMDiff_equivTangentBundleProd (n := 0)).continuous.comp continuous_snd
  have h1 : Continuous
      fun q : (ℝ × ℝ) × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) =>
      (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm (halfLineMk q.1.1,
        q.1.2 • ((tangentBundleModelSpaceHomeomorph (𝓡∂ 1)
          (equivTangentBundleProd (𝓡∂ 1) (EuclideanHalfSpace 1) J Y q.2).1).2)) := by
    refine (Homeomorph.continuous _).comp (Continuous.prodMk ?_ ?_)
    · exact continuous_halfLineMk.comp (continuous_fst.comp continuous_fst)
    · exact (continuous_snd.comp continuous_fst).smul
        (continuous_snd.comp ((Homeomorph.continuous _).comp (continuous_fst.comp h)))
  exact (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
    (h1.prodMk (continuous_snd.comp h))

/-- The slides of a continuous family form a continuous family. -/
theorem continuous_collarSlide [T2Space W] [CompactSpace Y] {S : Type*} [TopologicalSpace S]
    {κ μ : S → ℝ → ℝ} (hκ : Continuous fun q : S × ℝ => κ q.1 q.2)
    (hμ : Continuous fun q : S × ℝ => μ q.1 q.2) {R : ℝ} (hκR : ∀ s t, R ≤ t → κ s t = t)
    (hμR : ∀ s t, R ≤ t → μ s t = 1) :
    Continuous fun q : S × TangentBundle I W => collarSlide I J c (κ q.1) (μ q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s, v⟩ => ?_
  by_cases hv : v.proj ∈ range c
  · obtain ⟨v, rfl⟩ := exists_tangentMap_eq hc (by simp) hv
    let q : S × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) → S × TangentBundle I W :=
      Prod.map id (tangentMap ((𝓡∂ 1).prod J) I c)
    have hq : IsOpenMap q := IsOpenMap.id.prodMap (isOpenMap_tangentMap hc (by simp) hinj)
    have h : Continuous fun p : S × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) =>
        collarSlide I J c (κ p.1) (μ p.1) (tangentMap ((𝓡∂ 1).prod J) I c p.2) := by
      simp only [collarSlide_tangentMap hc hinj]
      have ht : Continuous fun p : S × TangentBundle ((𝓡∂ 1).prod J) (EuclideanHalfSpace 1 × Y) =>
          (p.1, halfLineCoord p.2.proj.1) := continuous_fst.prodMk (continuous_halfLineCoord.comp
            (continuous_fst.comp ((FiberBundle.continuous_proj _ _).comp continuous_snd)))
      exact (hc.contMDiff.continuous_tangentMap (by simp)).comp
        (continuous_cylinderSlide.comp (((hκ.comp ht).prodMk (hμ.comp ht)).prodMk continuous_snd))
    exact Tendsto.mono_left (x := map q (𝓝 (s, v))) (tendsto_map'_iff.2 h.continuousAt)
      (hq.nhds_le (s, v))
  · have hcl := isClosed_image_halfLineCoord_le (c := c) hc.contMDiff.continuous R
    have hp : Continuous fun q : S × TangentBundle I W => q.2.proj :=
      (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_snd
    have hU := (hcl.isOpen_compl.preimage hp).mem_nhds
      (show (s, v) ∈ (fun q : S × TangentBundle I W => q.2.proj) ⁻¹' _ from
        fun ⟨p, _, hp⟩ => hv ⟨p, hp⟩)
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [hU] with q hq
    by_cases hqr : q.2.proj ∈ range c
    · obtain ⟨u, hu⟩ := exists_tangentMap_eq hc (by simp) hqr
      have hR : R ≤ halfLineCoord u.proj.1 := by
        by_contra h
        exact hq ⟨u.proj, (not_le.1 h).le, congrArg Bundle.TotalSpace.proj hu⟩
      rw [← hu, collarSlide_tangentMap_of_eq hc hinj (hκR _ _ hR) (hμR _ _ hR)]
    · exact (collarSlide_of_notMem _ _ hqr).symm

/-- On every tangent space a slide with positive factors is an isomorphism that preserves
orientation. -/
theorem exists_equiv_collarSlide [FiniteDimensional ℝ F] {oY : Orientation J Y}
    {o : Orientation I W} (ho : (BordismB.halfLine.prod oY).Preserves o c) {κ μ : ℝ → ℝ}
    (hμ : ∀ t, 0 ≤ t → 0 < μ t) (x : W) {x' : W}
    (hx : x' = (collarSlide I J c κ μ ⟨x, 0⟩).proj) :
    ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I x',
      (∀ v, (⟨x', A v⟩ : TangentBundle I W) = collarSlide I J c κ μ ⟨x, v⟩) ∧
      _root_.Orientation.reindex ℝ (TangentSpace I x') (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o.toFun x' := by
  by_cases hr : x ∈ range c
  · obtain ⟨p, rfl⟩ := hr
    let p' : EuclideanHalfSpace 1 × Y := (halfLineMk (κ (halfLineCoord p.1)), p.2)
    obtain ⟨A₁, hA₁, ho₁⟩ := ho p
    obtain ⟨A₂, hA₂, ho₂⟩ := ho p'
    have hv : ∀ v : TangentSpace I (c p), (⟨c p, v⟩ : TangentBundle I W) =
        tangentMap ((𝓡∂ 1).prod J) I c ⟨p, A₁.symm v⟩ := fun v =>
      congrArg (Bundle.TotalSpace.mk (c p)) ((A₁.apply_symm_apply v).symm.trans (hA₁ _))
    rw [hv, collarSlide_tangentMap hc hinj] at hx
    obtain rfl : x' = c p' := hx
    have hm := hμ _ (halfLineCoord_nonneg p.1)
    let V := EuclideanSpace ℝ (Fin 1) × F
    let D : V ≃ₗ[ℝ] V := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) _ hm.ne').prodCongr
      (LinearEquiv.refl ℝ F)
    have hD : 0 < LinearMap.det (D : V →ₗ[ℝ] V) := by
      have h : (D : V →ₗ[ℝ] V) = LinearMap.prodMap (μ (halfLineCoord p.1) • LinearMap.id)
        LinearMap.id := rfl
      rw [h, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id]
      simpa using hm
    refine ⟨A₁.symm.trans (D.trans A₂), fun v => ?_, ?_⟩
    · rw [hv, collarSlide_tangentMap hc hinj]
      exact congrArg (Bundle.TotalSpace.mk (c p')) (hA₂ _)
    · have hDo : _root_.Orientation.map (Fin (finrank ℝ V)) D
          ((BordismB.halfLine.prod oY).toFun p) = (BordismB.halfLine.prod oY).toFun p :=
        (_root_.Orientation.map_eq_iff_det_pos _ D (Fintype.card_fin _)).2 hD
      have h₁ := Orientation.PreservesAt.reindex_map_trans A₁ (A₁.symm.trans (D.trans A₂))
        A₁.finrank_eq (A₁.symm.trans (D.trans A₂)).finrank_eq (D.trans A₂).finrank_eq
        ((BordismB.halfLine.prod oY).toFun p)
      have h₂ := Orientation.PreservesAt.reindex_map_trans D A₂ D.finrank_eq A₂.finrank_eq
        (D.trans A₂).finrank_eq ((BordismB.halfLine.prod oY).toFun p)
      have he : A₁.trans (A₁.symm.trans (D.trans A₂)) = D.trans A₂ :=
        LinearEquiv.ext fun v => congrArg (D.trans A₂) (A₁.symm_apply_apply v)
      rw [he] at h₁
      refine Eq.trans (congrArg (fun q => _root_.Orientation.reindex ℝ _
        (finCongr (A₁.symm.trans (D.trans A₂)).finrank_eq)
        (_root_.Orientation.map _ (A₁.symm.trans (D.trans A₂)) q)) ho₁.symm)
        (h₁.symm.trans (h₂.trans (Eq.trans ?_ ho₂)))
      exact congrArg (fun q => _root_.Orientation.reindex ℝ _ (finCongr A₂.finrank_eq)
        (_root_.Orientation.map _ A₂ q)) ((Orientation.reindex_finCongr_self _ _).trans hDo)
  · rw [collarSlide_of_notMem _ _ hr] at hx
    obtain rfl : x' = x := hx
    exact ⟨LinearEquiv.refl ℝ _, fun v => (collarSlide_of_notMem _ _ hr).symm,
      (Orientation.reindex_finCongr_self _ _).trans (by rw [_root_.Orientation.map_refl]; rfl)⟩

/-- **Sliding a `p₁`-structure along a collar.**  The structure pulled back along a slide that is
trivial at the boundary and far out is homotopic to the given one relative to the boundary. -/
theorem P1Lift.exists_homotopic_collarSlide [T2Space W] [CompactSpace Y]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {oY : Orientation J Y} {o : Orientation I W}
    (ho : (BordismB.halfLine.prod oY).Preserves o c ∨ (BordismB.halfLine.prod oY).Reverses o c)
    (hb : ∀ p, c p ∈ I.boundary W → halfLineCoord p.1 = 0) {k : ℕ} (θ : P1Lift o k)
    {κ μ : ℝ → ℝ} (hκ : Continuous κ) (hμ : Continuous μ) (hμ_pos : ∀ t, 0 ≤ t → 0 < μ t)
    (hκ₀ : κ 0 = 0) (hμ₀ : μ 0 = 1) {R : ℝ} (hκR : ∀ t, R ≤ t → κ t = t)
    (hμR : ∀ t, R ≤ t → μ t = 1) :
    ∃ φ : P1Lift o k, θ.Homotopic φ ∧ ∀ (a : Fin k → ℝ) (v : TangentBundle I W),
      φ.toFun v.proj (a, v.2) =
        θ.toFun (collarSlide I J c κ μ v).proj (a, (collarSlide I J c κ μ v).2) := by
  let κ' : unitInterval → ℝ → ℝ := fun s t => (1 - s) * t + s * κ t
  let μ' : unitInterval → ℝ → ℝ := fun s t => (1 - s) + s * μ t
  have hκ' : Continuous fun q : unitInterval × ℝ => κ' q.1 q.2 := by fun_prop
  have hμ' : Continuous fun q : unitInterval × ℝ => μ' q.1 q.2 := by fun_prop
  have hpos : ∀ s t, 0 ≤ t → 0 < μ' s t := fun s t ht => by
    have h0 := s.2.1
    have h1 := s.2.2
    have h2 := hμ_pos t ht
    rcases h0.lt_or_eq with h | h
    · have := mul_pos h h2
      show 0 < (1 - (s : ℝ)) + s * μ t
      linarith
    · show 0 < (1 - (s : ℝ)) + s * μ t
      rw [← h]
      simp
  have hR := continuous_collarSlide hc hinj hκ' hμ'
    (fun s t ht => show (1 - (s : ℝ)) * t + s * κ t = t by rw [hκR t ht]; ring)
    (fun s t ht => show (1 - (s : ℝ)) + s * μ t = 1 by rw [hμR t ht]; ring)
  have hA : ∀ s x, ∃ A : TangentSpace I x ≃ₗ[ℝ]
      TangentSpace I (collarSlide I J c (κ' s) (μ' s) ⟨x, 0⟩).proj,
      (∀ v, (⟨_, A v⟩ : TangentBundle I W) = collarSlide I J c (κ' s) (μ' s) ⟨x, v⟩) ∧
      _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun x)) = o.toFun _ := by
    intro s x
    rcases ho with ho | ho
    · exact exists_equiv_collarSlide hc hinj ho (hpos s) x rfl
    · obtain ⟨A, hA, h⟩ := exists_equiv_collarSlide hc hinj ho (hpos s) x rfl
      exact ⟨A, hA, neg_injective (((_root_.Orientation.reindex_neg _ _).symm.trans
        (congrArg _ (_root_.Orientation.map_neg A (o.toFun x)).symm)).trans h)⟩
  choose A hA hAo using hA
  have hB : ∀ s, IsOrientedBundleMap o o
      (fun x => (collarSlide I J c (κ' s) (μ' s) ⟨x, 0⟩).proj) fun x => (A s x).toLinearMap :=
    fun s => ⟨(hR.comp (Continuous.prodMk_right s)).congr fun v => (hA s v.proj v.2).symm,
      fun x => ⟨A s x, fun v => rfl, hAo s x⟩⟩
  let Θ : (Fin k → ℝ) → TangentBundle I W → Fin 3 → ℂ := fun a w => θ.toFun w.proj (a, w.2)
  have hF : ∀ s x a v, (θ.bundlePullback (hB s) θ.add_finrank).toFun x (a, v) =
      Θ a (collarSlide I J c (κ' s) (μ' s) ⟨x, v⟩) := fun s x a v => congrArg (Θ a) (hA s x v)
  have hfix : ∀ s (v : TangentBundle I W), (∀ p, c p = v.proj → κ' s (halfLineCoord p.1) =
      halfLineCoord p.1 ∧ μ' s (halfLineCoord p.1) = 1) →
      collarSlide I J c (κ' s) (μ' s) v = v := fun s v h => by
    by_cases hr : v.proj ∈ range c
    · obtain ⟨u, rfl⟩ := exists_tangentMap_eq hc (by simp) hr
      exact collarSlide_tangentMap_of_eq hc hinj (h _ rfl).1 (h _ rfl).2
    · exact collarSlide_of_notMem _ _ hr
  refine ⟨θ.bundlePullback (hB 1) θ.add_finrank, ⟨fun s => θ.bundlePullback (hB s) θ.add_finrank,
    ?_, rfl, ?_, ?_⟩, fun a v => ?_⟩
  · refine P1Lift.ext_toFun (funext fun x => LinearMap.ext fun u =>
      (hF 0 x u.1 u.2).trans (congrArg (Θ u.1) (hfix 0 _ fun p _ => ?_)))
    simp [κ', μ']
  · exact (θ.continuous_toFun.comp ((continuous_fst.comp continuous_snd).prodMk (hR.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).congr fun q =>
        (hF q.1 q.2.2.proj q.2.1 q.2.2.2).symm
  · refine fun s x hx => LinearMap.ext fun u =>
      (hF s x u.1 u.2).trans (congrArg (Θ u.1) (hfix s _ fun p hp => ?_))
    have h0 := hb p (hp ▸ hx)
    simp [κ', μ', h0, hκ₀, hμ₀]
  · refine (hF 1 v.proj a v.2).trans ?_
    have h1 : κ' 1 = κ := by
      funext t
      simp [κ']
    have h2 : μ' 1 = μ := by
      funext t
      simp [μ']
    rw [h1, h2]

end Collar

end Manifold
