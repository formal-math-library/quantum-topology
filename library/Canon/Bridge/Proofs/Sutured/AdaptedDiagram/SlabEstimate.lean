/-
The blended pair on a thin slab.
-/
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.Slab
import Canon.Bridge.Proofs.Sutured.AdaptedDiagram.SlabBlend

/-!
# The blended pair on a thin slab

On the product take the pair of the boundary where the weight is one and that of the surface where
it is zero, and add `a` times the profile to the height and `a` times the speed to the field.  As
the width goes to zero the derivative of the height along the field tends to that on the surface
in the middle zone; near the boundary and near the saddles it is exact.

## Main definitions

* `Sutured.DecomposingSurface.slabHeight`, `Sutured.DecomposingSurface.slabField`

## Main results

* `Sutured.DecomposingSurface.IsBlend.eventually_pos`
* `Sutured.DecomposingSurface.IsBlend.eventually_abs_le`
* `Sutured.DecomposingSurface.IsBlend.eventually_fibre_bound`
* `Sutured.DecomposingSurface.IsBlend.eventually_zero`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

namespace Slab

variable {c s : ℝ}

theorem contDiff_profile (c : ℝ) : ContDiff ℝ ∞ (profile c) :=
  contDiff_id.sub ((contDiff_id.pow 3).div_const _)

theorem contDiff_speed (c : ℝ) : ContDiff ℝ ∞ (speed c) :=
  (contDiff_const.sub (contDiff_id.pow 2)).div_const _

/-- The derivative of the profile is twice the speed over `c`. -/
theorem hasDerivAt_profile (hc : 0 < c) (s : ℝ) :
    HasDerivAt (profile c) (2 * speed c s / c) s := by
  have h : HasDerivAt (fun t : ℝ => t - t ^ 3 / (3 * c ^ 2))
      (1 - (3 : ℕ) * s ^ (3 - 1) / (3 * c ^ 2)) s :=
    (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const _)
  refine h.congr_deriv ?_
  simp only [speed]
  push_cast
  field_simp

/-- On the triple slab the profile is small. -/
theorem abs_profile_le_of_triple (hc : 0 < c) (hs : |s| ≤ 3 * c) : |profile c s| ≤ 12 * c := by
  have h1 : |s ^ 3 / (3 * c ^ 2)| ≤ (3 * c) ^ 3 / (3 * c ^ 2) := by
    rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < 3 * c ^ 2)]
    gcongr
  have h2 : (3 * c) ^ 3 / (3 * c ^ 2) = 9 * c := by field_simp; ring
  calc |profile c s| ≤ |s| + |s ^ 3 / (3 * c ^ 2)| := abs_sub _ _
    _ ≤ 12 * c := by linarith

/-- On the triple slab the speed is small. -/
theorem abs_speed_le (hc : 0 < c) (hs : |s| ≤ 3 * c) : |speed c s| ≤ 4 * c := by
  have h : s ^ 2 ≤ (3 * c) ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  rw [speed, abs_div, abs_of_pos (by linarith : 0 < 2 * c), div_le_iff₀ (by linarith)]
  exact abs_le.2 ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩

/-- The speed vanishes on the two sides only. -/
theorem speed_eq_zero_iff (hc : 0 < c) : speed c s = 0 ↔ |s| = c := by
  rw [speed, div_eq_zero_iff, sub_eq_zero, or_iff_left (by linarith : (2 * c : ℝ) ≠ 0),
    sq_eq_sq_iff_abs_eq_abs, abs_of_pos hc, eq_comm]

end Slab

/-- A property near the middle of a compact set holds on a slab. -/
theorem exists_slab_subset {F : Type*} [TopologicalSpace F] {K : Set F} (hK : IsCompact K)
    {O : Set (F × ℝ)} (hO : IsOpen O) (h : ∀ x ∈ K, (x, (0 : ℝ)) ∈ O) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K, ∀ s, |s| ≤ η → (x, s) ∈ O := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : ℝ))) hO fun ⟨x, s⟩ hp => by
      obtain rfl : s = 0 := hp.2
      exact h x hp.1
  obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (hv0 rfl))
  filter_upwards [Ioo_mem_nhdsGT hε] with η hη x hx s hs
  exact huv ⟨hu hx, hεv (by simpa using lt_of_le_of_lt hs hη.2)⟩

/-- A constant times a small width is small. -/
theorem eventually_mul_lt {k : ℝ} (hk : 0 < k) (K : ℝ) : ∀ᶠ c in 𝓝[>] (0 : ℝ), K * c < k :=
  nhdsWithin_le_nhds ((by simpa using (continuous_const_mul K).tendsto (0 : ℝ) :
    Tendsto (fun c : ℝ => K * c) (𝓝 0) (𝓝 0)).eventually (gt_mem_nhds hk))

/-- The derivative of a function of the first factor. -/
theorem mfderiv_comp_fst_apply {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {φ : F → ℝ} {p : F × ℝ}
    (hφ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) φ p.1) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (φ ∘ Prod.fst) p v) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) φ p.1 v.1 :=
  DFunLike.congr_fun ((mfderiv_comp p hφ (mdifferentiableAt_fst (I := 𝓡∂ 2)
    (I' := 𝓘(ℝ, ℝ)))).trans (by rw [mfderiv_fst])) v

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace DecomposingSurface

variable (S : DecomposingSurface γ) (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡∂ 3) q)
  (g : S.Surface → ℝ) (X : ∀ x : S.Surface, TangentSpace (𝓡∂ 2) x) (lam a : S.Surface → ℝ)
  (c : ℝ)

/-- The unit field along the fibres. -/
def fibreField (p : S.Surface × ℝ) : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)

/-- A field of the surface, along the slices. -/
def liftField (p : S.Surface × ℝ) : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  ((X p.1, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)

/-- The height of the boundary blended with that of the surface. -/
def blendHeight (p : S.Surface × ℝ) : ℝ :=
  lam p.1 * f (S.tube p) + (1 - lam p.1) * g p.1

/-- The fields of the boundary and of the surface blended along the slices. -/
def blendField (p : S.Surface × ℝ) : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  lam p.1 • (S.pullField w p -
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w p).2 • S.fibreField p) +
    (1 - lam p.1) • S.liftField X p

/-- The height on the slab of width `c`. -/
def slabHeight (p : S.Surface × ℝ) : ℝ :=
  S.blendHeight f g lam p + a p.1 * Slab.profile c p.2

/-- The field on the slab of width `c`. -/
def slabField (p : S.Surface × ℝ) : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p :=
  S.blendField w X lam p + (a p.1 * Slab.speed c p.2) • S.fibreField p

variable {S f w g X lam a c} {U : Set M} {c₁ : ℝ} {u N : Set S.Surface}

/-- The unit field along the fibres is smooth. -/
theorem contMDiff_fibreField (S : DecomposingSurface γ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ fun p =>
      (⟨p, S.fibreField p⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) :=
  contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 2))).comp contMDiff_fst).prodMk
      ((contMDiff_vectorSpace_iff_contDiff.2 (contDiff_const (c := (1 : ℝ)))).comp contMDiff_snd))

/-- The component of the blended field along the fibres vanishes. -/
theorem blendField_snd (p : S.Surface × ℝ) :
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.blendField w X lam p).2 = 0 := by
  show lam p.1 * ((show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w p).2 -
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w p).2 * 1) + (1 - lam p.1) * 0 = 0
  ring

/-- The component of the slab field along the fibres. -/
theorem slabField_snd (p : S.Surface × ℝ) :
    (show EuclideanSpace ℝ (Fin 2) × ℝ from S.slabField w X lam a c p).2 =
      a p.1 * Slab.speed c p.2 := by
  show (show EuclideanSpace ℝ (Fin 2) × ℝ from S.blendField w X lam p).2 +
    a p.1 * Slab.speed c p.2 * 1 = _
  rw [blendField_snd, zero_add, mul_one]

namespace IsBlend

variable (hp : S.IsBoundaryPair f w U c₁) (hb : S.IsBlend f w U g X lam a u N)
include hp hb

/-- The blended height is smooth. -/
theorem contMDiff_blendHeight :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (S.blendHeight f g lam) :=
  ((hb.contMDiff_weight.comp contMDiff_fst).mul
    (hp.contMDiff_height.comp S.isDecomposingTube.1)).add
      ((contMDiff_const.sub (hb.contMDiff_weight.comp contMDiff_fst)).mul
        (hb.contMDiff_height.comp contMDiff_fst))

/-- The blended field is smooth. -/
theorem contMDiff_blendField :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ fun p =>
      (⟨p, S.blendField w X lam p⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) := by
  have hA := S.contMDiff_pullField hp.contMDiff_field
  have h2 : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : S.Surface × ℝ =>
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w p).2 :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field
      (contMDiff_snd : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Prod.snd : S.Surface × ℝ → ℝ))
      hA.contMDiffOn)).congr fun p => by rw [mfderiv_snd]; rfl
  exact ((hb.contMDiff_weight.comp contMDiff_fst).smul_section
    (hA.sub_section (h2.smul_section S.contMDiff_fibreField))).add_section
      ((contMDiff_const.sub (hb.contMDiff_weight.comp contMDiff_fst)).smul_section
        (contMDiff_equivTangentBundleProd_symm.comp ((hb.contMDiff_field.comp contMDiff_fst).prodMk
          ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))).comp contMDiff_snd))))

omit hp in
/-- On the middle the blended pair is that of the surface. -/
theorem blend_middle (x : S.Surface) :
    S.blendHeight f g lam (x, 0) = g x ∧
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.blendField w X lam (x, 0)) = (X x, 0) := by
  by_cases hx : lam x = 0
  · simp [blendHeight, blendField, hx]
    rfl
  obtain ⟨h1, h2⟩ := hb.agree x hx
  refine ⟨?_, ?_⟩
  · rw [blendHeight, h1]
    ring
  · show lam x • ((show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)) -
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.pullField w (x, 0)).2 •
        ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) +
      (1 - lam x) • ((X x, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) = (X x, 0)
    rw [h2]
    exact (by intros; module : ∀ (l : ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ),
      l • (v - (0 : ℝ) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) + (1 - l) • v = v) _ _

/-- The derivative of the blended height along the blended field on the middle. -/
theorem mfderiv_blend_middle (x : S.Surface) :
    (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) (x, 0)
      (S.blendField w X lam (x, 0))) = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x (X x) := by
  have hι : ContMDiff (𝓡∂ 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun y : S.Surface => ((y, 0) : S.Surface × ℝ) := contMDiff_id.prodMk contMDiff_const
  have h := mfderiv_comp_apply x
    ((hb.contMDiff_blendHeight hp (x, 0)).mdifferentiableAt (by simp))
    ((hι x).mdifferentiableAt (by simp)) (X x)
  rw [mfderiv_prod_left, show S.blendHeight f g lam ∘ (fun y : S.Surface => (y, (0 : ℝ))) = g from
    funext fun y => (hb.blend_middle y).1] at h
  exact (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) (x, 0))
    (hb.blend_middle x).2).trans h.symm

/-- The slab pair is smooth. -/
theorem contMDiff_slab (c : ℝ) :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (S.slabHeight f g lam a c) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).tangent ∞ fun p =>
        (⟨p, S.slabField w X lam a c p⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) :=
  ⟨(hb.contMDiff_blendHeight hp).add ((hb.contMDiff_factor.comp contMDiff_fst).mul
      ((Slab.contDiff_profile c).contMDiff.comp contMDiff_snd)),
    (hb.contMDiff_blendField hp).add_section (((hb.contMDiff_factor.comp contMDiff_fst).mul
      ((Slab.contDiff_speed c).contMDiff.comp contMDiff_snd)).smul_section S.contMDiff_fibreField)⟩

/-- The derivative of the slab height. -/
theorem mfderiv_slabHeight (hc : 0 < c) (p : S.Surface × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p v) =
      (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p v) +
        (Slab.profile c p.2 * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1 v.1) +
          a p.1 * (2 * Slab.speed c p.2 / c * v.2)) := by
  have h1 := ((hb.contMDiff_blendHeight hp p).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((hb.contMDiff_factor p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) p)
  have h3 : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : S.Surface × ℝ => Slab.profile c q.2) p
      ((ContinuousLinearMap.toSpanSingleton ℝ (2 * Slab.speed c p.2 / c)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)) :=
    (Slab.hasDerivAt_profile hc p.2).hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd p)
  rw [show S.slabHeight f g lam a c = S.blendHeight f g lam +
      (a ∘ Prod.fst) * fun q : S.Surface × ℝ => Slab.profile c q.2 from rfl,
    (h1.add (h2.mul h3)).mfderiv]
  show (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p v) +
    (a p.1 * (v.2 * (2 * Slab.speed c p.2 / c)) +
      Slab.profile c p.2 * (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1 v.1)) = _
  ring

/-- In the zone about the boundary the slab pair is that of the boundary. -/
theorem slab_eq_boundary {p : S.Surface × ℝ} (hu : p.1 ∈ u) (hs : |p.2| < c₁) :
    S.slabHeight f g lam a c p = f (S.tube p) ∧ S.slabField w X lam a c p = S.pullField w p := by
  obtain ⟨h1, h2⟩ := hb.eq_boundaryZone p.1 hu
  refine ⟨?_, ?_⟩
  · rw [slabHeight, blendHeight, h1, h2]
    ring
  · rw [slabField, blendField, h1, h2, hp.pullField_snd p hs]
    simp

omit hp in
/-- In the zone about the saddles it is a product. -/
theorem slab_eq_saddle {p : S.Surface × ℝ} (hN : p.1 ∈ N) :
    S.slabHeight f g lam a c p = g p.1 + Slab.profile c p.2 ∧
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.slabField w X lam a c p) =
        (X p.1, Slab.speed c p.2) := by
  obtain ⟨h1, h2⟩ := hb.eq_saddleZone p.1 hN
  refine ⟨?_, ?_⟩
  · rw [slabHeight, blendHeight, h1, h2]
    ring
  · show (show EuclideanSpace ℝ (Fin 2) × ℝ from
      lam p.1 • (S.pullField w p - _ • S.fibreField p) +
        (1 - lam p.1) • S.liftField X p +
          (a p.1 * Slab.speed c p.2) • S.fibreField p) = _
    rw [h1, h2, zero_smul, sub_zero, one_smul, zero_add, one_mul]
    refine Prod.ext ?_ ?_
    · show (show EuclideanSpace ℝ (Fin 2) from X p.1) +
        Slab.speed c p.2 • (0 : EuclideanSpace ℝ (Fin 2)) = X p.1
      rw [smul_zero, add_zero]
    · show (0 : ℝ) + Slab.speed c p.2 * 1 = Slab.speed c p.2
      ring

/-- For a thin slab the height increases along the field off the zeros and the edges. -/
theorem eventually_pos : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
    (p.1 ∈ u → S.tube p ∈ U) ∧ (S.tube p ∉ γ.edges → S.slabField w X lam a c p ≠ 0 →
      0 < (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p
        (S.slabField w X lam a c p))) := by
  have := S.t2Space_surface
  obtain ⟨hts, -, -, htb, -, -, -⟩ := S.isDecomposingTube
  let J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)
  let E₁ : S.Surface × ℝ → ℝ := fun p =>
    mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p (S.blendField w X lam p)
  let E₂ : S.Surface × ℝ → ℝ := fun p =>
    mfderiv J 𝓘(ℝ, ℝ) (a ∘ Prod.fst) p (S.blendField w X lam p)
  let E₃ : S.Surface × ℝ → ℝ := fun p =>
    mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p (S.fibreField p)
  have hVh := hb.contMDiff_blendField hp
  have hΦ := hb.contMDiff_blendHeight hp
  have hE₁ : Continuous E₁ := (contMDiffOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hΦ hVh.contMDiffOn)).continuous
  have hE₂ : Continuous E₂ := (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field
    (hb.contMDiff_factor.comp contMDiff_fst) hVh.contMDiffOn)).continuous
  have hE₃ : Continuous E₃ := (contMDiffOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hΦ S.contMDiff_fibreField.contMDiffOn)).continuous
  have hda : ∀ (p : S.Surface × ℝ) (v : EuclideanSpace ℝ (Fin 2) × ℝ),
      mfderiv J 𝓘(ℝ, ℝ) (a ∘ Prod.fst) p v = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1 v.1 := fun p v =>
    mfderiv_comp_fst_apply ((hb.contMDiff_factor p.1).mdifferentiableAt (by simp)) v
  set Km : Set S.Surface := (u ∪ N)ᶜ
  have hKm : IsCompact Km := (hb.isOpen_boundaryZone.union hb.isOpen_saddleZone).isClosed_compl.isCompact
  have hKmpos : ∀ x ∈ Km, 0 < E₁ (x, 0) := fun x hx =>
    lt_of_lt_of_eq (hb.increases x (fun h => hx (Or.inl h))
      fun h0 => hx (Or.inr (hb.zero_mem x h0))) (hb.mfderiv_blend_middle hp x).symm
  obtain ⟨η, hη1, hη2, hη0⟩ := ((exists_slab_subset hKm
    (isOpen_lt continuous_const hE₁) hKmpos).and
    ((exists_slab_subset (isClosed_closure (s := u)).isCompact (hp.isOpen.preimage hts.continuous)
      hb.closure_subset).and (Ioo_mem_nhdsGT (lt_min hp.pos one_pos)))).exists
  obtain ⟨hη0, hηc⟩ := hη0
  obtain ⟨δ, hδ, hδE⟩ : ∃ δ > 0, ∀ p ∈ Km ×ˢ Icc (-η) η, δ ≤ E₁ p := by
    rcases (Km ×ˢ Icc (-η) η).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p, hp', hmin⟩ := (hKm.prod isCompact_Icc).exists_isMinOn hne' hE₁.continuousOn
    exact ⟨_, hη1 p.1 hp'.1 p.2 (abs_le.2 hp'.2), fun q hq => hmin hq⟩
  obtain ⟨B, hB⟩ := ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
    ((continuous_abs.comp hE₂).max (continuous_abs.comp hE₃))).bddAbove
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hη0 3, eventually_mul_lt hδ (16 * |B|)]
    with c (hc : 0 < c) hcη hcδ p hps
  have hsη : |p.2| ≤ η := by linarith
  have hs₁ : |p.2| < c₁ := lt_of_le_of_lt hsη (lt_of_lt_of_le hηc (min_le_left _ _))
  have hs1 : |p.2| ≤ 1 := hsη.trans (hηc.le.trans (min_le_right _ _))
  refine ⟨fun hu => hη2 p.1 (subset_closure hu) p.2 hsη, fun he hV0 => ?_⟩
  by_cases hpu : p.1 ∈ u
  · have hev : S.slabHeight f g lam a c =ᶠ[𝓝 p] f ∘ S.tube := by
      filter_upwards [((hb.isOpen_boundaryZone.preimage continuous_fst).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)).mem_nhds ⟨hpu, hs₁⟩]
        with r hr
      exact (hb.slab_eq_boundary hp hr.1 hr.2).1
    rw [hev.mfderiv_eq, (hb.slab_eq_boundary hp hpu hs₁).2]
    exact lt_of_lt_of_eq (hp.increases _ (hη2 p.1 (subset_closure hpu) p.2 hsη) he)
      ((mfderiv_comp_apply p ((hp.contMDiff_height _).mdifferentiableAt (by simp))
        ((hts p).mdifferentiableAt (by simp)) _).trans
          (congrArg _ (S.mfderiv_pullField w p))).symm
  have e₁ : (show ℝ from mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p (S.slabField w X lam a c p)) =
      E₁ p + a p.1 * Slab.speed c p.2 * E₃ p := by
    show (show ℝ from mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p
      (S.blendField w X lam p + _ • S.fibreField p)) = _
    rw [map_add, map_smul]
    rfl
  have e₂ : (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1
      (show EuclideanSpace ℝ (Fin 2) × ℝ from S.slabField w X lam a c p).1) = E₂ p := by
    refine Eq.trans ?_ (hda p (S.blendField w X lam p)).symm
    refine congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1) ?_
    show (show EuclideanSpace ℝ (Fin 2) × ℝ from S.blendField w X lam p).1 +
      (a p.1 * Slab.speed c p.2) • (0 : EuclideanSpace ℝ (Fin 2)) = _
    rw [smul_zero, add_zero]
  refine lt_of_lt_of_eq ?_ (hb.mfderiv_slabHeight hp hc p (S.slabField w X lam a c p)).symm
  rw [slabField_snd, e₁, e₂]
  by_cases hpN : p.1 ∈ N
  · have hnhd : ∀ᶠ r in 𝓝 p, r.1 ∈ N :=
      (hb.isOpen_saddleZone.preimage continuous_fst).mem_nhds hpN
    obtain ⟨hl, ha1⟩ := hb.eq_saddleZone p.1 hpN
    have e₄ : E₂ p = 0 := by
      show mfderiv J 𝓘(ℝ, ℝ) (a ∘ Prod.fst) p (S.blendField w X lam p) = 0
      rw [Filter.EventuallyEq.mfderiv_eq (f := fun _ : S.Surface × ℝ => (1 : ℝ))
        (show a ∘ Prod.fst =ᶠ[𝓝 p] _ from hnhd.mono fun r hr => (hb.eq_saddleZone _ hr).2),
        mfderiv_const]
      rfl
    have hev : S.blendHeight f g lam =ᶠ[𝓝 p] g ∘ Prod.fst := hnhd.mono fun r hr => by
      rw [blendHeight, (hb.eq_saddleZone _ hr).1, comp_apply]
      ring
    have hd : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ, mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p v =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g p.1 v.1 := fun v => by
      rw [hev.mfderiv_eq]
      exact mfderiv_comp_fst_apply ((hb.contMDiff_height p.1).mdifferentiableAt (by simp)) v
    have e₅ : E₃ p = 0 := (hd _).trans (map_zero _)
    have e₆ : E₁ p = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g p.1 (X p.1) := by
      show mfderiv J 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p (S.blendField w X lam p) = _
      refine (congrArg _ (show S.blendField w X lam p = S.liftField X p from ?_)).trans (hd _)
      simp [blendField, hl]
    rw [e₄, e₅, e₆, ha1]
    have h2 : 0 ≤ 2 * Slab.speed c p.2 / c * Slab.speed c p.2 := by
      rw [show 2 * Slab.speed c p.2 / c * Slab.speed c p.2 =
        2 / c * Slab.speed c p.2 ^ 2 by ring]
      positivity
    by_cases h0 : X p.1 = 0
    · rw [h0, map_zero]
      have h3 : Slab.speed c p.2 ≠ 0 := fun h => hV0 (by
        show (show EuclideanSpace ℝ (Fin 2) × ℝ from S.slabField w X lam a c p) = 0
        rw [(hb.slab_eq_saddle hpN).2, h0, h]
        rfl)
      have : 0 < 2 / c * Slab.speed c p.2 ^ 2 := by positivity
      show (0 : ℝ) < 0 + 1 * Slab.speed c p.2 * 0 + (Slab.profile c p.2 * 0 +
        1 * (2 * Slab.speed c p.2 / c * (1 * Slab.speed c p.2)))
      linarith [show 2 * Slab.speed c p.2 / c * Slab.speed c p.2 =
        2 / c * Slab.speed c p.2 ^ 2 by ring]
    · have := hb.increases p.1 hpu h0
      exact (by intros; nlinarith : ∀ x A B C : ℝ, 0 < x → 0 ≤ 2 * B / A * B →
        0 < x + 1 * B * 0 + (C * 0 + 1 * (2 * B / A * (1 * B)))) _ _ _ _ this h2
  have h1 := hδE p ⟨fun h => h.elim hpu hpN, abs_le.1 hsη⟩
  have h23 := (hB ⟨p, ⟨mem_univ _, abs_le.1 hs1⟩, rfl⟩).trans (le_abs_self B)
  have hθ : |a p.1 * Slab.speed c p.2| ≤ 4 * c := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2
      ⟨by linarith [(hb.factor_mem_Icc p.1).1], (hb.factor_mem_Icc p.1).2⟩)).trans
        (Slab.abs_speed_le hc hps)
  have h4 : |a p.1 * Slab.speed c p.2 * E₃ p| ≤ 4 * c * |B| := by
    rw [abs_mul]
    exact mul_le_mul hθ ((le_max_right _ _).trans h23) (abs_nonneg _) (by linarith)
  have h5 : |Slab.profile c p.2 * E₂ p| ≤ 12 * c * |B| := by
    rw [abs_mul]
    exact mul_le_mul (Slab.abs_profile_le_of_triple hc hps)
      ((le_max_left _ _).trans h23) (abs_nonneg _)
      (by linarith)
  have h6 : 0 ≤ a p.1 * (2 * Slab.speed c p.2 / c * (a p.1 * Slab.speed c p.2)) := by
    rw [show a p.1 * (2 * Slab.speed c p.2 / c * (a p.1 * Slab.speed c p.2)) =
      2 / c * (a p.1 * Slab.speed c p.2) ^ 2 by ring]
    positivity
  linarith [neg_abs_le (a p.1 * Slab.speed c p.2 * E₃ p),
    neg_abs_le (Slab.profile c p.2 * E₂ p)]

/-- For a thin slab the height stays between the ends. -/
theorem eventually_abs_le : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
    |S.slabHeight f g lam a c p| ≤ 1 ∧
      (p.1 ∈ (𝓡∂ 2).interior S.Surface → |S.slabHeight f g lam a c p| < 1) := by
  obtain ⟨hts, -, -, htb, -, -, -⟩ := S.isDecomposingTube
  have hΦ := hb.contMDiff_blendHeight hp
  have hK : IsCompact uᶜ := hb.isOpen_boundaryZone.isClosed_compl.isCompact
  obtain ⟨η, hη1, hη0, hηc⟩ := ((exists_slab_subset hK
    (isOpen_lt (continuous_abs.comp hΦ.continuous) continuous_const) fun x hx => by
      show |S.blendHeight f g lam (x, 0)| < 1
      rw [(hb.blend_middle x).1]
      refine hb.abs_lt x ?_
      rw [← (𝓡∂ 2).compl_boundary]
      exact fun h => hx (hb.boundary_subset h)).and (Ioo_mem_nhdsGT hp.pos)).exists
  obtain ⟨δ, hδ, hδΦ⟩ : ∃ δ > 0, ∀ p ∈ uᶜ ×ˢ Icc (-η) η, |S.blendHeight f g lam p| ≤ 1 - δ := by
    rcases ((uᶜ : Set S.Surface) ×ˢ Icc (-η) η).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p, hp', hmax⟩ := (hK.prod isCompact_Icc).exists_isMaxOn hne'
      (continuous_abs.comp hΦ.continuous).continuousOn
    refine ⟨1 - |S.blendHeight f g lam p|, sub_pos.2 (hη1 p.1 hp'.1 p.2 (abs_le.2 hp'.2)),
      fun q hq => ?_⟩
    rw [sub_sub_cancel]
    exact hmax hq
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hη0 3, eventually_mul_lt hδ 12]
    with c (hc : 0 < c) hcη hcδ p hps
  by_cases hpu : p.1 ∈ u
  · rw [(hb.slab_eq_boundary hp hpu (by linarith)).1]
    refine ⟨abs_le.2 (hp.mem_Icc _), fun hi => _root_.abs_lt.2 (hp.mem_Ioo _ ?_)⟩
    rw [← (𝓡∂ 3).compl_boundary]
    exact fun h => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p.1).1 hi ((htb p).1 h)
  · have h1 : |S.slabHeight f g lam a c p| ≤
        |S.blendHeight f g lam p| + |a p.1 * Slab.profile c p.2| := abs_add_le _ _
    have h2 := hδΦ p ⟨hpu, abs_le.1 (by linarith)⟩
    have h3 : |a p.1 * Slab.profile c p.2| ≤ 12 * c := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2
        ⟨by linarith [(hb.factor_mem_Icc p.1).1], (hb.factor_mem_Icc p.1).2⟩)).trans
          (Slab.abs_profile_le_of_triple hc hps)
    exact ⟨by linarith, fun _ => by linarith⟩

/-- For a thin slab the height is almost constant along the fibres. -/
theorem eventually_fibre_bound : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
    |(show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ))| * c ≤ 1 / 4 := by
  obtain ⟨B, hB⟩ := ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).image
    (continuous_abs.comp (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field
      (hb.contMDiff_blendHeight hp) S.contMDiff_fibreField.contMDiffOn)).continuous)).bddAbove
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt one_pos 3,
    eventually_mul_lt (by norm_num : (0 : ℝ) < 1 / 4) (|B| + 8)] with c (hc : 0 < c) hc3 hcB p hps
  have h1 := (hB ⟨p, ⟨mem_univ _, abs_le.1 (by linarith)⟩, rfl⟩).trans (le_abs_self B)
  have e : (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.slabHeight f g lam a c) p
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p
        (S.fibreField p)) +
      (Slab.profile c p.2 * 0 + a p.1 * (2 * Slab.speed c p.2 / c * 1)) := by
    refine (hb.mfderiv_slabHeight hp hc p _).trans ?_
    congr 3
    exact map_zero (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) a p.1)
  rw [e]
  show |(show ℝ from mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p
    (S.fibreField p)) + (Slab.profile c p.2 * 0 + a p.1 * (2 * Slab.speed c p.2 / c * 1))| * c ≤ _
  have h4 : |a p.1 * (2 * Slab.speed c p.2 / c)| ≤ 8 := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos hc, abs_two]
    refine (mul_le_of_le_one_left (by positivity) (abs_le.2
      ⟨by linarith [(hb.factor_mem_Icc p.1).1], (hb.factor_mem_Icc p.1).2⟩)).trans ?_
    rw [div_le_iff₀ hc]
    linarith [Slab.abs_speed_le hc hps]
  rw [mul_zero, zero_add, mul_one]
  exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add h1 h4)) hc.le) hcB)

/-- For a thin slab the zeros are over the saddles, on the two sides. -/
theorem eventually_zero : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p : S.Surface × ℝ, |p.2| ≤ 3 * c →
    (S.slabField w X lam a c p = 0 ↔ X p.1 = 0 ∧ |p.2| = c) := by
  have := S.t2Space_surface
  obtain ⟨hts, -, -, -, -, -, -⟩ := S.isDecomposingTube
  let E : S.Surface × ℝ → ℝ := fun p => mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
    (S.blendHeight f g lam) p (S.blendField w X lam p)
  have hE₁ : Continuous E :=
    (contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field (hb.contMDiff_blendHeight hp)
      (hb.contMDiff_blendField hp).contMDiffOn)).continuous
  obtain ⟨η, hη1, hη2, hη0⟩ := ((exists_slab_subset
    ((hb.isOpen_boundaryZone.union hb.isOpen_saddleZone).isClosed_compl.isCompact)
    (isOpen_lt continuous_const hE₁) fun x hx =>
      lt_of_lt_of_eq (hb.increases x (fun h => hx (Or.inl h))
        fun h0 => hx (Or.inr (hb.zero_mem x h0))) (hb.mfderiv_blend_middle hp x).symm).and
    ((exists_slab_subset (isClosed_closure (s := u)).isCompact (hp.isOpen.preimage hts.continuous)
      hb.closure_subset).and (Ioo_mem_nhdsGT hp.pos))).exists
  filter_upwards [self_mem_nhdsWithin, eventually_mul_lt hη0.1 3] with c (hc : 0 < c) hcη p hps
  have hsη : |p.2| ≤ η := by linarith
  constructor
  · intro h0
    by_cases hpN : p.1 ∈ N
    · have h := (hb.slab_eq_saddle (c := c) hpN).2
      rw [h0] at h
      exact ⟨(congrArg Prod.fst h).symm,
        (Slab.speed_eq_zero_iff hc).1 (congrArg Prod.snd h).symm⟩
    exfalso
    by_cases hpu : p.1 ∈ u
    · rw [(hb.slab_eq_boundary hp hpu (lt_of_le_of_lt hsη hη0.2)).2] at h0
      exact (hp.ne_zero _ (hη2 p.1 (subset_closure hpu) p.2 hsη)).1
        (by rw [← S.mfderiv_pullField w p, h0, map_zero])
    · have h2 : (0 : ℝ) = a p.1 * Slab.speed c p.2 := by
        rw [← slabField_snd (S := S) (w := w) (X := X) (lam := lam) (a := a) (c := c) p, h0]
        rfl
      have h3 : S.blendField w X lam p = 0 := by
        have h4 : S.blendField w X lam p +
            (a p.1 * Slab.speed c p.2) • S.fibreField p = 0 := h0
        rwa [← h2, zero_smul, add_zero] at h4
      have h5 : 0 < E p := hη1 p.1 (fun h => h.elim hpu hpN) p.2 hsη
      refine absurd ?_ (ne_of_gt h5)
      exact (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p) h3).trans
        (map_zero (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (S.blendHeight f g lam) p))
  · rintro ⟨h0, hs⟩
    show (show EuclideanSpace ℝ (Fin 2) × ℝ from S.slabField w X lam a c p) = 0
    rw [(hb.slab_eq_saddle (hb.zero_mem _ h0)).2, h0, (Slab.speed_eq_zero_iff hc).2 hs]
    rfl

end IsBlend

end DecomposingSurface

end Sutured
