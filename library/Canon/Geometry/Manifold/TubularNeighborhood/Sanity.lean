import Canon.Geometry.Manifold.TubularNeighborhood
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

universe u

open Bundle Set CategoryTheory Opposite TopPair Filter
open scoped Manifold Bundle Topology

namespace Bundle

/-- The fibre of the disk bundle `E(1)` of the trivial line bundle over a point is `(-1, 1)`.
Catalogue: ht-con-disk-bundle. -/
theorem diskBundle_unit_fiber :
    {v : ℝ | (⟨(), v⟩ : TotalSpace ℝ (fun _ : Unit => ℝ)) ∈
      diskBundle ℝ (fun _ : Unit => ℝ) (fun _ => 1)} = Ioo (-1) 1 := by
  ext v
  simp [diskBundle, abs_lt]

/-- A vector of length exactly the radius is not in the (open) disk bundle.
Catalogue: ht-con-disk-bundle. -/
theorem not_mem_diskBundle_boundary :
    (⟨(), 1⟩ : TotalSpace ℝ (fun _ : Unit => ℝ)) ∉
      diskBundle ℝ (fun _ : Unit => ℝ) (fun _ => 1) := by
  simp [diskBundle]

/-- The zero vector over `b` lies in `E(c)` iff `c(b) > 0`; the fibre is empty where `c ≤ 0`.
Catalogue: ht-con-disk-bundle. -/
theorem zero_mem_diskBundle_iff {B F : Type*} {E : B → Type*} [∀ b, NormedAddCommGroup (E b)]
    (c : B → ℝ) (b : B) : (⟨b, 0⟩ : TotalSpace F E) ∈ diskBundle F E c ↔ 0 < c b := by
  simp [diskBundle]

section DiskPair

variable {B : Type u} {F : Type u} {E : B → Type u} [∀ b, NormedAddCommGroup (E b)]
  [TopologicalSpace (TotalSpace F E)]

/-- The inclusion of pairs `(E(c'), E(c')₀) → (E(c), E(c)₀)` for radii `c' ≤ c`. -/
private def diskPairMapOfLE {c c' : B → ℝ} (h : ∀ b, c' b ≤ c b) :
    diskPair F E c' ⟶ diskPair F E c :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun p => ⟨p.1, lt_of_lt_of_le p.2 (h p.1.1)⟩,
      continuous_subtype_val.subtype_mk _⟩)
    (TopCat.ofHom ⟨fun q => ⟨⟨q.1.1, lt_of_lt_of_le q.1.2 (h q.1.1.1)⟩, q.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _).subtype_mk _⟩)
    (by ext; rfl)

private theorem diskPairMapOfLE_comp_diskPairIncl {c c' : B → ℝ} (h : ∀ b, c' b ≤ c b) :
    diskPairMapOfLE h ≫ diskPairIncl F E c = diskPairIncl F E c' := by
  ext <;> rfl

end DiskPair

end Bundle

namespace Manifold

private theorem riemannianEDist_real (a b : ℝ) :
    riemannianEDist 𝓘(ℝ) a b = ENNReal.ofReal |a - b| :=
  (IsRiemannianManifold.out (I := 𝓘(ℝ)) a b).symm.trans (by rw [edist_dist, Real.dist_eq])

private theorem norm_tangent_real {x : ℝ} (v : TangentSpace 𝓘(ℝ) x) :
    ‖v‖ = |(show ℝ from v)| :=
  norm_tangentSpace_vectorSpace.trans (Real.norm_eq_abs _)

/-- In `ℝ`, the line `t ↦ x + t v` is a geodesic arc from `x` with initial velocity `v`.
Catalogue: ht-con-exponential-map. -/
theorem isGeodesicArc_line (x v : ℝ) :
    IsGeodesicArc 𝓘(ℝ) x (v : TangentSpace 𝓘(ℝ) x) (fun t => x + t * v) := by
  refine ⟨by simp, ?_, 1, one_pos, fun s _ t _ _ => ?_⟩
  · exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
      ((hasDerivAt_mul_const v).const_add x).hasDerivWithinAt
  · refine (riemannianEDist_real _ _).trans ?_
    refine (congrArg ENNReal.ofReal ?_).trans
      (congrArg (fun r => ENNReal.ofReal (r * |s - t|)) (norm_tangent_real _)).symm
    show |x + s * v - (x + t * v)| = |v| * |s - t|
    rw [← abs_mul]
    congr 1
    ring

/-- In `ℝ`, `t ↦ t + t²` (velocity `1` at `0`, but not constant speed) is not a geodesic arc.
Catalogue: ht-con-exponential-map. -/
theorem not_isGeodesicArc_quadratic :
    ¬ IsGeodesicArc 𝓘(ℝ) (0 : ℝ) ((1 : ℝ) : TangentSpace 𝓘(ℝ) (0 : ℝ)) (fun t => t + t ^ 2) := by
  rintro ⟨-, -, δ, hδ, h⟩
  obtain ⟨t, ht0, ht1, htd⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t < δ :=
    ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _,
      (min_le_left _ _).trans_lt (by linarith)⟩
  have e := h t ⟨ht0.le, ht1⟩ 0 ⟨le_rfl, zero_le_one⟩
    (by rw [sub_zero, abs_of_pos ht0]; exact htd)
  have e2 : |(t + t ^ 2) - (0 + 0 ^ 2)| = |(1 : ℝ)| * |t - 0| :=
    (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).1
      ((riemannianEDist_real _ _).symm.trans (e.trans
        (congrArg (fun r => ENNReal.ofReal (r * |t - 0|)) (norm_tangent_real _))))
  rw [show (t + t ^ 2) - (0 + 0 ^ 2) = t + t ^ 2 by ring, abs_one, one_mul, sub_zero,
    abs_of_pos ht0, abs_of_pos (by positivity : (0 : ℝ) < t + t ^ 2)] at e2
  nlinarith

section Exp

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

end Exp

/-- A constant-speed curve in `ℝ` with `γ(0) = x`, `γ'(0) = v` ends at `γ(1) = x + v`. -/
private theorem arc_real_endpoint {γ : ℝ → ℝ} {x v δ : ℝ} (h0 : γ 0 = x)
    (hd : HasDerivWithinAt γ v (Icc 0 1) 0) (hδ : 0 < δ)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, |s - t| < δ → |γ s - γ t| = |v| * |s - t|) :
    γ 1 = x + v := by
  have A : ∀ a b c : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 → c - a < δ →
      (c - b) * (γ b - γ a) = (b - a) * (γ c - γ b) := by
    intro a b c ha hab hbc hc hca
    have e1 := hγ b ⟨ha.trans hab, hbc.trans hc⟩ a ⟨ha, (hab.trans hbc).trans hc⟩
      (by rw [abs_of_nonneg (sub_nonneg.2 hab)]; linarith)
    have e2 := hγ c ⟨(ha.trans hab).trans hbc, hc⟩ b ⟨ha.trans hab, hbc.trans hc⟩
      (by rw [abs_of_nonneg (sub_nonneg.2 hbc)]; linarith)
    have e3 := hγ c ⟨(ha.trans hab).trans hbc, hc⟩ a ⟨ha, (hab.trans hbc).trans hc⟩
      (by rw [abs_of_nonneg (sub_nonneg.2 (hab.trans hbc))]; linarith)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at e1
    rw [abs_of_nonneg (sub_nonneg.2 hbc)] at e2
    rw [abs_of_nonneg (sub_nonneg.2 (hab.trans hbc))] at e3
    have hsum : |(γ b - γ a) + (γ c - γ b)| = |γ b - γ a| + |γ c - γ b| := by
      rw [show (γ b - γ a) + (γ c - γ b) = γ c - γ a by ring, e1, e2, e3]; ring
    rcases (abs_add_eq_add_abs_iff _ _).1 hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1] at e1
      rw [abs_of_nonneg h2] at e2
      linear_combination (c - b) * e1 - (b - a) * e2
    · rw [abs_of_nonpos h1] at e1
      rw [abs_of_nonpos h2] at e2
      linear_combination -(c - b) * e1 + (b - a) * e2
  obtain ⟨d, hd0, hdδ, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ δ ∧ d ≤ 1 :=
    ⟨min δ 1, lt_min hδ one_pos, min_le_left _ _, min_le_right _ _⟩
  have hd2 : d / 2 ≠ 0 := by positivity
  have B : ∀ t, 0 ≤ t → t < d → d / 2 * (γ t - x) = t * (γ (d / 2) - x) := by
    intro t ht htd
    rcases le_total t (d / 2) with htc | htc
    · have h := A 0 t (d / 2) le_rfl ht htc (by linarith) (by linarith)
      rw [h0] at h
      linear_combination h
    · have h := A 0 (d / 2) t le_rfl (by positivity) htc (by linarith) (by linarith)
      rw [h0] at h
      linear_combination -h
  obtain ⟨w, hw0⟩ : ∃ w, d / 2 * w = γ (d / 2) - x := ⟨(γ (d / 2) - x) / (d / 2), by field_simp⟩
  have hw : ∀ t, 0 ≤ t → t < d → γ t = x + t * w := by
    intro t ht htd
    have h := B t ht htd
    rw [← hw0] at h
    have := mul_left_cancel₀ hd2 (h.trans (by ring : t * (d / 2 * w) = d / 2 * (t * w)))
    linarith
  have hvw : v = w := by
    have hg : HasDerivWithinAt (fun t => x + t * w) w (Icc 0 1) 0 :=
      ((hasDerivAt_mul_const w).const_add x).hasDerivWithinAt
    have heq : (fun t => x + t * w) =ᶠ[𝓝[Icc 0 1] 0] γ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd0)] with t ht htd
      exact (hw t ht.1 htd).symm
    have hd' : HasDerivWithinAt (fun t => x + t * w) v (Icc 0 1) 0 :=
      hd.congr_of_eventuallyEq heq (by simp [h0])
    exact (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ hd' hg
  have D : ∀ n : ℕ, ∀ t, 0 ≤ t → t ≤ 1 → t < d + n * (d / 4) → γ t = x + t * v := by
    intro n
    induction n with
    | zero =>
      intro t ht _ htd
      rw [hvw]
      exact hw t ht (by simpa using htd)
    | succ n ih =>
      intro t ht ht1 htd
      push_cast at htd
      have hn : (0 : ℝ) ≤ n * (d / 4) := by positivity
      rcases lt_or_ge t (d + n * (d / 4)) with h | h
      · exact ih t ht ht1 h
      · have ha := ih (t - d / 2) (by linarith) (by linarith) (by linarith)
        have hb := ih (t - d / 4) (by linarith) (by linarith) (by linarith)
        have hA := A (t - d / 2) (t - d / 4) t (by linarith) (by linarith) (by linarith) ht1
          (by linarith)
        rw [ha, hb] at hA
        have key : d / 4 * (γ t - (x + t * v)) = 0 := by linear_combination -hA
        rcases mul_eq_zero.1 key with h4 | h4
        · linarith
        · linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hn' : 4 < (n : ℝ) * d := (div_lt_iff₀ hd0).1 hn
  have := D n 1 zero_le_one le_rfl (by linarith)
  simpa using this

section ExpSmooth

open scoped ContDiff

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
  [BoundarylessManifold J N]

/-- Whenever a geodesic arc from `x` with velocity `v` exists, `Exp(x, v)` is the endpoint `γ(1)` of
such an arc, on a smooth Hausdorff Riemannian manifold without boundary.
Catalogue: ht-con-exponential-map. -/
theorem exists_isGeodesicArc_eq_riemannianExp_smooth (x : N) (v : TangentSpace J x)
    (h : ∃ γ, IsGeodesicArc J x v γ) : ∃ γ, IsGeodesicArc J x v γ ∧ γ 1 = riemannianExp J x v :=
  ⟨h.choose, h.choose_spec, by rw [riemannianExp, dif_pos h]⟩

end ExpSmooth

/-- In `ℝ` with its standard (smooth) metric, `Exp(x, v) = x + v`, the source's Euclidean case,
proved through the smooth form of the endpoint lemma: `ℝ` meets all four binders.
Catalogue: ht-con-exponential-map. -/
theorem riemannianExp_real (x v : ℝ) :
    riemannianExp 𝓘(ℝ) x (v : TangentSpace 𝓘(ℝ) x) = x + v := by
  obtain ⟨γ, ⟨h0, hd, δ, hδ, hγ⟩, h1⟩ := exists_isGeodesicArc_eq_riemannianExp_smooth
    (J := 𝓘(ℝ)) x (v : TangentSpace 𝓘(ℝ) x) ⟨_, isGeodesicArc_line x v⟩
  refine h1.symm.trans ?_
  refine arc_real_endpoint h0 (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hd) hδ ?_
  intro s hs t ht hst
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).1
    ((riemannianEDist_real _ _).symm.trans ((hγ s hs t ht hst).trans
      (congrArg (fun r => ENNReal.ofReal (r * |s - t|)) (norm_tangent_real _))))

section NormalExpReal

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type} [TopologicalSpace H₀]
  (I₀ : ModelWithCorners ℝ E₀ H₀) {M₀ : Type} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]

/-- For any `f : M → ℝ`, the exponential map of the normal bundle is `Exp(x, v) = f x + v`, the
source's Euclidean case.
Catalogue: ht-con-exponential-map. -/
theorem normalExp_real (f : M₀ → ℝ) (p : TotalSpace ℝ (NormalBundle I₀ 𝓘(ℝ) f)) :
    normalExp I₀ 𝓘(ℝ) f p = f p.proj + (show ℝ from (OrthogonalComplement.inclusion p).2) :=
  riemannianExp_real _ _

/-- For any `f : M → ℝ`, the exponential map of the normal bundle sends the zero section to `f`:
`Exp(x, 0) = f x`.
Catalogue: ht-con-exponential-map. -/
theorem normalExp_real_zero (f : M₀ → ℝ) (x : M₀) :
    normalExp I₀ 𝓘(ℝ) f (⟨x, 0⟩ : TotalSpace ℝ (NormalBundle I₀ 𝓘(ℝ) f)) = f x := by
  refine (riemannianExp_real _ _).trans ?_
  show f x + (show ℝ from (0 : NormalBundle I₀ 𝓘(ℝ) f x).1) = f x
  exact add_zero (f x)

end NormalExpReal

/-- The standard metric of `ℝ`. -/
noncomputable abbrev stdMetricReal : RiemannianMetric (fun x : ℝ => TangentSpace 𝓘(ℝ) x) :=
  (riemannianMetricVectorSpace ℝ).toRiemannianMetric

/-- On `ℝ × ℝ` with the product of the standard metrics, `|(1, 1)|² = 1² + 1² = 2`.
Catalogue: ht-con-product-riemannian-manifold-m-m. -/
theorem prodRiemannianMetric_real_one_one (p : ℝ × ℝ) :
    (prodRiemannianMetric 𝓘(ℝ) 𝓘(ℝ) stdMetricReal stdMetricReal).inner p
      (((1 : ℝ), (1 : ℝ)) : ℝ × ℝ) (((1 : ℝ), (1 : ℝ)) : ℝ × ℝ) = 2 := by
  change (innerSL ℝ (1 : ℝ)) (1 : ℝ) + (innerSL ℝ (1 : ℝ)) (1 : ℝ) = (2 : ℝ)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_one]
  norm_num

/-- On `ℝ × ℝ` with the product metric, the horizontal `(1, 0)` and vertical `(0, 1)` are
orthogonal.
Catalogue: ht-con-product-riemannian-manifold-m-m. -/
theorem prodRiemannianMetric_real_orthogonal (p : ℝ × ℝ) :
    (prodRiemannianMetric 𝓘(ℝ) 𝓘(ℝ) stdMetricReal stdMetricReal).inner p
      (((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ) = 0 := by
  change (innerSL ℝ (1 : ℝ)) (0 : ℝ) + (innerSL ℝ (0 : ℝ)) (1 : ℝ) = (0 : ℝ)
  simp

section Empty

variable {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ)

/-- `Aⁿ(X) = 0` for an empty space `X` (additivity over the empty family). -/
private theorem subsingleton_of_isEmpty (n : ℤ) (X : TopCat.{u}) [IsEmpty X] :
    Subsingleton ((T.A n).obj (op (incl.obj X))) := by
  let Xf : PEmpty.{u + 1} → TopCat.{u} := PEmpty.elim
  have hs : Subsingleton ((T.A n).obj (op (incl.obj (TopCat.of (Σ i, Xf i))))) :=
    ⟨fun a b => (T.additive n PEmpty Xf).1 (funext fun i => i.elim)⟩
  let e : X ≅ TopCat.of (Σ i, Xf i) := TopCat.isoOfHomeo Homeomorph.empty
  exact ((T.A n).mapIso (incl.mapIso e).op).addCommGroupIsoToAddEquiv.symm.toEquiv.subsingleton

/-- For a pair `(X, ∅)`, `j* : Aᵏ(X, ∅) → Aᵏ(X)` is injective (exactness, `Aᵏ⁻¹(∅) = 0`). -/
private theorem injective_j_of_isEmpty (P : TopPair.{u}) [IsEmpty P.snd] (k : ℤ) :
    Function.Injective ((T.A k).map (j P).op).hom := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by ring⟩
  have : Subsingleton ((proj₂.op ⋙ incl.op ⋙ T.A n).obj (op P)) :=
    subsingleton_of_isEmpty T n P.snd
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := (T.exact_right n P a).1 ha
  rw [Subsingleton.elim b 0, map_zero]

/-- `Aᵏ(∅, ∅) = 0`. -/
private theorem subsingleton_of_isEmpty_fst (P : TopPair.{u}) [IsEmpty P.fst] (k : ℤ) :
    Subsingleton ((T.A k).obj (op P)) := by
  have : IsEmpty P.snd := ⟨fun y => isEmptyElim (P.map y)⟩
  have := subsingleton_of_isEmpty T k P.fst
  exact (injective_j_of_isEmpty T P k).subsingleton

end Empty

section DualClass

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsManifold J 1 N]
  {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ) (f : M → N) {k : ℤ}

end DualClass

/-- The dual class `u'|A` vanishes iff `u'` comes from `Aᵏ⁻¹(A − M)` under the connecting map `δ`.
Catalogue: ht-def-poincar-dual-of-a-submanifold. -/
theorem poincareDual_eq_zero_iff {Λ : Type u} [AddCommGroup Λ]
    (T : OrdinaryCohomologyWithCup.{u} Λ) {A X : Type u} [TopologicalSpace A] (f : X → A) (n : ℤ)
    (u' : (T.A (n + 1)).obj (op (complementPair f))) :
    poincareDual T f u' = 0 ↔ u' ∈ Set.range ((T.δ n).app (op (complementPair f))).hom :=
  T.exact_right n (complementPair f) u'

/-- In `A = ℝᵐ`, the dual class of any `M ⊂ ℝᵐ` of codimension `k ≠ 0` is zero, since
`Aᵏ(ℝᵐ) = 0`.
Catalogue: ht-def-poincar-dual-of-a-submanifold. -/
theorem poincareDual_euclidean {Λ : Type} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{0} Λ)
    {X : Type} {m : ℕ} (f : X → EuclideanSpace ℝ (Fin m)) {k : ℤ} (hk : k ≠ 0)
    (u' : (T.A k).obj (op (complementPair f))) : poincareDual T f u' = 0 := by
  let Y := TopCat.of (EuclideanSpace ℝ (Fin m))
  let p : Y ⟶ TopCat.of PUnit := TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩
  let s : TopCat.of PUnit ⟶ Y := TopCat.ofHom ⟨fun _ => 0, continuous_const⟩
  let K : ContinuousMap.Homotopy (ContinuousMap.id (EuclideanSpace ℝ (Fin m)))
      (ContinuousMap.const _ 0) :=
    { toFun := fun q => (1 - (q.1 : ℝ)) • q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun y => by simp
      map_one_left := fun y => by simp }
  have hom : TopPair.Homotopic (incl.map (𝟙 Y)) (incl.map (p ≫ s)) :=
    ⟨{ fst := K
       snd := ContinuousMap.Homotopy.refl _
       w := by ext q; exact PEmpty.elim q.1 }⟩
  have hsub := T.subsingleton_coeff k hk
  have e := T.homotopy k hom
  have key : ∀ y : (T.A k).obj (op (incl.obj Y)), y = 0 := by
    intro y
    calc y = ((T.A k).map (incl.map (𝟙 Y)).op).hom y := by
          rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
          try rfl
      _ = ((T.A k).map (incl.map (p ≫ s)).op).hom y := by rw [e]
      _ = ((T.A k).map (incl.map p).op).hom (((T.A k).map (incl.map s).op).hom y) := by
          rw [Functor.map_comp, op_comp, Functor.map_comp]
          try rfl
      _ = ((T.A k).map (incl.map p).op).hom 0 := by
          congr 1
          exact @Subsingleton.elim _ hsub _ _
      _ = 0 := map_zero _
  exact key _

/-- If `f` is surjective (`A − M = ∅`), the dual class determines `u'`: `u' ↦ u'|A` is injective,
by exactness and `Aᵏ⁻¹(∅) = 0`.
Catalogue: ht-def-poincar-dual-of-a-submanifold. -/
theorem poincareDual_injective_of_surjective {Λ : Type u} [AddCommGroup Λ]
    (T : OrdinaryCohomologyWithCup.{u} Λ) {A X : Type u} [TopologicalSpace A] {f : X → A}
    (hf : Function.Surjective f) (k : ℤ) : Function.Injective (poincareDual T f (k := k)) := by
  have : IsEmpty (complementPair f).snd := ⟨fun y => y.2 (hf y.1)⟩
  exact injective_j_of_isEmpty T (complementPair f) k

/-- The metric `c(x) · (v · w)` on the tangent spaces of `ℝ`, for a function `c ≥ 1`. -/
noncomputable def scaledMetricReal (c : ℝ → ℝ) (hc : ∀ x, 1 ≤ c x) :
    RiemannianMetric (fun x : ℝ => TangentSpace 𝓘(ℝ) x) where
  inner x := c x • (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
  symm x v w := by
    change c x * (innerSL ℝ (v : ℝ) (w : ℝ)) = c x * (innerSL ℝ (w : ℝ) (v : ℝ))
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  pos x v hv := by
    change 0 < c x * (innerSL ℝ (v : ℝ) (v : ℝ))
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    have : (0 : ℝ) < ‖(v : ℝ)‖ := norm_pos_iff.2 hv
    have := hc x
    positivity
  continuousAt x := by
    change ContinuousAt (fun v : ℝ => c x * (innerSL ℝ v v)) 0
    fun_prop
  isVonNBounded x := by
    refine (NormedSpace.isVonNBounded_iff ℝ (E := ℝ)).2
      ((Metric.isBounded_ball (x := (0 : ℝ)) (r := 1)).subset ?_)
    intro v (hv : c x * (innerSL ℝ (v : ℝ) (v : ℝ)) < 1)
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := hc x
    nlinarith [norm_nonneg (v : ℝ)]

/-- The metric `4 (v · w)` at `0` and `v · w` elsewhere on `ℝ`, discontinuous at `0`
(a helper term). -/
noncomputable def bumpMetric : RiemannianMetric (fun x : ℝ => TangentSpace 𝓘(ℝ) x) :=
  scaledMetricReal (fun x => if x = 0 then 4 else 1) (fun x => by split_ifs <;> norm_num)

/-- The jumping metric as the metric of the tangent bundle of `ℝ` (a helper term, made a
local instance below only). -/
noncomputable def bumpBundle : RiemannianBundle (fun x : ℝ => TangentSpace 𝓘(ℝ) x) :=
  ⟨bumpMetric⟩

section Bump

attribute [local instance 2000] bumpBundle

/-- Under the jumping metric, a tangent vector `w` at `y` has length `√(c(y) w²)`. -/
theorem bump_norm (y : ℝ) (w : ℝ) :
    @norm (TangentSpace 𝓘(ℝ) y) _ w = Real.sqrt ((if y = 0 then 4 else 1) * (w * w)) := by
  refine (@norm_eq_sqrt_real_inner (TangentSpace 𝓘(ℝ) y) _ _ w).trans ?_
  congr 1

open scoped ContDiff in
/-- The metric on `ℝ` that is `4 (v · w)` at `0` and `v · w` elsewhere is not a smooth
metric: no `IsContMDiffRiemannianBundle` instance exists for it, so the exponential map and the
dual class, which ask for one, do not apply to it. (Without this requirement,
`Exp(0, v) = 0` for `v ≠ 0`; not proved here.)
Catalogue: ht-con-exponential-map. -/
theorem not_isContMDiffRiemannianBundle_bump :
    ¬ IsContMDiffRiemannianBundle 𝓘(ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ) x) := by
  rintro ⟨g, hg, hinner⟩
  have h0 := hg 0
  rw [contMDiffAt_section] at h0
  have h2 := (h0.continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))).clm_apply
    (continuousAt_const (y := (1 : ℝ)))
  have hval : ∀ x : ℝ, g x (1 : ℝ) (1 : ℝ) = if x = 0 then 4 else 1 := by
    intro x
    have e := hinner x (1 : ℝ) (1 : ℝ)
    rw [← e]
    refine (@real_inner_self_eq_norm_sq (TangentSpace 𝓘(ℝ) x) _ _ (1 : ℝ)).trans ?_
    refine (congrArg (· ^ 2) (bump_norm x 1)).trans ?_
    simp only [mul_one]
    exact Real.sq_sqrt (by split_ifs <;> norm_num)
  have h3 : ContinuousAt (fun x : ℝ => g x (1 : ℝ) (1 : ℝ)) 0 := by
    convert h2 using 1
    funext x
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _
      (by rw [hom_trivializationAt_baseSet]; simp [chartAt_self_eq])]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, TangentBundle.symmL_model_space]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _
      (by simp)]
    rfl
  simp only [hval] at h3
  have ht : Tendsto (fun x : ℝ => if x = 0 then (4 : ℝ) else 1) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    rw [if_neg hx]
  have := tendsto_nhds_unique (h3.tendsto.mono_left nhdsWithin_le_nhds) ht
  norm_num at this

end Bump

section DualClassSmooth

open scoped ContDiff

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type u} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type u} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N => TangentSpace J y)] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N => TangentSpace J y)] [T2Space N]
  [BoundarylessManifold J N]
  {Λ : Type u} [AddCommGroup Λ] (T : OrdinaryCohomologyWithCup.{u} Λ) (f : M → N) {k : ℤ}

/-- Reversing the orientation class (`u ↦ -u`) negates the dual class (`u' ↦ -u'`), on a smooth
Hausdorff Riemannian manifold without boundary.
Catalogue: ht-con-thom-class-dual-class-of-a-submanifold. -/
theorem isDualClass_neg_smooth {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' : (T.A k).obj (op (complementPair f))} (h : IsDualClass I J T f u u') :
    IsDualClass I J T f (-u) (-u') := by
  obtain ⟨c, hcc, hc, h1, h2, h⟩ := h
  exact ⟨c, hcc, hc, h1, h2, by rw [map_neg, map_neg, h]⟩

/-- If `0` is dual to `u`, then `u` restricts to `0` on some disk bundle `(E(c), E(c)₀)`, on a
smooth Hausdorff Riemannian manifold without boundary.
Catalogue: ht-con-thom-class-dual-class-of-a-submanifold. -/
theorem IsDualClass.exists_restrict_eq_zero_smooth
    {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))} (h : IsDualClass I J T f u 0) :
    ∃ c : M → ℝ, (∀ x, 0 < c x) ∧
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u = 0 := by
  obtain ⟨c, -, hc, h1, h2, h⟩ := h
  exact ⟨c, hc, by rw [← h, map_zero]⟩

/-- Degenerate case `M = ∅`: every `u'` is dual to every `u`, since `(E(c), E(c)₀) = (∅, ∅)`, on
a smooth Hausdorff Riemannian manifold without boundary.
Catalogue: ht-con-thom-class-dual-class-of-a-submanifold. -/
theorem isDualClass_of_isEmpty_smooth [IsEmpty M]
    (u : (T.A k).obj (op (thomPair F (NormalBundle I J f))))
    (u' : (T.A k).obj (op (complementPair f))) : IsDualClass I J T f u u' := by
  have : IsEmpty (diskPair F (NormalBundle I J f) (fun _ => 1)).fst :=
    ⟨fun p => isEmptyElim p.1.1⟩
  have := subsingleton_of_isEmpty_fst T (diskPair F (NormalBundle I J f) (fun _ => 1)) k
  exact ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun p _ => isEmptyElim p.1,
    fun p _ => (IsEmpty.false p.1).elim, Subsingleton.elim _ _⟩

/-- The pull-back identity at a radius `c` gives it at any admissible smaller radius `c'`, on a
smooth Hausdorff Riemannian manifold without boundary (a helper for the additivity row). -/
theorem isDualClass_restrict_smooth {c c' : M → ℝ} (hle : ∀ x, c' x ≤ c x)
    (hc : ContinuousOn (normalExp I J f) (diskBundle F (NormalBundle I J f) c))
    (hM : ∀ p ∈ diskBundle F (NormalBundle I J f) c, p.2 ≠ 0 → normalExp I J f p ∉ range f)
    (hc' : ContinuousOn (normalExp I J f) (diskBundle F (NormalBundle I J f) c'))
    (hM' : ∀ p ∈ diskBundle F (NormalBundle I J f) c', p.2 ≠ 0 → normalExp I J f p ∉ range f)
    {u : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' : (T.A k).obj (op (complementPair f))}
    (h : ((T.A k).map (normalExpPairMap I J f c hc hM).op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c).op).hom u) :
    ((T.A k).map (normalExpPairMap I J f c' hc' hM').op).hom u' =
      ((T.A k).map (diskPairIncl F (NormalBundle I J f) c').op).hom u := by
  have e : Bundle.diskPairMapOfLE hle ≫ normalExpPairMap I J f c hc hM =
      normalExpPairMap I J f c' hc' hM' := by
    ext <;> rfl
  rw [← e, ← Bundle.diskPairMapOfLE_comp_diskPairIncl hle, op_comp, Functor.map_comp, op_comp,
    Functor.map_comp, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, h]

/-- Linearity: if `u'` is dual to `u` and `w'` to `w`, then `u' + w'` is dual to `u + w`
(common radius `min c c'`), on a smooth Hausdorff Riemannian manifold without boundary.
Catalogue: ht-con-thom-class-dual-class-of-a-submanifold. -/
theorem isDualClass_add_smooth {u w : (T.A k).obj (op (thomPair F (NormalBundle I J f)))}
    {u' w' : (T.A k).obj (op (complementPair f))} (hu : IsDualClass I J T f u u')
    (hw : IsDualClass I J T f w w') : IsDualClass I J T f (u + w) (u' + w') := by
  obtain ⟨c, hcc, hc, h1, h2, h⟩ := hu
  obtain ⟨d, hdc, hd, g1, g2, g⟩ := hw
  have hl : ∀ x, min (c x) (d x) ≤ c x := fun x => min_le_left _ _
  have hr : ∀ x, min (c x) (d x) ≤ d x := fun x => min_le_right _ _
  have m1 : ContinuousOn (normalExp I J f)
      (diskBundle F (NormalBundle I J f) fun x => min (c x) (d x)) :=
    h1.mono fun p hp => lt_of_lt_of_le hp (hl p.1)
  have m2 : ∀ p ∈ diskBundle F (NormalBundle I J f) (fun x => min (c x) (d x)), p.2 ≠ 0 →
      normalExp I J f p ∉ range f :=
    fun p hp => h2 p (lt_of_lt_of_le hp (hl p.1))
  refine ⟨fun x => min (c x) (d x), hcc.min hdc, fun x => lt_min (hc x) (hd x), m1, m2, ?_⟩
  rw [map_add, map_add, isDualClass_restrict_smooth T f hl h1 h2 m1 m2 h,
    isDualClass_restrict_smooth T f hr g1 g2 m1 m2 g]

end DualClassSmooth

end Manifold
