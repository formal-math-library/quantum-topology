import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Canon.FactorizationHomology.FramingGraph
import Canon.FactorizationHomology.RectMap
import Canon.Lemmas.Bordism.Higher.CutBordism
import Canon.Lemmas.FactorizationHomology.FramedManifold

/-!
# Standard framing graphs and standard maps of cubes

Examples of framing graphs and of maps of cubes, with the facts about them that the tests of
rectilinear and framed embeddings use.

## Main definitions and results

* `FactorizationHomology.RectMap.homothety a b`: the rectilinear embedding `x ↦ a x + b`, and
  `RectMap.eq_of_apply_eq`: a rectilinear embedding is determined by its map.
* `FactorizationHomology.RectMap.ofBounds`: the rectilinear embedding with given coefficients,
  when the affine map sends the cube into the cube.
* `FactorizationHomology.rectMap c' ρ`, `rectPath ρ`: the map of `k` cubes to `l` cubes that is
  `ρ c` on the cube `c`, and its path of diagonal matrices.
* `FactorizationHomology.FrGraph.lin A`: the graph of `ℝ^n`, placed at the origin of `ℝ^∞`,
  with the constant framing in which a vector `v` has the coordinates `A v`.
* `FactorizationHomology.FramedManifold.lin A`: for an invertible `A` this framed manifold.
* `FactorizationHomology.linMap A ρ`: the map of `k` cubes to `ℝ^n` that is `ρ c` on the cube
  `c`, with `linMap_chart` and `eq_of_mem_lin`: what the graph of `A` asks of the matrices at
  the end of a homotopy of framings.
-/

open Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology

variable {n : ℕ}

/-- The point of the cube all of whose coordinates are `t`. -/
def Cube.const (t : ℝ) (ht : |t| < 1) : Cube n := ⟨fun _ => t, fun _ => ht⟩

theorem Cube.const_apply (t : ℝ) (ht : |t| < 1) (i : Fin n) :
    (Cube.const t ht : Cube n).1 i = t := rfl

namespace RectMap

/-- The rectilinear embedding `x ↦ a x + b` that rescales every coordinate by `a` and
translates every coordinate by `b`. -/
def homothety (a b : ℝ) (ha : 0 < a) (hab : |b| + a ≤ 1) : RectMap n :=
  ⟨(fun _ => a, fun _ => b), fun _ => ⟨ha, hab⟩⟩

theorem apply_homothety (a b : ℝ) (ha : 0 < a) (hab : |b| + a ≤ 1) (y : Cube n) (i : Fin n) :
    ((homothety a b ha hab).apply y).1 i = a * y.1 i + b := rfl

theorem scale_homothety (a b : ℝ) (ha : 0 < a) (hab : |b| + a ≤ 1) (i : Fin n) :
    (homothety a b ha hab : RectMap n).scale i = a := rfl

/-- The rectilinear embedding that rescales the cube by `1 / 2`. -/
def half : RectMap n := homothety (1 / 2) 0 (by norm_num) (by norm_num)

/-- The rectilinear embedding of the cube onto the box `(-1, 0)^n`. -/
def lower : RectMap n := homothety (1 / 2) (-(1 / 2)) (by norm_num) (by norm_num)

/-- The rectilinear embedding of the cube onto the box `(0, 1)^n`. -/
def upper : RectMap n := homothety (1 / 2) (1 / 2) (by norm_num) (by norm_num)

theorem apply_lower_lt (y : Cube n) (i : Fin n) : ((lower : RectMap n).apply y).1 i < 0 := by
  have h := abs_lt.1 (y.2 i)
  rw [lower, apply_homothety]
  linarith [h.2]

theorem apply_upper_pos (y : Cube n) (i : Fin n) : 0 < ((upper : RectMap n).apply y).1 i := by
  have h := abs_lt.1 (y.2 i)
  rw [upper, apply_homothety]
  linarith [h.1]

theorem apply_coe (ρ : RectMap n) (y : Cube n) (i : Fin n) :
    (ρ.apply y).1 i = ρ.scale i * y.1 i + ρ.shift i := rfl

/-- A rectilinear embedding is determined by its map. -/
theorem eq_of_apply_eq {ρ ρ' : RectMap n} (h : ∀ y : Cube n, ρ.apply y = ρ'.apply y) :
    ρ = ρ' := by
  have h0 : ∀ i, ρ.shift i = ρ'.shift i := fun i => by
    have := congrArg (fun z : Cube n => z.1 i) (h (Cube.const 0 (by norm_num)))
    simpa [apply_coe, Cube.const_apply] using this
  refine ext (funext fun i => ?_) (funext h0)
  have := congrArg (fun z : Cube n => z.1 i) (h (Cube.const (1 / 2) (by norm_num [abs_of_pos])))
  simp only [apply_coe, Cube.const_apply, h0 i] at this
  linarith

/-- If the affine map `x ↦ (aᵢ xᵢ + bᵢ)` with all `aᵢ > 0` sends the points of the cube with
equal coordinates into the cube, then `|bᵢ| + aᵢ ≤ 1`. -/
theorem abs_add_le_one {a b : ℝ} (ha : 0 < a) (h : ∀ t : ℝ, |t| < 1 → |a * t + b| < 1) :
    |b| + a ≤ 1 := by
  have hb := abs_lt.1 (by simpa using h 0 (by norm_num))
  have h1 : a + b ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have ht : |(1 - b) / a| < 1 := by
      rw [abs_lt]
      constructor
      · have : 0 < (1 - b) / a := div_pos (by linarith [hb.2]) ha
        linarith
      · rw [div_lt_one ha]
        linarith
    have := h _ ht
    rw [mul_div_cancel₀ _ ha.ne'] at this
    norm_num at this
  have h2 : -1 ≤ b - a := by
    by_contra hcon
    rw [not_le] at hcon
    have ht : |(-1 - b) / a| < 1 := by
      rw [abs_lt]
      constructor
      · rw [lt_div_iff₀ ha]
        linarith
      · have : (-1 - b) / a < 0 := div_neg_of_neg_of_pos (by linarith [hb.1]) ha
        linarith
    have := h _ ht
    rw [mul_div_cancel₀ _ ha.ne'] at this
    norm_num at this
  have : |b| ≤ 1 - a := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- The rectilinear embedding with the scaling factors `a` and the translation vector `b`,
when the affine map with these coefficients sends the cube into the cube. -/
def ofBounds (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ y : Cube n, ∀ i, |a i * y.1 i + b i| < 1) : RectMap n :=
  ⟨(a, b), fun i => ⟨ha i, abs_add_le_one (ha i) fun t ht => h (Cube.const t ht) i⟩⟩

theorem apply_ofBounds (a b : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ y : Cube n, ∀ i, |a i * y.1 i + b i| < 1) (y : Cube n) (i : Fin n) :
    ((ofBounds a b ha h).apply y).1 i = a i * y.1 i + b i := rfl

end RectMap

/-- The map from `k` cubes to `l` cubes that sends the cube with the index `c` into the cube
with the index `c' c` by the rectilinear embedding `ρ c`. -/
def rectMap {k l : ℕ} (c' : Fin k → Fin l) (ρ : Fin k → RectMap n) :
    C(Fin k × Cube n, Fin l × Cube n) where
  toFun p := (c' p.1, (ρ p.1).apply p.2)
  continuous_toFun :=
    (continuous_of_discreteTopology.comp continuous_fst).prodMk
      (RectMap.continuous_apply_uncurry.comp
        ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd))

theorem rectMap_apply {k l : ℕ} (c' : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (p : Fin k × Cube n) : rectMap c' ρ p = (c' p.1, (ρ p.1).apply p.2) := rfl

/-- The family of paths of diagonal matrices on `k` cubes that on the cube `c` is the path
from the identity to the differential of `ρ c`. -/
def rectPath {k : ℕ} (ρ : Fin k → RectMap n) : C((Fin k × Cube n) × I, GLn n) where
  toFun p := (ρ p.1.1).twist p.2
  continuous_toFun :=
    RectMap.continuous_twist.comp
      ((continuous_of_discreteTopology.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))

theorem rectPath_apply {k : ℕ} (ρ : Fin k → RectMap n) (p : (Fin k × Cube n) × I) :
    rectPath ρ p = (ρ p.1.1).twist p.2 := rfl

theorem rectPath_zero {k : ℕ} (ρ : Fin k → RectMap n) (p : Fin k × Cube n) :
    rectPath ρ (p, 0) = 1 :=
  RectMap.twist_zero _

theorem rectPath_one_apply {k : ℕ} (ρ : Fin k → RectMap n) (p : Fin k × Cube n)
    (v : Fin n → ℝ) :
    (rectPath ρ (p, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = RectMap.diagCLM (ρ p.1).scale v := by
  funext i
  exact RectMap.twist_apply_one _ v i

/-- A matrix at the end of a path of invertible matrices that starts at the identity has a
positive determinant. -/
theorem det_pos_of_path {u : I → GLn n} (hu : Continuous u) (h0 : u 0 = 1) (t : I) :
    0 < ((u t : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det := by
  let f : I → ℝ := fun s => ((u s : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp (Units.continuous_val.comp hu)
  have hne : ∀ s, f s ≠ 0 := fun s hs => by
    have h1 : f s * ((u s)⁻¹ : GLn n).1.det = 1 := by
      change (u s : GLn n).1.det * ((u s)⁻¹ : GLn n).1.det = 1
      rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← map_mul]
      have : ((u s : GLn n).1 : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) * ((u s)⁻¹ : GLn n).1 = 1 := by
        have h2 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
          (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) (u s).mul_inv
        exact h2
      rw [this, map_one]
    rw [hs, zero_mul] at h1
    exact zero_ne_one h1
  have hf0 : f 0 = 1 := by
    change ((u 0 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det = 1
    rw [h0]
    simp [ContinuousLinearMap.det]
  by_contra hcon
  have hlt : f t ≤ 0 := not_lt.1 hcon
  obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hf
    (show (0 : ℝ) ∈ Set.Icc (f t) (f 0) from ⟨hlt, by rw [hf0]; exact zero_le_one⟩)
  exact hne s hs


/-- The map of one cube to one cube that reverses every coordinate. -/
def negMap : C(Fin 1 × Cube n, Fin 1 × Cube n) where
  toFun p := (p.1, ⟨-p.2.1, fun i => by simpa using p.2.2 i⟩)
  continuous_toFun :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).neg.subtype_mk _)

theorem negMap_apply (p : Fin 1 × Cube n) (i : Fin n) : ((negMap p).2 : Fin n → ℝ) i = -p.2.1 i :=
  rfl

theorem negMap_negMap (p : Fin 1 × Cube n) : negMap (negMap p) = p :=
  Prod.ext rfl (Subtype.ext (neg_neg _))

/-- The reflection of the cube is a homeomorphism, so an open embedding. -/
theorem isOpenEmbedding_negMap : IsOpenEmbedding (negMap : C(Fin 1 × Cube n, Fin 1 × Cube n)) :=
  (Homeomorph.mk ⟨negMap, negMap, negMap_negMap, negMap_negMap⟩ negMap.continuous
    negMap.continuous).isOpenEmbedding

/-- The graph of `ℝ^n`, placed at the origin of `ℝ^∞`, with the constant framing given by a
linear map `A`: the triples of a point `(0, x)`, a vector `(0, v)` and the vector `A v`. -/
def FrGraph.lin (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : FrGraph n :=
  {g | g.1.1 = 0 ∧ g.2.1.1 = 0 ∧ g.2.2 = A g.2.1.2}

theorem FrGraph.mem_lin_iff {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {y u : Inf n}
    {w : Fin n → ℝ} : (y, u, w) ∈ FrGraph.lin A ↔ y.1 = 0 ∧ u.1 = 0 ∧ w = A u.2 :=
  Iff.rfl

theorem FrGraph.mem_support_lin_iff {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {y : Inf n} :
    y ∈ (FrGraph.lin A).support ↔ y.1 = 0 :=
  ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨0, 0, h, rfl, by simp⟩⟩

/-- The support of the graph of a constant framing of `ℝ^n` is a copy of `ℝ^n`. -/
def FrGraph.linHomeomorph (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (Fin n → ℝ) ≃ₜ (FrGraph.lin A).support where
  toFun x := ⟨(0, x), FrGraph.mem_support_lin_iff.2 rfl⟩
  invFun y := y.1.2
  left_inv _ := rfl
  right_inv y := Subtype.ext (Prod.ext (FrGraph.mem_support_lin_iff.1 y.2).symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- For an invertible linear map `A`, the graph of `ℝ^n` with the constant framing `A` is a
framing graph. -/
theorem isFramingGraph_lin (A : GLn n) :
    IsFramingGraph (FrGraph.lin (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) := by
  let E := (Fin 0 → ℝ) × (Fin n → ℝ)
  have hT : ∀ y : E, HigherBord.tangentSpace (Set.univ : Set E) y = ⊤ := fun y =>
    HigherBord.tangentSpace_eq_top_of_mem_nhds Filter.univ_mem
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofUnit A
  let φ : ∀ y : (Set.univ : Set E), HigherBord.tangentSpace (Set.univ : Set E) (y : E) ≃ₗ[ℝ]
      (Fin n → ℝ) := fun y =>
    ((LinearEquiv.ofTop _ (hT y)).trans LinearEquiv.uniqueProd).trans e.toLinearEquiv
  refine ⟨0, Set.univ, φ, HigherBord.isSubmanifold_univ, ?_, ?_⟩
  · have hc : Continuous fun p : {p : ↥(Set.univ : Set E) × E //
        p.2 ∈ HigherBord.tangentSpace (Set.univ : Set E) (p.1 : E)} =>
          ((p.1.1, e p.1.2.2) : ↥(Set.univ : Set E) × (Fin n → ℝ)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (e.continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    refine isHomeomorph_iff_exists_inverse.2 ⟨hc,
      fun z => ⟨(z.1, ((0 : Fin 0 → ℝ), e.symm z.2)), by rw [hT]; trivial⟩,
      fun p => Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _)
        (e.symm_apply_apply _))),
      fun z => Prod.ext rfl (e.apply_symm_apply _), ?_⟩
    exact Continuous.subtype_mk (continuous_fst.prodMk (continuous_const.prodMk
      (e.symm.continuous.comp continuous_snd))) _
  · ext ⟨y, u, w⟩
    constructor
    · rintro ⟨hy, hu, hw⟩
      refine ⟨⟨((0 : Fin 0 → ℝ), y.2), trivial⟩, ⟨((0 : Fin 0 → ℝ), u.2), by rw [hT]; trivial⟩,
        Prod.ext ?_ (Prod.ext ?_ hw)⟩
      · exact Prod.ext (hy.trans (funext fun i => by simp [toInf, HigherBord.extendZero])) rfl
      · exact Prod.ext (hu.trans (funext fun i => by simp [toInf, HigherBord.extendZero])) rfl
    · rintro ⟨x, a, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨funext fun i => by simp [toInf, HigherBord.extendZero],
        funext fun i => by simp [toInf, HigherBord.extendZero], rfl⟩

/-- `ℝ^n`, placed at the origin of `ℝ^∞`, with the constant framing given by an invertible linear
map `A`; for `A = 1` it is `ℝ^n` with its standard framing. -/
def FramedManifold.lin (A : GLn n) : FramedManifold n :=
  ⟨FrGraph.lin (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)), isFramingGraph_lin A⟩

/-- The map from `k` cubes to `ℝ^n`, with the constant framing given by `A`, that is the
rectilinear embedding `ρ c` on the cube with the index `c`. -/
def linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {k : ℕ} (ρ : Fin k → RectMap n) :
    C(Fin k × Cube n, (FrGraph.lin A).support) where
  toFun p := FrGraph.linHomeomorph A ((ρ p.1).apply p.2).1
  continuous_toFun :=
    (FrGraph.linHomeomorph A).continuous.comp
      (continuous_subtype_val.comp (RectMap.continuous_apply_uncurry.comp
        ((continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd)))

theorem linMap_coe (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {k : ℕ} (ρ : Fin k → RectMap n)
    (p : Fin k × Cube n) : (linMap A ρ p : Inf n) = (0, (ρ p.1).affine p.2.1) := rfl

/-- On each cube the standard map to `ℝ^n` is an open embedding. -/
theorem isOpenEmbedding_linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {k : ℕ}
    (ρ : Fin k → RectMap n) (c : Fin k) :
    IsOpenEmbedding fun y : Cube n => linMap A ρ (c, y) :=
  (FrGraph.linHomeomorph A).isOpenEmbedding.comp
    ((RectMap.isOpen_cube n).isOpenEmbedding_subtypeVal.comp (ρ c).isOpenEmbedding_apply)

/-- The standard map of cubes to `ℝ^n` is an open embedding exactly when it is injective. -/
theorem isOpenEmbedding_linMap_iff (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {k : ℕ}
    (ρ : Fin k → RectMap n) : IsOpenEmbedding (linMap A ρ) ↔ Function.Injective (linMap A ρ) :=
  ⟨fun h => h.injective, fun h =>
    IsOpenEmbedding.of_continuous_injective_isOpenMap (linMap A ρ).continuous h
      (isOpenMap_prod_of_discrete_left.2 fun c => (isOpenEmbedding_linMap A ρ c).isOpenMap)⟩

/-- The standard map of one cube to `ℝ^n` is injective. -/
theorem injective_linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (ρ : Fin 1 → RectMap n) :
    Function.Injective (linMap A ρ) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  obtain rfl : c = c' := Subsingleton.elim _ _
  exact congrArg (Prod.mk c) ((isOpenEmbedding_linMap A ρ c).injective h)

/-- The standard map that sends two cubes to `ℝ^n` by the same rectilinear embedding is not
injective. -/
theorem not_injective_linMap_const (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (ρ : RectMap n) :
    ¬ Function.Injective (linMap A fun _ : Fin 2 => ρ) := fun h => by
  have := h (a₁ := (0, Cube.const 0 (by norm_num))) (a₂ := (1, Cube.const 0 (by norm_num))) rfl
  exact absurd (show (0 : Fin 2) = 1 from congrArg Prod.fst this) (by decide)

/-- The chart of `ℝ^n` in `ℝ^0 × ℝ^n` composed with the affine map of a rectilinear
embedding. -/
def linChart (ρ : RectMap n) (x : Fin n → ℝ) : (Fin 0 → ℝ) × (Fin n → ℝ) := (0, ρ.affine x)

theorem hasFDerivAt_linChart (ρ : RectMap n) (x : Fin n → ℝ) :
    HasFDerivAt (linChart ρ)
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 0 → ℝ)).prod (RectMap.diagCLM ρ.scale)) x :=
  (hasFDerivAt_const (0 : Fin 0 → ℝ) x).prodMk (ρ.hasFDerivAt_affine x)

theorem contDiff_linChart (ρ : RectMap n) : ContDiff ℝ ∞ (linChart ρ) :=
  contDiff_const.prodMk (contDiff_pi.2 fun i =>
    ((contDiff_apply ℝ ℝ i).const_smul (ρ.scale i)).add contDiff_const)

theorem toInf_zero (p : (Fin 0 → ℝ) × (Fin n → ℝ)) : toInf 0 n p = (0, p.2) :=
  Prod.ext (funext fun i => by simp [toInf, HigherBord.extendZero]) rfl

theorem toInf_snd (r : ℕ) (p : (Fin r → ℝ) × (Fin n → ℝ)) : (toInf r n p).2 = p.2 := rfl

/-- The standard map of cubes to `ℝ^n` with the constant framing `A` has, on each cube, a
smooth chart whose differential sends a vector `v` to a tangent vector with the coordinates
`γ v` in the framing, for every family of matrices `γ` that at the end of the paths is `A`
composed with the differential of the rectilinear embedding. -/
theorem linMap_chart (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {k : ℕ} (ρ : Fin k → RectMap n)
    (γ : C((Fin k × Cube n) × I, GLn n)) (c : Fin k)
    (hγ : ∀ (y : Cube n) (v : Fin n → ℝ),
      (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = A (RectMap.diagCLM (ρ c).scale v)) :
    ∃ (r : ℕ) (f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)), ContDiffOn ℝ ∞ f (Cube n) ∧
      ∀ y : Cube n, (linMap A ρ (c, y) : Inf n) = toInf r n (f y) ∧
        ∀ v : Fin n → ℝ, ((linMap A ρ (c, y) : Inf n), toInf r n (fderiv ℝ f y v),
          (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ FrGraph.lin A := by
  refine ⟨0, linChart (ρ c), (contDiff_linChart (ρ c)).contDiffOn, fun y => ⟨?_, fun v => ?_⟩⟩
  · rw [toInf_zero]
    rfl
  · rw [toInf_zero, (hasFDerivAt_linChart (ρ c) y.1).fderiv]
    exact ⟨rfl, rfl, hγ y v⟩

/-- The component in `ℝ^n` of the differential of a chart in `ℝ^r × ℝ^n` that is smooth on the
cube, when this component of the chart is a differentiable map `g` on the cube. -/
theorem snd_fderiv_eq {r : ℕ} {f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    (hf : ContDiffOn ℝ ∞ f (Cube n)) {g : (Fin n → ℝ) → Fin n → ℝ}
    {g' : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} (y : Cube n) (hg : HasFDerivAt g g' y.1)
    (h : ∀ x ∈ Cube n, (f x).2 = g x) (v : Fin n → ℝ) : (fderiv ℝ f y.1 v).2 = g' v := by
  have hd : DifferentiableAt ℝ f y.1 :=
    (hf.differentiableOn (by simp)).differentiableAt ((RectMap.isOpen_cube n).mem_nhds y.2)
  have h1 : fderiv ℝ (fun x => (f x).2) y.1 = (ContinuousLinearMap.snd ℝ _ _).comp
      (fderiv ℝ f y.1) := hd.hasFDerivAt.snd.fderiv
  have h2 : (fun x => (f x).2) =ᶠ[𝓝 y.1] g :=
    Filter.eventually_of_mem ((RectMap.isOpen_cube n).mem_nhds y.2) h
  have h3 : fderiv ℝ (fun x => (f x).2) y.1 = g' := h2.fderiv_eq.trans hg.fderiv
  have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L v) (h1.symm.trans h3)
  exact this

/-- In the graph of the constant framing `A`, the coordinates of the image of a vector `v`
under the differential of a chart of a rectilinear embedding `ρ` of the cube in `ℝ^n` are
`A` applied to the differential of `ρ` at `v`. -/
theorem eq_of_mem_lin {A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {r : ℕ}
    {f : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)} (hf : ContDiffOn ℝ ∞ f (Cube n))
    (ρ : RectMap n) (hfρ : ∀ x : Cube n, ((0 : ℕ → ℝ), ρ.affine x.1) = toInf r n (f x.1))
    (y : Cube n) {z : Inf n} {v w : Fin n → ℝ}
    (hm : (z, toInf r n (fderiv ℝ f y.1 v), w) ∈ FrGraph.lin A) :
    w = A (RectMap.diagCLM ρ.scale v) := by
  have h2 : (fderiv ℝ f y.1 v).2 = RectMap.diagCLM ρ.scale v :=
    snd_fderiv_eq hf y (ρ.hasFDerivAt_affine y.1)
      (fun x hx => (congrArg Prod.snd (hfρ ⟨x, hx⟩)).symm) v
  rw [← h2]
  exact hm.2.2

end FactorizationHomology
