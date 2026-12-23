import Canon.FactorizationHomology.FramedPiece
import Canon.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramingGraph
import Canon.Lemmas.FactorizationHomology.FramedCircle
import Canon.Lemmas.Calculus.MulAbsSelf

/-!
# Tests for rectilinear and framed embeddings of cubes

## Rectilinear embeddings

* examples: every family of rectilinear maps of the cube with disjoint images
  (`isRectilinear_rectMap`); one cube in one cube (`isRectilinear_rectMap_one`); the
  multiplication, two cubes in one cube onto the boxes `(-1, 0)^(n+1)` and `(0, 1)^(n+1)`
  (`isRectilinear_lower_upper`);
* non-examples: the fold map of two cubes onto one (`not_isRectilinear_fold`), the reflection
  of the cube (`not_isRectilinear_negMap`), and in dimension `0`, where the cube is a point, any
  map of two or more cubes to one cube (`not_isRectilinear_zero`);
* values: the rectilinear embeddings are the injective maps that on each cube are given by
  coefficients `aᵢ > 0` and `bᵢ` with `|bᵢ| + aᵢ ≤ 1` (`isRectilinear_iff_exists_rectMap`); for
  the interval they are the maps `x ↦ a x + b` with `a > 0` and `|b| + a ≤ 1`
  (`isRectilinear_interval_iff`); in dimension `0` they are the injective maps
  (`isRectilinear_zero_iff`);
* properties: on each cube a rectilinear embedding goes into one cube
  (`fst_eq_of_isRectilinear`) and increases in every coordinate (`lt_of_isRectilinear`);
  identities and composites are rectilinear (`isRectilinear_id`, `isRectilinear_comp`);
* the path of diagonal matrices of a rectilinear embedding exists and is determined by it
  (`exists_isRectPath`, `path_eq_of_isRectPath`); it starts at the identity
  (`path_zero_of_isRectPair`) and ends at the differential: on each cube the map is affine
  with linear part the end of the path (`sub_eq_path_one_of_isRectPair`).

## Framed embeddings

`FramedManifold.lin A` is `ℝ^n` with the constant framing in which a vector `v` has the
coordinates `A v`; for `A = 1` it is the standard framing.

* examples: rectilinearly embedded disjoint cubes in `ℝ^n` with the standard framing, with the
  paths of their diagonal matrices (`isFramedEmbedding_linMap`), among them one cube
  (`isFramedEmbedding_linMap_one`) and two disjoint cubes (`isFramedEmbedding_lower_upper`);
  the empty union of cubes in any framed manifold (`isFramedEmbedding_zero`); the arc of the
  angles in `(-1, 1)` of the circle framed by its unit tangent vector, with the constant paths
  (`isFramedEmbedding_circleArc`);
* value: for cubes embedded rectilinearly in `ℝ^n` with the constant framing `A`, the framed
  embeddings are the homotopies from the identity to `A` composed with the differential
  (`isFramedEmbedding_linMap_iff`);
* non-examples: two cubes with the same image (`not_isFramedEmbedding_fold`); a cube in `ℝ^n`
  with a constant framing of negative determinant, whatever the homotopy
  (`not_isFramedEmbedding_lin_of_det_neg`), such as the line with the reflected framing
  (`not_isFramedEmbedding_lin_neg_one`); the standard cube with the constant path at a matrix
  other than the identity (`not_isFramedEmbedding_const`); the open embedding `x ↦ x + x |x| / 4`
  of the interval in the line, which is once but not twice differentiable
  (`not_isFramedEmbedding_kink`, `exists_isOpenEmbedding_not_isFramedEmbedding`);
* properties: a framed embedding is an open embedding (`isOpenEmbedding_of_isFramedEmbedding`);
  it is smooth as a map to every `ℝ^r × ℝ^n` that it factors through, with differential read
  there, so that the choice of `r` does not matter (`contDiffOn_of_isFramedEmbedding`); the end
  of the paths is determined by the map (`path_one_eq_of_isFramedEmbedding`), and the
  differential is injective (`fderiv_injective_of_isFramedEmbedding`);
  the matrix at the end of each path has positive determinant
  (`det_pos_of_isFramedEmbedding`); a rectilinear embedding with its path, followed by a framed
  embedding, is a framed embedding, the paths being multiplied
  (`isFramedEmbedding_comp_isRectPair`).
-/

namespace FactorizationHomology

open Topology
open scoped ContDiff unitInterval

variable {n : ℕ}

/-! ### Rectilinear embeddings -/

/-- Rectilinear maps of `k` cubes to `l` cubes with disjoint images form a rectilinear
embedding. -/
theorem isRectilinear_rectMap {k l : ℕ} (c' : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap c' ρ)) : IsRectilinear (rectMap c' ρ) :=
  isRectilinear_of_injective h fun c => ⟨c' c, ρ c, fun _ => rfl⟩

/-- Every rectilinear map of the cube is a rectilinear embedding of one cube in one cube. -/
theorem isRectilinear_rectMap_one (ρ : RectMap n) :
    IsRectilinear (rectMap (fun _ : Fin 1 => (0 : Fin 1)) fun _ => ρ) :=
  isRectilinear_rectMap _ _ fun _ _ h =>
    Prod.ext (Subsingleton.elim _ _) (ρ.apply_injective (congrArg Prod.snd h))

theorem injective_rectMap_lower_upper :
    Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      ![(RectMap.lower : RectMap (n + 1)), RectMap.upper]) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  have h2 : (![(RectMap.lower : RectMap (n + 1)), RectMap.upper] c).apply y =
      (![(RectMap.lower : RectMap (n + 1)), RectMap.upper] c').apply y' := congrArg Prod.snd h
  have hl := RectMap.apply_lower_lt (n := n + 1)
  have hu := RectMap.apply_upper_pos (n := n + 1)
  fin_cases c <;> fin_cases c'
  · exact congrArg (Prod.mk _) (RectMap.lower.apply_injective h2)
  · have h3 := congrArg (fun z : Cube (n + 1) => z.1 0) h2
    exact absurd h3 (ne_of_lt ((hl y 0).trans (hu y' 0)))
  · have h3 := congrArg (fun z : Cube (n + 1) => z.1 0) h2
    exact absurd h3.symm (ne_of_lt ((hl y' 0).trans (hu y 0)))
  · exact congrArg (Prod.mk _) (RectMap.upper.apply_injective h2)

/-- The multiplication of little cubes: the two halves `(-1, 0)^(n+1)` and `(0, 1)^(n+1)` of
the diagonal of the cube of dimension `n + 1` are a rectilinear embedding of two cubes in one
cube. -/
theorem isRectilinear_lower_upper :
    IsRectilinear (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      ![(RectMap.lower : RectMap (n + 1)), RectMap.upper]) :=
  isRectilinear_rectMap _ _ injective_rectMap_lower_upper

/-- The fold map, which sends two cubes onto one cube by the identity, is not a rectilinear
embedding: the images of different cubes have to be disjoint. -/
theorem not_isRectilinear_fold :
    ¬ IsRectilinear (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      fun _ => (RectMap.one : RectMap n)) := fun h => by
  have := h.1.injective (a₁ := (0, Cube.const 0 (by norm_num)))
    (a₂ := (1, Cube.const 0 (by norm_num))) rfl
  exact absurd (show (0 : Fin 2) = 1 from congrArg Prod.fst this) (by decide)

/-- The reflection `x ↦ -x` of the cube of positive dimension is not a rectilinear embedding:
the scaling factors of a rectilinear embedding are positive. -/
theorem not_isRectilinear_negMap :
    ¬ IsRectilinear (negMap : C(Fin 1 × Cube (n + 1), Fin 1 × Cube (n + 1))) := fun h => by
  obtain ⟨c', a, b, ha, hj⟩ := h.2 0
  have key : ∀ y : Cube (n + 1), -y.1 0 = a 0 * y.1 0 + b 0 := fun y => (hj y).2 0
  have h0 := key (Cube.const 0 (by norm_num))
  have h1 := key (Cube.const (1 / 2) (by norm_num [abs_of_pos]))
  simp only [Cube.const_apply] at h0 h1
  linarith [ha 0]

/-- In dimension `0` the cube is a point, and two or more cubes have no rectilinear embedding
in one cube. -/
theorem not_isRectilinear_zero {k : ℕ} (j : C(Fin (k + 2) × Cube 0, Fin 1 × Cube 0)) :
    ¬ IsRectilinear j := fun h => by
  have hs : Subsingleton (Fin 1 × Cube 0) :=
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => i.elim0))⟩
  have := h.1.injective (a₁ := (0, Cube.const 0 (by norm_num)))
    (a₂ := (1, Cube.const 0 (by norm_num))) (Subsingleton.elim _ _)
  exact absurd (congrArg (fun p : Fin (k + 2) × Cube 0 => (p.1 : ℕ)) this) (by simp)

/-- The rectilinear embeddings of `k` cubes in `l` cubes through their coefficients: they are
the injective maps that on each cube are given, in one of the `l` cubes, by scaling factors
`aᵢ > 0` and translations `bᵢ` with `|bᵢ| + aᵢ ≤ 1`, the condition that the box
`∏ (bᵢ - aᵢ, bᵢ + aᵢ)` lies in the cube. -/
theorem isRectilinear_iff_exists_rectMap {k l : ℕ} (j : C(Fin k × Cube n, Fin l × Cube n)) :
    IsRectilinear j ↔ Function.Injective j ∧ ∀ c : Fin k, ∃ (c' : Fin l) (ρ : RectMap n),
      ∀ y : Cube n, j (c, y) = (c', ρ.apply y) :=
  ⟨fun h => ⟨h.1.injective, h.exists_rectMap⟩, fun h => isRectilinear_of_injective h.1 h.2⟩

/-- The rectilinear embeddings of the interval `(-1, 1)` in itself are the maps `x ↦ a x + b`
with `a > 0` and `|b| + a ≤ 1`. -/
theorem isRectilinear_interval_iff (j : C(Fin 1 × Cube 1, Fin 1 × Cube 1)) :
    IsRectilinear j ↔ ∃ a b : ℝ, 0 < a ∧ |b| + a ≤ 1 ∧
      ∀ y : Cube 1, (j (0, y)).2.1 0 = a * y.1 0 + b := by
  constructor
  · intro h
    obtain ⟨c', ρ, hρ⟩ := h.exists_rectMap 0
    exact ⟨ρ.scale 0, ρ.shift 0, ρ.scale_pos 0, (ρ.2 0).2, fun y =>
      congrArg (fun z : Fin 1 × Cube 1 => z.2.1 0) (hρ y)⟩
  · rintro ⟨a, b, ha, hab, hj⟩
    have key : ∀ c (y : Cube 1), j (c, y) = (0, (RectMap.homothety a b ha hab).apply y) :=
      fun c y => by
        obtain rfl : c = 0 := Subsingleton.elim _ _
        refine Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => ?_))
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact hj y
    refine isRectilinear_of_injective (fun p q hpq => ?_) fun c => ⟨0, _, key c⟩
    obtain ⟨c, y⟩ := p
    obtain ⟨c', y'⟩ := q
    rw [key, key] at hpq
    exact Prod.ext (Subsingleton.elim _ _)
      ((RectMap.homothety a b ha hab).apply_injective (congrArg Prod.snd hpq))

/-- In dimension `0`, where the cube is a point, the rectilinear embeddings of `k` cubes in `l`
cubes are the injective maps. -/
theorem isRectilinear_zero_iff {k l : ℕ} (j : C(Fin k × Cube 0, Fin l × Cube 0)) :
    IsRectilinear j ↔ Function.Injective j := by
  have hs : Subsingleton (Cube 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
  refine ⟨fun h => h.1.injective, fun h => isRectilinear_of_injective h fun c =>
    ⟨(j (c, Cube.const 0 (by norm_num))).1, RectMap.one, fun y => ?_⟩⟩
  exact Prod.ext (congrArg (fun z => (j (c, z)).1) (Subsingleton.elim _ _))
    (Subsingleton.elim _ _)

/-- A rectilinear embedding sends each cube into one cube. -/
theorem fst_eq_of_isRectilinear {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    (h : IsRectilinear j) (c : Fin k) (y y' : Cube n) : (j (c, y)).1 = (j (c, y')).1 := by
  obtain ⟨c', a, b, -, hj⟩ := h.2 c
  rw [(hj y).1, (hj y').1]

/-- A rectilinear embedding increases in every coordinate, on every cube. -/
theorem lt_of_isRectilinear {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    (h : IsRectilinear j) (c : Fin k) {y y' : Cube n} {i : Fin n} (hy : y.1 i < y'.1 i) :
    (j (c, y)).2.1 i < (j (c, y')).2.1 i := by
  obtain ⟨c', a, b, ha, hj⟩ := h.2 c
  rw [(hj y).2 i, (hj y').2 i]
  have := mul_lt_mul_of_pos_left hy (ha i)
  linarith

/-- The identity of `k` cubes is a rectilinear embedding. -/
theorem isRectilinear_id (k : ℕ) : IsRectilinear (ContinuousMap.id (Fin k × Cube n)) :=
  isRectilinear_of_injective Function.injective_id fun c =>
    ⟨c, RectMap.one, fun y => by simp [RectMap.apply_one]⟩

/-- The composite of two rectilinear embeddings is a rectilinear embedding. -/
theorem isRectilinear_comp {k l m : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {j' : C(Fin l × Cube n, Fin m × Cube n)} (h : IsRectilinear j) (h' : IsRectilinear j') :
    IsRectilinear (j'.comp j) := by
  refine isRectilinear_of_injective (h'.1.injective.comp h.1.injective) fun c => ?_
  obtain ⟨c', ρ, hρ⟩ := h.exists_rectMap c
  obtain ⟨c'', ρ', hρ'⟩ := h'.exists_rectMap c'
  refine ⟨c'', ρ'.comp ρ, fun y => ?_⟩
  change j' (j (c, y)) = _
  rw [hρ y, hρ' _, RectMap.apply_comp]

/-- Every rectilinear embedding has a path of diagonal matrices. -/
theorem exists_isRectPath {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    (h : IsRectilinear j) : ∃ γ, IsRectPath j γ := by
  choose c' ρ hρ using h.exists_rectMap
  refine ⟨rectPath ρ, fun c c'' ρ' hρ' y t => ?_⟩
  have : ρ c = ρ' := RectMap.eq_of_apply_eq fun x =>
    congrArg Prod.snd ((hρ c x).symm.trans (hρ' x))
  rw [← this]
  rfl

/-- The path of diagonal matrices of a rectilinear embedding is determined by the
embedding. -/
theorem path_eq_of_isRectPath {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ γ' : C((Fin k × Cube n) × I, GLn n)} (h : IsRectilinear j) (hγ : IsRectPath j γ)
    (hγ' : IsRectPath j γ') : γ = γ' := by
  refine ContinuousMap.ext fun p => ?_
  obtain ⟨⟨c, y⟩, t⟩ := p
  obtain ⟨c', ρ, hρ⟩ := h.exists_rectMap c
  rw [hγ c c' ρ hρ y t, hγ' c c' ρ hρ y t]

/-- Rectilinear maps of `k` cubes to `l` cubes with disjoint images, with the paths of their
diagonal matrices, form a rectilinear embedding with its path. -/
theorem isRectPair_rectMap {k l : ℕ} (c' : Fin k → Fin l) (ρ : Fin k → RectMap n)
    (h : Function.Injective (rectMap c' ρ)) : IsRectPair (rectMap c' ρ) (rectPath ρ) :=
  isRectPair_iff.2 ⟨h, fun c => ⟨c' c, ρ c, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩

/-- The path of matrices of a rectilinear embedding starts at the identity. -/
theorem path_zero_of_isRectPair {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ : C((Fin k × Cube n) × I, GLn n)} (h : IsRectPair j γ) (p : Fin k × Cube n) :
    γ (p, 0) = 1 := by
  obtain ⟨c, y⟩ := p
  obtain ⟨c', ρ, hρ⟩ := (isRectPair_iff.1 h).2 c
  rw [(hρ y).2 0]
  exact RectMap.twist_zero ρ

/-- The path of matrices of a rectilinear embedding ends at its differential: on each cube the
map is affine, and its linear part is the matrix at the end of the path. -/
theorem sub_eq_path_one_of_isRectPair {k l : ℕ} {j : C(Fin k × Cube n, Fin l × Cube n)}
    {γ : C((Fin k × Cube n) × I, GLn n)} (h : IsRectPair j γ) (c : Fin k) (y y' : Cube n) :
    (j (c, y')).2.1 - (j (c, y)).2.1 =
      (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (y'.1 - y.1) := by
  obtain ⟨c', ρ, hρ⟩ := (isRectPair_iff.1 h).2 c
  rw [(hρ y').1, (hρ y).1, (hρ y).2 1]
  refine funext fun i => ?_
  have h1 : (ρ.twist ((1 : I) : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (y'.1 - y.1) i =
      ρ.scale i * (y'.1 - y.1) i := RectMap.twist_apply_one ρ _ i
  rw [h1]
  simp only [Pi.sub_apply, RectMap.apply_coe]
  ring

/-! ### Framed embeddings -/

/-- The framed embeddings of rectilinearly embedded cubes in `ℝ^n` with the constant framing
`A`: the map has to be injective, and the paths of matrices have to lead from the identity to
`A` composed with the differential of the rectilinear embedding. -/
theorem isFramedEmbedding_linMap_iff {A : GLn n} {k : ℕ}
    (ρ : Fin k → RectMap n) (γ : C((Fin k × Cube n) × I, GLn n)) :
    IsFramedEmbedding (FramedManifold.lin A) (linMap A ρ) γ ↔
      Function.Injective (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ) ∧
        (∀ p, γ (p, 0) = 1) ∧ ∀ (c : Fin k) (y : Cube n) (v : Fin n → ℝ),
          (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
            (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (RectMap.diagCLM (ρ c).scale v) := by
  constructor
  · rintro ⟨hi, h0, h⟩
    refine ⟨hi.injective, h0, fun c y v => ?_⟩
    obtain ⟨r, f, hf, hG⟩ := h c
    exact eq_of_mem_lin hf (ρ c) (fun x => (hG x).1) y ((hG y).2 v)
  · rintro ⟨hi, h0, h⟩
    exact ⟨(isOpenEmbedding_linMap_iff _ ρ).2 hi, h0, fun c => linMap_chart _ ρ γ c (h c)⟩

/-- Rectilinearly embedded cubes in `ℝ^n` with the standard framing, with disjoint images and
the paths of their diagonal matrices, are a framed embedding. -/
theorem isFramedEmbedding_linMap {k : ℕ} (ρ : Fin k → RectMap n)
    (h : Function.Injective (linMap 1 ρ)) :
    IsFramedEmbedding (FramedManifold.lin 1) (linMap 1 ρ) (rectPath ρ) :=
  (isFramedEmbedding_linMap_iff ρ _).2
    ⟨h, rectPath_zero ρ, fun c y v => rectPath_one_apply ρ (c, y) v⟩

/-- A rectilinearly embedded cube in `ℝ^n` with the standard framing, with the path of its
diagonal matrices, is a framed embedding. -/
theorem isFramedEmbedding_linMap_one (ρ : Fin 1 → RectMap n) :
    IsFramedEmbedding (FramedManifold.lin 1) (linMap 1 ρ) (rectPath ρ) :=
  isFramedEmbedding_linMap ρ (injective_linMap 1 ρ)

/-- The two disjoint cubes `(-1, 0)^(n+1)` and `(0, 1)^(n+1)` in `ℝ^(n+1)` with the standard
framing are a framed embedding of two cubes. -/
theorem isFramedEmbedding_lower_upper :
    IsFramedEmbedding (FramedManifold.lin 1)
      (linMap 1 ![(RectMap.lower : RectMap (n + 1)), RectMap.upper])
      (rectPath ![(RectMap.lower : RectMap (n + 1)), RectMap.upper]) := by
  refine isFramedEmbedding_linMap _ fun p q h => ?_
  refine injective_rectMap_lower_upper (Prod.ext (Subsingleton.elim _ _) (Subtype.ext ?_))
  exact congrArg (fun z : (FrGraph.lin (1 : (Fin (n + 1) → ℝ) →L[ℝ] _)).support => z.1.2) h

/-- The arc of the angles between `-1` and `1` is a framed embedding of the interval in the
circle framed by its unit tangent vector, with the constant paths at the identity. -/
theorem isFramedEmbedding_circleArc :
    IsFramedEmbedding FramedManifold.circle circleArc 1 :=
  ⟨isOpenEmbedding_circleArc, fun _ => rfl, fun c =>
    ⟨1, circleArcChart, contDiff_circleArcChart.contDiffOn, fun y => by
      obtain rfl : c = 0 := Subsingleton.elim _ _
      exact ⟨rfl, circleArc_chart y⟩⟩⟩

/-- The empty union of cubes has a framed embedding in every framed manifold. -/
theorem isFramedEmbedding_zero (M : FramedManifold n) (j : C(Fin 0 × Cube n, M.support))
    (γ : C((Fin 0 × Cube n) × I, GLn n)) : IsFramedEmbedding M j γ :=
  ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap j.continuous (fun p => p.1.elim0)
    (isOpenMap_prod_of_discrete_left.2 fun c => c.elim0),
    fun p => p.1.elim0, fun c => c.elim0⟩

/-- Two cubes with the same image in `ℝ^n` are not a framed embedding. -/
theorem not_isFramedEmbedding_fold (ρ : RectMap n) (γ : C((Fin 2 × Cube n) × I, GLn n)) :
    ¬ IsFramedEmbedding (FramedManifold.lin 1) (linMap 1 fun _ : Fin 2 => ρ) γ := fun h =>
  not_injective_linMap_const 1 ρ h.1.injective

/-- The matrix at the end of each path of a framed embedding has positive determinant: the
framing pulled back along the embedding is homotopic to the standard framing of the cubes. -/
theorem det_pos_of_isFramedEmbedding {k : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, M.support)} {γ : C((Fin k × Cube n) × I, GLn n)}
    (h : IsFramedEmbedding M j γ) (p : Fin k × Cube n) :
    0 < (γ (p, 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det :=
  det_pos_of_path (u := fun t => γ (p, t))
    (γ.continuous.comp (continuous_const.prodMk continuous_id)) (h.2.1 p) 1

/-- A cube that is rectilinearly embedded in `ℝ^n` with a constant framing `A` of negative
determinant is not a framed embedding, whatever the paths of matrices: no path of invertible
matrices leads from the identity to `A` composed with the differential. -/
theorem not_isFramedEmbedding_lin_of_det_neg {A : GLn n}
    (hA : (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det < 0) {k : ℕ} (ρ : Fin (k + 1) → RectMap n)
    (γ : C((Fin (k + 1) × Cube n) × I, GLn n)) :
    ¬ IsFramedEmbedding (FramedManifold.lin A) (linMap A ρ) γ := fun h => by
  obtain ⟨-, h0, h1⟩ := (isFramedEmbedding_linMap_iff ρ γ).1 h
  let y : Cube n := Cube.const 0 (by norm_num)
  let u : I → GLn n := fun t => γ ((0, y), t) * ((ρ 0).twist t)⁻¹
  have hu : Continuous u :=
    (γ.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (RectMap.continuous_twist.comp (continuous_const.prodMk continuous_subtype_val)).inv
  have hu0 : u 0 = 1 := by
    change γ ((0, y), 0) * ((ρ 0).twist 0)⁻¹ = 1
    rw [h0, RectMap.twist_zero, inv_one, mul_one]
  have hu1 : u 1 = A := by
    refine Units.ext (ContinuousLinearMap.ext fun v => funext fun i => ?_)
    have h2 := h1 0 y ((((ρ 0).twist 1)⁻¹ : GLn n).1 v)
    have h3 : RectMap.diagCLM (ρ 0).scale ((((ρ 0).twist 1)⁻¹ : GLn n).1 v) = v := by
      have h4 : (((ρ 0).twist 1 : GLn n).1) ((((ρ 0).twist 1)⁻¹ : GLn n).1 v) = v := by
        have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L v)
          ((ρ 0).twist 1).mul_inv
        exact this
      refine Eq.trans (funext fun i => ?_) h4
      exact (RectMap.diagCLM_apply _ _ i).trans (RectMap.twist_apply_one (ρ 0) _ i).symm
    rw [h3] at h2
    exact congrFun h2 i
  have := det_pos_of_path hu hu0 1
  rw [hu1] at this
  exact lt_asymm this hA

/-- The line with the reflected framing: the identity of the interval is not a framed
embedding in it, whatever the path of matrices. -/
theorem not_isFramedEmbedding_lin_neg_one (γ : C((Fin 1 × Cube 1) × I, GLn 1)) :
    ¬ IsFramedEmbedding (FramedManifold.lin (-1))
      (linMap (-1) fun _ : Fin 1 => (RectMap.one : RectMap 1)) γ := by
  refine not_isFramedEmbedding_lin_of_det_neg ?_ _ γ
  have h : ((-1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) =
      (-1 : ℝ) • LinearMap.id := by
    ext
    simp
  rw [Units.val_neg, Units.val_one, ContinuousLinearMap.det, h, LinearMap.det_smul]
  simp

/-- The cube rescaled by `1 / 2` in `ℝ^(n+1)` with the standard framing is not a framed
embedding with the constant paths at the identity: the paths have to end at the
differential. -/
theorem not_isFramedEmbedding_const :
    ¬ IsFramedEmbedding (FramedManifold.lin 1)
      (linMap 1 fun _ : Fin 1 => (RectMap.half : RectMap (n + 1))) 1 := fun h => by
  obtain ⟨-, -, h1⟩ := (isFramedEmbedding_linMap_iff _ _).1 h
  have h2 := congrFun (h1 0 (Cube.const 0 (by norm_num)) fun _ => 1) 0
  have h3 : (1 : ℝ) = 1 / 2 * 1 := h2
  norm_num at h3

/-- An embedding of the interval in the line that is once but not twice differentiable, such as
`x ↦ x + x |x| / 4`, is not a framed embedding, whatever the path of matrices. -/
theorem not_isFramedEmbedding_kink (j : C(Fin 1 × Cube 1, (FramedManifold.lin 1).support))
    (hj : ∀ y : Cube 1, (j (0, y)).1.2 0 = y.1 0 + y.1 0 * |y.1 0| / 4)
    (γ : C((Fin 1 × Cube 1) × I, GLn 1)) :
    ¬ IsFramedEmbedding (FramedManifold.lin 1) j γ := fun h => by
  obtain ⟨r, f, hf, hG⟩ := h.2.2 0
  let l : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)
  let g : ℝ → ℝ := fun t => 4 * (l (f fun _ => t) - t)
  have hmem : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (fun _ : Fin 1 => t) ∈ Cube 1 := fun t ht _ =>
    abs_lt.2 ⟨ht.1, ht.2⟩
  have hg : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, g t = t * |t| := fun t ht => by
    have h1 : (j (0, ⟨_, hmem t ht⟩)).1.2 = (f fun _ => t).2 :=
      congrArg Prod.snd (hG ⟨_, hmem t ht⟩).1
    have h2 : l (f fun _ => t) = t + t * |t| / 4 := (congrFun h1 0).symm.trans (hj _)
    simp only [g, h2]
    ring
  have hsm : ContDiffOn ℝ 2 g (Set.Ioo (-1) 1) :=
    contDiffOn_const.mul (((l.contDiff.comp_contDiffOn
      ((hf.of_le (by decide)).comp (contDiff_pi.2 fun _ => contDiff_id).contDiffOn
        hmem))).sub contDiffOn_id)
  have hs : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have h1 : ContDiffOn ℝ 1 (deriv g) (Set.Ioo (-1) 1) :=
    hsm.deriv_of_isOpen hs (by norm_num)
  have h2 : Set.EqOn (deriv g) (fun t => 2 * |t|) (Set.Ioo (-1) 1) := fun t ht =>
    ((hasDerivAt_mul_abs_self t).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds ht) hg)).deriv
  have h0 : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := hs.mem_nhds (by norm_num)
  have h3 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t|) 0 :=
    ((h1.differentiableOn one_ne_zero).differentiableAt h0).congr_of_eventuallyEq
      (Filter.eventually_of_mem h0 fun t ht => (h2 ht).symm)
  have h4 := h3.const_mul (1 / 2 : ℝ)
  exact not_differentiableAt_abs_zero (h4.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by ring))

/-- The map `x ↦ x + x |x| / 4` is an open embedding of the interval in the line, and with no
family of paths a framed embedding. -/
theorem exists_isOpenEmbedding_not_isFramedEmbedding :
    ∃ j : C(Fin 1 × Cube 1, (FramedManifold.lin 1).support), IsOpenEmbedding j ∧
      ∀ γ, ¬ IsFramedEmbedding (FramedManifold.lin 1) j γ := by
  let g : ℝ → ℝ := fun x => x + x * |x| / 4
  have hc : Continuous g := by fun_prop
  have hm : StrictMono g := by
    intro a b hab
    have h : a * |a| ≤ b * |b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp only [abs_of_nonneg, abs_of_nonpos, ha, hb] <;> nlinarith
    simp only [g]
    linarith
  have hs : Function.Surjective g := fun y =>
    intermediate_value_univ (-|y|) |y| hc ⟨by
      have := mul_nonneg (abs_nonneg y) (abs_nonneg y)
      simp only [g, abs_neg, abs_abs, neg_mul]
      linarith [neg_abs_le y], by
      have := mul_nonneg (abs_nonneg y) (abs_nonneg y)
      simp only [g, abs_abs]
      linarith [le_abs_self y]⟩
  let e : (Fin 1 → ℝ) ≃ₜ (Fin 1 → ℝ) := (Homeomorph.funUnique (Fin 1) ℝ).trans
    ((hm.orderIsoOfSurjective g hs).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ).symm)
  let i : Fin 1 × Cube 1 ≃ₜ Cube 1 := Homeomorph.uniqueProd (Fin 1) (Cube 1)
  have hj := ((FrGraph.linHomeomorph (1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ))).isOpenEmbedding.comp
    (e.isOpenEmbedding.comp (RectMap.isOpen_cube 1).isOpenEmbedding_subtypeVal)).comp
      i.isOpenEmbedding
  exact ⟨⟨_, hj.continuous⟩, hj, fun γ =>
    not_isFramedEmbedding_kink _ (fun _ => rfl) γ⟩

/-- A framed embedding of cubes is an open embedding in the manifold. -/
theorem isOpenEmbedding_of_isFramedEmbedding {k : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, M.support)} {γ : C((Fin k × Cube n) × I, GLn n)}
    (h : IsFramedEmbedding M j γ) : IsOpenEmbedding j :=
  h.1

/-- A framed embedding is smooth as a map to every `ℝ^r × ℝ^n` that it factors through, and the
coordinates of the image of a vector under its differential there are given by the end of the
path. -/
theorem contDiffOn_of_isFramedEmbedding {k : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, M.support)} {γ : C((Fin k × Cube n) × I, GLn n)}
    (h : IsFramedEmbedding M j γ) (c : Fin k) {r : ℕ}
    {g : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    (hg : ∀ y : Cube n, (j (c, y) : Inf n) = toInf r n (g y)) :
    ContDiffOn ℝ ∞ g (Cube n) ∧ ∀ (y : Cube n) (v : Fin n → ℝ),
      ((j (c, y) : Inf n), toInf r n (fderiv ℝ g y v),
        (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) ∈ M.graph := by
  obtain ⟨s, f, hf, hG⟩ := h.2.2 c
  let L : (Fin s → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin r =>
      if hi : (i : ℕ) < s then
        (ContinuousLinearMap.proj (⟨i, hi⟩ : Fin s)).comp (ContinuousLinearMap.fst ℝ _ _)
      else 0).prod (ContinuousLinearMap.snd ℝ _ _)
  have heq : ∀ x : Cube n, toInf r n (g x) = toInf s n (f x) := fun x =>
    (hg x).symm.trans (hG x).1
  have hgL : ∀ x ∈ Cube n, g x = L (f x) := fun x hx => by
    refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd (heq ⟨x, hx⟩) :)
    have h1 := congrFun (congrArg Prod.fst (heq ⟨x, hx⟩)) i
    by_cases hi : (i : ℕ) < s <;> simpa [toInf, HigherBord.extendZero, L, hi] using h1
  refine ⟨(L.contDiff.comp_contDiffOn hf).congr hgL, fun y v => ?_⟩
  have hn : Cube n ∈ 𝓝 y.1 := (RectMap.isOpen_cube n).mem_nhds y.2
  have hd : DifferentiableAt ℝ f y.1 := (hf.differentiableOn (by simp)).differentiableAt hn
  have hgd : HasFDerivAt g (L.comp (fderiv ℝ f y.1)) y.1 :=
    (L.hasFDerivAt.comp y.1 hd.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem hn hgL)
  have hkey : toInf r n (fderiv ℝ g y v) = toInf s n (fderiv ℝ f y v) := by
    rw [hgd.fderiv]
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i < r <;> by_cases hi' : i < s <;>
      simp [toInf, HigherBord.extendZero, L, hi, hi']
    have hfi : HasFDerivAt (fun x => (f x).1 ⟨i, hi'⟩)
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) ⟨i, hi'⟩).comp
          (ContinuousLinearMap.fst ℝ _ (Fin n → ℝ))).comp (fderiv ℝ f y.1)) y.1 :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) ⟨i, hi'⟩).comp
        (ContinuousLinearMap.fst ℝ _ (Fin n → ℝ))).hasFDerivAt.comp y.1 hd.hasFDerivAt
    have h0 : HasFDerivAt (fun x => (f x).1 ⟨i, hi'⟩) (0 : (Fin n → ℝ) →L[ℝ] ℝ) y.1 := by
      refine (hasFDerivAt_const (0 : ℝ) y.1).congr_of_eventuallyEq
        (Filter.eventually_of_mem hn fun x hx => ?_)
      have h1 := congrFun (congrArg Prod.fst (heq ⟨x, hx⟩)) i
      simpa [toInf, HigherBord.extendZero, hi, hi'] using h1.symm
    exact (congrArg (fun T : (Fin n → ℝ) →L[ℝ] ℝ => T v) (hfi.unique h0)).symm
  rw [hkey]
  exact (hG y).2 v

/-- The end of the paths of a framed embedding is determined by the map: it is the pulled back
framing. -/
theorem path_one_eq_of_isFramedEmbedding {k : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, M.support)} {γ γ' : C((Fin k × Cube n) × I, GLn n)}
    (h : IsFramedEmbedding M j γ) (h' : IsFramedEmbedding M j γ') (p : Fin k × Cube n) :
    γ (p, 1) = γ' (p, 1) := by
  obtain ⟨r, f, -, hG⟩ := h'.2.2 p.1
  refine Units.ext (ContinuousLinearMap.ext fun v => ?_)
  exact M.coord_eq_of_mem ((contDiffOn_of_isFramedEmbedding h p.1 fun y => (hG y).1).2 p.2 v)
    ((hG p.2).2 v)

/-- The differential of a framed embedding is injective. -/
theorem fderiv_injective_of_isFramedEmbedding {k : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, M.support)} {γ : C((Fin k × Cube n) × I, GLn n)}
    (h : IsFramedEmbedding M j γ) (c : Fin k) {r : ℕ}
    {g : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    (hg : ∀ y : Cube n, (j (c, y) : Inf n) = toInf r n (g y)) (y : Cube n) :
    Function.Injective (fderiv ℝ g y) := fun v w hvw => by
  have hv := (contDiffOn_of_isFramedEmbedding h c hg).2 y v
  have hw := (contDiffOn_of_isFramedEmbedding h c hg).2 y w
  rw [hvw] at hv
  exact (ContinuousLinearEquiv.ofUnit (γ ((c, y), 1))).injective (M.coord_eq_of_mem hv hw)

/-- A rectilinear embedding with its path, followed by a framed embedding, is a framed
embedding, the paths being multiplied. -/
theorem isFramedEmbedding_comp_isRectPair {k l : ℕ} {M : FramedManifold n}
    {j : C(Fin k × Cube n, Fin l × Cube n)} {γ : C((Fin k × Cube n) × I, GLn n)}
    {j' : C(Fin l × Cube n, M.support)} {γ' : C((Fin l × Cube n) × I, GLn n)}
    (h : IsRectPair j γ) (h' : IsFramedEmbedding M j' γ') :
    IsFramedEmbedding M (j'.comp j) ((γ'.comp (j.prodMap (ContinuousMap.id I))) * γ) :=
  isEmb1_inl_inr_iff.1 (h.isEmb1.comp (isEmb1_inl_inr_iff.2 h'))

end FactorizationHomology
