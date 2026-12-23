import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.OneForms

/-!
# Products of closed one-forms

If the values of any two cocycles on a simplicial set are proportional on each simplex, then every
product of two closed one-forms is exact. If there are two triangles with exchanged faces on which
two cocycles take the values of the two triangles of a square, then the product of their forms is
not exact.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.PolynomialForm Opposite Simplicial

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {K : Type u} [CommRing K] {S : SSet.{u}}

/-! ### Values at simplices -/

/-- The evaluation of functions on the simplices of a simplicial set at a simplex. -/
def evalAt {a : SimplexCategory} (s : S.obj (op a)) : ((functions K).obj (op S)).obj a →+* K :=
  Pi.evalRingHom (fun _ : S.obj (op a) => K) s

/-- The value of a form on a simplicial set at a simplex. -/
def valueAt (x : families ((functions K).obj (op S))) {a : SimplexCategory} (s : S.obj (op a)) :
    PolynomialForm K a.len :=
  mapCoeff (evalAt s) (x.1 a)

/-- The value at a simplex restricts to the value at a face. -/
theorem pullback_valueAt (x : families ((functions K).obj (op S))) {a b : SimplexCategory}
    (θ : a ⟶ b) (s : S.obj (op b)) :
    pullback θ.toOrderHom (valueAt x s) = valueAt x (S.map θ.op s) := by
  rw [valueAt, ← mapCoeff_pullback, families_compatible x θ, ← mapCoeff_comp]
  rfl

/-- The value of the form of a cocycle at a simplex. -/
theorem valueAt_oneForm (u : S ⟶ vertexFunctions K) {a : SimplexCategory} (s : S.obj (op a)) :
    valueAt (oneForm u) s = d (affineFunction (u.app (op a) s).1) :=
  (mapCoeff_d _ _).trans (congrArg d (mapCoeff_affineFunction _ _))

/-! ### Exact products -/

variable (K S) in
/-- The values of any two cocycles on `S` are proportional on each simplex. -/
def HasProportionalCocycles : Prop :=
  ∀ (u v : S ⟶ vertexFunctions K) (a : SimplexCategory) (s : S.obj (op a)) (i j : Fin (a.len + 1)),
    (u.app (op a) s).1 i * (v.app (op a) s).1 j = (u.app (op a) s).1 j * (v.app (op a) s).1 i

/-- In a dg algebra, two closed elements of degree `-1` whose product is zero up to boundaries have
a product that is a boundary. -/
theorem exists_d_eq_mul {R : Type u} [CommRing R] (A : DGAlgCat.{u} R) {x y g h : A.carrier}
    (hx : x ∈ A.deg (-1)) (hy : y ∈ A.deg (-1)) (hg : g ∈ A.deg 0) (hh : h ∈ A.deg 0)
    (hdx : A.d x = 0) (hdy : A.d y = 0) (hxy : x * y = 0) :
    ∃ z ∈ A.deg (-1), A.d z = (x + A.d g) * (y + A.d h) := by
  have h₁ := A.d_mul (y + A.d h) hg
  have h₂ := A.d_mul h hx
  rw [map_add, hdy, A.d_d, add_zero, mul_zero, smul_zero, add_zero] at h₁
  rw [hdx, zero_mul, zero_add, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul] at h₂
  refine ⟨g * (y + A.d h) - x * h, sub_mem ?_ ?_, ?_⟩
  · simpa using SetLike.GradedMul.mul_mem hg (add_mem hy (A.d_mem hh))
  · simpa using SetLike.GradedMul.mul_mem hx hh
  · rw [map_sub, h₁, h₂, add_mul, mul_add x, hxy, zero_add, sub_neg_eq_add, add_comm]

variable [Algebra ℚ K]

/-- If the values of any two cocycles are proportional on each simplex, then every product of two
closed one-forms is exact. -/
theorem HasProportionalCocycles.exists_d_eq_mul (h : HasProportionalCocycles K S)
    {x y : (cosimplicialForms.obj ((functions K).obj (op S))).obj.carrier}
    (hx : x ∈ (cosimplicialForms.obj ((functions K).obj (op S))).obj.deg (-1))
    (hy : y ∈ (cosimplicialForms.obj ((functions K).obj (op S))).obj.deg (-1))
    (hdx : (cosimplicialForms.obj ((functions K).obj (op S))).obj.d x = 0)
    (hdy : (cosimplicialForms.obj ((functions K).obj (op S))).obj.d y = 0) :
    ∃ z ∈ (cosimplicialForms.obj ((functions K).obj (op S))).obj.deg (-1),
      (cosimplicialForms.obj ((functions K).obj (op S))).obj.d z = x * y := by
  obtain ⟨u, g, hg, eu⟩ := exists_eq_oneForm_add x hx (congrArg Subtype.val hdx)
  obtain ⟨v, k, hk, ev⟩ := exists_eq_oneForm_add y hy (congrArg Subtype.val hdy)
  obtain ⟨z, hz, e⟩ := PolynomialForms.exists_d_eq_mul
    (cosimplicialForms.obj ((functions K).obj (op S))).obj
    (oneForm_mem_familyDeg u) (oneForm_mem_familyDeg v) hg hk (Subtype.ext (allD_oneForm u))
    (Subtype.ext (allD_oneForm v)) (oneForm_mul_eq_zero u v (h u v))
  exact ⟨z, hz, e.trans (congrArg₂ (· * ·) (Subtype.ext eu.symm) (Subtype.ext ev.symm))⟩

/-! ### Products that are not exact -/

/-- The integral over the interval of an affine function times the differential of an affine
function. -/
theorem two_mul_intervalIntegral (c c' : Fin 2 → K) :
    2 * intervalIntegral (affineFunction (m := 1) c * d (affineFunction c')) =
      (c 0 + c 1) * (c' 1 - c' 0) := by
  let t : PolynomialForm K 1 := algebraMap (MvPolynomial (Fin 1) K) _ (.X 0)
  have ht (c : Fin 2 → K) : affineFunction (m := 1) c = algebraMap K _ (c 0) + (c 1 - c 0) • t := by
    have h₀ : (vertexCoordinate 0 : MvPolynomial (Fin 1) K) = 1 - .X 0 := by simp [vertexCoordinate]
    have h₁ : (vertexCoordinate 1 : MvPolynomial (Fin 1) K) = .X 0 := vertexCoordinate_succ 0
    rw [Algebra.algebraMap_eq_smul_one, affineFunction, Fin.sum_univ_two, h₀, h₁, map_sub, map_one,
      smul_sub, sub_smul, sub_add_eq_add_sub, add_sub_assoc]
  have hv (j : Fin 2) : vertexValue j t = if j = 1 then 1 else 0 := by
    refine (vertexValue_vertexCoordinate j 1).trans ?_
    simp only [eq_comm]
  have h₁ : intervalIntegral (d t) = 1 := by
    rw [intervalIntegral_d, hv, hv]
    simp
  have h₂ : 2 * intervalIntegral (t * d t) = 1 := by
    have e : d (t * t) = t * d t + t * d t := by
      rw [d_mul, AlgHom.commutes, ← Algebra.commutes]
    have e' := congrArg intervalIntegral e
    rw [intervalIntegral_d, map_mul, map_mul, hv, hv, map_add, ← two_mul (intervalIntegral _)] at e'
    simpa using e'.symm
  rw [ht, ht, map_add, d_algebraMap', zero_add, map_smul, mul_smul_comm, add_mul, smul_mul_assoc,
    ← Algebra.smul_def, map_smul, map_add, map_smul, map_smul, h₁, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  linear_combination (c' 1 - c' 0) * (c 1 - c 0) * h₂

/-- The integral of a closed form over the boundary of the triangle vanishes. -/
theorem sum_intervalIntegral_eq_zero {x : PolynomialForm K 2} (hx : d x = 0) :
    intervalIntegral (pullback ![1, 2] x) - intervalIntegral (pullback ![0, 2] x) +
      intervalIntegral (pullback ![0, 1] x) = 0 := by
  obtain ⟨r, y, -, -, rfl⟩ := exists_constant_add_boundary 0 ⊤ (fun _ _ => Submodule.mem_top)
    (fun _ _ => Submodule.mem_top) (x := x) Submodule.mem_top hx
  have h (θ : Fin 2 → Fin 3) : intervalIntegral (pullback (m := 2) (n := 1) θ
      (algebraMap K _ r + d y)) = vertexValue (θ 1) y - vertexValue (θ 0) y := by
    rw [map_add, map_add, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 1) K), intervalIntegral_algebraMap,
      zero_add, pullback_d, intervalIntegral_d, vertexValue_pullback, vertexValue_pullback]
  rw [h, h, h]
  simp

/-- Stokes' theorem on the triangle, for a form whose differential is the product of the
differentials of two affine functions. -/
theorem two_mul_sum_intervalIntegral {x : PolynomialForm K 2} {c c' : Fin 3 → K}
    (hx : d x = d (affineFunction c) * d (affineFunction c')) :
    2 * (intervalIntegral (pullback ![1, 2] x) - intervalIntegral (pullback ![0, 2] x) +
      intervalIntegral (pullback ![0, 1] x)) =
        (c 1 - c 0) * (c' 2 - c' 0) - (c 2 - c 0) * (c' 1 - c' 0) := by
  have h := sum_intervalIntegral_eq_zero (x := x - affineFunction c * d (affineFunction c')) (by
    rw [map_sub, hx, d_mul, d_d, mul_zero, add_zero, sub_self])
  have e (θ : Fin 2 → Fin 3) : 2 * intervalIntegral (pullback (m := 2) (n := 1) θ
      (affineFunction c * d (affineFunction c'))) =
        (c (θ 0) + c (θ 1)) * (c' (θ 1) - c' (θ 0)) := by
    rw [map_mul, pullback_d, pullback_affineFunction, pullback_affineFunction]
    exact two_mul_intervalIntegral _ _
  have e₀ := e ![1, 2]
  have e₁ := e ![0, 2]
  have e₂ := e ![0, 1]
  simp only [map_sub, Matrix.cons_val_zero, Matrix.cons_val_one] at h e₀ e₁ e₂
  linear_combination 2 * h + e₀ - e₁ + e₂

/-- If the product of the forms of two cocycles is exact, then it has the same integral over any two
triangles with exchanged faces. -/
theorem sub_eq_sub_of_d_eq {u v : S ⟶ vertexFunctions K}
    {z : families ((functions K).obj (op S))}
    (hz : allD ((functions K).obj (op S)) z.1 = (oneForm u * oneForm v).1) {s t : S _⦋2⦌}
    (h₀ : S.δ 0 s = S.δ 2 t) (h₁ : S.δ 1 s = S.δ 1 t) (h₂ : S.δ 2 s = S.δ 0 t) :
    (u.app _ s).1 1 * (v.app _ s).1 2 - (u.app _ s).1 2 * (v.app _ s).1 1 =
      (u.app _ t).1 1 * (v.app _ t).1 2 - (u.app _ t).1 2 * (v.app _ t).1 1 := by
  have h (s : S _⦋2⦌) : 2 * (intervalIntegral (valueAt z (S.δ 0 s)) -
      intervalIntegral (valueAt z (S.δ 1 s)) + intervalIntegral (valueAt z (S.δ 2 s))) =
        (u.app _ s).1 1 * (v.app _ s).1 2 - (u.app _ s).1 2 * (v.app _ s).1 1 := by
    have e := two_mul_sum_intervalIntegral (x := valueAt z s) (c := (u.app _ s).1)
      (c' := (v.app _ s).1) (by
        rw [← valueAt_oneForm, ← valueAt_oneForm, valueAt, ← mapCoeff_d]
        exact (congrArg (fun w => mapCoeff (evalAt s) (w ⦋2⦌)) hz).trans (map_mul _ _ _))
    have face (i : Fin 3) (θ : Fin 2 → Fin 3) (hθ : (SimplexCategory.δ i).toOrderHom = θ) :
        valueAt z (S.δ i s) = pullback θ (valueAt z s) := by
      rw [← hθ]
      exact (pullback_valueAt z (SimplexCategory.δ i) s).symm
    rw [face 0 ![1, 2] (by ext j; fin_cases j <;> rfl),
      face 1 ![0, 2] (by ext j; fin_cases j <;> rfl),
      face 2 ![0, 1] (by ext j; fin_cases j <;> rfl)]
    refine e.trans ?_
    rw [(u.app _ s).2, (v.app _ s).2, sub_zero, sub_zero, sub_zero, sub_zero]
  rw [← h, ← h, h₀, h₁, h₂]
  ring

end ComplementaryLemmas.PolynomialForms
