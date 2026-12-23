/-
Sobolev functions on the circle with values in a finite-dimensional space.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Calculus
import Canon.Lemmas.Analysis.SobolevCircle.Tuple
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Vector-valued Sobolev functions

For a finite-dimensional real space `V` the functions of class `H^s` with values in `V` are the
tuples of their coordinates in a fixed basis.  Linear and bilinear maps of the values act on them,
as do smooth maps for `s > 1/2`, and differentiation obeys the Leibniz and chain rules.

## Main definitions

* `SobolevCircle.Vec V s`: the functions, `SobolevCircle.Vec.vals` their values.
* `SobolevCircle.Vec.map`, `SobolevCircle.Vec.bilin`: linear and bilinear maps of the values.
* `SobolevCircle.Vec.compMap`: smooth maps of the values.

## Main results

* `SobolevCircle.Vec.deriv_bilin`, `SobolevCircle.Vec.deriv_compMap`: Leibniz and chain rule.
-/

open Filter Function Topology Module
open scoped ContDiff

noncomputable section

namespace SobolevCircle

variable {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (V) in
/-- The functions of class `H^s` on the circle with values in `V`, by coordinates. -/
abbrev Vec (s : ℝ) : Type := Fin (finrank ℝ V) → Space s

namespace Vec

variable {r s t : ℝ}

variable (V) in
/-- The coordinates of the values. -/
def coordEquiv [FiniteDimensional ℝ V] : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) :=
  (finBasis ℝ V).equivFun.toContinuousLinearEquiv

/-- The inclusion in a lower order. -/
def incl (h : t ≤ s) : Vec V s →L[ℝ] Vec V t :=
  ContinuousLinearMap.pi fun i => (Space.incl h).comp (ContinuousLinearMap.proj i)

/-- The components of an inclusion. -/
@[simp] theorem incl_apply (h : t ≤ s) (a : Vec V s) (i : Fin (finrank ℝ V)) :
    incl h a i = Space.incl h (a i) := rfl

/-- Keeping the coefficients of degree at most `N`. -/
def truncate (N : ℕ) : Vec V s →L[ℝ] Vec V t :=
  ContinuousLinearMap.pi fun i => (Space.truncate N).comp (ContinuousLinearMap.proj i)

/-- A truncation in a lower order. -/
theorem incl_truncate (h : t ≤ r) (N : ℕ) (a : Vec V s) :
    incl h (truncate N a : Vec V r) = truncate N a :=
  funext fun i => Space.incl_truncate h N (a i)

/-- Functions with finitely many coefficients are dense. -/
theorem tendsto_truncate (a : Vec V s) :
    Tendsto (fun N => (truncate N a : Vec V s)) atTop (𝓝 a) :=
  tendsto_pi_nhds.2 fun i => Space.tendsto_truncate (a i)

/-- Continuous maps that agree on functions of a higher order agree. -/
theorem eq_of_forall_incl {X : Type*} [TopologicalSpace X] [T2Space X] {F G : Vec V t → X}
    (hF : Continuous F) (hG : Continuous G) (h : t ≤ r)
    (heq : ∀ a : Vec V r, F (incl h a) = G (incl h a)) : F = G :=
  funext fun a => tendsto_nhds_unique ((hF.tendsto a).comp (tendsto_truncate a))
    (((hG.tendsto a).comp (tendsto_truncate a)).congr fun N => by
      simp only [Function.comp_apply]
      rw [← incl_truncate h N a, heq])

/-- An inclusion in a higher order determines the function. -/
theorem incl_injective (h : t ≤ s) : Injective (incl (V := V) h) := fun a b hab => funext fun i =>
  Space.coeff_injective (funext fun n => by
    simpa using congrArg (fun c : Space t => Space.coeff c n) (congrFun hab i))

/-- An inclusion of an inclusion. -/
@[simp] theorem incl_incl (h : t ≤ r) (h' : r ≤ s) (a : Vec V s) :
    incl h (incl h' a) = incl (h.trans h') a :=
  funext fun i => Space.coeff_injective (funext fun n => by simp)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ U]

/-- A linear map of the values. -/
def map (L : V →L[ℝ] W) : Vec V s →L[ℝ] Vec W s :=
  ContinuousLinearMap.pi fun j => ∑ i,
    (coordEquiv W (L (finBasis ℝ V i)) j) • ContinuousLinearMap.proj i

/-- A bilinear map of the values, a product of the orders `s > 1/2` and `t`. -/
def bilin (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (ht : |t| ≤ s) :
    Vec V s →L[ℝ] Vec W t →L[ℝ] Vec U t :=
  ∑ k, (ContinuousLinearMap.compL ℝ (Vec W t) (Space t) (Vec U t)
    (ContinuousLinearMap.single ℝ (fun _ : Fin (finrank ℝ U) => Space t) k)).comp
    (∑ i, ∑ j, (coordEquiv U (B (finBasis ℝ V i) (finBasis ℝ W j)) k) •
      (Space.mul hs ht).bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj j))

/-- The components of a product. -/
theorem bilin_apply (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Vec V s)
    (c : Vec W t) (k : Fin (finrank ℝ U)) : bilin B hs ht a c k = ∑ i, ∑ j,
      coordEquiv U (B (finBasis ℝ V i) (finBasis ℝ W j)) k • Space.mul hs ht (a i) (c j) := by
  simp [bilin, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq, smul_ite]

omit [FiniteDimensional ℝ U] in
/-- The components of a linear map. -/
theorem map_apply (L : V →L[ℝ] W) (a : Vec V s) (j : Fin (finrank ℝ W)) :
    map L a j = ∑ i, coordEquiv W (L (finBasis ℝ V i)) j • a i := by
  simp [map]

/-- A vector by the coordinates. -/
theorem sum_coord_smul (v : V) : ∑ i, coordEquiv V v i • finBasis ℝ V i = v :=
  (finBasis ℝ V).sum_repr v

section Values

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The values. -/
def vals (hs : 1 / 2 < s) : Vec V s →L[ℝ] C(AddCircle T, V) where
  toFun a := (coordEquiv V).symm.toContinuousLinearMap.compLeftContinuous ℝ (AddCircle T)
    (Space.tupleFun hs a)
  map_add' a b := by
    rw [show Space.tupleFun (T := T) hs (a + b) = Space.tupleFun hs a + Space.tupleFun hs b by
      ext x i; simp [Space.tupleFun], map_add]
  map_smul' c a := by
    rw [show Space.tupleFun (T := T) hs (c • a) = c • Space.tupleFun hs a by
      ext x i; simp [Space.tupleFun], map_smul, RingHom.id_apply]
  cont := (ContinuousLinearMap.continuous _).comp (Space.continuous_tupleFun hs)

/-- The coordinates of the values. -/
theorem coord_vals (hs : 1 / 2 < s) (a : Vec V s) (x : AddCircle T) (i : Fin (finrank ℝ V)) :
    coordEquiv V (vals hs a x) i = Space.toFun hs (a i) x :=
  congrFun ((coordEquiv V).apply_symm_apply (Space.tupleFun hs a x)) i

/-- The values determine the function. -/
theorem ext_vals (hs : 1 / 2 < s) {a b : Vec V s}
    (h : ∀ x : AddCircle T, vals hs a x = vals hs b x) : a = b :=
  Space.tupleFun_injective hs (ContinuousMap.ext fun x => (coordEquiv V).symm.injective (h x))

/-- The values in a lower order. -/
theorem vals_incl (hs : 1 / 2 < s) (hr : 1 / 2 < r) (h : s ≤ r) (a : Vec V r) (x : AddCircle T) :
    vals hs (incl h a) x = vals hr a x :=
  (coordEquiv V).injective (funext fun i => by
    rw [coord_vals, coord_vals, incl_apply, Space.toFun_incl T hs hr])

omit [FiniteDimensional ℝ U] in
/-- The values of a linear map. -/
@[simp] theorem vals_map (hs : 1 / 2 < s) (L : V →L[ℝ] W) (a : Vec V s) (x : AddCircle T) :
    vals hs (map L a) x = L (vals hs a x) := by
  refine (coordEquiv W).injective (funext fun j => ?_)
  conv_rhs => rw [← sum_coord_smul (vals hs a x), map_sum, map_sum]
  simp [coord_vals, map_apply, map_sum, Finset.sum_apply, mul_comm]

/-- The values of a product. -/
@[simp] theorem vals_bilin (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (ht : |t| ≤ s)
    (ht' : 1 / 2 < t) (a : Vec V s) (c : Vec W t) (x : AddCircle T) :
    vals ht' (bilin B hs ht a c) x = B (vals hs a x) (vals ht' c x) := by
  refine (coordEquiv U).injective (funext fun k => ?_)
  conv_rhs => rw [← sum_coord_smul (vals hs a x), ← sum_coord_smul (vals ht' c x)]
  simp only [coord_vals, bilin_apply, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    Space.toFun_mul hs ht ht', ContinuousMap.mul_apply, smul_eq_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] in
/-- The values of a function of an order above three halves are differentiable. -/
theorem hasDerivAt_vals (h1 : 1 / 2 < s - 1) (hs : 1 / 2 < s) (a : Vec V s) (y : ℝ) :
    HasDerivAt (fun z : ℝ => vals (T := T) hs a z)
      (vals h1 (fun i => Space.deriv T (a i) : Vec V (s - 1)) (y : AddCircle T)) y :=
  (coordEquiv V).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_pi.2 fun i => Space.hasDerivAt_toFun h1 hs (a i) y)

end Values

omit [FiniteDimensional ℝ U] in
/-- Linear maps commute with the inclusions. -/
theorem incl_map (h : t ≤ s) (L : V →L[ℝ] W) (a : Vec V s) :
    incl h (map L a) = map L (incl h a) :=
  funext fun j => by simp [map_apply, map_sum, map_smul]

/-- Composites of linear maps of the values. -/
theorem map_map (L : V →L[ℝ] W) (L' : W →L[ℝ] U) (a : Vec V t) :
    map L' (map L a) = map (L'.comp L) a := by
  refine congrFun (eq_of_forall_incl (F := fun a => map L' (map L a))
    (G := fun a => map (L'.comp L) a) ((map L').continuous.comp (map L).continuous)
    (map _).continuous (le_max_left t 1) fun b => ?_) a
  rw [← incl_map, ← incl_map, ← incl_map]
  exact congrArg _ (ext_vals (T := 1) (by linarith [le_max_right t 1]) fun x => by simp)

omit [FiniteDimensional ℝ U] in
/-- A linear map that fixes all vectors fixes all functions. -/
theorem map_eq_self {L : V →L[ℝ] V} (hL : ∀ v, L v = v) (a : Vec V t) : map L a = a := by
  refine congrFun (eq_of_forall_incl (F := fun a => map L a) (G := fun a => a)
    (map L).continuous continuous_id (le_max_left t 1) fun b => ?_) a
  rw [← incl_map]
  exact congrArg _ (ext_vals (T := 1) (by linarith [le_max_right t 1]) fun x => by simp [hL])

omit [FiniteDimensional ℝ U] in
/-- Linear maps commute with the truncations. -/
theorem map_truncate (L : V →L[ℝ] W) (N : ℕ) (a : Vec V s) :
    map L (truncate N a : Vec V t) = truncate N (map L a) :=
  funext fun j => Space.coeff_injective (funext fun n => by
    simp [truncate, map_apply, Space.coeff_sum, Finset.sum_ite_irrel])

/-- Products commute with the inclusions of the second factor. -/
theorem incl_bilin (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (ht : |t| ≤ s) (hr : |r| ≤ s)
    (h : t ≤ r) (a : Vec V s) (c : Vec W r) :
    incl h (bilin B hs hr a c) = bilin B hs ht a (incl h c) :=
  funext fun k => by simp [bilin_apply, map_sum, map_smul, Space.incl_mul hs ht hr h]

/-- Products commute with the inclusions of the first factor. -/
theorem bilin_incl (B : V →L[ℝ] W →L[ℝ] U) {s' : ℝ} (hs : 1 / 2 < s) (hs' : 1 / 2 < s')
    (ht : |t| ≤ s) (ht' : |t| ≤ s') (h : s' ≤ s) (a : Vec V s) (c : Vec W t) :
    bilin B hs' ht' (incl h a) c = bilin B hs ht a c :=
  funext fun k => by
    simp only [bilin_apply, incl_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact Space.coeff_injective (funext fun n => by simp [Space.coeff_mul])

/-- An identity between bilinear maps of the values passes to products of every order. -/
theorem bilin_bilin {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {B : V →L[ℝ] W →L[ℝ] X} {C : X →L[ℝ] U →L[ℝ] Z} {B' : W →L[ℝ] U →L[ℝ] Y}
    {C' : V →L[ℝ] Y →L[ℝ] Z} (hB : ∀ v w u, C (B v w) u = C' v (B' w u))
    (hs : 1 / 2 < s) (h : |s| ≤ s) (ht : |t| ≤ s) (a : Vec V s) (b : Vec W s) (c : Vec U t) :
    bilin C hs ht (bilin B hs h a b) c = bilin C' hs ht a (bilin B' hs ht b c) := by
  have hts : t ≤ s := (le_abs_self t).trans ht
  refine congrFun (eq_of_forall_incl (F := fun c => bilin C hs ht (bilin B hs h a b) c)
    (G := fun c => bilin C' hs ht a (bilin B' hs ht b c))
    (bilin C hs ht (bilin B hs h a b)).continuous
    ((bilin C' hs ht a).continuous.comp (bilin B' hs ht b).continuous) hts fun c => ?_) c
  rw [← incl_bilin C hs ht h hts, ← incl_bilin B' hs ht h hts, ← incl_bilin C' hs ht h hts]
  exact congrArg _ (ext_vals (T := 1) hs fun x => by simp [hB])

/-- An identity between a linear and a bilinear map of the values passes to functions. -/
theorem map_bilin {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {B : V →L[ℝ] W →L[ℝ] U}
    {L : U →L[ℝ] X} {B' : Y →L[ℝ] Z →L[ℝ] X} {P : V →L[ℝ] Y} {Q : W →L[ℝ] Z}
    (hB : ∀ v w, L (B v w) = B' (P v) (Q w)) (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Vec V s)
    (c : Vec W t) : map L (bilin B hs ht a c) = bilin B' hs ht (map P a) (map Q c) := by
  have h : |s| ≤ s := abs_le.2 ⟨by linarith, le_rfl⟩
  have hts : t ≤ s := (le_abs_self t).trans ht
  refine congrFun (eq_of_forall_incl (F := fun c => map L (bilin B hs ht a c))
    (G := fun c => bilin B' hs ht (map P a) (map Q c))
    ((map L).continuous.comp (bilin B hs ht a).continuous)
    ((bilin B' hs ht (map P a)).continuous.comp (map Q).continuous) hts fun c => ?_) c
  rw [← incl_bilin B hs ht h hts, ← incl_map, ← incl_map, ← incl_bilin B' hs ht h hts]
  exact congrArg _ (ext_vals (T := 1) hs fun x => by simp [hB])

/-- Multiplications that commute on the values commute on functions. -/
theorem bilin_bilin_comm {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {B : W →L[ℝ] U →L[ℝ] X} {C : V →L[ℝ] X →L[ℝ] Z} {B' : V →L[ℝ] U →L[ℝ] Y}
    {C' : W →L[ℝ] Y →L[ℝ] Z} (hB : ∀ v w u, C v (B w u) = C' w (B' v u))
    (hs : 1 / 2 < s) (ht : |t| ≤ s) (a : Vec V s) (b : Vec W s) (c : Vec U t) :
    bilin C hs ht a (bilin B hs ht b c) = bilin C' hs ht b (bilin B' hs ht a c) := by
  have h : |s| ≤ s := abs_le.2 ⟨by linarith, le_rfl⟩
  have hts : t ≤ s := (le_abs_self t).trans ht
  refine congrFun (eq_of_forall_incl (F := fun c => bilin C hs ht a (bilin B hs ht b c))
    (G := fun c => bilin C' hs ht b (bilin B' hs ht a c))
    ((bilin C hs ht a).continuous.comp (bilin B hs ht b).continuous)
    ((bilin C' hs ht b).continuous.comp (bilin B' hs ht a).continuous) hts fun c => ?_) c
  rw [← incl_bilin B hs ht h hts, ← incl_bilin B' hs ht h hts, ← incl_bilin C hs ht h hts,
    ← incl_bilin C' hs ht h hts]
  exact congrArg _ (ext_vals (T := 1) hs fun x => by simp [hB])

section Deriv

variable (T : ℝ) [hT : Fact (0 < T)]

/-- Differentiation. -/
def deriv : Vec V s →L[ℝ] Vec V (s - 1) :=
  ContinuousLinearMap.pi fun i => (Space.deriv T).comp (ContinuousLinearMap.proj i)

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
/-- The components of a derivative. -/
@[simp] theorem deriv_apply (a : Vec V s) (i : Fin (finrank ℝ V)) :
    deriv T a i = Space.deriv T (a i) := rfl

omit [FiniteDimensional ℝ U] in
/-- Differentiation commutes with linear maps. -/
theorem deriv_map (L : V →L[ℝ] W) (a : Vec V s) : deriv T (map L a) = map L (deriv T a) :=
  funext fun j => by simp [map_apply, map_sum, map_smul]

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ W] [FiniteDimensional ℝ V] in
/-- Differentiation commutes with the inclusions. -/
theorem deriv_incl (h : t ≤ s) (a : Vec V s) :
    deriv T (incl h a) = incl (sub_le_sub_right h 1) (deriv T a) :=
  funext fun i => Space.coeff_injective (funext fun n => by simp)

/-- **Leibniz rule.** -/
theorem deriv_bilin (B : V →L[ℝ] W →L[ℝ] U) (hs : 1 / 2 < s) (h : |s| ≤ s) (h1 : |s - 1| ≤ s)
    (a : Vec V s) (c : Vec W s) : deriv T (bilin B hs h a c) =
      bilin B hs h1 a (deriv T c) + bilin B.flip hs h1 c (deriv T a) := by
  funext k
  simp only [deriv_apply, bilin_apply, map_sum, map_smul, Pi.add_apply,
    Space.deriv_mul (T := T) hs h h1, smul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => coordEquiv U (B.flip (finBasis ℝ W i) (finBasis ℝ V j)) k •
    Space.mul hs h1 (c i) (Space.deriv T (a j)))]
  simp [ContinuousLinearMap.flip_apply]

variable {T}

/-- A smooth map of the values. -/
def compMap (hs : 1 / 2 < s) {F : V → W} (hF : ContDiff ℝ ∞ F) (a : Vec V s) : Vec W s :=
  Space.compVec T hs ((coordEquiv W).contDiff.comp (hF.comp (coordEquiv V).symm.contDiff)) a

omit [FiniteDimensional ℝ U] in
/-- The values of a composition. -/
@[simp] theorem vals_compMap (hs : 1 / 2 < s) {F : V → W} (hF : ContDiff ℝ ∞ F) (a : Vec V s)
    (x : AddCircle T) : vals hs (compMap (T := T) hs hF a) x = F (vals hs a x) := by
  refine (coordEquiv W).injective (funext fun j => ?_)
  rw [coord_vals, compMap]
  exact congrFun (Space.tupleFun_compVec hs _ a x) j

omit [FiniteDimensional ℝ U] in
/-- Composition with a smooth map is smooth. -/
theorem contDiff_compMap (hs : 1 / 2 < s) {F : V → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (compMap (T := T) hs hF) :=
  Space.contDiff_compVec (T := T) hs ((coordEquiv W).contDiff.comp
    (hF.comp (coordEquiv V).symm.contDiff))

omit [FiniteDimensional ℝ U] in
/-- Compositions commute with the inclusions. -/
theorem incl_compMap (hs : 1 / 2 < s) (hr : 1 / 2 < r) (h : s ≤ r) {F : V → W}
    (hF : ContDiff ℝ ∞ F) (a : Vec V r) :
    incl h (compMap (T := T) hr hF a) = compMap (T := T) hs hF (incl h a) :=
  ext_vals (T := T) hs fun x => by
    rw [vals_incl hs hr, vals_compMap, vals_compMap, vals_incl hs hr]

omit [FiniteDimensional ℝ U] in
/-- The chain rule where functions are differentiable. -/
theorem deriv_compMap_of_lt (hr : 1 / 2 < r) (hr1 : 1 / 2 < r - 1) (hr' : |r - 1| ≤ r) {F : V → W}
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ (fderiv ℝ F)) (a : Vec V r) :
    deriv T (compMap (T := T) hr hF a) =
      bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hr hr' (compMap (T := T) hr hF' a)
        (deriv T a) :=
  ext_vals (T := T) hr1 fun x => QuotientAddGroup.induction_on x fun y => by
    have h₁ := hasDerivAt_vals (T := T) hr1 hr (compMap (T := T) hr hF a) y
    have h₂ := (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_vals (T := T) hr1 hr a y)
    rw [vals_bilin, vals_compMap]
    refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_))
    exact vals_compMap hr hF a _

omit [FiniteDimensional ℝ U] in
/-- **Chain rule.** -/
theorem deriv_compMap (hs : 1 / 2 < s) (h1 : |s - 1| ≤ s) {F : V → W}
    (hF : ContDiff ℝ ∞ F) (a : Vec V s) : deriv T (compMap (T := T) hs hF a) =
      bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hs h1
        (compMap (T := T) hs
          (show ContDiff ℝ ∞ (fderiv ℝ F) from hF.fderiv_right (m := ∞) le_rfl) a)
        (deriv T a) := by
  obtain ⟨r, hsr, hr2⟩ : ∃ r, s ≤ r ∧ (2 : ℝ) ≤ r :=
    ⟨max s 2, le_max_left _ _, le_max_right _ _⟩
  have hr : 1 / 2 < r := by linarith
  have hr1 : 1 / 2 < r - 1 := by linarith
  have hr' : |r - 1| ≤ r := abs_le.2 ⟨by linarith, by linarith⟩
  have hF' : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (m := ∞) le_rfl
  have h1r : |s - 1| ≤ r := h1.trans hsr
  refine congrFun (eq_of_forall_incl (F := fun a => deriv T (compMap (T := T) hs hF a))
    (G := fun a => bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] W)) hs h1
      (compMap (T := T) hs hF' a) (deriv T a))
    ((deriv T).continuous.comp (contDiff_compMap (T := T) hs hF).continuous)
    (((bilin _ hs h1).continuous.comp (contDiff_compMap (T := T) hs hF').continuous).clm_apply
      (deriv T).continuous) hsr fun b => ?_) a
  have key := congrArg (incl (sub_le_sub_right hsr 1))
    (deriv_compMap_of_lt (T := T) hr hr1 hr' hF hF' b)
  rw [← deriv_incl T hsr, incl_compMap hs hr hsr, incl_bilin _ hr h1r hr'] at key
  rw [key, ← deriv_incl, ← incl_compMap hs hr hsr hF', bilin_incl _ hr hs h1r h1]

end Deriv

end Vec

end SobolevCircle
