/-
The restriction of formal functions of residual coordinates to frames.
-/
import Canon.FieldTheoryResults.BVBFV.ResidualFrame
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward

/-!
# Frames for residual coordinates

The linear map that restricts formal functions to the image of a matrix and to lines acts as the map
given by components.  Without lines the exponent is zero, the Gaussian integral is one and the
expectation value of a function is its value.

## Main results

* `FieldTheoryResults.BVBFV.comap_frameMap`
* `FieldTheoryResults.BVBFV.gaussianIntegral_noLines`, `FieldTheoryResults.BVBFV.expectationValue_noLines`
* `FieldTheoryResults.BVBFV.frameBerezinian_diagonal`
* `FieldTheoryResults.BVBFV.comap_frameMap_single`: for a frame of coordinate vectors variables are renamed.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

/-- The exponent in the words of series. -/
theorem quadraticExponent_eq {m : ℕ} (de : Fin m → ℤ) (q : Matrix (Fin m) (Fin m) ℝ)
    (B : GradedSpace.{0}) : quadraticExponent de q B = seriesQuadratic de q B := rfl

/-- The exponential of zero is one. -/
theorem exponential_zero {W : GradedSpace.{0}} (h) :
    exponential (0 : List W.Point → StateRing) h = one := by
  funext l
  have hp : ∀ k, pow (0 : List W.Point → StateRing) (k + 1) = 0 := fun k => zero_mul' _
  rw [exponential, Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by rw [hp]; simp]
  simp [pow]

section NoLines

variable {de : Fin 0 → ℤ} {q : GL (Fin 0) ℝ} {B : GradedSpace.{0}}

/-- Without lines the exponent is zero. -/
theorem quadraticExponent_noLines {q : Matrix (Fin 0) (Fin 0) ℝ} :
    quadraticExponent de q B = 0 := by
  funext l
  unfold quadraticExponent
  split
  · rename_i r _ _ _; exact r.elim0
  · rfl

/-- Without lines the expectation value is the value. -/
theorem expectationValue_noLines (g : List (B.prod (lineSpace de)).Point → StateRing)
    (l : List B.Point) :
    expectationValue de q B g l = PowerSeries.C (g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) := by
  refine PowerSeries.ext fun k => ?_
  rw [expectationValue, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases k with _ | k
  · simp
  · rw [Function.iterate_succ_apply', if_neg k.succ_ne_zero]
    simp [wickContraction]

/-- Without lines the Gaussian integral is one. -/
theorem gaussianIntegral_noLines {ħ : ℝ} (hħ : 0 < ħ) : gaussianIntegral de q ħ = 1 := by
  rw [gaussianIntegral_eq_of_det_ne_zero hħ (fun r => r.elim0) (fun r => r.elim0) q.det_ne_zero]
  simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
    Matrix.charpoly, Matrix.det_isEmpty]

end NoLines

/-- The value of a constant series. -/
theorem isValueAtHbar_C (s : StateRing) : IsValueAtHbar (PowerSeries.C s) s := by
  intro K
  have h : ∀ j, j ≠ 0 → PowerSeries.coeff K (PowerSeries.coeff j (PowerSeries.C s)) = 0 := by
    intro j hj
    rw [PowerSeries.coeff_C, if_neg hj, map_zero]
  refine ⟨(Set.finite_singleton 0).subset fun j hj => by_contra fun h0 => hj (h j h0), ?_⟩
  rw [finsum_eq_single _ 0 fun j hj => by rw [h j hj, mul_zero], PowerSeries.coeff_C, if_pos rfl]
  simp [hbarMonomial]

/-- The value of a polynomial in `ħ`. -/
theorem isValueAtHbar_sum {s : PowerSeries StateRing} (m : ℕ)
    (h : ∀ j, m ≤ j → PowerSeries.coeff j s = 0) :
    IsValueAtHbar s
      (∑ j ∈ Finset.range m, PowerSeries.C (hbarMonomial 1 j) * PowerSeries.coeff j s) := by
  intro K
  have h' : ∀ j, j ∉ Finset.range m → PowerSeries.coeff K (PowerSeries.coeff j s) = 0 :=
    fun j hj => by rw [h j (by simpa using hj), map_zero]
  refine ⟨(Finset.range m).finite_toSet.subset fun j hj => by_contra fun h0 => hj (h' j h0), ?_⟩
  rw [map_sum, finsum_eq_sum_of_support_subset _ fun j hj => by_contra fun h0 => hj ?_]
  · exact Finset.sum_congr rfl fun j _ => PowerSeries.coeff_C_mul _ _ _
  · rw [h' j h0, mul_zero]

/-- The determinant of a block of a diagonal matrix. -/
theorem abs_det_block {X : Type} [Fintype X] (p : X → Prop) {i₁ : DecidableEq {x // p x}}
    {i₂ : Fintype {x // p x}} {A : X → X → ℝ} {c : X → ℝ} (hc : ∀ x, A x x = c x)
    (h0 : ∀ x y, x ≠ y → A x y = 0) [DecidablePred p] :
    |(Matrix.of fun (x y : {x // p x}) => A x.1 y.1).det| = ∏ x, if p x then |c x| else 1 := by
  have h : (Matrix.of fun (x y : {x // p x}) => A x.1 y.1) = Matrix.diagonal fun x => c x.1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [hc]
    · rw [Matrix.diagonal_apply_ne _ hxy]
      exact h0 _ _ fun e => hxy (Subtype.ext e)
  rw [h, Matrix.det_diagonal, Finset.abs_prod, ← Finset.prod_filter]
  exact (Finset.prod_subtype (Finset.univ.filter p) (by simp) fun x => |c x|).symm

/-- **The Berezinian of a frame of multiples of coordinate vectors.** -/
theorem frameBerezinian_diagonal {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ'] {deg' : ρ' → ℕ} {m : ℕ}
    {de : Fin m → ℤ} {σ : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ}
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {e f : Fin m → Bool × ι × ρ → ℝ}
    {c : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m → ℝ} (hc : ∀ x, Sum.elim M (Sum.elim e f) x (σ x) = c x)
    (h0 : ∀ x y, x ≠ y → Sum.elim M (Sum.elim e f) x (σ y) = 0) :
    frameBerezinian deg' de σ M e f =
      (∏ x, if Even (frameDegree deg' de x) then |c x| else 1) /
        ∏ x, if Odd (frameDegree deg' de x) then |c x| else 1 := by
  rw [frameBerezinian]
  exact congrArg₂ (· / ·) (abs_det_block (fun x => Even (frameDegree deg' de x)) hc h0)
    (abs_det_block (fun x => Odd (frameDegree deg' de x)) hc h0)

section

open Classical

variable {W W' : GradedSpace.{0}} {R : Type} [CommRing R] {s : ℤ}

/-- The sum of the values of an additive function on the components of a vector, as a map. -/
def componentSum (k : ℤ) (g : W.Point → R) (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    W.degreePart k →+ R :=
  DFinsupp.sumAddHom fun i : {i // W.degree i = k} => AddMonoidHom.mk' (fun v => g ⟨i, v⟩) (hg i)

theorem sumImage_eq_componentSum (L : GradedLinearMap W' W s) (x : W'.Point) {g : W.Point → R}
    (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    L.sumImage x g = componentSum _ g hg (L.toFun x.1 x.2) := by
  rw [componentSum, DFinsupp.sumAddHom_apply]
  rfl

theorem componentSum_toDegreePart {k : ℤ} {X : Type} {_ : AddCommGroup X} {_ : Module ℝ X}
    (i : W.Index) (h : W.degree i = k) (φ : X →ₗ[ℝ] W.space i) (x : X) {g : W.Point → R}
    (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    componentSum k g hg (toDegreePart i h φ x) = g ⟨i, φ x⟩ :=
  DFinsupp.sumAddHom_single _ _ _

end

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ]
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {R : Type} [CommRing R]

/-- The sum over the components of a multiple of a vector of residual coordinates. -/
theorem componentSum_lineMap (v : Bool × ι × ρ → ℝ) (k : ℤ) (t : ℝ)
    {g : (compositeSpace n N ι ρ aPart deg).Point → R}
    (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    componentSum k g hg (lineMap n aPart deg v k t) =
      ∑ y, if coordinateDegree deg y = k then g ⟨Sum.inl y, v y * t⟩ else 0 := by
  rw [lineMap, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · exact componentSum_toDegreePart ..
  · exact map_zero _

theorem sumImage_frameMap (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × ρ → ℝ)
    (x : ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point)
    {g : (compositeSpace n N ι ρ aPart deg).Point → R}
    (hg : ∀ i v v', g ⟨i, v + v'⟩ = g ⟨i, v⟩ + g ⟨i, v'⟩) :
    (frameMap n aPart deg deg' M de e).sumImage x g =
      (((fibreMap n aPart deg deg' de e M).apply x).map g).sum := by
  classical
  have key : ∀ (v : Bool × ι × ρ → ℝ) (k : ℤ) (t : ℝ),
      ∑ y, (if coordinateDegree deg y = k then g ⟨Sum.inl y, v y * t⟩ else 0) =
        ((((Finset.univ.filter fun y => coordinateDegree deg y = k).toList).map fun y =>
          g ⟨Sum.inl y, v y * t⟩)).sum := fun v k t => by
    rw [Finset.sum_map_toList, Finset.sum_filter]
  rw [sumImage_eq_componentSum _ _ hg]
  obtain ⟨(x | a) | r, t⟩ := x
  · refine (componentSum_lineMap _ _ _ hg).trans ((key _ _ _).trans ?_)
    rw [add_zero, GradedMap.apply, List.map_map]
    show _ = (((Finset.univ.filter _).toList.map _).map _).sum
    rw [List.map_map]
    rfl
  · exact (componentSum_toDegreePart ..).trans (add_zero _).symm
  · refine (componentSum_lineMap _ _ _ hg).trans ((key _ _ _).trans ?_)
    rw [add_zero, GradedMap.apply, List.map_map]
    show _ = (((Finset.univ.filter _).toList.map _).map _).sum
    rw [List.map_map]
    rfl

variable [Algebra ℝ R]

/-- **The restriction of a formal function to a frame**, by a linear map and by components. -/
theorem comap_frameMap (M : Bool × ι × ρ' → Bool × ι × ρ → ℝ) {m : ℕ} (de : Fin m → ℤ)
    (e : Fin m → Bool × ι × ρ → ℝ) {F : List (compositeSpace n N ι ρ aPart deg).Point → R}
    (hF : F ∈ formalFunctions _ R) :
    (frameMap n aPart deg deg' M de e).comap F = comap (fibreMap n aPart deg deg' de e M) F := by
  funext l
  induction l generalizing F with
  | nil => exact (comap_nil _ F).symm
  | cons x l ih =>
    have h : (fun y => (frameMap n aPart deg deg' M de e).comap (insertion y F) l) =
        fun y => comap (fibreMap n aPart deg deg' de e M) (insertion y F) l :=
      funext fun y => ih (insertion_mem hF y)
    show (frameMap n aPart deg deg' M de e).sumImage x
      (fun y => (frameMap n aPart deg deg' M de e).comap (insertion y F) l) = _
    rw [h, sumImage_frameMap _ _ _ _ fun i v v' => ?_, comap_cons]
    rw [show insertion ⟨i, v + v'⟩ F = insertion ⟨i, v⟩ F + insertion ⟨i, v'⟩ F from
      funext fun k => hF.1 [] k i v v', comap_add, Pi.add_apply]

section Renaming

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} {deg : ρ → ℕ} {deg' : ρ' → ℕ} {m : ℕ}
  {de : Fin m → ℤ}

/-- The variable of the larger space to which the frame vector `κ` sends a variable. -/
def frameVariable (κ : (Bool × ι × ρ') ⊕ Fin m → Bool × ι × ρ) :
    ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point →
      (compositeSpace n N ι ρ aPart deg).Point
  | ⟨Sum.inl (Sum.inl x), t⟩ => ⟨Sum.inl (κ (Sum.inl x)), t⟩
  | ⟨Sum.inl (Sum.inr a), α⟩ => ⟨Sum.inr a, α⟩
  | ⟨Sum.inr r, t⟩ => ⟨Sum.inl (κ (Sum.inr r)), t⟩

variable {κ : (Bool × ι × ρ') ⊕ Fin m → Bool × ι × ρ}

theorem degree_frameVariable
    (hdM : ∀ x, coordinateDegree deg (κ (Sum.inl x)) = coordinateDegree deg' x)
    (hde : ∀ r, coordinateDegree deg (κ (Sum.inr r)) = de r)
    (x : ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    (compositeSpace n N ι ρ aPart deg).degree (frameVariable κ x).1 =
      ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).degree x.1 := by
  obtain ⟨(x | a) | r, t⟩ := x
  · exact hdM x
  · rfl
  · exact hde r

open Classical in
/-- **Along a frame of coordinate vectors a formal function is restricted by renaming.** -/
theorem comap_frameMap_single [Fintype ι] [Fintype ρ] {R : Type} [CommRing R] [Algebra ℝ R]
    {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ} {e : Fin m → Bool × ι × ρ → ℝ}
    (hM : ∀ x, M x = Pi.single (κ (Sum.inl x)) 1) (he : ∀ r, e r = Pi.single (κ (Sum.inr r)) 1)
    (hdM : ∀ x, coordinateDegree deg (κ (Sum.inl x)) = coordinateDegree deg' x)
    (hde : ∀ r, coordinateDegree deg (κ (Sum.inr r)) = de r)
    {F : List (compositeSpace n N ι ρ aPart deg).Point → R} (hF : F ∈ formalFunctions _ R)
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point) :
    (frameMap n aPart deg deg' M de e).comap F l = F (l.map (frameVariable κ)) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have hg : ∀ i v v', insertion ⟨i, v + v'⟩ F (l.map (frameVariable κ)) =
        insertion ⟨i, v⟩ F (l.map (frameVariable κ)) +
          insertion ⟨i, v'⟩ F (l.map (frameVariable κ)) := fun i v v' => hF.1 [] _ i v v'
    have h0 : ∀ y, F (⟨Sum.inl y, (0 : ℝ)⟩ :: l.map (frameVariable κ)) = 0 := fun y =>
      (congrArg (fun v : ℝ => F (⟨Sum.inl y, v⟩ :: l.map (frameVariable κ)))
        (smul_zero (0 : ℝ)).symm).trans ((hF.2.1 [] _ (Sum.inl y) 0 (0 : ℝ)).trans (zero_smul ℝ _))
    have key : ∀ (v : Bool × ι × ρ → ℝ) (z : Bool × ι × ρ) (k : ℤ) (t : ℝ), v = Pi.single z 1 →
        coordinateDegree deg z = k → (∑ y, if coordinateDegree deg y = k then
          F (⟨Sum.inl y, v y * t⟩ :: l.map (frameVariable κ)) else 0) =
        F (⟨Sum.inl z, t⟩ :: l.map (frameVariable κ)) := fun v z k t hv hz => by
      rw [Finset.sum_eq_single z (fun y _ hy => ?_) fun h => absurd (Finset.mem_univ _) h,
        if_pos hz, hv, Pi.single_eq_same, one_mul]
      rw [hv, Pi.single_eq_of_ne hy, zero_mul, h0, ite_self]
    show (frameMap n aPart deg deg' M de e).sumImage x
      (fun y => (frameMap n aPart deg deg' M de e).comap (insertion y F) l) = _
    rw [show (fun y => (frameMap n aPart deg deg' M de e).comap (insertion y F) l) =
      fun y => insertion y F (l.map (frameVariable κ)) from funext fun y => ih (insertion_mem hF y),
      sumImage_eq_componentSum _ _ hg]
    obtain ⟨(x | a) | r, t⟩ := x
    · exact (componentSum_lineMap _ _ _ hg).trans
        (key _ _ _ _ (hM x) ((hdM x).trans (add_zero _).symm))
    · exact componentSum_toDegreePart ..
    · exact (componentSum_lineMap _ _ _ hg).trans
        (key _ _ _ _ (he r) ((hde r).trans (add_zero _).symm))

end Renaming

end FieldTheoryResults.BVBFV
