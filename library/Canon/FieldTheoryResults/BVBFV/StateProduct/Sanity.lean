/-
Tests for products of states.
-/
import Canon.FieldTheoryResults.BVBFV.StateProduct
import Canon.FieldTheoryResults.BVBFV.StateSpace.Sanity
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.FieldTheory.BVBFV.Interval
import Canon.Lemmas.FieldTheory.BVBFV.Product
import Canon.Lemmas.FieldTheoryResults.BVBFV.FiniteTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.DenseTensor
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointPoints
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakDensity
import Canon.Lemmas.QuantisationTheory.BVBFV.Restriction
import Canon.Lemmas.QuantisationTheory.BVBFV.ProductState

/-!
# Tests for products of states

Restricting along the identity does nothing and forgets the residual coordinates outside the domain
of their map. Restricting along a composite is restricting twice, and along the dilation by `c` of
the line the field with value `dx` goes to the one with value `c dx`, so the derivative of the map
enters. The product of a state at the left point and one at the right point is a state, and the
products make the states on the two points a completed tensor product. Two points: the product of
the value of a field at the left one with that at the right one is one on the fields there and
minus one in the other order, and the first depends only on the fields at its point; the product
of constant states is constant. The states on
the whole manifold are all states; the value of a field and a function that is not linear are no
states on the empty part. Functions on a product of two sets are the completed tensor product of
the functions on the sets, and all states that of the states on the whole and on the empty part,
and on finitely many points of those on any part and on the other points, as for the left and the
right one of two; a map with zero values, one with diagonal image and those that are not linear in
either function or over the Laurent series are none, nor is a line in the plane whose coefficients
are free in every finite window; on finitely many points density is exact. In positive dimension the product of states on
two parts is a state, and the states on a union of components and off it make all of them.
-/

noncomputable section

namespace FieldTheoryResults.BVBFV.StateProductSanity

open scoped Manifold ContDiff
open _root_.BVBFV hiding fieldValue
open StateSpaceSanity IntervalModel

set_option maxSynthPendingDepth 3

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-! ### Restriction -/

/-- A homogeneous vector among those of its degree. -/
def vector {W : GradedSpace.{0}} (x : W.Point) : W.degreePart (W.degree x.1 + 0) :=
  toDegreePart x.1 (add_zero _).symm LinearMap.id x.2

/-- Vectors of one homogeneous part are equal when they are among those of its degree. -/
theorem vector_inj {W : GradedSpace.{0}} {i : W.Index} {v v' : W.space i} :
    vector ⟨i, v⟩ = vector ⟨i, v'⟩ ↔ v = v' := by
  classical
  exact (DirectSum.of_injective (β := fun j : {j // W.degree j = W.degree i + 0} => W.space j)
    ⟨i, (add_zero _).symm⟩).eq_iff

/-- Restriction along the identity leaves every variable. -/
theorem restrictionMap_id_apply (x : (compositeSpace n N ι ρ aPart deg).Point) :
    (restrictionMap (n := n) (N := N) (aPart := aPart) (ι := ι) (deg := deg) (deg' := deg) id contMDiff_id
      (show aPart = id ⁻¹' aPart from rfl) some fun _ _ h => by cases h; rfl).toFun x.1 x.2 = vector x := by
  obtain ⟨⟨b, i, r⟩ | ⟨b, I, q⟩, α⟩ := x
  · rfl
  · exact vector_inj.2 (Subtype.ext (Manifold.pullback_id α.1))

/-- A residual coordinate outside the domain goes to zero. -/
theorem restrictionMap_none (b : Bool) (i : ι) (r : ρ) :
    (restrictionMap (n := n) (N := N) (aPart := aPart) (ι := ι) (deg := deg) (deg' := deg) id contMDiff_id
      (show aPart = id ⁻¹' aPart from rfl) (fun _ => none) fun _ _ h => by cases h).toFun
        (Sum.inl (b, i, r)) = 0 :=
  rfl

variable {N' N'' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
  [IsManifold (𝓡 n) ∞ N'] [TopologicalSpace N''] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N'']
  [IsManifold (𝓡 n) ∞ N''] {ρ' ρ'' : Type} {aPart' : Set N'} {aPart'' : Set N''}
  {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ}

/-- **Functoriality:** substitution along the restriction by a composite is substitution along the
two restrictions. -/
theorem comap_restrictionMap_comp {j : N' → N} (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j)
    (ha : aPart' = j ⁻¹' aPart) {res : ρ → Option ρ'}
    (hres : ∀ r r', res r = some r' → deg' r' = deg r) {j' : N'' → N'}
    (hj' : ContMDiff (𝓡 n) (𝓡 n) ∞ j') (ha' : aPart'' = j' ⁻¹' aPart') {res' : ρ' → Option ρ''}
    (hres' : ∀ r r', res' r = some r' → deg'' r' = deg' r)
    (ha'' : aPart'' = (j ∘ j') ⁻¹' aPart)
    (hres'' : ∀ r r'', (res r).bind res' = some r'' → deg'' r'' = deg r)
    {f : List (compositeSpace n N'' ι ρ'' aPart'' deg'').Point → LaurentSeries ℂ}
    (hf : f ∈ formalFunctions _ (LaurentSeries ℂ)) :
    (restrictionMap j hj ha res hres).comap ((restrictionMap j' hj' ha' res' hres').comap f) =
      (restrictionMap (j ∘ j') (hj.comp hj') ha'' (fun r => (res r).bind res') hres'').comap f := by
  rw [comap_restrictionMap j' _ _ _ _ hf, comap_restrictionMap (j ∘ j') _ _ _ _ hf,
    comap_restrictionMap j _ _ _ _ (comap_mem _ hf)]
  exact QuantisationTheory.BVBFV.Restriction.comap_comp hj ha hres hj' ha' hres' ha'' hres'' f

/-- The line as a boundary manifold. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The dilation `x ↦ c x` of the line. -/
def lineMap (c : ℝ) : Line →L[ℝ] Line := c • ContinuousLinearMap.id ℝ Line

/-- The one-form `dx` as an alternating map. -/
def dx : Line [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
    (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0)

/-- The form `dx` on the whole line, with all of it in the `A`-representation. -/
def lineForm : sideForms 1 Line (bif true then (Set.univ : Set Line) else Set.univᶜ) 1 :=
  ⟨fun _ => dx,
    (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡 1) fun _ : Line => dx).2 contDiffOn_const,
    fun y hy => absurd (Set.mem_univ y) hy⟩

/-- The field of form degree one with value `dx`. -/
def lineField : (compositeSpace 1 Line Unit Empty (Set.univ : Set Line) Empty.elim).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 1), lineForm⟩

/-- **The derivative enters:** along the dilation `x ↦ c x` of the line the field `dx` goes to the
field `c dx`. -/
theorem restrictionMap_dilation (c : ℝ) :
    (restrictionMap (ι := Unit) (deg := Empty.elim) (deg' := Empty.elim) (lineMap c)
      (lineMap c).contDiff.contMDiff Set.preimage_univ.symm some fun r => r.elim).toFun lineField.1
        lineField.2 = vector ⟨lineField.1, c • lineForm⟩ :=
  vector_inj.2 (QuantisationTheory.BVBFV.Restriction.sidePullback_lineMap c)

/-- The reflection of the line does not leave the field `dx`. -/
theorem restrictionMap_reflection_ne :
    (restrictionMap (ι := Unit) (deg := Empty.elim) (deg' := Empty.elim) (lineMap (-1))
      (lineMap (-1)).contDiff.contMDiff Set.preimage_univ.symm some fun r => r.elim).toFun lineField.1
        lineField.2 ≠ vector lineField := by
  rw [restrictionMap_dilation]
  intro h
  have h0 : (-1 : ℝ) • dx = dx := congrArg (fun α : sideForms 1 Line
    (bif true then (Set.univ : Set Line) else Set.univᶜ) 1 => α.1 0) (vector_inj.1 h)
  have h1 := congrArg
    (fun α : Line [⋀^Fin 1]→L[ℝ] ℝ => α fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) h0
  norm_num [dx] at h1

/-! ### Two points -/

/-- The restriction to one of the two points along an inclusion `j`. -/
def toPoint (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) :
    GradedLinearMap (boundarySpace 0 Ends Unit (∅ : Set Ends))
      (boundarySpace 0 Pt Unit (∅ : Set Pt)) 0 :=
  restrictionMap j hj (Set.preimage_empty).symm Option.some fun r => r.elim

/-- Its components. -/
def toPointParts (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) :
    GradedMap (boundarySpace 0 Ends Unit (∅ : Set Ends)) (boundarySpace 0 Pt Unit (∅ : Set Pt)) 0 :=
  restrictionParts j hj (Set.preimage_empty).symm Option.some fun r => r.elim

/-- The value of a restricted field by components. -/
theorem comap_toPoint (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) :
    (toPoint j hj).comap fieldValue = comap (toPointParts j hj) fieldValue :=
  comap_restrictionMap _ _ _ _ _ oneField_mem

/-- A field that is one at one of two points and zero at the other. -/
def endField (y₀ : Ends) : (boundarySpace 0 Ends Unit (∅ : Set Ends)).Point :=
  ⟨Sum.inr (bLetter.inDegree 0),
    (⟨fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 0) y) (Fin 0)
        (open Classical in if y = y₀ then 1 else 0),
      fun _ => contDiffOn_const.congr fun u _ => congrArg _ (Subsingleton.elim u 0),
      fun y hy => absurd (Set.notMem_empty y) hy⟩ :
        sideForms 0 Ends (∅ : Set Ends)ᶜ 0)⟩

/-- The restriction of a field of one letter to the point has the value there. -/
theorem fieldValue_toPoint (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) (y₀ : Ends) :
    (toPoint j hj).comap fieldValue [endField y₀] =
      open Classical in HahnSeries.single 0 (if j 0 = y₀ then 1 else 0) := by
  classical
  have h : ((toPointParts j hj).choices [endField y₀]).map fieldValue =
      [fieldValue [⟨Sum.inr (bLetter.inDegree 0),
        sidePullback (s := (∅ : Set Ends)ᶜ) (s' := (∅ : Set Pt)ᶜ) j hj rfl 0
          (endField y₀).2⟩]] := rfl
  rw [comap_toPoint, comap, h, List.sum_singleton, fieldValue]
  erw [oneField_self]
  simp [valueAtPoint, sidePullback, Manifold.pullback, endField]
  split_ifs <;> rfl

/-- The left point. -/
def left : Ends := Sum.inl 0

/-- The right point. -/
def right : Ends := Sum.inr 0

/-- The inclusion of the left point. -/
theorem contMDiff_left : ContMDiff (𝓡 0) (𝓡 0) ∞ (Sum.inl : Pt → Ends) :=
  ContMDiff.inl

/-- The inclusion of the right point. -/
theorem contMDiff_right : ContMDiff (𝓡 0) (𝓡 0) ∞ (Sum.inr : Pt → Ends) :=
  ContMDiff.inr

/-- **The product of states on two points**, in both orders of the fields. -/
theorem tensorState_points :
    tensorState (toPoint Sum.inl contMDiff_left) (toPoint Sum.inr contMDiff_right)
        fieldValue fieldValue [endField left, endField right] = 1 ∧
      tensorState (toPoint Sum.inl contMDiff_left) (toPoint Sum.inr contMDiff_right)
        fieldValue fieldValue [endField right, endField left] = -1 := by
  have h0 : ∀ (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j),
      (toPoint j hj).comap fieldValue [] = 0 := fun j hj => by
    simp only [comap_toPoint]
    simp only [comap, GradedMap.choices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact oneField_of_length (by simp)
  have h2 : ∀ (j : Pt → Ends) (hj : ContMDiff (𝓡 0) (𝓡 0) ∞ j) (x y : _),
      (toPoint j hj).comap fieldValue [x, y] = 0 := fun j hj x y => by
    rw [comap_toPoint]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
    simp only [GradedMap.choices, List.mem_flatMap, List.mem_map, List.mem_singleton] at hl
    obtain ⟨_, _, r, ⟨_, _, _, rfl, rfl⟩, rfl⟩ := hl
    exact oneField_of_length (by simp)
  have hne : (Sum.inl 0 : Ends) ≠ Sum.inr 0 := Sum.inl_ne_inr
  constructor
  · simp [tensorState, mul, splits, h0, h2, fieldValue_toPoint, GradedSpace.listDegree, left,
      right, hne, hne.symm]
  · have hd : ∀ y, (boundarySpace 0 Ends Unit (∅ : Set Ends)).degree (endField y).1 = -1 :=
      fun _ => rfl
    simp [tensorState, mul, splits, h0, h2, fieldValue_toPoint, GradedSpace.listDegree, left,
      right, hne, hne.symm, koszulSign, hd]

/-- **The product of the constant states is the constant state,** whatever the maps do to the
variables: a variable that a map sends to nothing kills its term, it is not left out of the list. -/
theorem tensorState_one {N₁ N₂ ρ₁ ρ₂ : Type} [TopologicalSpace N₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁] [TopologicalSpace N₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂] [IsManifold (𝓡 n) ∞ N₂] {a₁ : Set N₁}
    {a₂ : Set N₂} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
    (R₁ : GradedLinearMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N₁ ι ρ₁ a₁ deg₁) 0)
    (R₂ : GradedLinearMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N₂ ι ρ₂ a₂ deg₂) 0) :
    tensorState R₁ R₂ one one = one := by
  have h0 : ∀ {A B : GradedSpace.{0}} (R : GradedLinearMap A B 0) (l : List A.Point),
      R.comap (R := LaurentSeries ℂ) (fun _ => 0) l = 0 := fun R l => by
    induction l with
    | nil => rfl
    | cons x l ih => exact Finset.sum_eq_zero fun _ _ => ih
  have h : ∀ {A B : GradedSpace.{0}} (R : GradedLinearMap A B 0),
      R.comap (R := LaurentSeries ℂ) one = one := fun R => funext fun l => by
    rcases l with _ | ⟨x, l⟩
    · rfl
    · exact Finset.sum_eq_zero fun _ _ => h0 R l
  rw [tensorState, h, h, _root_.BVBFV.mul_one']

/-- The value at the left point is a functional of the fields on the left point and not of those
on the right point. -/
theorem comap_left_mem_supportedFunctionals :
    (toPoint Sum.inl contMDiff_left).comap fieldValue ∈ supportedFunctionals {left} ∧
      (toPoint Sum.inl contMDiff_left).comap fieldValue ∉ supportedFunctionals {right} := by
  classical
  rw [comap_toPoint]
  have hlen : ∀ (l : List (boundarySpace 0 Ends Unit (∅ : Set Ends)).Point),
      ∀ l' ∈ (toPointParts Sum.inl contMDiff_left).choices l, l'.length = l.length := by
    intro l
    induction l with
    | nil => simp [GradedMap.choices]
    | cons x l ih =>
      obtain ⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩ := x
      · exact r.elim
      · intro l' h
        simp only [GradedMap.choices, List.mem_flatMap, List.mem_map] at h
        obtain ⟨y, hy, l'', hl, rfl⟩ := h
        simp [ih l'' hl]
  constructor
  · intro pre post inA I q α hα
    by_cases h : pre = [] ∧ post = []
    · obtain ⟨rfl, rfl⟩ := h
      have hl : ((toPointParts Sum.inl contMDiff_left).choices [⟨Sum.inr (inA, I, q), α⟩]).map
          fieldValue = [fieldValue [⟨Sum.inr (inA, I, q), sidePullback Sum.inl contMDiff_left
            (preimage_side (Set.preimage_empty).symm inA) q α⟩]] := rfl
      rw [List.nil_append, comap, hl, List.sum_singleton, fieldValue]
      by_cases hi : ((inA, I, q) : FieldKind Unit) = bLetter.inDegree 0
      · cases hi
        erw [oneField_self]
        simp [valueAtPoint, sidePullback, Manifold.pullback, hα (Sum.inl 0) rfl]
      · erw [oneField_of_ne hi]
    · refine List.sum_eq_zero fun z hz => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
      exact oneField_of_length (by
        rw [hlen _ l hl]
        simp only [List.length_append, List.length_cons]
        intro h2
        exact h ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩)
  · intro h
    have h1 := h [] [] false bLetter.2 0 (endField left).2 fun y hy => by
      ext v
      simp [endField, Set.mem_singleton_iff.1 hy, left, right]
    change comap (toPointParts Sum.inl contMDiff_left) fieldValue [endField left] = 0 at h1
    rw [← comap_toPoint, fieldValue_toPoint] at h1
    simp [left] at h1

/-! ### Parts -/

variable [T2Space N] [CompactSpace N]

/-- The states on the whole manifold are all states. -/
theorem supportedStates_univ (oN : Manifold.Orientation (𝓡 n) N) :
    supportedStates ι ρ aPart deg oN Set.univ = stateSpace ι aPart ρ deg oN := by
  refine inf_eq_left.2 fun F hF pre post inA I q α hα => ?_
  have hz : (0 : ℝ) • α = α := Subtype.ext (funext fun y => by
    simp [hα y (Set.mem_univ y)])
  have h := hF.1.2.1 pre post (Sum.inr (inA, I, q)) 0 α
  rw [Algebra.smul_def, map_zero, zero_mul] at h
  erw [hz] at h
  exact h

/-- Every field is seen on the whole manifold. -/
theorem fieldValue_mem_supportedFunctionals_univ :
    fieldValue ∈ supportedFunctionals (N := Pt) (ι := Unit) (aPart := (∅ : Set Pt))
      (deg := Empty.elim) Set.univ :=
  (supportedStates_univ oPt ▸ fieldValue_mem_stateSpace).2

/-- A constant is a state on every part. -/
theorem one_mem_supportedStates (oN : Manifold.Orientation (𝓡 n) N) (s : Set N) :
    one ∈ supportedStates ι ρ aPart deg oN s :=
  ⟨one_mem_stateSpace oN, fun pre post inA I q α _ => by simp [one]⟩

/-- The value of a field is not a state on the empty part. -/
theorem fieldValue_not_mem_supportedStates :
    fieldValue ∉ supportedStates Unit Empty (∅ : Set Pt) Empty.elim oPt ∅ := by
  intro h
  have h1 := h.2 [] [] false bLetter.2 0 pointUnit fun y hy => absurd hy (Set.notMem_empty y)
  simp only [fieldValue, List.nil_append] at h1
  erw [oneField_self] at h1
  simp [valueAtPoint, pointUnit] at h1

open scoped Classical in
/-- The indicator of the list of one residual coordinate with value one. -/
def residualIndicator :
    List (compositeSpace 0 Pt Unit Unit (∅ : Set Pt) fun _ => 0).Point → LaurentSeries ℂ :=
  fun l => if l = [⟨Sum.inl (true, (), ()), (1 : ℝ)⟩] then 1 else 0

/-- A function that sees no field and is not linear is a state on no part. -/
theorem residualIndicator_not_mem_supportedStates :
    residualIndicator ∉ supportedStates Unit Unit (∅ : Set Pt) (fun _ => 0) oPt ∅ := by
  intro h
  have h1 := h.1.1.1 [] [] (Sum.inl (true, (), ())) (1 : ℝ) (1 : ℝ)
  simp only [residualIndicator, List.nil_append] at h1
  simp only [if_true] at h1
  rw [if_neg] at h1
  swap
  · intro h2
    have h3 : (1 : ℝ) + 1 = 1 := eq_of_heq (Sigma.mk.inj_iff.1 (List.singleton_inj.1 h2)).2
    norm_num at h3
  have h2 := congrArg (fun z => HahnSeries.coeff z (0 : ℤ)) h1
  simp only [HahnSeries.coeff_zero, HahnSeries.coeff_add, HahnSeries.coeff_one, if_true] at h2
  norm_num at h2

/-! ### Completed tensor products -/

variable {X₁ X₂ : Type}

/-- **Functions on a product** are the completed tensor product of the functions on the factors. -/
theorem isDenseTensorProduct_product :
    IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (X₁ × X₂ → LaurentSeries ℂ))
      fun f g p => f p.1 * g p.2 := by
  classical
  refine ⟨fun f _ g _ => ⟨trivial, fun f' _ a => ?_, fun g' _ a => ?_⟩, fun k f g _ _ hf hs => ?_,
    fun F _ S ε hε => ?_⟩
  · funext p; simp [mul_assoc, add_mul]
  · funext p; simp [mul_add, mul_left_comm]
  · have h : ∀ u, ∑ i, g i u • f i = 0 := fun u => funext fun x => by
      simpa [mul_comm] using congrFun hs (x, u)
    exact fun i => funext fun u => Fintype.linearIndependent_iff.1 hf (fun j => g j u) (h u) i
  · set T := (S.image fun p => p.1.1).toList
    refine ⟨T.length, fun i x => if x = T.get i then 1 else 0, fun i u => F (T.get i, u),
      fun _ => trivial, fun _ => trivial, fun p hp => ?_⟩
    have hmem : p.1.1 ∈ T := Finset.mem_toList.2 (Finset.mem_image_of_mem _ hp)
    obtain ⟨i₀, hi₀⟩ := List.get_of_mem hmem
    rw [Finset.sum_apply, Finset.sum_eq_single i₀ (fun j _ hj => by
      dsimp only
      rw [if_neg fun h => hj ((Finset.nodup_toList _).injective_get (h.symm.trans hi₀.symm)),
        zero_mul]) (by simp)]
    dsimp only
    rw [if_pos hi₀.symm, one_mul, hi₀]
    simpa using hε

/-- The zero map is none. -/
theorem not_isDenseTensorProduct_zero :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ)) fun _ _ _ => 0 := by
  rintro ⟨-, h, -⟩
  have h1 := h 1 (fun _ => 1) (fun _ => 1) (fun _ => trivial) (fun _ => trivial)
    (Fintype.linearIndependent_iff.2 fun c hc i => by
      obtain rfl := Fin.fin_one_eq_zero i
      simpa using congrFun hc ()) (by funext; simp) 0
  exact one_ne_zero h1

/-- A map onto the diagonal is none: its image is not dense. -/
theorem not_isDenseTensorProduct_diagonal :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Bool → LaurentSeries ℂ))
      fun f g _ => f () * g () := by
  rintro ⟨-, -, h⟩
  classical
  obtain ⟨k, f, g, -, -, hd⟩ := h (fun b => if b then 1 else 0) trivial
    {((true, 1) : Bool × LaurentSeries ℂ), (false, 1)} (1 / 2) (by norm_num)
  have h1 := hd (true, 1) (by simp)
  have h2 := hd (false, 1) (by simp)
  simp only [Finset.sum_apply, one_mul] at h1 h2
  generalize (∑ i, f i () * g i ()).coeff 0 = z at h1 h2
  simp at h1 h2
  have := norm_sub_le (1 - z) (-z)
  simp at this
  linarith

/-- **Density is exact on finitely many points:** there every element is a sum of products. -/
theorem exists_eq_on_of_isDense {X₁ X₂ X : Type}
    {H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ)}
    {H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ)}
    {H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ)}
    {μ : (X₁ → LaurentSeries ℂ) → (X₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ}
    (h : IsDenseTensorProduct H₁ H₂ H μ) {F : X → LaurentSeries ℂ} (hF : F ∈ H) (T : Finset X) :
    ∃ (k : ℕ) (f : Fin k → X₁ → LaurentSeries ℂ) (g : Fin k → X₂ → LaurentSeries ℂ),
      (∀ i, f i ∈ H₁) ∧ (∀ i, g i ∈ H₂) ∧ ∀ x ∈ T, (∑ i, μ (f i) (g i)) x = F x :=
  QuantisationTheory.BVBFV.WeakDensity.exists_eq_on_of_isDense h hF T

/-- A line in the plane is no completed tensor product, even if each finitely many coefficients of
its points are free: the second coordinate is the first times a series with ever longer gaps. -/
theorem not_isDenseTensorProduct_sparseLine :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Bool → LaurentSeries ℂ))
      fun f g b => bif b then HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.mk fun t => if 4 ^ Nat.log 4 t = t then 1 else 0) * (f () * g ())
      else f () * g () := by
  intro h
  obtain ⟨k, f, g, -, -, hd⟩ :=
    exists_eq_on_of_isDense h (F := fun b => if b then 1 else 0) trivial {true, false}
  have h1 := hd true (by simp)
  have h2 := hd false (by simp)
  simp only [Finset.sum_apply, cond_true, cond_false, ← Finset.mul_sum] at h1 h2
  simp [h2] at h1

/-- A product that leaves the space is none: with the zero space as target the product of one and
one is outside, although the product is bilinear, injective and trivially dense. -/
theorem not_isDenseTensorProduct_outside :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ)) fun f g u => f u * g u := by
  rintro ⟨h, -, -⟩
  have h1 := congrFun ((Submodule.mem_bot _).1 (h 1 trivial 1 trivial).1) ()
  simp at h1

/-- The approximating products take their factors from the two spaces: with the zero space as
first factor nothing but zero is approximated. -/
theorem not_isDenseTensorProduct_zeroFactor :
    ¬ IsDenseTensorProduct (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ)) fun f g u => f u * g u := by
  rintro ⟨-, -, h⟩
  obtain ⟨k, f, g, hf, -, hd⟩ := h 1 trivial {(((), 1) : Unit × LaurentSeries ℂ)} (1 / 2) (by norm_num)
  have h1 := hd ((), 1) (by simp)
  simp [fun i => (Submodule.mem_bot _).1 (hf i)] at h1
  norm_num at h1

/-- A map that is not linear is none. -/
theorem not_isDenseTensorProduct_cube :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      fun f g u => f u * f u * f u * g u := by
  rintro ⟨h, -, -⟩
  have h1 := congrFun ((h 1 trivial 1 trivial).2.1 1 trivial 1) ()
  simp at h1
  norm_num at h1
  rw [← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 8,
    ← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 2] at h1
  exact absurd (HahnSeries.C_injective h1) (by norm_num)

/-- A map that is linear in the first function only is none. -/
theorem not_isDenseTensorProduct_cubeSecond :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      fun f g u => f u * (g u * g u * g u) := by
  rintro ⟨h, -, -⟩
  have h1 := congrFun ((h 1 trivial 1 trivial).2.2 1 trivial 1) ()
  simp at h1
  norm_num at h1
  rw [← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 8,
    ← map_ofNat (HahnSeries.C : ℂ →+* LaurentSeries ℂ) 2] at h1
  exact absurd (HahnSeries.C_injective h1) (by norm_num)

/-- The approximating products take their second factors from the second space. -/
theorem not_isDenseTensorProduct_zeroSecondFactor :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ)) fun f g u => f u * g u := by
  rintro ⟨-, -, h⟩
  obtain ⟨k, f, g, -, hg, hd⟩ := h 1 trivial {(((), 1) : Unit × LaurentSeries ℂ)} (1 / 2) (by norm_num)
  have h1 := hd ((), 1) (by simp)
  simp [fun i => (Submodule.mem_bot _).1 (hg i)] at h1
  norm_num at h1

/-- A map that is linear over the constants but not over the Laurent series is none: doubling
the coefficient of `ħ ^ 0` of the second function. -/
theorem not_isDenseTensorProduct_semilinear :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      fun f g u => f u * (g u + HahnSeries.C ((g u).coeff 0)) := by
  rintro ⟨h, -, -⟩
  have h1 := congrFun ((h 1 trivial 1 trivial).2.2 0 trivial (HahnSeries.single 1 1)) ()
  have h2 := congrArg (fun z : LaurentSeries ℂ => z.coeff 1) h1
  simp [mul_add] at h2

/-- Injectivity is asked on sums, not only on simple products: multiplication of two linear
polynomials has no zero divisors and is onto the quadratic ones, but is symmetric in the two. -/
theorem not_isDenseTensorProduct_linearPolynomials :
    ¬ IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Bool → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Bool → LaurentSeries ℂ))
      (⊤ : Submodule (LaurentSeries ℂ) (Option Bool → LaurentSeries ℂ))
      fun f g o => o.elim (f false * g true + f true * g false) fun b => f b * g b := by
  rintro ⟨-, hinj, -⟩
  let u : Bool → Bool → LaurentSeries ℂ := fun b x => if x = b then 1 else 0
  have hu : LinearIndependent (LaurentSeries ℂ) ![u false, u true] :=
    LinearIndependent.pair_iff.2 fun s t h => by
      have h₁ := congrFun h false
      have h₂ := congrFun h true
      simp [u] at h₁ h₂
      exact ⟨h₁, h₂⟩
  have hz : u true = 0 := hinj 2 ![u false, u true] ![u true, -u false] (fun _ => trivial)
    (fun _ => trivial) hu (funext fun o => by rcases o with - | (- | -) <;> simp [u]) 0
  simpa [u] using congrFun hz true

/-- Only elements of the two spaces are asked to be independent: the zero map makes the zero
space a tensor product with a zero factor. -/
theorem isDenseTensorProduct_bot :
    IsDenseTensorProduct (⊤ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ))
      (⊥ : Submodule (LaurentSeries ℂ) (Unit → LaurentSeries ℂ)) fun _ _ _ => 0 := by
  refine ⟨fun f _ g _ => ⟨(Submodule.mem_bot _).2 rfl, fun f' _ a => funext fun u => by simp,
    fun g' _ a => funext fun u => by simp⟩,
    fun k f g _ hg _ _ i => (Submodule.mem_bot _).1 (hg i),
    fun F hF S ε hε => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun p _ => ?_⟩⟩
  simpa [(Submodule.mem_bot _).1 hF] using hε

/-- A state on the empty part is constant. -/
theorem eq_smul_one_of_mem_supportedStates_empty {oN : Manifold.Orientation (𝓡 n) N}
    {F : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ supportedStates ι Empty aPart Empty.elim oN ∅) : F = F [] • one := by
  funext l
  rcases l with _ | ⟨⟨⟨_, _, r⟩ | ⟨b, I, q⟩, α⟩, l⟩
  · simp [one]
  · exact r.elim
  · simpa [one] using hF.2 [] l b I q α fun y hy => absurd hy (Set.notMem_empty y)

/-- **All states are the completed tensor product of those on the whole and on the empty part.** -/
theorem isDenseTensorProduct_supportedStates (oN : Manifold.Orientation (𝓡 n) N) :
    IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN Set.univ)
      (supportedStates ι Empty aPart Empty.elim oN ∅)
      (stateSpace ι aPart Empty Empty.elim oN) mul := by
  rw [supportedStates_univ]
  have hmul : ∀ f, ∀ g ∈ supportedStates ι Empty aPart Empty.elim oN ∅,
      mul f g = g [] • f := fun f g hg => by
    conv_lhs => rw [eq_smul_one_of_mem_supportedStates_empty hg, _root_.BVBFV.mul_smul', _root_.BVBFV.mul_one']
  refine ⟨fun f hf g hg => ⟨?_, fun f' _ a => ?_, fun g' _ a => ?_⟩,
    fun k f g _ hg hind hs i => ?_,
    fun F hF S ε hε => ⟨1, fun _ => F, fun _ => one, fun _ => hF,
      fun _ => one_mem_supportedStates oN ∅, fun p _ => ?_⟩⟩
  · rw [hmul f g hg]
    exact Submodule.smul_mem _ _ hf
  · rw [_root_.BVBFV.add_mul', _root_.BVBFV.smul_mul']
  · rw [_root_.BVBFV.mul_add', _root_.BVBFV.mul_smul']
  · simp only [hmul _ _ (hg _)] at hs
    rw [eq_smul_one_of_mem_supportedStates_empty (hg i),
      Fintype.linearIndependent_iff.1 hind _ hs i, zero_smul]
  · simpa [_root_.BVBFV.mul_one'] using hε

/-- **On finitely many points all states are the completed tensor product** of the states on any
part and those on the other points. -/
theorem isDenseTensorProduct_finitePoints {N : Type} [TopologicalSpace N] [DiscreteTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N] [IsManifold (𝓡 0) ∞ N] [T2Space N]
    [CompactSpace N] [Finite N] {ι : Type} {aPart : Set N} (oN : Manifold.Orientation (𝓡 0) N)
    (s : Set N) :
    IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN s)
      (supportedStates ι Empty aPart Empty.elim oN sᶜ)
      (stateSpace ι aPart Empty Empty.elim oN) mul :=
  isDenseTensorProduct_of_dim_zero oN s

/-- **In positive dimension:** for every union of components `s` the states on `s` and those off it
make all states their completed tensor product. -/
theorem isDenseTensorProduct_components [Fintype ι] (hn : 1 ≤ n) (hA : IsClopen aPart)
    (oN : Manifold.Orientation (𝓡 n) N) {s : Set N} (hs : IsClopen s) :
    IsDenseTensorProduct (supportedStates ι Empty aPart Empty.elim oN s)
      (supportedStates ι Empty aPart Empty.elim oN sᶜ)
      (stateSpace ι aPart Empty Empty.elim oN) mul :=
  QuantisationTheory.BVBFV.Union.isDenseTensorProduct_supportedStates hn oN hA hs

/-- **Two points:** all states are the completed tensor product of those that see the fields on
the left one and those that see the fields on the right one. -/
theorem isDenseTensorProduct_ends (oN : Manifold.Orientation (𝓡 0) Ends) :
    IsDenseTensorProduct (supportedStates Unit Empty (∅ : Set Ends) Empty.elim oN {left})
      (supportedStates Unit Empty (∅ : Set Ends) Empty.elim oN {right})
      (stateSpace Unit (∅ : Set Ends) Empty Empty.elim oN) mul := by
  have h : ({left} : Set Ends)ᶜ = {right} := by
    ext y
    rcases y with y | y <;> simp [left, right, Subsingleton.elim y 0]
  exact h ▸ isDenseTensorProduct_finitePoints oN {left}

/-- **A disjoint union:** `tensorState` makes the states on two points the completed tensor
product of the states on the left and on the right one; in particular it gives states. -/
theorem isDenseTensorProduct_tensorState_ends (oN : Manifold.Orientation (𝓡 0) Ends) :
    IsDenseTensorProduct (stateSpace Unit (∅ : Set Pt) Empty Empty.elim oPt)
      (stateSpace Unit (∅ : Set Pt) Empty Empty.elim oPt)
      (stateSpace Unit (∅ : Set Ends) Empty Empty.elim oN)
      (tensorState (toPoint Sum.inl contMDiff_left) (toPoint Sum.inr contMDiff_right)) := by
  have he : (fun r : Empty => (r.elim : Option Empty)) = some := funext fun r => r.elim
  have h := QuantisationTheory.BVBFV.isDenseTensorProduct_tensorState (ι := Unit)
    (aPart := (∅ : Set Ends)) (a₁ := (∅ : Set Pt)) (a₂ := (∅ : Set Pt))
    (j := (Sum.inl : Pt → Ends)) (hj := contMDiff_left) (ha := Set.preimage_empty.symm)
    (j₂ := (Sum.inr : Pt → Ends)) (hj₂ := contMDiff_right) (ha₂ := Set.preimage_empty.symm)
    (oN := oN) (oN₁ := oPt) (oN₂ := oPt) Sum.inl_injective Sum.inr_injective
    Set.compl_range_inl.symm
  simp only [toPoint, he] at h ⊢
  exact h

/-- The product of two states is a state on the disjoint union. -/
theorem tensorState_fieldValue_mem_stateSpace (oN : Manifold.Orientation (𝓡 0) Ends) :
    tensorState (toPoint Sum.inl contMDiff_left) (toPoint Sum.inr contMDiff_right)
      fieldValue fieldValue ∈ stateSpace Unit (∅ : Set Ends) Empty Empty.elim oN :=
  ((isDenseTensorProduct_tensorState_ends oN).1 _ fieldValue_mem_stateSpace _
    fieldValue_mem_stateSpace).1

/-- **In positive dimension the product of states on two parts is a state:** the part with the
`A`-representation is a union of components. -/
theorem mul_mem_stateSpace_of_supportedStates (hn : 1 ≤ n) (hA : IsClopen aPart)
    {oN : Manifold.Orientation (𝓡 n) N} {s : Set N}
    {F G : List (boundarySpace n N ι aPart).Point → LaurentSeries ℂ}
    (hF : F ∈ supportedStates ι Empty aPart Empty.elim oN s)
    (hG : G ∈ supportedStates ι Empty aPart Empty.elim oN sᶜ) :
    mul F G ∈ stateSpace ι aPart Empty Empty.elim oN :=
  QuantisationTheory.BVBFV.mul_mem_stateSpace hn hA hF.1 hG.1

end FieldTheoryResults.BVBFV.StateProductSanity

end
