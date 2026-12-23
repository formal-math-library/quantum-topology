import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelClasses
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsCells
import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellStep

/-!
# Forms on a product of two simplices relative to both boundaries

Let `S` be a commutative dg algebra over a `ℚ`-algebra. A form on `Δᵐ × Δⁿ` that vanishes on both
boundaries and has a multiple of the class of `Δⁿ` as differential is a multiple of that class
plus a boundary, both vanishing on the boundaries, and such a form is the face `0` of one on
`Δᵐ⁺¹ × Δⁿ` that vanishes on all other faces.

* `DerivedGeometry.IsRelative`: vanishing on both boundaries.
* `DerivedGeometry.exists_class_correction`, `DerivedGeometry.exists_relative_extension`.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k)

/-- Restriction of `S ⊗ Ω(Δᵐ)` to the faces; zero for a point. -/
def boundaryRestriction (m : ℕ) : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier →ₗ[k]
    (Fin (m + 1) → ((tensorForms S).obj (op ⦋m - 1⦌)).obj.carrier) :=
  match m with
  | 0 => 0
  | m + 1 => LinearMap.pi fun j =>
      ((tensorForms S).map (SimplexCategory.δ j : ⦋m⦌ ⟶ ⦋m + 1⦌).op).hom.toAlgHom.toLinearMap

variable {S} {m n : ℕ}

/-- A form on `Δᵐ × Δⁿ` that vanishes on both boundaries. -/
def IsRelative (z : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier) : Prop :=
  LinearMap.rTensor (PolynomialForm k n) (boundaryRestriction S m)
      (formsCoefficients ((tensorForms S).obj (op ⦋m⦌)) n z) = 0 ∧
    HasNoFaces (A := PolynomialForm.formsTensor k ((tensorForms S).obj (op ⦋m⦌)).obj.carrier)
      (formsCoefficients ((tensorForms S).obj (op ⦋m⦌)) n z)

theorem rTensor_boundaryRestriction_eq_zero_iff
    {z : (biForms S (op ⦋m + 1⦌) (op ⦋n⦌)).obj.carrier} :
    LinearMap.rTensor (PolynomialForm k n) (boundaryRestriction S (m + 1))
        (formsCoefficients ((tensorForms S).obj (op ⦋m + 1⦌)) n z) = 0 ↔
      ∀ j, ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
        (op ⦋n⦌)).hom.toAlgHom z = 0 := by
  refine ⟨fun h j => ?_, fun h => rTensor_pi_eq_zero _ _ fun j => ?_⟩
  · apply (formsCoefficients _ n).injective
    rw [formsCoefficients_tensorFormsHom, map_zero]
    have e := congrArg (LinearMap.rTensor (PolynomialForm k n)
      (LinearMap.proj (R := k) (φ := fun _ : Fin (m + 2) =>
        ((tensorForms S).obj (op ⦋m⦌)).obj.carrier) j)) h
    rwa [← LinearMap.rTensor_comp_apply, boundaryRestriction, LinearMap.proj_pi, map_zero] at e
  · rw [← formsCoefficients_tensorFormsHom, h j, map_zero]

theorem hasNoFaces_biForms_iff {d : SimplexCategoryᵒᵖ}
    {z : (biForms S d (op ⦋n + 1⦌)).obj.carrier} :
    HasNoFaces (A := PolynomialForm.formsTensor k ((tensorForms S).obj d).obj.carrier)
        (formsCoefficients ((tensorForms S).obj d) (n + 1) z) ↔
      ∀ l, ((tensorForms ((tensorForms S).obj d)).map
        (SimplexCategory.δ l).op).hom.toAlgHom z = 0 :=
  ⟨fun h l => (formsCoefficients _ n).injective
      ((formsCoefficients_δ _ l z).trans ((h l).trans (map_zero _).symm)),
    fun h l => (formsCoefficients_δ _ l z).symm.trans
      ((congrArg (formsCoefficients _ n) (h l)).trans (map_zero _))⟩

theorem biFormsSwap_apply_swap (d e : SimplexCategoryᵒᵖ) (z : (biForms S d e).obj.carrier) :
    (biFormsSwap S e d).hom.toAlgHom ((biFormsSwap S d e).hom.toAlgHom z) = z :=
  congrArg (fun f : biForms S d e ⟶ biForms S d e => f.hom.toAlgHom z)
    (biFormsSwap_biFormsSwap d e)

theorem biFormsSwap_tensorFormsHom {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (e : SimplexCategoryᵒᵖ) (z : (biForms S d e).obj.carrier) :
    (biFormsSwap S d' e).hom.toAlgHom
        (((tensorFormsHom ((tensorForms S).map θ)).app e).hom.toAlgHom z) =
      ((tensorForms ((tensorForms S).obj e)).map θ).hom.toAlgHom
        ((biFormsSwap S d e).hom.toAlgHom z) :=
  congrArg (fun f : biForms S d e ⟶ biForms S e d' => f.hom.toAlgHom z)
    (biFormsSwap_naturality θ e)

theorem biFormsSwap_map {e e' : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (d : SimplexCategoryᵒᵖ)
    (z : (biForms S d e).obj.carrier) :
    (biFormsSwap S d e').hom.toAlgHom
        (((tensorForms ((tensorForms S).obj d)).map φ).hom.toAlgHom z) =
      ((tensorFormsHom ((tensorForms S).map φ)).app d).hom.toAlgHom
        ((biFormsSwap S d e).hom.toAlgHom z) := by
  have h := biFormsSwap_tensorFormsHom φ d ((biFormsSwap S d e).hom.toAlgHom z)
  rw [biFormsSwap_apply_swap] at h
  rw [← h, biFormsSwap_apply_swap]

/-- Vanishing on both boundaries is symmetric in the simplices. -/
theorem IsRelative.swap {z : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier} (hz : IsRelative z) :
    IsRelative ((biFormsSwap S (op ⦋m⦌) (op ⦋n⦌)).hom.toAlgHom z) := by
  constructor
  · cases n with
    | zero => simp [boundaryRestriction]
    | succ r =>
      refine rTensor_boundaryRestriction_eq_zero_iff.2 fun l => ?_
      rw [← biFormsSwap_map, hasNoFaces_biForms_iff.1 hz.2 l, map_zero]
  · cases m with
    | zero => trivial
    | succ r =>
      refine hasNoFaces_biForms_iff.2 fun j => ?_
      rw [← biFormsSwap_tensorFormsHom, rTensor_boundaryRestriction_eq_zero_iff.1 hz.1 j, map_zero]

/-- The homogeneous parts of a form relative to both boundaries are relative. -/
theorem IsRelative.decompose {z : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier} (hz : IsRelative z)
    (i : ℤ) :
    IsRelative (DirectSum.decompose (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.deg z i).1 := by
  constructor
  · cases m with
    | zero => simp [boundaryRestriction]
    | succ r =>
      refine rTensor_boundaryRestriction_eq_zero_iff.2 fun j => ?_
      rw [CommDGAlgCat.map_decompose, rTensor_boundaryRestriction_eq_zero_iff.1 hz.1 j,
        DirectSum.decompose_zero]
      rfl
  · cases n with
    | zero => trivial
    | succ r =>
      refine hasNoFaces_biForms_iff.2 fun j => ?_
      rw [CommDGAlgCat.map_decompose, hasNoFaces_biForms_iff.1 hz.2 j,
        DirectSum.decompose_zero]
      rfl

/-- A form relative to both boundaries is the face `0` in the first simplex of one that vanishes
on the other faces and on the boundary of the second. -/
theorem exists_relative_extension {N : ℤ} {y : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier}
    (hy : y ∈ (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.deg N) (hr : IsRelative y) :
    ∃ Y ∈ (biForms S (op ⦋m + 1⦌) (op ⦋n⦌)).obj.deg N,
      (∀ j, ((tensorFormsHom ((tensorForms S).map (SimplexCategory.δ j).op)).app
          (op ⦋n⦌)).hom.toAlgHom Y = if j = 0 then y else 0) ∧
        HasNoFaces
          (A := PolynomialForm.formsTensor k ((tensorForms S).obj (op ⦋m + 1⦌)).obj.carrier)
          (formsCoefficients ((tensorForms S).obj (op ⦋m + 1⦌)) n Y) := by
  let T := (tensorForms S).obj (op ⦋n⦌)
  let y' := (biFormsSwap S (op ⦋m⦌) (op ⦋n⦌)).hom.toAlgHom y
  have hy' : IsRelative y' := hr.swap
  obtain ⟨x, hx₀, hx⟩ : ∃ x : Fin (m + 2) → T.obj.carrier ⊗[k] PolynomialForm k m,
      x 0 = formsCoefficients T m y' ∧ ∀ j, j ≠ 0 → x j = 0 :=
    ⟨Function.update 0 0 (formsCoefficients T m y'), Function.update_self .., fun j hj =>
      Function.update_of_ne hj ..⟩
  obtain ⟨w, hfw, hw⟩ := PolynomialForm.exists_kernel_faces_eq (boundaryRestriction S n)
    (x := x) (by
      cases m with
      | zero => trivial
      | succ r =>
        intro a b _
        have key : ∀ (c : Fin (r + 3)) (i : Fin (r + 2)),
            (PolynomialForm.formsTensor k T.obj.carrier).δ i (x c) = 0 := fun c i => by
          by_cases hc : c = 0
          · subst hc; rw [hx₀]; exact hy'.2 i
          · rw [hx c hc]
            exact map_zero ((PolynomialForm.formsTensor k T.obj.carrier).δ i).hom
        exact (key _ _).trans (key _ _).symm)
    (fun j => by
      by_cases hj : j = 0
      · subst hj; rw [hx₀]; exact hy'.1
      · rw [hx j hj]; exact map_zero _)
  obtain ⟨w, rfl⟩ := (formsCoefficients T (m + 1)).surjective w
  let u := (DirectSum.decompose (biForms S (op ⦋n⦌) (op ⦋m + 1⦌)).obj.deg w N).1
  refine ⟨(biFormsSwap S (op ⦋n⦌) (op ⦋m + 1⦌)).hom.toAlgHom u,
    (biFormsSwap S _ _).hom.map_mem (DirectSum.decompose (biForms S _ _).obj.deg w N).2,
    fun j => ?_, ?_⟩
  · have e : ((tensorForms T).map (SimplexCategory.δ j).op).hom.toAlgHom w =
        if j = 0 then y' else 0 := by
      apply (formsCoefficients T m).injective
      refine (formsCoefficients_δ T j w).trans ((hw j).trans ?_)
      by_cases hj : j = 0
      · subst hj; rw [if_pos rfl, hx₀]
      · rw [if_neg hj, hx j hj]; exact (map_zero _).symm
    rw [← biFormsSwap_map, CommDGAlgCat.map_decompose, e]
    by_cases hj : j = 0
    · rw [if_pos hj, if_pos hj,
        decompose_of_mem_same _ ((biFormsSwap S (op ⦋m⦌) (op ⦋n⦌)).hom.map_mem hy)]
      exact biFormsSwap_apply_swap _ _ y
    · rw [if_neg hj, if_neg hj, DirectSum.decompose_zero]
      exact map_zero _
  · cases n with
    | zero => trivial
    | succ r =>
      refine hasNoFaces_biForms_iff.2 fun l => ?_
      rw [← biFormsSwap_tensorFormsHom, CommDGAlgCat.map_decompose,
        rTensor_boundaryRestriction_eq_zero_iff.1 hfw l, DirectSum.decompose_zero]
      exact map_zero _

variable [Algebra ℚ k] in
/-- A form relative to both boundaries whose differential is a multiple of the class by an element
relative to the boundary is a multiple of the class plus a boundary. -/
theorem exists_class_correction {β : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hβ : β ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg ((n : ℤ) - 1))
    (hfβ : boundaryRestriction S m β = 0) (hdβ : ((tensorForms S).obj (op ⦋m⦌)).obj.d β = 0)
    {D : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier}
    (hD : D ∈ (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.deg 0) (hr : IsRelative D)
    (hdD : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.d D =
      classTerm ((tensorForms S).obj (op ⦋m⦌)) n β) :
    ∃ (b : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier)
      (y : (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.carrier),
      b ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (n : ℤ) ∧ boundaryRestriction S m b = 0 ∧
        ((tensorForms S).obj (op ⦋m⦌)).obj.d b = β ∧
        y ∈ (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.deg 1 ∧ IsRelative y ∧
        D = classTerm ((tensorForms S).obj (op ⦋m⦌)) n b +
          (biForms S (op ⦋m⦌) (op ⦋n⦌)).obj.d y := by
  let T := (tensorForms S).obj (op ⦋m⦌)
  let B := biForms S (op ⦋m⦌) (op ⦋n⦌)
  let Q := boundaryRestriction S m
  let T' := (tensorForms S).obj (op ⦋m - 1⦌)
  let pQ : (Fin (m + 1) → T'.obj.carrier) →ₗ[k] (Fin (m + 1) → T'.obj.carrier) :=
    LinearMap.pi fun j => CommDGAlgCat.degreeSign T' ∘ₗ LinearMap.proj j
  let dQ : (Fin (m + 1) → T'.obj.carrier) →ₗ[k] (Fin (m + 1) → T'.obj.carrier) :=
    LinearMap.pi fun j => T'.obj.d ∘ₗ LinearMap.proj j
  have hQd : ∀ a, Q (T.obj.d a) = dQ (Q a) := fun a => by
    cases m with
    | zero => exact (map_zero dQ).symm
    | succ r => exact funext fun j => ((tensorForms S).map (SimplexCategory.δ j).op).hom.map_d a
  have hQp : ∀ a, Q (CommDGAlgCat.degreeSign T a) = pQ (Q a) := fun a => by
    cases m with
    | zero => exact (map_zero pQ).symm
    | succ r => exact funext fun j =>
        CommDGAlgCat.map_degreeSign ((tensorForms S).map (SimplexCategory.δ j).op) a
  have hQdec : ∀ a i, Q a = 0 → Q (DirectSum.decompose T.obj.deg a i).1 = 0 := fun a i ha => by
    cases m with
    | zero => rfl
    | succ r =>
      refine funext fun j => (CommDGAlgCat.map_decompose
        ((tensorForms S).map (SimplexCategory.δ j).op) a i).trans ?_
      rw [show ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom a = 0 from congrFun ha j,
        DirectSum.decompose_zero]
      rfl
  obtain ⟨b₁, hb₁, rfl⟩ := PolynomialForm.exists_kernel_primitive_of_class
    (f := Q) (p := CommDGAlgCat.degreeSign T) (dS := T.obj.d) (pT := pQ) (dT := dQ)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d T.obj.d_d hQd hQp hfβ hdβ
    hr.1 hr.2 (by rw [← formsCoefficients_d, hdD, formsCoefficients_classTerm])
  obtain ⟨a, y, hfa, hda, hfy, hy, e⟩ := PolynomialForm.exists_kernel_class_add_boundary
    (f := Q) (p := CommDGAlgCat.degreeSign T) (dS := T.obj.d) (pT := pQ) (dT := dQ)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d T.obj.d_d hQd hQp
    (x := formsCoefficients T n (D - classTerm T n b₁))
    (by rw [map_sub, map_sub, hr.1, formsCoefficients_classTerm, LinearMap.rTensor_tmul, hb₁,
      TensorProduct.zero_tmul, sub_zero])
    (by
      rw [map_sub, formsCoefficients_classTerm]
      cases n with
      | zero => trivial
      | succ r =>
        intro l
        refine (map_sub _ _ _).trans ?_
        exact (congrArg₂ (· - ·) (hr.2 l)
          (PolynomialForm.hasNoFaces_tmul_relativeClass k b₁ (r + 1) l)).trans (sub_zero _))
    (by rw [← formsCoefficients_d, map_sub, hdD, d_classTerm, sub_self, map_zero])
  obtain ⟨y, rfl⟩ := (formsCoefficients T n).surjective y
  rw [← formsCoefficients_d, ← formsCoefficients_classTerm, ← map_add] at e
  replace e : D = classTerm T n (b₁ + a) + B.obj.d y := by
    rw [map_add, add_assoc, ← (formsCoefficients T n).injective e]
    exact (add_sub_cancel _ _).symm
  refine ⟨(DirectSum.decompose T.obj.deg (b₁ + a) (n : ℤ)).1,
    (DirectSum.decompose B.obj.deg y 1).1, (DirectSum.decompose T.obj.deg _ _).2,
    hQdec _ _ (by rw [map_add, hb₁, hfa, add_zero]), ?_, (DirectSum.decompose B.obj.deg y 1).2,
    IsRelative.decompose ⟨hfy, hy⟩ 1, ?_⟩
  · rw [CommDGAlgCat.d_decompose, map_add, hda, add_zero]
    exact decompose_of_mem_same _ hβ
  · rw [CommDGAlgCat.d_decompose, sub_self]
    have h := congrArg (fun z => (DirectSum.decompose B.obj.deg z 0).1) e
    simp only [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add] at h
    rw [decompose_of_mem_same _ hD, decompose_classTerm] at h
    refine h.trans (congrArg (· + _) ?_)
    exact congrArg (fun i : ℤ => classTerm T n (DirectSum.decompose T.obj.deg (b₁ + a) i).1)
      (zero_add _)

end DerivedGeometry
