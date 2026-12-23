import Canon.Lemmas.DerivedGeometry.Laft.CoverForms

/-!
# Postnikov squares are functorial in maps into forms

Over a field the map of stages `n + 1` given by a map into forms carries the top cycles into
forms with coefficients in the top cycles and the augmentation ideal to zero modulo itself, so
the square-zero squares of the steps form families of diagrams functorial in maps into forms.

## Main definitions and results

* `DerivedGeometry.isCarried_stageForms`: the ideals of a step are carried.
* `DerivedGeometry.postnikovSquareForms`: the family of the squares of step `n`.
-/

universe u

open CategoryTheory Limits DirectSum Opposite CommDGAlgCat TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {A B : CommDGAlgCat.{u} k} (hA : ∀ i < 0, A.obj.deg i = ⊥)
  (hB : ∀ i < 0, B.obj.deg i = ⊥) {d : SimplexCategoryᵒᵖ}

/-- A cycle of the top degree of forms with coefficients in a stage has its coefficients in the
top cycles. -/
theorem mem_span_of_cycle (n : ℕ) {y : ((tensorForms (postnikov hB (n + 1))).obj d).obj.carrier}
    (hy : y ∈ ((tensorForms (postnikov hB (n + 1))).obj d).obj.deg ((n : ℤ) + 1))
    (hdy : ((tensorForms (postnikov hB (n + 1))).obj d).obj.d y = 0) :
    y ∈ Submodule.span k {z | ∃ (i : (postnikov hB (n + 1)).obj.carrier) (ω : _),
      i ∈ (postnikovSquareZero hB n).ker ∧ tm i ω = z} := by
  classical
  let T := postnikov hB (n + 1)
  let W := (polynomialForms k).obj d
  let ι := (T.obj.deg ((n : ℤ) + 1)).subtype
  let of := (GradedTensorProduct.of k T.obj.deg W.obj.deg).toLinearMap
  let τ : T.obj.deg ((n : ℤ) + 1) ⊗[k] W.obj.carrier →ₗ[k] TensorCarrier T W :=
    of ∘ₗ LinearMap.rTensor W.obj.carrier ι
  let δ := T.obj.d ∘ₗ ι
  let π : T.obj.carrier →ₗ[k] T.obj.carrier :=
    (T.obj.deg (n : ℤ)).subtype ∘ₗ DirectSum.component k ℤ _ (n : ℤ) ∘ₗ
      (decomposeLinearEquiv T.obj.deg).toLinearMap
  have hπ : ∀ x, π x = (decompose T.obj.deg x (n : ℤ) : T.obj.carrier) := fun _ => rfl
  obtain ⟨Y, rfl⟩ : ∃ Y, τ Y = y := by
    refine LinearMap.mem_range.1 ?_
    clear hdy
    change (y : TensorCarrier T W) ∈ τ.range
    induction hy using Submodule.span_induction with
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha => exact Submodule.smul_mem _ c ha
    | mem x hx =>
      obtain ⟨p, q, a, ω, hpq, ha, hω, rfl⟩ := hx
      rcases lt_or_ge 0 q with hq | hq
      · have h0 : ω = 0 := (Submodule.mem_bot k).1
          ((PolynomialForm.deg_of_pos (k := k) (m := d.unop.len) hq) ▸ hω)
        rw [h0, tm_zero]
        exact zero_mem _
      · rcases eq_or_ne p ((n : ℤ) + 1) with rfl | hp
        · exact ⟨⟨a, ha⟩ ⊗ₜ ω, rfl⟩
        · rw [eq_zero_of_lt_deg hB (show ((n + 1 : ℕ) : ℤ) < p by push_cast; omega) ha, zero_tm]
          exact zero_mem _
  have hσ : ∀ Z, of (LinearMap.rTensor W.obj.carrier δ Z) =
      (of ∘ₗ LinearMap.rTensor W.obj.carrier π ∘ₗ
        (GradedTensorProduct.of k T.obj.deg W.obj.deg).symm.toLinearMap) (tensorD T W (τ Z)) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a ω =>
      show tm (T.obj.d a.1) ω = _
      rw [show τ (a ⊗ₜ ω) = tm a.1 ω from rfl, tensorD_tm ω a.2, map_add, map_zsmul]
      show tm (T.obj.d a.1) ω =
        tm (π (T.obj.d a.1)) ω + _ • tm (π a.1) (W.obj.d ω)
      have h₁ : π (T.obj.d a.1) = T.obj.d a.1 := by
        rw [hπ, decompose_of_mem_same T.obj.deg]
        simpa using T.obj.d_mem a.2
      have h₂ : π a.1 = 0 := by rw [hπ, decompose_of_mem_ne T.obj.deg a.2 (by omega)]
      rw [h₁, h₂, zero_tm, smul_zero, add_zero]
  have hY : LinearMap.rTensor W.obj.carrier δ Y = 0 := by
    apply (GradedTensorProduct.of k T.obj.deg W.obj.deg).injective
    rw [map_zero]
    exact (hσ Y).trans ((congrArg _ hdy).trans (map_zero _))
  have hex : Function.Exact δ.ker.subtype δ := LinearMap.exact_subtype_ker_map δ
  have hW := Module.Flat.rTensor_exact (R := k) W.obj.carrier
    (N := δ.ker) (N' := T.obj.deg ((n : ℤ) + 1)) (N'' := T.obj.carrier)
  obtain ⟨Z, rfl⟩ := (hW hex Y).1 hY
  clear hy hdy hY
  induction Z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb =>
    simp only [map_add]
    exact Submodule.add_mem _ ha hb
  | tmul z ω =>
    refine Submodule.subset_span ⟨z.1.1, ω,
      DGQuotient.mem_homogeneousIdeal_of_mem (hl := mul_mem_topCycles hB n)
        (hr := mul_mem_topCycles' hB n) (i := (n : ℤ) + 1) ?_, rfl⟩
    rw [topCycles, if_pos rfl]
    exact ⟨z.1.2, z.2⟩

variable (ψ : A ⟶ (tensorForms B).obj d) (n : ℕ)

/-- The map of stages `n + 1` carries the ideals of the step. -/
theorem isCarried_stageForms :
    (postnikovSquareZero hA n).IsCarried (postnikovSquareZero hB n)
      (stageForms hA hB ψ (n + 1)) where
  map_ker x hx := by
    classical
    replace hx : x ∈ DGQuotient.homogeneousIdeal (topCycles hA n) (mul_mem_topCycles hA n)
      (mul_mem_topCycles' hA n) := hx
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := DGQuotient.component_mem_of_mem_homogeneousIdeal (topCycles_le hA n) hx i
    obtain h₀ | ⟨rfl, hd⟩ := mem_topCycles hA h
    · rw [h₀, map_zero]
      exact Submodule.zero_mem _
    · refine mem_span_of_cycle hB n ((stageForms hA hB ψ (n + 1)).hom.map_mem
        (topCycles_le hA n _ h)) ?_
      rw [← (stageForms hA hB ψ (n + 1)).hom.map_d, hd, map_zero]
  map_ann x hx := by
    classical
    replace hx : x ∈ DGQuotient.homogeneousIdeal (augmentationDeg hA (n + 1))
      (mul_mem_augmentationDeg hA (n + 1)) (mul_mem_augmentationDeg' hA (n + 1)) := hx
    let S' := postnikovSquareZero hB n
    let g := stageForms hA hB ψ (n + 1) ≫
      (tensorFormsHom (DGQuotient.commQuotientMap S'.isDGIdeal_ann)).app d
    have hU : ∀ i, (0 : ℤ) < i → ∀ z ∈ ((tensorForms (DGQuotient.commQuotient
        S'.isDGIdeal_ann)).obj d).obj.deg i, z = 0 := fun i hi z hz =>
      eq_zero_of_mem_tensorForms_deg (fun j hj t ht => by
        obtain ⟨a, ha, rfl⟩ := DGQuotient.exists_commQuotientMap_eq ht
        refine DGQuotient.commQuotientMap_eq_zero_iff.2
          (show a ∈ DGQuotient.homogeneousIdeal (augmentationDeg hB (n + 1))
            (mul_mem_augmentationDeg hB (n + 1)) (mul_mem_augmentationDeg' hB (n + 1)) from
              DGQuotient.mem_homogeneousIdeal_of_mem (i := j) ?_)
        rwa [augmentationDeg, if_neg (by omega)]) hi hz
    rw [← sum_support_decompose (postnikov hA (n + 1)).obj.deg x, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := DGQuotient.component_mem_of_mem_homogeneousIdeal (augmentationDeg_le hA (n + 1)) hx i
    change g.hom.toAlgHom _ = 0
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · rw [eq_zero_of_connective (postnikov_connective hA (n + 1)) hi
        (augmentationDeg_le hA (n + 1) i h), map_zero]
    · rw [augmentationDeg, if_pos rfl] at h
      obtain ⟨w, hw, e⟩ := h
      rw [← e, g.hom.map_d, hU 1 one_pos _ (g.hom.map_mem hw), map_zero]
    · exact hU i hi _ (g.hom.map_mem (augmentationDeg_le hA (n + 1) i h))

section Square

variable {R S T : (semifreeAlgebras k).Obj}

/-- The ideals of a step are carried by the map of stages of semifree algebras. -/
theorem isCarried_semifree (ψ : R.1 ⟶ (tensorForms S.1).obj d) (n : ℕ) :
    (postnikovSquareZero (toStrictSemifree R).deg_eq_bot n).IsCarried
      (postnikovSquareZero (toStrictSemifree S).deg_eq_bot n)
      (stageForms (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ (n + 1)) :=
  isCarried_stageForms _ _ ψ n

/-- The maps of a square with its apex given by a map into forms. -/
def squareFormsVertex (n : ℕ) (ψ : R.1 ⟶ (tensorForms S.1).obj d) : ∀ x,
    ((squareCones n).obj (toStrictSemifree R)).obj x ⟶
      (tensorForms (((squareCones n).obj (toStrictSemifree S)).obj x)).obj d
  | WithInitial.star => stageForms _ _ ψ (n + 1)
  | WithInitial.of WalkingCospan.left => SquareZeroIdeals.coverForms (isCarried_semifree ψ n)
  | WithInitial.of WalkingCospan.right =>
    quotientForms _ _ _ (isCarried_semifree ψ n).map_ann
  | WithInitial.of WalkingCospan.one => SquareZeroIdeals.baseForms (isCarried_semifree ψ n)

open SquareZeroIdeals in
/-- The maps of a square are natural. -/
theorem squareFormsVertex_natural (n : ℕ) (ψ : R.1 ⟶ (tensorForms S.1).obj d)
    {x y : WithInitial Limits.WalkingCospan} (f : x ⟶ y) :
    ((squareCones n).obj (toStrictSemifree R)).map f ≫ squareFormsVertex n ψ y =
      squareFormsVertex n ψ x ≫
        (tensorFormsHom (((squareCones n).obj (toStrictSemifree S)).map f)).app d := by
  have hid : ∀ {P Q : CommDGAlgCat.{u} k} (a : P ⟶ (tensorForms Q).obj d),
      𝟙 P ≫ a = a ≫ (tensorFormsHom (𝟙 Q)).app d := fun a => by
    rw [Category.id_comp, tensorFormsHom_id, NatTrans.id_app, Category.comp_id]
  have hc := isCarried_semifree ψ n
  let S₁ := postnikovSquareZero (toStrictSemifree R).deg_eq_bot n
  let S₂ := postnikovSquareZero (toStrictSemifree S).deg_eq_bot n
  match x, y, f with
  | WithInitial.star, WithInitial.star, _ => exact hid _
  | WithInitial.star, WithInitial.of WalkingCospan.left, _ => exact incl_coverForms hc
  | WithInitial.star, WithInitial.of WalkingCospan.right, _ =>
    exact commQuotientMap_quotientForms _ _ _ hc.map_ann
  | WithInitial.star, WithInitial.of WalkingCospan.one, _ =>
    show (S₁.incl ≫ S₁.toBase) ≫ baseForms hc = _ ≫ (tensorFormsHom (S₂.incl ≫ S₂.toBase)).app d
    rw [Category.assoc, toBase_baseForms, incl_coverForms_assoc, tensorFormsHom_comp,
      NatTrans.comp_app]
    rfl
  | WithInitial.of a, WithInitial.of b, f =>
    cases (f : a ⟶ b) with
    | id => exact hid _
    | term j =>
      cases j
      · exact toBase_baseForms hc
      · exact bottom_baseForms hc

end Square

variable (k) in
/-- The squares of step `n` of the Postnikov towers of semifree algebras over a field, with their
apexes, as a family functorial in maps into forms. -/
def postnikovSquareForms (n : ℕ) : FormsFamily k (WithInitial Limits.WalkingCospan) :=
  FormsFamily.ofVertices (fun R => (squareCones n).obj (toStrictSemifree R))
    (fun {_ _ _} ψ => squareFormsVertex n ψ)
    (fun {_ _ _} ψ {_ _} f => squareFormsVertex_natural n ψ f)
    (fun {R S d d'} θ ψ x => by
      have h := stageForms_map (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ
        (n + 1) θ
      have hθ := isCarried_semifree (ψ ≫ (tensorForms S.1).map θ) n
      have hc := isCarried_semifree ψ n
      match x with
      | WithInitial.star => exact h
      | WithInitial.of WalkingCospan.left =>
        revert hθ
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hθ => SquareZeroIdeals.coverForms_map hc θ hθ
      | WithInitial.of WalkingCospan.right =>
        revert hθ
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hθ => quotientForms_map _ _ _ hc.map_ann θ hθ.map_ann
      | WithInitial.of WalkingCospan.one =>
        revert hθ
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hθ => SquareZeroIdeals.baseForms_map hc θ hθ)
    (fun R d x => by
      have h := stageForms_constants (toStrictSemifree R).deg_eq_bot (n + 1) d
      have hc := isCarried_semifree (constants R.1 d) n
      match x with
      | WithInitial.star => exact h
      | WithInitial.of WalkingCospan.left =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => SquareZeroIdeals.coverForms_constants hc
      | WithInitial.of WalkingCospan.right =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => quotientForms_constants _ d hc.map_ann
      | WithInitial.of WalkingCospan.one =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => SquareZeroIdeals.baseForms_constants hc)
    (fun {R S T d} ψ φ x => by
      have h := stageForms_comp (toStrictSemifree R).deg_eq_bot (toStrictSemifree S).deg_eq_bot ψ
        (n + 1) (toStrictSemifree T).deg_eq_bot φ
      have hψ := isCarried_semifree ψ n
      have hφ := isCarried_semifree φ n
      have hc := isCarried_semifree (ψ ≫ descForms φ ((formsIncl T.1).app d)) n
      match x with
      | WithInitial.star => exact h
      | WithInitial.of WalkingCospan.left =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => SquareZeroIdeals.coverForms_comp hψ hφ hc
      | WithInitial.of WalkingCospan.right =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => quotientForms_comp _ _ _ hψ.map_ann _ _ hφ.map_ann hc.map_ann
      | WithInitial.of WalkingCospan.one =>
        revert hc
        dsimp only [squareFormsVertex]
        simp only [h]
        exact fun hc => SquareZeroIdeals.baseForms_comp hψ hφ hc)

end DerivedGeometry

end
