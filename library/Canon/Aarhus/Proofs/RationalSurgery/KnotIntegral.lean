/-
The Gaussian integral of a chain on a knot.
-/
import Canon.Aarhus.Proofs.RationalSurgery.KnotChain
import Canon.Lemmas.Jacobi.GaussianParts.SurgeryGlue
import Canon.Lemmas.Jacobi.GaussianParts.SplitRecolour

/-!
# The Gaussian integral of a chain on a knot

Gluing in both stages drops the wheels of the barred colours, and gluing in the first stage
alone eliminates them one after another from the last end to the first. So the integral of a chain
on a knot is, up to a factor that does not depend on the knot, the series of the knot glued with
the weights at the two corners of the inverse matrix.

## Main results

* `Aarhus.exists_component_gaussianIntegral_wheeledKnotChain`: the integral.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion

variable {q : ℕ}

/-- The product of the wheels elements at the first colours of a sequence. -/
abbrev pathWheels (col : ℕ → Colour q) (n : ℕ) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds q)) :=
  (((List.range n).map col).map (wheelsColour ℂ)).prod

/-- One more colour of the sequence. -/
theorem pathWheels_succ (col : ℕ → Colour q) (n : ℕ) :
    pathWheels col (n + 1) = wheelsColour ℂ (col n) * pathWheels col n := by
  rw [pathWheels, List.range_succ, List.map_append, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  exact coloured_mul_comm _ _

/-- **Eliminating a path of colours** from its end leaves an invertible factor and the wheels
element at its beginning. -/
theorem exists_glueSeries_pathWheels {A : Matrix (Colour q) (Colour q) ℂ} (hA : A.IsSymm)
    (col : ℕ → Colour q) (x₀ : Colour q) (n : ℕ)
    (hadj : ∀ i < n, A (col (i + 1)) x₀ = 0 ∧ ∀ j < i, A (col (i + 1)) (col j) = 0) :
    ∃ E : Space.Completed ℂ, IsUnit E ∧ ∀ (v : ℕ) (x : TangleSpace ℂ (colourKinds q)),
      x ∈ strutlessPart ℂ {x₀} v →
        glueSeries (strutPairing A) (pathWheels col (n + 1)) x =
          E * glueSeries (strutPairing A) (wheelsColour ℂ (col 0)) x := by
  induction n with
  | zero => exact ⟨1, isUnit_one, fun v x _ => by simp [pathWheels]⟩
  | succ n ih =>
    obtain ⟨E, hE, hE'⟩ := ih fun i hi => hadj i (by omega)
    refine ⟨thetaExp (-A (col (n + 1)) (col (n + 1)) / 48) *
      (wheelsPairing ℂ (A (col (n + 1)) (col n)) * E),
      (isUnit_thetaExp _).mul ((isUnit_wheelsPairing _).mul hE), fun v x hx => ?_⟩
    set S : Set (Colour q) := insert x₀ {c | c ∈ (List.range n).map col}
    rw [pathWheels_succ col (n + 1), pathWheels_succ col n,
      glueSeries_wheelsColour_mul hA (S := S)
        (fun d => strutlessPart_mono (Set.subset_insert _ _) _
          (component_prod_wheelsColour_mem _ d))
        (strutlessPart_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) _ hx) ?_ _
        (component_thetaExp_neg_div _),
      ← pathWheels_succ col n, hE' v x hx, mul_assoc, mul_assoc]
    rintro c (rfl | hc)
    · exact (hadj n (Nat.lt_succ_self n)).1
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      exact (hadj n (Nat.lt_succ_self n)).2 j (List.mem_range.1 hj)

/-- The first stage of a chain on a knot, and both stages, glue one open diagram at the first
end. -/
abbrev chainGlue {p : ℕ} (φ : TangleSpace ℂ (colourKinds (p + p)) →ₗ[ℂ] Space ℂ Empty)
    (C F : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds p))) (x₀ : Colour p) :
    TangleSpace ℂ (colourKinds 1) →ₗ[ℂ] Space.Completed ℂ :=
  (glueSeries φ (barPlainSeries C F)).comp
    (recolourHom fun _ => Fin.natAdd p x₀).toLinearMap

variable {l : ℕ} (a : Fin (l + 1) → ℤ)

/-- The barred colours of a chain and then the plain one at the last end. -/
def pathColours (l : ℕ) (i : ℕ) : Colour (l + 1 + (l + 1)) :=
  if h : i < l + 1 then Fin.castAdd (l + 1) ⟨i, h⟩ else Fin.natAdd (l + 1) (Fin.last l)

/-- The wheels of a chain on a knot are those of the path. -/
theorem barPlainSeries_chain :
    barPlainSeries ((List.finRange (l + 1)).map (wheelsColour ℂ)).prod
        (wheelsColour ℂ (Fin.last l)) = pathWheels (pathColours l) (l + 2) := by
  have h : ((List.range (l + 1)).map (pathColours l)) =
      (List.finRange (l + 1)).map (Fin.castAdd (l + 1)) := by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun i _ => dif_pos i.isLt
  rw [pathWheels_succ, pathWheels, h, barPlainSeries, map_recolourHom_prod_wheelsColour,
    map_recolourHom_wheelsColour, List.map_map, coloured_mul_comm]
  exact congrArg (fun c => wheelsColour ℂ c * _) (by simp [pathColours])

/-- The matrix of the first stage is zero between colours of the path that are not neighbours. -/
theorem firstMatrix_pathColours (i : ℕ) (hi : i < l + 1) :
    firstMatrix (complexChain a) (pathColours l (i + 1)) (Fin.natAdd (l + 1) 0) = 0 ∧
      ∀ j < i, firstMatrix (complexChain a) (pathColours l (i + 1)) (pathColours l j) = 0 := by
  have hsymm := isSymm_firstMatrix (Λ := complexChain a) ((Matrix.chain_isSymm a).map _)
  by_cases h : i + 1 < l + 1
  · simp only [pathColours, dif_pos h]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [firstMatrix_castAdd_natAdd, Matrix.one_apply_ne (by simp [Fin.ext_iff]), neg_zero]
    · rw [dif_pos (by omega : j < l + 1), firstMatrix_castAdd_castAdd]
      simp [Matrix.chain, Fin.ext_iff, show i + 1 ≠ j by omega, show i + 1 + 1 ≠ j by omega,
        show j ≠ i by omega]
  · simp only [pathColours, dif_neg h]
    refine ⟨firstMatrix_natAdd_natAdd _ _ _, fun j hj => ?_⟩
    rw [dif_pos (by omega : j < l + 1), hsymm.apply (Fin.castAdd (l + 1) ⟨j, _⟩),
      firstMatrix_castAdd_natAdd, Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega), neg_zero]

/-- The first stage alone closes up what wheeling closes up. -/
theorem exists_chainGlue_firstMatrix (t : ℂ) :
    ∃ E : Space.Completed ℂ, IsUnit E ∧ ∀ x ∈ strutFreePart ℂ 1,
      chainGlue (strutPairing (firstMatrix (complexChain a)))
          ((List.finRange (l + 1)).map (wheelsColour ℂ)).prod (wheelsColour ℂ (Fin.last l)) 0 x =
        E * vacuumGlue t x := by
  have hΛ : (complexChain a).IsSymm := (Matrix.chain_isSymm a).map _
  set M := firstMatrix (complexChain a) with hM
  have hMs : M.IsSymm := isSymm_firstMatrix hΛ
  obtain ⟨E, hE, hE'⟩ := exists_glueSeries_pathWheels hMs (pathColours l)
    (Fin.natAdd (l + 1) 0) (l + 1) (firstMatrix_pathColours a)
  set f : Colour 2 → Colour (l + 1 + (l + 1)) :=
    ![Fin.natAdd (l + 1) 0, Fin.castAdd (l + 1) 0] with hf
  set E₀ := thetaExp (-(M.submatrix f f) 1 1 / 48)
  refine ⟨E * E₀, hE.mul (isUnit_thetaExp _), fun x hx => ?_⟩
  refine eqOn_strutFreePart_one (T' := (LinearMap.mulLeft ℂ (E * E₀)).comp (vacuumGlue t))
    (fun j y hy => ?_) hx
  have h0 : pathColours l 0 = f 1 := by simp [pathColours, hf]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, recolourHom_atColour, vacuumGlue_eq, recolourHom_atColour,
    barPlainSeries_chain, hE' j _ (atColour_mem_strutlessPart _ hy), h0,
    ← map_recolourHom_wheelsColour f 1,
    show atColour ℂ (Fin.natAdd (l + 1) (0 : Colour (l + 1))) y =
      recolourHom f (atColour ℂ (0 : Colour 2) y) by rw [recolourHom_atColour]; rfl,
    glueSeries_recolourHom]
  have h10 : M (f 1) (f 0) = -1 := by
    rw [hM]
    change firstMatrix _ (Fin.castAdd (l + 1) 0) (Fin.natAdd (l + 1) 0) = _
    rw [firstMatrix_castAdd_natAdd, Matrix.one_apply_eq]
  have hs : scaledWheelsColour (-(M.submatrix f f) 1 0) (1 : Colour 2) =
      wheelsColour ℂ (1 : Colour 2) := by
    refine GradedCompletion.ext fun d => ?_
    rw [component_scaledWheelsColour, Matrix.submatrix_apply, h10, neg_neg, one_pow, one_smul]
  rw [glueSeries_wheelsColour_single (hMs.submatrix f) (isSymm_surgeryWeights 0)
    (A' := surgeryWeights 0) rfl rfl ?_ hy E₀ (component_thetaExp_neg_div _), hs, mul_assoc]
  change (0 : ℂ) = firstMatrix _ (Fin.natAdd (l + 1) 0) (Fin.natAdd (l + 1) 0)
  rw [firstMatrix_natAdd_natAdd]

/-- Both stages glue the series at the two ends through the inverse matrix. -/
theorem exists_chainGlue_stages (hdet : IsUnit (complexChain a).det) :
    ∃ E : Space.Completed ℂ, IsUnit E ∧ ∀ x ∈ strutFreePart ℂ 1,
      chainGlue (strutPairing (firstMatrix (complexChain a) +
            secondMatrix (complexChain a) (complexChain a)⁻¹))
          ((List.finRange (l + 1)).map (wheelsColour ℂ)).prod (wheelsColour ℂ (Fin.last l)) 0 x =
        E * glueSeries (strutPairing (surgeryWeights ((complexChain a)⁻¹ 0 0)))
          (scaledWheelsColour (-(complexChain a)⁻¹ (Fin.last l) 0) 1)
          (recolourHom (fun _ => 0) x) := by
  have hΛ : (complexChain a).IsSymm := (Matrix.chain_isSymm a).map _
  have hinv : ((complexChain a)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hΛ.eq]
  set M := firstMatrix (complexChain a) + secondMatrix (complexChain a) (complexChain a)⁻¹
  have hM : M = (Matrix.fromBlocks 0 0 0 (complexChain a)⁻¹).submatrix finSumFinEquiv.symm
      finSumFinEquiv.symm := firstMatrix_add_substMatrix_mul hΛ hdet
  have hMs : M.IsSymm := by
    rw [hM]
    exact Matrix.IsSymm.submatrix
      (Matrix.IsSymm.fromBlocks Matrix.isSymm_zero (Matrix.transpose_zero) hinv) _
  set f : Colour 2 → Colour (l + 1 + (l + 1)) :=
    ![Fin.natAdd (l + 1) 0, Fin.natAdd (l + 1) (Fin.last l)] with hf
  have hMf : ∀ i j, M (Fin.natAdd (l + 1) i) (Fin.natAdd (l + 1) j) = (complexChain a)⁻¹ i j :=
    fun i j => by
      rw [hM, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
  set E₀ := thetaExp (-(M.submatrix f f) 1 1 / 48)
  refine ⟨E₀, isUnit_thetaExp _, fun x hx => ?_⟩
  refine eqOn_strutFreePart_one (T' := (LinearMap.mulLeft ℂ E₀).comp
    ((glueSeries (strutPairing (surgeryWeights ((complexChain a)⁻¹ 0 0)))
      (scaledWheelsColour (-(complexChain a)⁻¹ (Fin.last l) 0) 1)).comp
        (recolourHom fun _ => 0).toLinearMap)) (fun j y hy => ?_) hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, recolourHom_atColour,
    recolourHom_atColour, barPlainSeries, map_recolourHom_prod_wheelsColour,
    map_recolourHom_wheelsColour,
    glueSeries_mul_of_rows_eq_zero hMs (S := Set.range (Fin.castAdd (l + 1))) ?_ ?_ ?_,
    show wheelsColour ℂ (Fin.natAdd (l + 1) (Fin.last l)) =
      GradedCompletion.map (recolourHom f) (recolourHom_mem_degreePart f)
        (wheelsColour ℂ (1 : Colour 2)) by rw [map_recolourHom_wheelsColour]; rfl,
    show atColour ℂ (Fin.natAdd (l + 1) (0 : Colour (l + 1))) y =
      recolourHom f (atColour ℂ (0 : Colour 2) y) by rw [recolourHom_atColour]; rfl,
    glueSeries_recolourHom,
    glueSeries_wheelsColour_single (hMs.submatrix f) (isSymm_surgeryWeights _)
      (A' := surgeryWeights ((complexChain a)⁻¹ 0 0)) rfl rfl ?_ hy E₀
      (component_thetaExp_neg_div _)]
  · rw [Matrix.submatrix_apply,
      show f 1 = Fin.natAdd (l + 1) (Fin.last l) from rfl,
      show f 0 = Fin.natAdd (l + 1) (0 : Fin (l + 1)) from rfl, hMf]
  · rw [Matrix.submatrix_apply, show f 0 = Fin.natAdd (l + 1) (0 : Fin (l + 1)) from rfl, hMf]
    rfl
  · rintro c ⟨i, rfl⟩ c'
    induction c' using Fin.addCases with
    | left j => simp [hM]
    | right j =>
      rw [hM, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
  · intro d
    change component _ d ((List.finRange (l + 1)).map
      (wheelsColour ℂ ∘ Fin.castAdd (l + 1))).prod ∈ _
    rw [← List.map_map]
    refine strutlessPart_mono ?_ _ (component_prod_wheelsColour_mem _ d)
    intro c hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨i, rfl⟩
  · change component _ 0 ((List.finRange (l + 1)).map
      (wheelsColour ℂ ∘ Fin.castAdd (l + 1))).prod = _
    rw [← List.map_map]
    exact component_zero_prod_wheelsColour _

/-- Splitting sees a factor of the first map only on series without struts. -/
theorem splitMap_congr_left {V V' T : TangleSpace ℂ (colourKinds q) →ₗ[ℂ] Space.Completed ℂ}
    (h : ∀ x ∈ strutFreePart ℂ q, V x = V' x) {x : TangleSpace ℂ (colourKinds q)}
    (hx : x ∈ strutFreePart ℂ q) :
    splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V T) x =
      splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V' T) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [splitMap_of, splitMap_of, splitSum, splitSum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : D.IsNodeColoring c
    · simp only [dif_pos hc, LinearMap.compl₁₂_apply]
      rw [h _ (Submodule.subset_span ⟨_, legsOnVertices_part D hD c hc 0, rfl⟩)]
    · simp [hc]
  | zero => simp
  | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
  | smul c u _ hu => rw [map_smul, map_smul, hu]

/-- A factor moves out of a split product. -/
theorem splitMap_mulLeft (E : Space.Completed ℂ)
    (V T : TangleSpace ℂ (colourKinds q) →ₗ[ℂ] Space.Completed ℂ)
    (x : TangleSpace ℂ (colourKinds q)) :
    splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V ((LinearMap.mulLeft ℂ E).comp T)) x =
      E * splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V T) x := by
  refine LinearMap.congr_fun (g := (LinearMap.mulLeft ℂ E).comp
    (splitMap colourKinds_ne_circledAsterisk
      ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V T))) (TangleSpace.hom_ext fun D => ?_) x
  rw [LinearMap.comp_apply, splitMap_of, splitMap_of, splitSum, splitSum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  · simp [hc, mul_left_comm]
  · simp [hc]

/-- Two splittings that differ by factors have second parts that differ by factors. -/
theorem eq_of_split_factors {V V₁ T₁ G : TangleSpace ℂ (colourKinds q) →ₗ[ℂ] Space.Completed ℂ}
    {P P₁ : TangleSpace ℂ (colourKinds q) → Space.Completed ℂ} {E₁ E₂ : Space.Completed ℂ}
    (hu : IsUnit (V 1)) (hV : ∀ x ∈ strutFreePart ℂ q, V₁ x = E₁ * V x)
    (hP : ∀ x ∈ strutFreePart ℂ q, P₁ x = E₂ * P x)
    (hG : ∀ x ∈ strutFreePart ℂ q, splitMap colourKinds_ne_circledAsterisk
      ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V G) x = P x)
    (h₁ : ∀ x ∈ strutFreePart ℂ q, P₁ x = splitMap colourKinds_ne_circledAsterisk
      ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ V₁ T₁) x)
    {x : TangleSpace ℂ (colourKinds q)} (hx : x ∈ strutFreePart ℂ q) : E₁ * T₁ x = E₂ * G x := by
  refine eq_of_splitMap_mul_eq (T := (LinearMap.mulLeft ℂ E₁).comp T₁)
    (T' := (LinearMap.mulLeft ℂ E₂).comp G) hu (fun y hy => ?_) hx
  rw [splitMap_mulLeft E₂, hG y hy, ← hP y hy, h₁ y hy]
  refine Eq.trans ?_ (splitMap_congr_left (V := (LinearMap.mulLeft ℂ E₁).comp V) (T := T₁)
    (fun z hz => (hV z hz).symm) hy)
  refine congrArg (fun β => splitMap colourKinds_ne_circledAsterisk β y)
    (LinearMap.ext₂ fun u v => ?_)
  simp only [LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mul_apply']
  ring

/-- The part that wheeling closes up is a unit at the empty diagram. -/
theorem isUnit_vacuumGlue_one (t : ℂ) :
    IsUnit (vacuumGlue t (1 : TangleSpace ℂ (colourKinds 1))) := by
  refine GradedCompletion.isUnit_of_component_zero_eq_one _ ?_
  rw [vacuumGlue_eq, map_one, component_glueSeries, Finset.sum_range_one,
    GaussianParts.component_zero_wheelsColour, mul_one, strutPairing_one_eq,
    Space.vertexProj_of_mem ℂ _ ?_]
  exact Space.one_mem_trivalentPart ℂ

/-- **The integral of a chain on a knot**, up to a factor that does not see the knot. -/
theorem exists_component_gaussianIntegral_wheeledKnotChain
    (hdet : IsUnit (complexChain a).det) :
    ∃ κ : Space.Completed ℂ, IsUnit κ ∧
      ∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ),
        component _ n (gaussianIntegral (complexChain a) (wheeledKnotChain a K)) =
          ∑ e ∈ Finset.range (4 * n + 1), component _ n
            (κ * surgeryGlue ((complexChain a)⁻¹ 0 0) (-(complexChain a)⁻¹ (Fin.last l) 0)
              (atColour ℂ 0 (component _ e (knotSeries K)))) := by
  set t : ℂ := -(complexChain a)⁻¹ (Fin.last l) 0
  set c : ℂ := (complexChain a)⁻¹ 0 0
  obtain ⟨E₁, hE₁, hV⟩ := exists_chainGlue_firstMatrix a t
  obtain ⟨E₂, hE₂, hP⟩ := exists_chainGlue_stages a hdet
  set C := ((List.finRange (l + 1)).map (wheelsColour ℂ)).prod with hC
  set F := wheelsColour ℂ (Fin.last l) with hF
  set T₁ := chainGlue ((strutPairing (complexChain a)⁻¹).comp (firstStageMap (complexChain a)))
    C F 0
  have hCm : C ∈ balancedSeries ℂ (l + 1) := prod_wheelsColour_mem_balancedSeries _
  have hFm : F ∈ balancedSeries ℂ (l + 1) := wheelsColour_mem_balancedSeries _
  have hb : barPlainSeries C F ∈ balancedSeries ℂ (l + 1 + (l + 1)) :=
    (balancedSeries ℂ _).mul_mem (map_recolourHom_mem_balancedSeries _ hCm)
      (map_recolourHom_mem_balancedSeries _ hFm)
  have hg : barPlainSeries C F ∈ groupLikeSeries ℂ (l + 1 + (l + 1)) := by
    rw [barPlainSeries, hC, hF, map_recolourHom_prod_wheelsColour, map_recolourHom_wheelsColour]
    exact (groupLikeSeries ℂ _).mul_mem (prod_map_wheelsColour_mem_groupLikeSeries _ _)
      (wheelsColour_mem_groupLikeSeries _)
  set φ := strutPairing (firstMatrix (complexChain a))
  set ψ := strutPairing
    (firstMatrix (complexChain a) + secondMatrix (complexChain a) (complexChain a)⁻¹)
  have hstage : ∀ y ∈ strutFreePart ℂ 1, chainGlue ψ C F 0 y =
      splitMap colourKinds_ne_circledAsterisk
        ((LinearMap.mul ℂ (Space.Completed ℂ)).compl₁₂ (chainGlue φ C F 0) T₁) y := fun y hy => by
    have h := glueSeries_stages (Λ := complexChain a) (A := (complexChain a)⁻¹) hb hg
      (recolourHom_mem_strutFreePart (fun _ => Fin.natAdd (l + 1) (0 : Colour (l + 1))) hy)
    rw [splitMap_recolourHom] at h
    exact h.trans (congrArg (fun β => splitMap colourKinds_ne_circledAsterisk β y)
      (LinearMap.ext₂ fun _ _ => rfl))
  have hT : ∀ x ∈ strutFreePart ℂ 1, E₁ * T₁ x = E₂ * surgeryGlue c t x := fun x hx =>
    eq_of_split_factors (G := surgeryGlue c t) (isUnit_vacuumGlue_one t) hV hP
      (fun y hy => surgeryGlue_split c t hy) hstage hx
  refine ⟨Ring.inverse E₁ * E₂, hE₁.ringInverse.mul hE₂, fun K n => ?_⟩
  rw [component_gaussianIntegral_of_colouredDiffOp ((Matrix.chain_isSymm a).map _) hCm hFm
    (component_map_atColour_knotSeries_mem K) (component_wheeledKnotChain a K)]
  refine Finset.sum_congr rfl fun e _ => congrArg _ ?_
  rw [mul_assoc, ← hT _ (atColour_knotSeries_mem_strutFreePart K e),
    Ring.inverse_mul_cancel_left _ _ hE₁, component_map]
  have he : recolourHom (Fin.natAdd (l + 1))
        (atColour ℂ (0 : Colour (l + 1)) (component _ e (knotSeries K))) =
      recolourHom (fun _ => Fin.natAdd (l + 1) (0 : Colour (l + 1)))
        (atColour ℂ (0 : Colour 1) (component _ e (knotSeries K))) := by
    rw [recolourHom_atColour, recolourHom_atColour]
  rw [he]
  rfl

end Aarhus

end
