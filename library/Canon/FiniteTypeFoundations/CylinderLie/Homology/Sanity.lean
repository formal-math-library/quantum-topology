import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.CupForm
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurfaceBasis
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology

/-!
# Tests of the intersection form on `H₁(F_g; ℚ)`

An intersection form exists for every genus, it is antisymmetric with `β_i · α_i = -1`, it is
non-degenerate, and it is unique: the meridians and the parallels are a basis, the meridians dying
in the handlebody and the parallels not.  It is the form of cup products of relative cocycles.  The
left-bracketed words are those of the source.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie.Sanity

open AlgebraicTopology CategoryTheory
open scoped TensorProduct

variable {g : ℕ}

/-- **Real example**: every `F_g` has an intersection form. -/
theorem exists_isIntersectionForm (g : ℕ) :
    ∃ ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ, IsIntersectionForm ω :=
  ⟨standardForm g, isIntersectionForm_standardForm g⟩

/-- The meridians and the parallels are linearly independent: `H₁(F_g; ℚ)` has dimension at least
`2g`. -/
theorem linearIndependent_classes (g : ℕ) :
    LinearIndependent ℚ (Sum.elim (rationalMeridian (g := g)) rationalParallel) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rintro (i | i)
  · have := congrArg (meridianCoord i) hc
    simpa [Fintype.sum_sum_type, meridianCoord_meridian, meridianCoord_parallel] using this
  · have := congrArg (parallelCoord i) hc
    simpa [Fintype.sum_sum_type, parallelCoord_meridian, parallelCoord_parallel] using this

/-- The meridians and the parallels span `H₁(F_g; ℚ)`. -/
theorem span_classes (g : ℕ) :
    Submodule.span ℚ (Set.range (Sum.elim (rationalMeridian (g := g)) rationalParallel)) = ⊤ := by
  rw [← Submodule.ker_mkQ (Submodule.span ℚ _), LinearMap.ker_eq_top]
  refine hom_ext_rationalClasses (fun i => ?_) fun i => ?_ <;>
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  · exact Submodule.subset_span ⟨Sum.inr i, rfl⟩

/-- **`H₁(F_g; ℚ)` has dimension `2g`**: the surface has genus `g` and one boundary circle. -/
theorem finrank_rationalHomology (g : ℕ) : Module.finrank ℚ (RationalHomology g) = 2 * g := by
  rw [Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_classes g) (span_classes g).ge)]
  simp [two_mul]

/-- The meridians span the Lagrangian `A_g` of the classes which die in the handlebody. -/
theorem surfaceLagrangian_eq_span (g : ℕ) :
    surfaceLagrangian g = Submodule.span ℤ (Set.range (meridianClass (g := g))) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · rw [Windings.sum_windings_smul x]
    simp only [Windings.mem_surfaceLagrangian_iff.1 hx, zero_smul, Finset.sum_const_zero, sub_zero]
    exact Submodule.sum_mem (Submodule.span ℤ (Set.range meridianClass)) fun i _ =>
      zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  · rintro - ⟨i, rfl⟩
    exact firstHomologyMap_handlebodyInclusion_meridianClass i

/-- **`α_i` dies in the handlebody, `β_i` does not**, over `ℚ` too. -/
theorem meridian_dies_parallel_survives (i : Fin g) :
    LinearMap.baseChange ℚ (firstHomologyMap (handlebodyInclusion g))
        (rationalMeridian i : ℚ ⊗[ℤ] firstHomology (standardSurface g)) = 0 ∧
      LinearMap.baseChange ℚ (firstHomologyMap (handlebodyInclusion g))
        (rationalParallel i : ℚ ⊗[ℤ] firstHomology (standardSurface g)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [rationalMeridian, LinearMap.baseChange_tmul,
      firstHomologyMap_handlebodyInclusion_meridianClass, TensorProduct.tmul_zero]
  · rw [rationalParallel, LinearMap.baseChange_tmul] at h
    obtain ⟨G, hG⟩ := Windings.exists_extension_alongMap i
    let w : firstHomology (standardHandlebody g) →ₗ[ℤ] ℤ :=
      (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
        firstHomologyMap G
    have hw : w (firstHomologyMap (handlebodyInclusion g) (parallelClass i)) = -1 := by
      have e : firstHomologyMap (Windings.alongMap i) (parallelClass i) =
          firstHomologyMap G (firstHomologyMap (handlebodyInclusion g) (parallelClass i)) :=
        hG ▸ congrArg (fun m => m.hom (parallelClass i)) ((singularHomologyB ℤ 1).map_comp
          (TopCat.ofHom (handlebodyInclusion g)) (TopCat.ofHom G))
      have := Windings.along_parallelClass i i
      rw [if_pos rfl] at this
      refine Eq.trans ?_ this
      show _ = (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
        (firstHomologyMap (Windings.alongMap i) (parallelClass i))
      rw [e]
      rfl
    have e2 := congrArg (LinearMap.baseChange ℚ w) h
    rw [LinearMap.baseChange_tmul, hw, map_zero] at e2
    have e3 := congrArg (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ) e2
    simp at e3

/-- **`A_g ⊗ ℚ`**: the classes in `H₁(F_g; ℚ)` which die in the handlebody are exactly the
combinations of the meridians. -/
theorem ker_inclusion_eq_span (g : ℕ) :
    (LinearMap.ker (LinearMap.baseChange ℚ (firstHomologyMap (handlebodyInclusion g))) :
      Submodule ℚ (RationalHomology g)) =
      Submodule.span ℚ (Set.range (rationalMeridian (g := g))) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have hb : ∀ i, parallelCoord i x = 0 := fun i => by
      obtain ⟨G, hG⟩ := Windings.exists_extension_alongMap i
      let w : firstHomology (standardHandlebody g) →ₗ[ℤ] ℤ :=
        (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))).toLinearMap ∘ₗ
          firstHomologyMap G
      have e : Windings.winding (Windings.alongMap i) =
          w ∘ₗ firstHomologyMap (handlebodyInclusion g) := by
        refine LinearMap.ext fun y => ?_
        show (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
          (firstHomologyMap (Windings.alongMap i) y) = _
        rw [show firstHomologyMap (Windings.alongMap i) y =
            firstHomologyMap G (firstHomologyMap (handlebodyInclusion g) y) from
          hG ▸ congrArg (fun m => m.hom y) ((singularHomologyB ℤ 1).map_comp
            (TopCat.ofHom (handlebodyInclusion g)) (TopCat.ofHom G))]
        rfl
      show (-rationalWinding (Windings.alongMap i)) x = 0
      rw [LinearMap.neg_apply, neg_eq_zero, rationalWinding, e, LinearMap.baseChange_comp]
      exact (congrArg (fun y => TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ
        (LinearMap.baseChange ℚ w y)) hx).trans (by simp)
    have hid : (LinearMap.id : RationalHomology g →ₗ[ℚ] RationalHomology g) =
        (∑ i, (meridianCoord i).smulRight (rationalMeridian i)) +
          ∑ i, (parallelCoord i).smulRight (rationalParallel i) := by
      refine hom_ext_rationalClasses (fun j => ?_) fun j => ?_ <;>
        simp [LinearMap.sum_apply, meridianCoord_meridian, meridianCoord_parallel,
          parallelCoord_meridian, parallelCoord_parallel]
    rw [show x = (LinearMap.id : RationalHomology g →ₗ[ℚ] RationalHomology g) x from rfl, hid]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, hb, zero_smul,
      Finset.sum_const_zero, add_zero]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · rintro - ⟨i, rfl⟩
    exact (meridian_dies_parallel_survives i).1

/-- **Orientation**: `α_i` winds once around the core of handle `i` and `β_i` once backwards along
it. -/
theorem windings_classes (i : Fin g) :
    LinearMap.baseChange ℚ (Windings.winding (HandleTwist.angleMap i))
        (rationalMeridian i : ℚ ⊗[ℤ] firstHomology (standardSurface g)) = (1 : ℚ) ⊗ₜ[ℤ] (1 : ℤ) ∧
      LinearMap.baseChange ℚ (Windings.winding (Windings.alongMap i))
        (rationalParallel i : ℚ ⊗[ℤ] firstHomology (standardSurface g)) =
          (1 : ℚ) ⊗ₜ[ℤ] (-1 : ℤ) := by
  rw [rationalMeridian, rationalParallel, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
    Windings.core_meridianClass, Windings.along_parallelClass, if_pos rfl, if_pos rfl]
  exact ⟨rfl, rfl⟩

/-- An intersection form is antisymmetric, so `β_i · α_i = -1`. -/
theorem antisymm {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : IsIntersectionForm ω) (x y : RationalHomology g) : ω x y = -ω y x := by
  have := h.1 (x + y)
  simp only [map_add, LinearMap.add_apply, h.1 x, h.1 y] at this
  linarith

theorem parallel_meridian {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : IsIntersectionForm ω) (i : Fin g) :
    ω (rationalParallel i) (rationalMeridian i) = -1 := by
  rw [antisymm h, (h.2 i i).2.2, if_pos rfl]

/-- **Non-examples**: the opposite of an intersection form and the zero form are none, for
`g ≥ 1`. -/
theorem not_isIntersectionForm_neg {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : IsIntersectionForm ω) (i : Fin g) : ¬ IsIntersectionForm (-ω) := by
  intro h'
  have := (h'.2 i i).2.2
  rw [LinearMap.neg_apply, LinearMap.neg_apply, (h.2 i i).2.2, if_pos rfl] at this
  norm_num at this

theorem not_isIntersectionForm_zero (i : Fin g) :
    ¬ IsIntersectionForm (0 : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) := by
  intro h
  simpa using (h.2 i i).2.2

/-- **There is one intersection form**: the meridians and the parallels span `H₁(F_g; ℚ)`. -/
theorem eq_of_isIntersectionForm {ω ω' : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : IsIntersectionForm ω) (h' : IsIntersectionForm ω') : ω' = ω := by
  refine hom_ext_rationalClasses (fun i => ?_) fun i => ?_
  · refine hom_ext_rationalClasses (fun j => ?_) fun j => ?_
    · rw [(h.2 i j).1, (h'.2 i j).1]
    · rw [(h.2 i j).2.2, (h'.2 i j).2.2]
  · refine hom_ext_rationalClasses (fun j => ?_) fun j => ?_
    · rw [antisymm h, antisymm h', (h.2 j i).2.2, (h'.2 j i).2.2]
    · rw [(h.2 i j).2.1, (h'.2 i j).2.1]

open SurfaceBoundary Surface TopManifold in
/-- **The homological intersection**: for the orientation of `F_g` whose boundary is the rim run
anticlockwise, seen from above, the intersection form is the form of cup products of relative
cocycles, evaluated on the fundamental class, on the classes dual to them. -/
theorem isIntersectionForm_iff_cupProducts {w : singularChain (standardSurface g) 2}
    (hw : singularChainBoundary (standardSurface g) 2 w =
      Finsupp.single (Hurewicz.pathSimplex (rimLoop g).symm) 1)
    (hz : ∃ μ, IsRelativeFundamentalClass μ
      (relChainClass (manifoldBoundary 2 (standardSurface g)) 2 w))
    {p : standardSurface g} (hp : p ∈ manifoldBoundary 2 (standardSurface g))
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ) :
    IsIntersectionForm ω ↔ ∃ Q, (OneBoundary.mk (standardSurface g) (isOfType_standardSurface g) _
        hz p hp).IsIntersectionForm Q ∧
      ∀ x y : firstHomology (standardSurface g), ω ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] y) = Q x y :=
  isIntersectionForm_iff_cup hw hz hp ω

/-- **Poincaré duality**: only the zero class meets no class. -/
theorem separatingLeft {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
    (h : IsIntersectionForm ω) : ω.SeparatingLeft := by
  have e : LinearMap.id = ∑ i, (ω.flip (rationalParallel i)).smulRight (rationalMeridian i) -
      ∑ i, (ω.flip (rationalMeridian i)).smulRight (rationalParallel i) := by
    refine hom_ext_rationalClasses (fun j => ?_) fun j => ?_
    · simp [h.2 j]
    · simp [h.2 j, antisymm h (rationalParallel j) (rationalMeridian _), h.2 _ j]
  intro x hx
  simpa [hx] using LinearMap.congr_fun e x

/-- The word of `g = 3` is `((••)•)`. -/
theorem leftBracketedWord_three :
    leftBracketedWord 3 = (NonAssocWord.of () * NonAssocWord.of ()) * NonAssocWord.of () := by
  rfl

theorem leftBracketedWord_zero : leftBracketedWord 0 = 1 :=
  rfl

/-- The word of `n + 1` is that of `n` with one letter on its right. -/
theorem leftBracketedWord_succ (n : ℕ) :
    leftBracketedWord (n + 1) = leftBracketedWord n * NonAssocWord.of () := by
  simp [leftBracketedWord, NonAssocWord.standard, List.replicate_succ']

/-- It has `n` letters. -/
theorem length_leftBracketedWord (n : ℕ) : (leftBracketedWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leftBracketedWord_succ]
    rcases h : leftBracketedWord n with _ | a
    · rw [h] at ih
      simp only [NonAssocWord.of]
      exact (congrArg (· + 1) ih : (0 : ℕ) + 1 = n + 1)
    · rw [h] at ih
      exact (congrArg (· + 1) ih : a.length + 1 = n + 1)

end FiniteTypeFoundations.CylinderLie.Sanity

end
