/-
The cylinder over a triangulated manifold as two layers of prisms.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder

/-!
# Two layers of prisms

Two prisms over a `C¹` triangulation of a manifold without boundary, squeezed into the lower and
the upper half of the cylinder, amalgamate along their common layer to a `C¹` triangulation of the
cylinder.

## Main results

* `DefectTQFT.RTDefect.halfMap k`: the squeeze of the cylinder into a half.
* `DefectTQFT.RTDefect.exists_twoLayerPrism`: the triangulation.
-/

open scoped Manifold ContDiff
open Set Function AbstractSimplicialComplex TriangulationB

noncomputable section

namespace DefectTQFT.RTDefect

/-- The parameter of the segment squeezed into its lower half for `k = 0` and into its upper half
for `k = 1`. -/
def halfParam (k : Fin 2) (z : Icc (0 : ℝ) 1) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one (((k : ℕ) + (z : ℝ)) / 2)

/-- The squeezed parameter lies in the segment. -/
theorem halfParam_mem (k : Fin 2) (z : Icc (0 : ℝ) 1) :
    ((k : ℕ) + (z : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := by
  have h1 : ((k : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have h0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  exact ⟨by linarith [z.2.1], by linarith [z.2.2]⟩

/-- The value of the squeezed parameter. -/
theorem coe_halfParam (k : Fin 2) (z : Icc (0 : ℝ) 1) :
    (halfParam k z : ℝ) = ((k : ℕ) + (z : ℝ)) / 2 :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (halfParam_mem k z))

/-- The squeeze of the segment is smooth. -/
theorem contMDiff_halfParam (k : Fin 2) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (halfParam k) := by
  refine contMDiffOn_projIcc.comp_contMDiff ?_ (halfParam_mem k)
  exact ((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp contMDiff_subtypeVal_Icc

/-- The differential of the squeeze is injective. -/
theorem injective_mfderiv_halfParam (k : Fin 2) (z : Icc (0 : ℝ) 1) :
    Injective (mfderiv (𝓡∂ 1) (𝓡∂ 1) (halfParam k) z) := by
  let φ : ℝ → ℝ := fun x => ((k : ℕ) + x) / 2
  have hφ : HasDerivAt φ (1 / 2) (z : ℝ) :=
    ((hasDerivAt_id (z : ℝ)).const_add ((k : ℕ) : ℝ)).div_const 2
  have hval := fun w : Icc (0 : ℝ) 1 =>
    (contMDiff_subtypeVal_Icc (n := 1) w).mdifferentiableAt one_ne_zero
  have hfun : (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ∘ halfParam k = φ ∘ Subtype.val :=
    funext (coe_halfParam k)
  have h := mfderiv_comp z (hval _) ((contMDiff_halfParam k z).mdifferentiableAt (by simp))
  rw [hfun, mfderiv_comp z hφ.differentiableAt.mdifferentiableAt (hval z)] at h
  have h2 : Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ) φ (z : ℝ)) := by
    rw [mfderiv_eq_fderiv, hφ.hasFDerivAt.fderiv]
    intro (a : ℝ) (b : ℝ) (hab : a * (1 / 2) = b * (1 / 2))
    have : (a : ℝ) = b := by linarith
    exact this
  exact Injective.of_comp (f := mfderiv (𝓡∂ 1) 𝓘(ℝ) Subtype.val (halfParam k z))
    fun a b hab => (h2.comp (Manifold.injective_mfderiv_subtypeVal_Icc z))
      ((congrArg (fun L => L a) h).trans (hab.trans (congrArg (fun L => L b) h).symm))

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [IsManifold (𝓡 m) ∞ Y]

/-- The cylinder squeezed into its lower half for `k = 0` and into its upper half for `k = 1`. -/
def halfMap (k : Fin 2) (p : PrismSpace m Y) : PrismSpace m Y :=
  Manifold.ProdOverHalfSpace.diffeomorph m _ ∞
    (Prod.map (halfParam k) id ((Manifold.ProdOverHalfSpace.diffeomorph m _ ∞).symm p))

/-- The value of the squeeze. -/
theorem halfMap_apply (k : Fin 2) (z : Icc (0 : ℝ) 1) (y : Y) :
    halfMap (m := m) k (toPrismSpace m Y (z, y)) = toPrismSpace m Y (halfParam k z, y) :=
  rfl

/-- The squeeze is smooth. -/
theorem contMDiff_halfMap (k : Fin 2) :
    ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (halfMap (m := m) (Y := Y) k) :=
  (Manifold.ProdOverHalfSpace.diffeomorph m _ ∞).contMDiff.comp
    (((contMDiff_halfParam k).prodMap contMDiff_id).comp
      (Manifold.ProdOverHalfSpace.diffeomorph m _ ∞).symm.contMDiff)

/-- The squeeze is injective. -/
theorem injective_halfMap (k : Fin 2) : Injective (halfMap (m := m) (Y := Y) k) := by
  refine (EquivLike.injective _).comp (Injective.comp (Injective.prodMap (fun z w h => ?_)
    injective_id) (EquivLike.injective _))
  have := congrArg Subtype.val h
  rw [coe_halfParam, coe_halfParam] at this
  exact Subtype.ext (by linarith)

/-- The differential of the squeeze is injective. -/
theorem injective_mfderiv_halfMap (k : Fin 2) (p : PrismSpace m Y) :
    Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (halfMap (m := m) (Y := Y) k) p) := by
  let D := Manifold.ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × Y) ∞
  have hG : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞
      (Prod.map (halfParam k) (id : Y → Y)) := (contMDiff_halfParam k).prodMap contMDiff_id
  change Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1))
    (D ∘ (Prod.map (halfParam k) id ∘ D.symm)) p)
  rw [mfderiv_comp p (D.mdifferentiable (by simp) _)
      ((hG.comp D.symm.contMDiff).mdifferentiableAt (by simp)),
    mfderiv_comp p (hG.mdifferentiableAt (by simp)) (D.symm.mdifferentiable (by simp) _),
    mfderiv_prodMap ((contMDiff_halfParam k).mdifferentiableAt (by simp)) mdifferentiableAt_id,
    mfderiv_id]
  exact (D.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
    (((injective_mfderiv_halfParam k _).prodMap injective_id).comp
      (D.symm.mfderivToContinuousLinearEquiv (by simp) p).injective)

/-- Every point of the cylinder lies in one of the halves. -/
theorem mem_range_halfMap (x : PrismSpace m Y) :
    x ∈ range (halfMap (m := m) (Y := Y) 0) ∨ x ∈ range (halfMap (m := m) (Y := Y) 1) := by
  obtain ⟨⟨z, y⟩, rfl⟩ := (toPrismSpace m Y).surjective x
  rcases le_total (z : ℝ) (1 / 2) with h | h
  · refine Or.inl ⟨toPrismSpace m Y (⟨2 * z, by linarith [z.2.1], by linarith⟩, y), ?_⟩
    rw [halfMap_apply]
    refine congrArg (fun w => toPrismSpace m Y (w, y)) (Subtype.ext ?_)
    rw [coe_halfParam]
    simp
  · refine Or.inr ⟨toPrismSpace m Y (⟨2 * z - 1, by linarith, by linarith [z.2.2]⟩, y), ?_⟩
    rw [halfMap_apply]
    refine congrArg (fun w => toPrismSpace m Y (w, y)) (Subtype.ext ?_)
    rw [coe_halfParam]
    simp

omit [IsManifold (𝓡 m) ∞ Y] in
/-- A point of the prism at height one is the top copy of the point below it, a point at height
zero the bottom copy. -/
theorem eq_extend_of_prismHeight {S : TriangulationB Y}
    (p : (prismCylinder (m := m) S).complex.stdRealization) :
    (prismHeight p.1 = 1 → p.1 = extend (Fin.natAdd S.numVertices) (prismBase p.1) 0) ∧
      (prismHeight p.1 = 0 → p.1 = extend (Fin.castAdd S.numVertices) (prismBase p.1) 0) := by
  have hp := (prismCylinder (m := m) S).complex.realization_subset_stdSimplex p.2
  set z : Fin (S.numVertices + S.numVertices) → ℝ := p.1
  have hsum : ∑ i, z (Fin.castAdd S.numVertices i) + prismHeight z = 1 := by
    rw [prismHeight, ← Fin.sum_univ_add]
    exact hp.2
  constructor <;> intro h
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp.1 _).1
      (show ∑ i, z (Fin.castAdd S.numVertices i) = 0 by linarith)
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd i a ha.symm]
      exact h0 i (Finset.mem_univ _)
    | right i =>
      rw [(Fin.natAdd_injective _ _).extend_apply]
      show _ = z _ + z _
      rw [h0 i (Finset.mem_univ _), zero_add]
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hp.1 _).1 h
    funext j
    induction j using Fin.addCases with
    | left i =>
      rw [(Fin.castAdd_injective _ _).extend_apply]
      show _ = z _ + z _
      rw [h0 i (Finset.mem_univ _), add_zero]
    | right i =>
      rw [extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha]
      exact h0 i (Finset.mem_univ _)

omit [IsManifold (𝓡 m) ∞ Y] in
/-- The point of the cylinder at a point of the prism. -/
theorem prismCylinder_apply (S : TriangulationB Y)
    (p : (prismCylinder (m := m) S).complex.stdRealization) :
    (prismCylinder (m := m) S).toHomeomorph p =
      toPrismSpace m Y (⟨prismHeight p.1,
          prismHeight_mem_Icc
            ((prismCylinder (m := m) S).complex.realization_subset_stdSimplex p.2)⟩,
        S.toHomeomorph ⟨prismBase p.1, (S.prismMap p).1.2⟩) :=
  rfl

/-- **Two layers of prisms.**  The two prisms amalgamate to a `C¹` triangulation of the
cylinder. -/
theorem exists_twoLayerPrism [T2Space Y] {S : TriangulationB Y} (hS : S.IsOfClass (𝓡 m) 1) :
    ∃ (T : TriangulationB (PrismSpace m Y))
      (g₀ g₁ : Fin (S.numVertices + S.numVertices) → Fin T.numVertices),
      IsAmalgam (T₀ := prismCylinder (m := m) S) (T₁ := prismCylinder (m := m) S) T
          (halfMap (m := m) 0) (halfMap (m := m) 1)
          (Fin.natAdd S.numVertices) (Fin.castAdd S.numVertices) g₀ g₁ ∧
        T.IsOfClass (𝓡∂ (m + 1)) 1 := by
  have : T2Space (PrismSpace m Y) := (toPrismSpace m Y).t2Space
  have hpoint : ∀ p q : (prismCylinder (m := m) S).complex.stdRealization,
      halfMap 0 ((prismCylinder S).toHomeomorph p) = halfMap 1 ((prismCylinder S).toHomeomorph q) ↔
        ∃ z : Fin S.numVertices → ℝ, p.1 = extend (Fin.natAdd S.numVertices) z 0 ∧
          q.1 = extend (Fin.castAdd S.numVertices) z 0 := fun p q => by
    have hp := (prismCylinder (m := m) S).complex.realization_subset_stdSimplex p.2
    have hq := (prismCylinder (m := m) S).complex.realization_subset_stdSimplex q.2
    rw [prismCylinder_apply, prismCylinder_apply, halfMap_apply, halfMap_apply]
    constructor
    · intro h
      have h' := (toPrismSpace m Y).injective h
      have h1 := congrArg (fun w => ((w.1 : Icc (0 : ℝ) 1) : ℝ)) h'
      simp only [coe_halfParam, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h1
      have hb := congrArg Subtype.val (S.toHomeomorph.injective (congrArg Prod.snd h'))
      have hp' := prismHeight_mem_Icc hp
      have hq' := prismHeight_mem_Icc hq
      refine ⟨prismBase p.1, (eq_extend_of_prismHeight p).1 (by linarith [hp'.2, hq'.1]), ?_⟩
      rw [show prismBase p.1 = prismBase q.1 from hb]
      exact (eq_extend_of_prismHeight q).2 (by linarith [hp'.2, hq'.1])
    · rintro ⟨z, hz, hz'⟩
      have hbase : prismBase p.1 = prismBase q.1 := by
        funext i
        simp only [prismBase]
        rw [hz, hz', (Fin.natAdd_injective _ _).extend_apply,
          (Fin.castAdd_injective _ _).extend_apply,
          extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd i a ha.symm,
          extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha]
        simp
      have h0 : prismHeight q.1 = 0 := Finset.sum_eq_zero fun i _ => by
        rw [hz', extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd a i ha]
        rfl
      have h1 : prismHeight p.1 = 1 := by
        have hsum : ∑ j, p.1 j = 1 := hp.2
        rw [Fin.sum_univ_add, Finset.sum_eq_zero (fun i _ => ?_), zero_add] at hsum
        · exact hsum
        · rw [hz, extend_apply' _ _ _ fun ⟨a, ha⟩ => castAdd_ne_natAdd i a ha.symm]
          rfl
      refine congrArg (toPrismSpace m Y) (Prod.ext (Subtype.ext ?_)
        (congrArg S.toHomeomorph (Subtype.ext hbase)))
      simp only [coe_halfParam, h0, h1]
      norm_num
  obtain ⟨T, g₀, g₁, hT⟩ := exists_isAmalgam
    (T₀ := prismCylinder (m := m) S) (T₁ := prismCylinder (m := m) S)
    (j₀ := halfMap (m := m) 0) (j₁ := halfMap (m := m) 1)
    (contMDiff_halfMap 0).continuous (contMDiff_halfMap 1).continuous (injective_halfMap 0)
    (injective_halfMap 1) mem_range_halfMap (Fin.natAdd S.numVertices) (Fin.castAdd S.numVertices)
    (Fin.natAdd_injective _ _) (Fin.castAdd_injective _ _)
    (fun _ _ => ⟨fun h => show (_ : ℕ) < _ from Nat.lt_of_add_lt_add_left h,
      fun h => Nat.add_lt_add_left (show (_ : ℕ) < _ from h) _⟩) hpoint
  exact ⟨T, g₀, g₁, hT, hT.isOfClass (isOfClass_prismCylinder hS) (isOfClass_prismCylinder hS)
      ((contMDiff_halfMap 0).of_le (by simp)) (injective_mfderiv_halfMap 0)
      ((contMDiff_halfMap 1).of_le (by simp)) (injective_mfderiv_halfMap 1)⟩

end DefectTQFT.RTDefect

end
