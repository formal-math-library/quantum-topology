import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsCells

/-!
# Cycles on a product with prescribed boundary and first face

Over a `ℚ`-algebra restriction of `S ⊗ Ω(Δⁿ⁺¹)` to the face `0` is surjective with acyclic kernel,
so cycles of degree zero on `Δᵐ⁺¹ × Δⁿ⁺¹` can be prescribed on the boundary of the first simplex
and on the face `0` of the second.

* `DerivedGeometry.exists_cycle_boundary_face`: the statement.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (S : CommDGAlgCat.{u} k) {m n : ℕ}

theorem map_δ_map_σ (a : ((tensorForms S).obj (op ⦋n⦌)).obj.carrier) :
    ((tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op).hom.toAlgHom
      (((tensorForms S).map (SimplexCategory.σ (0 : Fin (n + 1))).op).hom.toAlgHom a) = a := by
  have h : (tensorForms S).map (SimplexCategory.σ (0 : Fin (n + 1))).op ≫
      (tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, ← Fin.castSucc_zero, SimplexCategory.δ_comp_σ_self, op_id,
      (tensorForms S).map_id]
  exact congrArg
    (fun f : (tensorForms S).obj (op ⦋n⦌) ⟶ (tensorForms S).obj (op ⦋n⦌) => f.hom.toAlgHom a) h

variable [Algebra ℚ k]

/-- The kernel of restriction to the face `0` is acyclic. -/
theorem exists_face_primitive {a : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.carrier}
    (ha : ((tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op).hom.toAlgHom a = 0)
    (hda : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d a = 0) :
    ∃ c, ((tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op).hom.toAlgHom c = 0 ∧
      ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d c = a := by
  let f := (tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op
  let s := (tensorForms S).map (SimplexCategory.σ (0 : Fin (n + 1))).op
  obtain ⟨b, y, -, e⟩ := PolynomialForm.exists_cycle_add_boundary
    (p := CommDGAlgCat.degreeSign S) (dS := S.obj.d)
    CommDGAlgCat.degreeSign_degreeSign CommDGAlgCat.degreeSign_d S.obj.d_d
    (x := formsCoefficients S (n + 1) a) (by rw [← formsCoefficients_d, hda, map_zero])
  obtain ⟨e₀, rfl⟩ : ∃ e₀, b = S.obj.d e₀ := by
    refine PolynomialForm.exists_primitive_of_tmul_one (p := CommDGAlgCat.degreeSign S)
      (y := -LinearMap.lTensor S.obj.carrier
        (PolynomialForm.pullback (k := k) (Fin.succAbove (0 : Fin (n + 2)))).toLinearMap y) ?_
    have h := congrArg (formsCoefficients S n) ha
    rw [formsCoefficients_δ, e, map_zero, map_add, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, map_one, PolynomialForm.lTensor_pullback_tensorD] at h
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨w, hw⟩ := (formsCoefficients S (n + 1)).surjective (e₀ ⊗ₜ[k] 1 + y)
  have hdw : ((tensorForms S).obj (op ⦋n + 1⦌)).obj.d w = a := by
    apply (formsCoefficients S (n + 1)).injective
    rw [formsCoefficients_d, hw, e, map_add, PolynomialForm.tensorD_tmul,
      ← map_one (algebraMap (MvPolynomial (Fin (n + 1)) k) (PolynomialForm k (n + 1))),
      PolynomialForm.d_algebraMap, PolynomialForm.gradient_one, map_zero, TensorProduct.tmul_zero,
      add_zero]
  refine ⟨w - s.hom.toAlgHom (f.hom.toAlgHom w), ?_, ?_⟩
  · rw [map_sub, map_δ_map_σ, sub_self]
  · rw [map_sub, ← s.hom.map_d, ← f.hom.map_d, hdw, ha, map_zero, sub_zero]

variable {S}

/-- Cycles of degree zero can be prescribed on the boundary of the first simplex and on the face
`0` of the second. -/
theorem exists_cycle_boundary_face {y : Fin (m + 2) → biCycles S (op ⦋m⦌) (op ⦋n + 1⦌)}
    (hy : IsSphere (A := fstCyclesGroup S (op ⦋n + 1⦌)) y)
    {x : biCycles S (op ⦋m + 1⦌) (op ⦋n⦌)}
    (hxy : ∀ j, restrictFst (SimplexCategory.δ j).op (op ⦋n⦌) x =
      restrictSnd (op ⦋m⦌) (SimplexCategory.δ (0 : Fin (n + 2))).op (y j)) :
    ∃ z : biCycles S (op ⦋m + 1⦌) (op ⦋n + 1⦌),
      (∀ j, restrictFst (SimplexCategory.δ j).op (op ⦋n + 1⦌) z = y j) ∧
        restrictSnd (op ⦋m + 1⦌) (SimplexCategory.δ (0 : Fin (n + 2))).op z = x := by
  let f := (tensorForms S).map (SimplexCategory.δ (0 : Fin (n + 2))).op
  let B := biForms S (op ⦋n + 1⦌) (op ⦋m + 1⦌)
  let t := biCyclesSwap S (op ⦋m + 1⦌) (op ⦋n⦌) x
  let ys (j : Fin (m + 2)) := biCyclesSwap S (op ⦋m⦌) (op ⦋n + 1⦌) (y j)
  obtain ⟨b, hb, hfb, hjb⟩ := exists_boundary_preimage f
    (Function.RightInverse.surjective (map_δ_map_σ S)) (N := 0) t.2.1
    (x := fun j => ⟨(ys j).1, (ys j).2.1⟩) (by
      cases m with
      | zero => trivial
      | succ r =>
        intro a c hac
        refine Subtype.ext ?_
        exact congrArg (fun w : biCycles S (op ⦋n + 1⦌) (op ⦋r⦌) => w.1)
          ((biCyclesSwap_restrictFst (SimplexCategory.δ a).op _ (y c.succ)).symm.trans
            ((congrArg (biCyclesSwap S _ _) (hy a c hac)).trans
              (biCyclesSwap_restrictFst _ _ _))))
    (fun j => congrArg (fun w : biCycles S (op ⦋n⦌) (op ⦋m⦌) => w.1)
      ((biCyclesSwap_restrictSnd (SimplexCategory.δ (0 : Fin (n + 2))).op (y j)).symm.trans
      ((congrArg (biCyclesSwap S _ _) (hxy j).symm).trans (biCyclesSwap_restrictFst _ _ _))))
  obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_boundary_primitive f
    (fun a ha hda => exists_face_primitive S ha hda) (m := 0) (B.obj.d_mem hb)
    (((_ : B ⟶ _).hom.map_d b).trans ((congrArg _ hfb).trans t.2.2))
    (fun l => (formsCoefficients_δ _ l _).symm.trans ((congrArg (formsCoefficients _ m)
      ((((tensorForms ((tensorForms S).obj (op ⦋n + 1⦌))).map
        (SimplexCategory.δ l).op).hom.map_d b).trans
          ((congrArg _ (hjb l)).trans (ys l).2.2))).trans (map_zero _)))
    (B.obj.d_d b)
  let z : biCycles S (op ⦋n + 1⦌) (op ⦋m + 1⦌) :=
    ⟨b - c, sub_mem hb hc, by rw [map_sub, hdc, sub_self]⟩
  have hz₁ : ∀ j, restrictSnd (op ⦋n + 1⦌) (SimplexCategory.δ j).op z = ys j := fun j =>
    Subtype.ext <| by
      show ((tensorForms ((tensorForms S).obj (op ⦋n + 1⦌))).map
        (SimplexCategory.δ j).op).hom.toAlgHom (b - c) = (ys j).1
      rw [map_sub, hjb j]
      exact sub_eq_self.2 ((formsCoefficients _ m).injective
        ((formsCoefficients_δ _ j c).trans ((hjc j).trans (map_zero _).symm)))
  have hz₂ : restrictFst (SimplexCategory.δ (0 : Fin (n + 2))).op (op ⦋m + 1⦌) z = t :=
    Subtype.ext <| by
      show ((tensorFormsHom f).app (op ⦋m + 1⦌)).hom.toAlgHom (b - c) = t.1
      rw [map_sub, hfb, hfc, sub_zero]
  refine ⟨biCyclesSwap S (op ⦋n + 1⦌) (op ⦋m + 1⦌) z, fun j => ?_, ?_⟩
  · rw [← biCyclesSwap_restrictSnd, hz₁ j, biCyclesSwap_biCyclesSwap]
  · rw [← biCyclesSwap_restrictFst, hz₂, biCyclesSwap_biCyclesSwap]

end DerivedGeometry
