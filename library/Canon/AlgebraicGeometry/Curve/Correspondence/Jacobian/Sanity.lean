import Canon.AlgebraicGeometry.Curve.Correspondence.Jacobian

universe u

open CategoryTheory Order MonoidalCategory MonObj

namespace AlgebraicGeometry

section Jacobian

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X]

variable (M : Scheme.JacobianModel k X)

/-- The identity of `J` acts as the identity of `J(X)`. -/
theorem Scheme.JacobianModel.endToEnd_id : M.endToEnd (𝟙 M.J) = 1 := by
  funext x
  show M.pointsEquiv (M.pointsEquiv.symm x ≫ 𝟙 _) = x
  simp only [Category.comp_id, Equiv.apply_symm_apply]

/-- Composition of regular maps is composition of the induced endomorphisms (`φ` first). -/
theorem Scheme.JacobianModel.endToEnd_comp (φ ψ : M.J ⟶ M.J) :
    M.endToEnd (φ ≫ ψ) = M.endToEnd ψ * M.endToEnd φ := by
  funext x
  show M.pointsEquiv (M.pointsEquiv.symm x ≫ φ ≫ ψ) =
    M.pointsEquiv (M.pointsEquiv.symm (M.pointsEquiv (M.pointsEquiv.symm x ≫ φ)) ≫ ψ)
  simp only [Equiv.symm_apply_apply, Category.assoc]

/-- The endomorphisms of `J(X)` coming from `End(J)` fix `0`. -/
theorem Scheme.JacobianModel.map_zero_of_mem_regularEndomorphisms
    {ψ : Function.End (Scheme.PicZero k X)} (hψ : ψ ∈ M.regularEndomorphisms) : ψ 0 = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := hψ
  have h1 : M.pointsEquiv 1 = 0 := by
    have h := M.map_mul 1 1
    rw [_root_.mul_one] at h
    simpa only [left_eq_add] using h
  have h3 : (1 : 𝟙_ (Over (Spec (.of k))) ⟶ M.J) ≫ φ = 1 := by
    rw [Hom.one_def, Category.assoc, hφ]
  show M.pointsEquiv (M.pointsEquiv.symm 0 ≫ φ) = 0
  rw [← h1, Equiv.symm_apply_apply, h3]

/-- The Abel–Jacobi map sends the base point to the origin of `J(X)`: `[P₀ − P₀] = 0`. -/
theorem Scheme.JacobianModel.pointsEquiv_basePoint_abelJacobi :
    M.pointsEquiv (M.basePoint ≫ M.abelJacobi) = 0 := by
  rw [M.pointsEquiv_abelJacobi M.basePoint (by rw [sub_self]; exact zero_mem _),
    ← QuotientAddGroup.mk_zero]
  congr 1
  exact Subtype.ext (sub_self _)

/-- The Albanese property applied to `A = J`, `g = aj`: the only homomorphism `f : J → J` with
`f ∘ aj = aj` is the identity (so no proper quotient `J → J'` can serve as `aj`'s target). -/
theorem Scheme.JacobianModel.eq_id_of_abelJacobi_comp (f : M.J ⟶ M.J) [IsMonHom f]
    (hf : M.abelJacobi ≫ f = M.abelJacobi) : f = 𝟙 M.J := by
  have h1 : M.pointsEquiv 1 = 0 := by
    have h := M.map_mul 1 1
    rw [_root_.mul_one] at h
    simpa only [left_eq_add] using h
  have hb : M.basePoint ≫ M.abelJacobi = 1 :=
    M.pointsEquiv.injective (M.pointsEquiv_basePoint_abelJacobi.trans h1.symm)
  have := M.isProper
  have := M.smooth
  have := M.isIntegral
  obtain ⟨f₀, -, hu⟩ := M.albanese M.J M.abelJacobi hb
  exact (hu f ⟨inferInstance, hf⟩).trans (hu (𝟙 M.J) ⟨inferInstance, Category.comp_id _⟩).symm

end Jacobian

end AlgebraicGeometry
