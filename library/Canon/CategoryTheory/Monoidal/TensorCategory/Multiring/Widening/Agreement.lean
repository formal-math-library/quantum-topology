import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring

universe w v u

namespace CategoryTheory.MultiringAgreement

open MonoidalCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Agreement (EGNO Definitions 4.1.1 and 4.2.3, `End(𝟙) ≅ k`), for the module
`Canon.CategoryTheory.Monoidal.TensorCategory.Multiring`: the form used by its fields
`IsTensorCategory.bijective_smul_id_tensorUnit` and
`IsRingCategory.bijective_smul_id_tensorUnit`, bijectivity of `c ↦ c • 𝟙_𝟙`, holds exactly
when there is a `k`-algebra isomorphism `End(𝟙) ≃ₐ[k] k`. The printed `≅` is read as an
isomorphism of `k`-algebras; a `k`-algebra map out of `k` is unique (it is `Algebra.ofId`), so
any such isomorphism has inverse `c ↦ c • 𝟙_𝟙`. Here `k` is an arbitrary field, whereas EGNO
assume `k` algebraically closed; off that domain a bare ring isomorphism `End(𝟙) ≅ k` would be a
weaker condition (it need not be `k`-linear).
Users needing algebraic closedness (Schur-type statements, fusion categories) must carry
`[IsAlgClosed k]` themselves. -/
theorem bijective_smul_id_tensorUnit_iff_nonempty_algEquiv :
    (Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) ↔ Nonempty (End (𝟙_ C) ≃ₐ[k] k) := by
  have hmap : (fun c : k => c • 𝟙 (𝟙_ C)) = Algebra.ofId k (End (𝟙_ C)) := by
    funext c
    rw [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro hb
    rw [hmap] at hb
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hb).symm⟩
  · rintro ⟨e⟩
    have he : (fun c : k => c • 𝟙 (𝟙_ C)) = e.symm := by
      rw [hmap]
      funext c
      exact DFunLike.congr_fun
        (Subsingleton.elim (Algebra.ofId k (End (𝟙_ C))) e.symm.toAlgHom) c
    rw [he]
    exact e.symm.bijective

end CategoryTheory.MultiringAgreement
