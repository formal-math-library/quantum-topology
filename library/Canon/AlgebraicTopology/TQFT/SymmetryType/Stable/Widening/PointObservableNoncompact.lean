import Canon.AlgebraicTopology.TQFT.SymmetryType.Stable

open Matrix Bundle

noncomputable section

namespace SymmetryType.WideningPointObservable

variable {n : ℕ} {H : Type*} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)

/-- `H̄ₙ` acting on the trivial line bundle over `Eⁿ` through the base only. -/
abbrev trivialAction :
    MulAction (EuclideanExtension ρ) (TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) where
  smul g e := ⟨euclideanSmul ρ g e.proj, e.snd⟩
  one_smul e := by
    show (⟨euclideanSmul ρ 1 e.proj, e.snd⟩ : TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) = e
    have h1 : euclideanSmul ρ 1 e.proj = e.proj := by
      rw [euclideanSmul, SemidirectProduct.one_right, SemidirectProduct.one_left, map_one,
        OneMemClass.coe_one, one_mulVec, toAdd_one, add_zero]
    rw [h1]
  mul_smul g h e := by
    show (⟨euclideanSmul ρ (g * h) e.proj, e.snd⟩ : TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ)) =
      ⟨euclideanSmul ρ g (euclideanSmul ρ h e.proj), e.snd⟩
    congr 1
    simp only [euclideanSmul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
      Submonoid.coe_mul, toAdd_mul, EuclideanGroup.orthogonalAction, MonoidHom.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, mulVec_add,
      mulVec_mulVec]
    abel

attribute [local instance] trivialAction

/-- The trivial line bundle over `Eⁿ` with `H̄ₙ` acting on the base is a point-observable bundle,
for any continuous `ρ`. -/
theorem pointObservableBundle_nonempty [TopologicalSpace H]
    (hρ : Continuous fun h => ((ρ h : orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) :
    Nonempty (PointObservableBundle ρ) :=
  ⟨{ F := ℂ
     O := Trivial (Fin n → ℝ) ℂ
     continuous_smul := by
       have he : Continuous fun p : (Fin n → ℝ) × H × TotalSpace ℂ (Trivial (Fin n → ℝ) ℂ) =>
           Trivial.homeomorphProd (Fin n → ℝ) ℂ p.2.2 :=
         (Trivial.homeomorphProd (Fin n → ℝ) ℂ).continuous.comp continuous_snd.snd
       exact (Trivial.homeomorphProd (Fin n → ℝ) ℂ).symm.continuous.comp
         ((((hρ.comp continuous_snd.fst).matrix_mulVec he.fst).add continuous_fst).prodMk he.snd)
     proj_smul := fun _ _ => rfl
     linear_smul := fun _ _ => ⟨LinearMap.id, fun _ => rfl⟩ }⟩

/-- The declarations at the instance: for `H = ℤ`, `n = 2` and `ρ` trivial, `H̄₂ → Euc₂` sends
`(b, k)` to `(b, 1)`, and a point-observable bundle exists.
Catalogue: qt-con-euclidean-symmetry-group-hn-bar-and-the-point-observable-bun. -/
theorem toEuclideanGroup_and_nonempty :
    (∀ (b : Multiplicative (Fin 2 → ℝ)) (k : Multiplicative ℤ),
      toEuclideanGroup (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ) ⟨b, k⟩ = ⟨b, 1⟩) ∧
    Nonempty (PointObservableBundle (1 : Multiplicative ℤ →* orthogonalGroup (Fin 2) ℝ)) := by
  refine ⟨fun _ _ => rfl, pointObservableBundle_nonempty _ ?_⟩
  simp only [MonoidHom.one_apply, OneMemClass.coe_one]
  exact continuous_const

/-- The group of the instance is not compact (the source's `Hₙ` is a compact Lie group).
Catalogue: qt-con-euclidean-symmetry-group-hn-bar-and-the-point-observable-bun. -/
theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := fun _ =>
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  not_finite (Multiplicative ℤ)

end SymmetryType.WideningPointObservable
