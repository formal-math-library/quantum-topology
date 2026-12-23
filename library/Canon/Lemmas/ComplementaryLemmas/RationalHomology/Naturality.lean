/-
The finite adelic points of the homology of a complex abelian variety are functorial.
-/
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Homology
import Canon.Lemmas.ComplementaryLemmas.RationalHomology.Period
import Canon.Lemmas.ComplementaryLemmas.Shimura.IdeleSigns
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.TateMap

/-!
# `V_f A = H₁(A, ℚ) ⊗ 𝔸_f` is natural

* `ComplementaryLemmas.Homology.periodEquiv_tateMap`: the isomorphism is natural for morphisms up to
  isogeny.
* `ComplementaryLemmas.Homology.transport`: the exponential map of an isomorphic abelian variety.
* `ComplementaryLemmas.Homology.exists_mul_algebraMap_eq_one`: the endomorphisms of `A` that act on `V_f A`
  by a scalar do so by a rational number.
* `ComplementaryLemmas.Homology.exists_unit_forall_ne`: not every unit of `𝔸_f` is a rational number.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open IsDedekindDomain FiniteAdeleRing
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.Homology

open RationalHomology

/-- The exponential map of an isomorphic abelian variety. -/
def transport {A B : Over (Spec (.of ℂ))} [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]
    [GrpObj B] [IsCommMonObj B] [IsAbelianVariety B] (E : ExponentialUniformization A) (f : A ≅ B)
    [IsMonHom f.hom] : ExponentialUniformization B :=
  let F : (𝟙_ (Over (Spec (.of ℂ))) ⟶ A) ≃* (𝟙_ (Over (Spec (.of ℂ))) ⟶ B) :=
    { IsMonHom.monoidHom f.hom _ with
      invFun := fun x => x ≫ f.inv
      left_inv := fun x => (Category.assoc _ _ _).trans (by rw [f.hom_inv_id, Category.comp_id])
      right_inv := fun x => (Category.assoc _ _ _).trans (by rw [f.inv_hom_id, Category.comp_id]) }
  have hker : (F.toAdditive.toAddMonoidHom.comp E.exp).ker = E.exp.ker := by
    ext v
    exact F.toAdditive.map_eq_zero_iff
  { Lie := E.Lie
    tangent := E.tangent.trans (MonoidHom.toMulEquiv (tangentMap f.hom) (tangentMap f.inv)
      (MonoidHom.ext fun t => Subtype.ext (by simp [tangentMap]))
      (MonoidHom.ext fun t => Subtype.ext (by simp [tangentMap]))).toAdditive
    tangent_smul := fun c v => (congrArg (fun t => tangentMap f.hom t) (E.tangent_smul c v)).trans
      (tangentMap_smul f.hom c _)
    exp := F.toAdditive.toAddMonoidHom.comp E.exp
    isExponentialMap := isExponentialMap_comp E.isExponentialMap f.hom
    exp_surjective := F.toAdditive.surjective.comp E.exp_surjective
    isFull := hker ▸ E.isFull }

variable {A B : IsogenyCategory ℂ ℚ} (E : ExponentialUniformization A.toOver)
  (E' : ExponentialUniformization B.toOver)

theorem periodEquiv_homGroup_tateMap (f : HomGroup A.toOver B.toOver)
    (x : rationalAdelicTateModule A.toOver) :
    periodEquiv E' (HomGroup.tateMap f x) =
      ((latticeMap E E' f.hom).toIntLinearMap.baseChange ℚ).baseChange 𝔸ᶠ[ℤ, ℚ]
        (periodEquiv E x) :=
  torsionEquiv_baseChange_map _ (isTorsionMap_periodTateMap E) _ (isTorsionMap_periodTateMap E')
    (g := latticeMap E E' f.hom)
    (F := adelicTateModule.map (IsMonHom.monoidHom f.hom (geometricPointOver ℂ)))
    (fun l => congrArg Additive.toMul (periodTateMap_latticeMap E E' f.hom l).symm)
    (fun _ _ _ h => congrArg (· ≫ f.hom) h) x

/-- **The isomorphism of `V_f A` with `H₁(A, ℚ) ⊗ 𝔸_f` is natural.** -/
theorem periodEquiv_tateMap (u : A ⟶ B) (x : rationalAdelicTateModule A.toOver) :
    periodEquiv E' (IsogenyCategory.tateMap u x) =
      (homologyMap E E' u).baseChange 𝔸ᶠ[ℤ, ℚ] (periodEquiv E x) := by
  obtain ⟨q, f, rfl⟩ := WeilPairing.exists_eq_smul_tmul (M := HomGroup A.toOver B.toOver) u
  have h₁ : homologyMap E E' (q • ((1 : ℚ) ⊗ₜ[ℤ] f)) =
      q • (latticeMap E E' f.hom).toIntLinearMap.baseChange ℚ := by
    rw [map_smul]
    refine congrArg (q • ·) (TensorProduct.AlgebraTensorModule.ext fun s v => ?_)
    refine (homologyMap_tmul E E' 1 s f v).trans ?_
    rw [_root_.one_mul]
    rfl
  have h₂ : IsogenyCategory.tateMap (A := A) (B := B) (q • ((1 : ℚ) ⊗ₜ[ℤ] f)) =
      q • HomGroup.tateMap f := by
    rw [← WeilPairing.tmul_eq_smul]
    exact WeilPairing.tateMap_tmul q f
  rw [h₁, h₂, LinearMap.baseChange_smul, LinearMap.smul_apply, map_smul,
    periodEquiv_homGroup_tateMap, LinearMap.smul_apply]

/-- If the multiplication by `a⁻¹` on `V_f A` comes from an endomorphism of `A` up to isogeny, then
`a` is a rational number. -/
theorem exists_mul_algebraMap_eq_one {J : Type*} (b : Module.Basis J ℤ E.torus.L) (i : J)
    {a : 𝔸ᶠ[ℤ, ℚ]} {u : A ⟶ A}
    (h : ∀ x, a • periodEquiv E (IsogenyCategory.tateMap u x) = periodEquiv E x) :
    ∃ q : ℚ, a * algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] q = 1 := by
  let c := b.baseChange ℚ
  let φ := (Algebra.linearMap ℚ 𝔸ᶠ[ℤ, ℚ] ∘ₗ c.coord i).liftBaseChange 𝔸ᶠ[ℤ, ℚ]
  have hφ (v) : φ (1 ⊗ₜ v) = algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] (c.coord i v) :=
    (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _)
  refine ⟨c.coord i (homologyMap E E u (c i)), ?_⟩
  obtain ⟨x, hx⟩ := (periodEquiv E).surjective (1 ⊗ₜ c i)
  have h1 := congrArg φ (h x)
  have hc : c.coord i (c i) = 1 := by rw [c.coord_apply, c.repr_self, Finsupp.single_eq_same]
  rwa [periodEquiv_tateMap, hx, LinearMap.baseChange_tmul, map_smul, hφ, hφ, hc, map_one,
    smul_eq_mul] at h1

/-- Not every unit of `𝔸_f` is a rational number. -/
theorem exists_unit_forall_ne :
    ∃ a : 𝔸ᶠ[ℤ, ℚ]ˣ, ∀ q : ℚ, (a : 𝔸ᶠ[ℤ, ℚ]) * algebraMap ℚ 𝔸ᶠ[ℤ, ℚ] q ≠ 1 := by
  refine ⟨IdeleSigns.isUnit_twoAtFive.unit, fun q h => ?_⟩
  have hq : q ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at h
    exact zero_ne_one h
  have h1 : IdeleSigns.isUnit_twoAtFive.unit = (unitEmbedding ℤ ℚ (Units.mk0 q hq))⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext h)
  exact IdeleSigns.twoAtFive_notMem_signs (h1 ▸ inv_mem (IdeleSigns.rational_mem_signs _))

end ComplementaryLemmas.Homology
