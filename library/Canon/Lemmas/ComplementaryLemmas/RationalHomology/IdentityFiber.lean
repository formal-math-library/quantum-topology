import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism

/-!
# The base change of an abelian variety along the identity

## Main definitions and results

* `ComplementaryLemmas.RationalHomology.baseChangeFst`: the isomorphism of the base change `A^τ` with `A`,
  for `τ` the identity.
* `ComplementaryLemmas.RationalHomology.pointsBaseChange_comp_baseChangeFst`: the base change of the
  geometric points.
* `ComplementaryLemmas.RationalHomology.isogenyIso`: an isomorphism of abelian varieties is an isomorphism
  up to isogeny.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Limits
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalHomology

section

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (F : C ⥤ C) [F.Monoidal]
  (a : ∀ X, F.obj X ⟶ X) (ha : ∀ ⦃X Y : C⦄ (g : X ⟶ Y), F.map g ≫ a Y = a X ≫ g)

open scoped Obj

include ha in
/-- A natural transformation from a monoidal functor to the identity is multiplicative. -/
theorem isMonHom_app (A : C) [MonObj A] : IsMonHom (a A) where
  one_hom := by
    rw [Functor.obj.η_def, Category.assoc, ha, ← Category.assoc, toUnit_unique (_ ≫ a _) (𝟙 _),
      Category.id_comp]
  mul_hom := by
    rw [Functor.obj.μ_def, Category.assoc, ha, ← Category.assoc]
    refine congrArg (· ≫ μ[A]) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, ← ha, Functor.Monoidal.μ_fst_assoc, tensorHom_fst]
    · rw [Category.assoc, ← ha, Functor.Monoidal.μ_snd_assoc, tensorHom_snd]

end

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))

/-- The projection `A^τ → A` for `τ` the identity. -/
def baseChangeFst : baseChange (RingHom.id K) A ⟶ A :=
  Over.homMk (pullback.fst A.hom _) (pullback.condition.trans
    ((congrArg (pullback.snd A.hom _ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)))

instance : IsIso (baseChangeFst A) := by
  have h : IsIso (Spec.map (CommRingCat.ofHom (RingHom.id K))) := by
    rw [CommRingCat.ofHom_id]
    infer_instance
  have : IsIso ((Over.forget _).map (baseChangeFst A)) :=
    inferInstanceAs (IsIso (pullback.fst A.hom (Spec.map (CommRingCat.ofHom (RingHom.id K)))))
  exact isIso_of_reflects_iso _ (Over.forget _)

instance isMonHom_baseChangeFst [GrpObj A] : IsMonHom (baseChangeFst A) :=
  isMonHom_app (Over.pullback _) baseChangeFst
    (fun _ _ _ => Over.OverMorphism.ext (pullback.lift_fst _ _ _)) A

/-- The base change of a geometric point along the identity is the same point. -/
theorem pointsBaseChange_comp_baseChangeFst [IsAlgClosed K] [GrpObj A]
    (x : geometricPointOver K ⟶ A) :
    pointsBaseChange (RingHom.id K) (algebraicClosureLift _)
      (algebraicClosureLift_comp_algebraMap _) A x ≫ baseChangeFst A = x := by
  have hσ : algebraicClosureLift (RingHom.id K) = RingHom.id _ := RingHom.ext fun z => by
    obtain ⟨w, rfl⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := AlgebraicClosure K)).2 z
    exact DFunLike.congr_fun (algebraicClosureLift_comp_algebraMap (RingHom.id K)) w
  let c := (Over.mapPullbackAdj (Spec.map (CommRingCat.ofHom (RingHom.id K)))).unit.app
    (geometricPointOver K)
  have hc : (c.left ≫ pullback.fst _ _ : _ ⟶ (geometricPointOver K).left) = 𝟙 _ :=
    pullback.lift_fst _ _ _
  refine Over.OverMorphism.ext ?_
  change (c.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
  refine (congrArg (· ≫ _) hc).trans ((Category.id_comp _).trans ?_)
  change Spec.map (CommRingCat.ofHom (algebraicClosureLift (RingHom.id K))) ≫ x.left = x.left
  rw [hσ, CommRingCat.ofHom_id, Spec.map_id]
  exact Category.id_comp x.left

/-- An isomorphism of abelian varieties as an isomorphism up to isogeny. -/
def isogenyIso {A B : IsogenyCategory K ℚ} (f : A.toOver ≅ B.toOver) [IsMonHom f.hom] : A ≅ B where
  hom := (1 : ℚ) ⊗ₜ[ℤ] HomGroup.mk f.hom
  inv := (1 : ℚ) ⊗ₜ[ℤ] HomGroup.mk f.inv
  hom_inv_id := (IsogenyCategory.compR_tmul 1 1 _ _).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (_root_.one_mul 1) (HomGroup.ext f.hom_inv_id))
  inv_hom_id := (IsogenyCategory.compR_tmul 1 1 _ _).trans
    (congrArg₂ (· ⊗ₜ[ℤ] ·) (_root_.one_mul 1) (HomGroup.ext f.inv_hom_id))

end ComplementaryLemmas.RationalHomology
