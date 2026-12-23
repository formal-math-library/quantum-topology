import Canon.AlgebraicGeometry.AbelianVariety.Virtual.BObject

/-!
# The Frobenius element of a virtual abelian variety is an endomorphism of it

The relative Frobenius of `A^{(q)}` is the twist of that of `A`. Hence `π_A = u ∘ Φ_A`, an
endomorphism of `A`, is one of the pair `(A, u)` too.
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

namespace ComplementaryLemmas.VirtualFrobenius

variable (p : ℕ) [hp : Fact p.Prime]

/-- The absolute Frobenius commutes with every morphism. -/
theorem absoluteFrobenius_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) :
    f ≫ Y.absoluteFrobenius p hY = X.absoluteFrobenius p hX ≫ f := by
  refine Scheme.Hom.ext rfl fun U => ?_
  erw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  ext s
  change f.app U ((Y.absoluteFrobenius p hY).app U s) =
    (X.absoluteFrobenius p hX).app (f ⁻¹ᵁ U) (f.app U s)
  exact map_pow (f.app U).hom s p

/-- The iterates of the absolute Frobenius commute with every morphism. -/
theorem absoluteFrobenius_pow_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (n : ℕ) :
    f ≫ (End.of (Y.absoluteFrobenius p hY) ^ n : Y ⟶ Y) =
      (End.of (X.absoluteFrobenius p hX) ^ n : X ⟶ X) ≫ f := by
  induction n with
  | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', End.mul_def, End.mul_def, reassoc_of% ih,
      absoluteFrobenius_naturality p f hX hY, Category.assoc]

variable {K : Type u} [Field K] [CharP K p]

omit hp in
/-- `p = 0` on every scheme over a field of characteristic `p`. -/
theorem natCast_eq_zero (A : Over (Spec (.of K))) : (p : Γ(A.left, ⊤)) = 0 := by
  have h : (p : Γ(Spec (.of K), ⊤)) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso (.of K)).inv.hom p, CharP.cast_eq_zero, map_zero]
  rw [← map_natCast A.hom.appTop.hom p, h, map_zero]

/-- The relative Frobenius followed by the first projection is the absolute Frobenius. -/
theorem relativeFrobenius_fst (r : ℕ) (A : Over (Spec (.of K))) :
    (relativeFrobenius p r A).left ≫
      pullback.fst A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) =
      (End.of (A.left.absoluteFrobenius p (natCast_eq_zero p A)) ^ r : A.left ⟶ A.left) := by
  simp only [relativeFrobenius, Scheme.relativeFrobenius, Over.homMk_left, Category.assoc,
    pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]

/-- The relative Frobenius followed by the second projection is the structure map. -/
theorem relativeFrobenius_snd (r : ℕ) (A : Over (Spec (.of K))) :
    (relativeFrobenius p r A).left ≫
      pullback.snd A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) = A.hom := by
  simp only [relativeFrobenius, Scheme.relativeFrobenius, Over.homMk_left, Category.assoc,
    pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]

/-- The iterates of the absolute Frobenius of `Spec K` are given by those of the Frobenius of `K`.
-/
theorem specMap_iterateFrobenius (r : ℕ) :
    Spec.map (CommRingCat.ofHom (iterateFrobenius K p r)) =
      (End.of ((Spec (.of K)).absoluteFrobenius p (natCast_eq_zero p (Over.mk (𝟙 _)))) ^ r :
        Spec (.of K) ⟶ Spec (.of K)) := by
  have h := relativeFrobenius_fst p r (Over.mk (𝟙 (Spec (.of K))))
  have h' := relativeFrobenius_snd p r (Over.mk (𝟙 (Spec (.of K))))
  have hc := pullback.condition (f := (Over.mk (𝟙 (Spec (.of K)))).hom)
    (g := Spec.map (CommRingCat.ofHom (iterateFrobenius K p r)))
  refine Eq.trans ?_ h
  rw [← Category.comp_id (pullback.fst _ _)]
  erw [hc, reassoc_of% h']
  exact (Category.id_comp _).symm

/-- The relative Frobenius of `A^{(q)}` is the twist of that of `A`. -/
theorem baseChangeMap_relativeFrobenius (r : ℕ) (A : Over (Spec (.of K))) :
    baseChangeMap (iterateFrobenius K p r) (relativeFrobenius p r A) =
      relativeFrobenius p r (baseChange (iterateFrobenius K p r) A) := by
  have h₁ : (baseChangeMap (iterateFrobenius K p r) (relativeFrobenius p r A)).left ≫
      pullback.fst (baseChange (iterateFrobenius K p r) A).hom _ =
        pullback.fst A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) ≫
          (relativeFrobenius p r A).left := pullback.lift_fst _ _ _
  have h₂ : (baseChangeMap (iterateFrobenius K p r) (relativeFrobenius p r A)).left ≫
      pullback.snd (baseChange (iterateFrobenius K p r) A).hom _ =
        pullback.snd A.hom (Spec.map (CommRingCat.ofHom (iterateFrobenius K p r))) :=
    pullback.lift_snd _ _ _
  ext : 1
  apply pullback.hom_ext
  · rw [h₁, relativeFrobenius_fst]
    apply pullback.hom_ext
    · rw [Category.assoc, relativeFrobenius_fst]
      exact absoluteFrobenius_pow_naturality p _ _ _ r
    · rw [Category.assoc, relativeFrobenius_snd, pullback.condition]
      exact (congrArg (_ ≫ ·) (specMap_iterateFrobenius p r)).trans
        (absoluteFrobenius_pow_naturality p _ _ _ r)
  · rw [h₂, relativeFrobenius_snd]
    rfl

variable {R : Type v} [CommRing R]

/-- The Frobenius of the twist of an abelian variety, up to isogeny, is the twist of its Frobenius.
-/
theorem twist_map_relativeFrobenius (r : ℕ) (A : IsogenyCategory K R) :
    (IsogenyCategory.twist (iterateFrobenius K p r)).map
        ((IsogenyCategory.relativeFrobenius p r).app A) =
      (IsogenyCategory.relativeFrobenius p r).app
        ((IsogenyCategory.twist (iterateFrobenius K p r)).obj A) := by
  change LinearMap.lTensor R _ ((1 : R) ⊗ₜ[ℤ] _) = (1 : R) ⊗ₜ[ℤ] _
  rw [LinearMap.lTensor_tmul]
  exact congrArg _ (HomGroup.ext (baseChangeMap_relativeFrobenius p r A.toOver))

/-- `π_A = u ∘ Φ_A` is an endomorphism of the pair `(A, u)`. -/
theorem frob_comm (r : ℕ) (X : Endofunctor.InvertibleAlgebra
      (IsogenyCategory.twist (R := R) (iterateFrobenius K p r))) :
    (IsogenyCategory.twist (iterateFrobenius K p r)).map
        (Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X) ≫ X.obj.str =
      X.obj.str ≫
        Endofunctor.InvertibleAlgebra.frob (IsogenyCategory.relativeFrobenius p r) X := by
  have h := (IsogenyCategory.relativeFrobenius p r).naturality X.obj.str
  rw [Endofunctor.InvertibleAlgebra.frob, Functor.map_comp, twist_map_relativeFrobenius]
  rw [Functor.id_map] at h
  exact (congrArg (· ≫ X.obj.str) h.symm).trans (Category.assoc _ _ _)

end ComplementaryLemmas.VirtualFrobenius
