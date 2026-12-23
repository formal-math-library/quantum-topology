import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineTorsor
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Translation
import Canon.Lemmas.RingTheory.AmitsurUnits
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Torsors of a split torus over a local ring are trivial

An fppf torsor of `Spec k[M]`, `M` free, on a scheme has a lift of each morphism from the spectrum
of a local `k`-algebra: the descent cocycle of a point over a faithfully flat algebra is,
character by character, a coboundary by Hilbert 90.

## Main results

* `AlgebraicGeometry.SplitTorus.exists_character_eq_coboundary`: cocycles are coboundaries.
* `AlgebraicGeometry.SplitTorus.exists_lift_of_isLocalRing`: the section.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

noncomputable section

namespace AlgebraicGeometry.SplitTorus

open Algebra.TensorProduct

section Cocycle

variable {R B M : Type*} [CommRing R] [IsLocalRing R] [CommRing B] [Algebra R B]
  [Module.FaithfullyFlat R B] [AddCommGroup M] [Module.Free ℤ M]

/-- A cocycle of a split torus on the Amitsur complex of a faithfully flat algebra over a local
ring is a coboundary. -/
theorem exists_character_eq_coboundary (g : Multiplicative M →* (B ⊗[R] B)ˣ)
    (hg : ∀ m, map (AlgHom.id R B) (includeRight : B →ₐ[R] B ⊗[R] B) (g m : B ⊗[R] B) =
      map (AlgHom.id R B) (includeLeft : B →ₐ[R] B ⊗[R] B) (g m : B ⊗[R] B) *
        (includeRight : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)) (g m : B ⊗[R] B)) :
    ∃ h : Multiplicative M →* Bˣ,
      g = ((Units.map (includeLeft : B →ₐ[R] B ⊗[R] B).toMonoidHom).comp h)⁻¹ *
        (Units.map (includeRight : B →ₐ[R] B ⊗[R] B).toMonoidHom).comp h := by
  classical
  let e := Module.Free.chooseBasis ℤ M
  choose b hb using fun i ↦ exists_unit_eq_of_cocycle (g (Multiplicative.ofAdd (e i))).isUnit
    (hg _)
  let h : Multiplicative M →* Bˣ :=
    AddMonoidHom.toMultiplicativeLeft (e.constr ℤ fun i ↦ Additive.ofMul (b i)).toAddMonoidHom
  refine ⟨h, AddMonoidHom.toMultiplicativeLeft.symm.injective ?_⟩
  refine AddMonoidHom.toIntLinearMap_injective (e.ext fun i ↦ ?_)
  refine Additive.toMul.injective (Units.ext ?_)
  have hi : h (.ofAdd (e i)) = b i := by simp [h]
  change (g (.ofAdd (e i)) : B ⊗[R] B) = _
  rw [hb i, ← hi]
  simp

end Cocycle

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R]
  {P X : Over (Spec (CommRingCat.of k))} [RightActObj (scheme k M) P] (π : P ⟶ X)

/-- **A torsor of a split torus over a local ring is trivial**: it has a section. -/
theorem exists_lift_of_isLocalRing [Flat π.left] [Surjective π.left]
    [LocallyOfFinitePresentation π.left]
    (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
    (f : spec k R ⟶ X) : ∃ s : spec k R ⟶ P, s ≫ π = f := by
  let P' : Over (Spec (CommRingCat.of R)) := Over.mk (pullback.snd π.left f.left)
  have : Flat P'.hom := inferInstanceAs (Flat (pullback.snd π.left f.left))
  have : Surjective P'.hom := inferInstanceAs (Surjective (pullback.snd π.left f.left))
  have : LocallyOfFinitePresentation P'.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd π.left f.left))
  obtain ⟨B, hB, ⟨x'⟩⟩ := exists_point_faithfullyFlat P'
  let _ : Algebra k B := ((algebraMap R B).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hk : ∀ {C : Type u} [CommRing C] [Algebra R C] [Algebra k C] [IsScalarTower k R C],
      Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ (spec k R).hom = (spec k C).hom := by
    intro C _ _ _ _
    change Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)) = Spec.map (CommRingCat.ofHom (algebraMap k C))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have hw : RightActObj.act (M := scheme k M) (X := P) ≫ π = fst P (scheme k M) ≫ π := hP.w
  have hx' : (x'.left ≫ pullback.fst π.left f.left) ≫ π.left =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ f.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ f.left) (Over.w x')
  let x : spec k B ⟶ P := Over.homMk (x'.left ≫ pullback.fst π.left f.left) (by
    rw [← Over.w π]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hx')).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans hk)))
  have hx : x ≫ π = specMap k (IsScalarTower.toAlgHom k R B) ≫ f := Over.OverMorphism.ext hx'
  let i₁ : B →ₐ[k] B ⊗[R] B := (includeLeft : B →ₐ[R] B ⊗[R] B).restrictScalars k
  let i₂ : B →ₐ[k] B ⊗[R] B := (includeRight : B →ₐ[R] B ⊗[R] B).restrictScalars k
  let q₁₂ : B ⊗[R] B →ₐ[k] B ⊗[R] (B ⊗[R] B) :=
    (map (AlgHom.id R B) includeLeft).restrictScalars k
  let q₁₃ : B ⊗[R] B →ₐ[k] B ⊗[R] (B ⊗[R] B) :=
    (map (AlgHom.id R B) includeRight).restrictScalars k
  let q₂₃ : B ⊗[R] B →ₐ[k] B ⊗[R] (B ⊗[R] B) :=
    (includeRight : B ⊗[R] B →ₐ[R] B ⊗[R] (B ⊗[R] B)).restrictScalars k
  have comp_specMap : ∀ {C C' C'' : Type u} [CommRing C] [CommRing C'] [CommRing C''] [Algebra k C]
      [Algebra k C'] [Algebra k C''] (φ : C →ₐ[k] C') (ψ : C' →ₐ[k] C''),
      specMap k ψ ≫ specMap k φ = specMap k (ψ.comp φ) := by
    intros
    refine Over.OverMorphism.ext ?_
    simp only [Over.comp_left, OverClass.asOverHom_left]
    exact (Spec.map_comp _ _).symm
  -- the cocycle of the point
  obtain ⟨g, hg, -⟩ := RightActObj.existsUnique_translation hP (specMap k i₁ ≫ x)
    (specMap k i₂ ≫ x) (by
      rw [Category.assoc, Category.assoc, hx, ← Category.assoc, ← Category.assoc, comp_specMap,
        comp_specMap]
      refine congrArg (· ≫ f) (congrArg (specMap k) ?_)
      exact (AlgHom.ext fun r : R ↦
        ((includeLeft : B →ₐ[R] B ⊗[R] B).commutes r).trans
          ((includeRight : B →ₐ[R] B ⊗[R] B).commutes r).symm))
  let u : Multiplicative M →* (B ⊗[R] B)ˣ := (pointsEquiv k _).symm g
  have hgu : g = pointsEquiv k _ u := ((pointsEquiv k _).apply_symm_apply g).symm
  have hq : ∀ {C : Type u} [CommRing C] [Algebra k C] (q : B ⊗[R] B →ₐ[k] C),
      lift ((specMap k q ≫ specMap k i₁) ≫ x) (specMap k q ≫ g) ≫ RightActObj.act =
        (specMap k q ≫ specMap k i₂) ≫ x := by
    intro C _ _ q
    simp only [Category.assoc, ← hg, comp_lift_assoc]
  have e₁ : specMap k q₁₃ ≫ specMap k i₁ = specMap k q₁₂ ≫ specMap k i₁ := by
    rw [comp_specMap, comp_specMap]
    exact congrArg (specMap k) (AlgHom.ext fun b ↦ by simp [i₁, q₁₂, q₁₃])
  have e₂ : specMap k q₁₃ ≫ specMap k i₂ = specMap k q₂₃ ≫ specMap k i₂ := by
    rw [comp_specMap, comp_specMap]
    exact congrArg (specMap k) (AlgHom.ext fun b ↦ by simp [i₂, q₁₃, q₂₃])
  have e₃ : specMap k q₁₂ ≫ specMap k i₂ = specMap k q₂₃ ≫ specMap k i₁ := by
    rw [comp_specMap, comp_specMap]
    exact congrArg (specMap k) (AlgHom.ext fun b ↦ by simp [i₁, i₂, q₁₂, q₂₃])
  have hco' : specMap k q₁₃ ≫ g = (specMap k q₁₂ ≫ g) * (specMap k q₂₃ ≫ g) := by
    refine (RightActObj.existsUnique_translation hP
      ((specMap k q₁₃ ≫ specMap k i₁) ≫ x) ((specMap k q₁₃ ≫ specMap k i₂) ≫ x) ?_).unique
      (hq q₁₃) ?_
    · rw [← hq q₁₃, Category.assoc (CartesianMonoidalCategory.lift _ _), hw, lift_fst_assoc]
    · rw [e₁, RightActObj.act_mul, hq, e₃, hq, e₂]
  rw [hgu, pointsEquiv_comp, pointsEquiv_comp, pointsEquiv_comp] at hco'
  obtain ⟨c, hc⟩ := exists_character_eq_coboundary u fun m ↦ val_eq_mul_of_pointsEquiv k hco' m
  -- move the point along the coboundary
  let y : spec k B ⟶ P := CartesianMonoidalCategory.lift x (pointsEquiv k B c⁻¹) ≫ RightActObj.act
  have hy : specMap k i₁ ≫ y = specMap k i₂ ≫ y := by
    simp only [y, comp_lift_assoc, pointsEquiv_comp]
    rw [← hg, hgu, ← RightActObj.act_mul, ← map_mul]
    congr 3
    rw [hc]
    refine MonoidHom.ext fun m ↦ ?_
    simp [i₁, i₂]
  have h1 : y ≫ π = x ≫ π := by simp only [y, Category.assoc, hw, lift_fst_assoc]
  let y' : (algSpec (CommRingCat.of R)).obj (op B) ⟶ P' :=
    Over.homMk (pullback.lift y.left (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (congrArg CommaMorphism.left (h1.trans hx))) (pullback.lift_snd _ _ _)
  have hpush : IsPushout (CommAlgCat.ofHom (Algebra.ofId R B)) (CommAlgCat.ofHom (Algebra.ofId R B))
      (CommAlgCat.ofHom (includeLeft : B →ₐ[R] B ⊗[R] B))
      (CommAlgCat.ofHom (includeRight : B →ₐ[R] B ⊗[R] B)) :=
    (IsPushout.of_isColimit_binaryCofan_of_isInitial (CommAlgCat.binaryCofanIsColimit B B)
      CommAlgCat.isInitialSelf).flip
  obtain ⟨z, -, -⟩ := existsUnique_algSpec_map_comp_eq P' (A := CommAlgCat.of R R) (B := B)
    (CommAlgCat.ofHom (Algebra.ofId R B))
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hB) hpush y' (Over.OverMorphism.ext (by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((congrArg (fun f ↦ f.left) hy).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm)
      · exact (Over.w _).trans (Over.w _).symm))
  have hz : (z.left ≫ pullback.fst π.left f.left) ≫ π.left = f.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ f.left) ((Over.w z).trans (Spec.map_id _))).trans (Category.id_comp _)
  have hzX : (z.left ≫ pullback.fst π.left f.left) ≫ P.hom = (spec k R).hom := by
    rw [← Over.w π, ← Category.assoc, hz]
    exact Over.w f
  exact ⟨Over.homMk _ hzX, Over.OverMorphism.ext hz⟩

end AlgebraicGeometry.SplitTorus
