import Canon.AlgebraicGeometry.Variety.Twist
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Complex.Module

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

section Twist

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- Being a `k'/k`-twist is symmetric: if `Y` is a twist of `X`, then `X` is a twist of `Y`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem IsTwist.symm {X Y : Over (Spec (.of k))} (h : IsTwist k' X Y) : IsTwist k' Y X :=
  h.elim fun e => ⟨e.symm⟩

/-- A `k`-scheme `k`-isomorphic to `X` is a (trivial) `k'/k`-twist of `X`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem isTwist_of_iso {X Y : Over (Spec (.of k))} (e : X ≅ Y) : IsTwist k' X Y :=
  ⟨(Over.pullback _).mapIso e⟩

/-- The empty `k`-scheme is not a `k'/k`-twist of the point `Spec k`.
Catalogue: nt-def-twist-of-a-variety. -/
theorem not_isTwist_spec_empty :
    ¬ IsTwist k' (Over.mk (𝟙 (Spec (.of k)))) (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨e⟩
  obtain ⟨x⟩ : Nonempty
      (pullback (C := Scheme.{u}) (𝟙 (Spec (.of k)))
        (Spec.map (CommRingCat.ofHom (algebraMap k k')))) :=
    inferInstance
  exact IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme.{u}))
    ((e.hom.left ≫ pullback.fst (Scheme.emptyTo (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k')))) x)

end Twist

section Cocycle

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- The trivial twist `(X, id)` has the trivial cocycle: `f_σ = 1` for every `σ`.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
theorem twistCocycle_refl (X : Over (Spec (.of k))) (σ : k' ≃ₐ[k] k') :
    twistCocycle k'
      (Iso.refl ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X)) σ =
        1 := by
  refine Aut.ext (Over.OverMorphism.ext ?_)
  change ((galoisAut k' X σ).inv ≫ (𝟙 _ ≫ (galoisAut k' X σ).hom)) ≫ 𝟙 _ = 𝟙 _
  simp

/-- Changing the trivialisation `φ` to `φ ∘ a`, `a ∈ Aut(X_{k'})`, changes the cocycle to the
cohomologous one `a⁻¹ · f_σ · σ(a)`.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
theorem twistCocycle_trans {X Y : Over (Spec (.of k))}
    (a : Aut ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X))
    (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y)
    (σ : k' ≃ₐ[k] k') :
    twistCocycle k' (a ≪≫ φ) σ = a⁻¹ * twistCocycle k' φ σ * σ • a := by
  refine Aut.ext (Over.OverMorphism.ext ?_)
  change ((galoisAut k' X σ).inv ≫ ((a.hom.left ≫ φ.hom.left) ≫ (galoisAut k' Y σ).hom)) ≫
      (φ.inv.left ≫ a.inv.left) =
    ((galoisAut k' X σ).inv ≫ (a.hom.left ≫ (galoisAut k' X σ).hom)) ≫
      ((((galoisAut k' X σ).inv ≫ (φ.hom.left ≫ (galoisAut k' Y σ).hom)) ≫ φ.inv.left) ≫
        a.inv.left)
  simp only [Category.assoc, galoisAut_hom_inv_id_assoc]

/-- The cocycle of a twist is a crossed homomorphism: `f_{στ} = f_σ · σ(f_τ)`.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
theorem isNonabelianCocycle₁_twistCocycle {X Y : Over (Spec (.of k))}
    (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y) :
    groupCohomology.IsNonabelianCocycle₁ (twistCocycle k' φ) := by
  intro σ τ
  have hm (Z : Over (Spec (.of k))) :
      (galoisAut k' Z (σ * τ)).hom = (galoisAut k' Z τ).hom ≫ (galoisAut k' Z σ).hom :=
    congrArg Iso.hom (map_mul (galoisAut k' Z) σ τ)
  have hi (Z : Over (Spec (.of k))) :
      (galoisAut k' Z (σ * τ)).inv = (galoisAut k' Z σ).inv ≫ (galoisAut k' Z τ).inv :=
    congrArg Iso.inv (map_mul (galoisAut k' Z) σ τ)
  refine Aut.ext (Over.OverMorphism.ext ?_)
  change ((galoisAut k' X (σ * τ)).inv ≫ (φ.hom.left ≫ (galoisAut k' Y (σ * τ)).hom)) ≫
      φ.inv.left =
    ((galoisAut k' X σ).inv ≫ ((((galoisAut k' X τ).inv ≫
      (φ.hom.left ≫ (galoisAut k' Y τ).hom)) ≫ φ.inv.left) ≫ (galoisAut k' X σ).hom)) ≫
      (((galoisAut k' X σ).inv ≫ (φ.hom.left ≫ (galoisAut k' Y σ).hom)) ≫ φ.inv.left)
  simp only [hm, hi, Category.assoc, galoisAut_hom_inv_id_assoc, Over.inv_left_hom_left_assoc]

/-- The Galois action on base changes is not trivial: complex conjugation acts on
`(Spec ℝ)_ℂ = Spec ℂ` by a non-identity automorphism.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
theorem galoisAut_conjAe_ne_one :
    galoisAut ℂ (Over.mk (𝟙 (Spec (.of ℝ)))) Complex.conjAe ≠ 1 := by
  intro h
  have h1 : (galoisAut ℂ (Over.mk (𝟙 (Spec (.of ℝ)))) Complex.conjAe).hom ≫
      pullback.snd (𝟙 (Spec (.of ℝ))) (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) =
      pullback.snd (𝟙 (Spec (.of ℝ))) (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ≫ 𝟙 _ := by
    rw [h, Category.comp_id]; exact Category.id_comp _
  have h2 : pullback.snd (𝟙 (Spec (.of ℝ))) (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) ≫
      Spec.map (CommRingCat.ofHom (Complex.conjAe⁻¹ : ℂ ≃ₐ[ℝ] ℂ).toAlgHom.toRingHom) =
      pullback.snd _ _ ≫ 𝟙 _ :=
    (pullback.lift_snd _ _ _).symm.trans h1
  have h3 := (cancel_epi _).mp h2
  rw [← Spec.map_id] at h3
  have h4 : (Complex.conjAe⁻¹ : ℂ ≃ₐ[ℝ] ℂ) = 1 := AlgEquiv.ext fun z =>
    congrArg (fun f : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => f.hom z) (Spec.map_injective h3)
  rw [inv_eq_one] at h4
  have h5 := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ Complex.I) h4
  norm_num [Complex.conjAe_coe, Complex.ext_iff] at h5

end Cocycle

section SeveriBrauer

variable (k : Type u) [Field k]

/-- Test (the trivial twist): projective space `ℙⁿ_k` is a Severi–Brauer variety for every
`n ≥ 0`, including the point `ℙ⁰_k`.
Catalogue: nt-def-severi-brauer-variety. -/
theorem isSeveriBrauer_projectiveSpace (n : ℕ) : IsSeveriBrauer (projectiveSpace k n) :=
  ⟨n, ⟨Iso.refl _⟩⟩

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Degenerate case: the empty `k`-scheme is not a Severi–Brauer variety (every `ℙⁿ_{kˢ}` is
nonempty; `ℙ^{-1} = ∅` is excluded).
Catalogue: nt-def-severi-brauer-variety. -/
theorem not_isSeveriBrauer_empty :
    ¬ IsSeveriBrauer (Over.mk (Scheme.emptyTo (Spec (.of k)))) := by
  rintro ⟨n, ⟨e⟩⟩
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) k) ≠ 0 := MvPolynomial.X_ne_zero 0
  have : IsDomain (Localization (Submonoid.powers (MvPolynomial.X 0 :
      MvPolynomial (Fin (n + 1)) k))) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hX)
  have : Nontrivial (HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) (MvPolynomial.X 0)) := ⟨⟨0, 1, fun h => by
    have h' := congrArg HomogeneousLocalization.val h
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_one] at h'
    exact zero_ne_one h'⟩⟩
  have : Nonempty (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) :=
    ⟨Proj.awayι _ (MvPolynomial.X 0)
      ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X k 0))
      one_pos (Classical.arbitrary _)⟩
  obtain ⟨x⟩ : Nonempty (pullback (C := Scheme.{u})
      (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k _)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) :=
    inferInstance
  exact IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme.{u}))
    ((e.hom.left ≫ pullback.fst (Scheme.emptyTo (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))))) x)

end SeveriBrauer

end AlgebraicGeometry.Scheme
