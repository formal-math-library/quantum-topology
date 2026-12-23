import Canon.AlgebraicGeometry.Descent.Quasicoherent
import Canon.AlgebraicGeometry.Variety.Descent
import Canon.Algebra.Central.Brauer
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] (k' : Type u) [Field k'] [Algebra k k']

/-- Auxiliary: the bare relation `X_{k'} ≅ Y_{k'}` (as `k'`-schemes) between `k`-schemes `X` and
`Y`, without Poonen's clause that `Y` is a `k`-variety. Poonen's `k'/k`-twist is
`IsVarietyTwist` in `Canon.AlgebraicGeometry.Variety.Twist.VarietyTwist`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §1.3.2
(auxiliary; the standard notion is `IsVarietyTwist`).
Catalogue: nt-def-twist-of-a-variety. -/
def IsTwist (X Y : Over (Spec (.of k))) : Prop :=
  Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y)

/-- Two `k'/k`-twists `(Y, φ)` and `(Z, ψ)` of `X` are equivalent if `Y ≅ Z` as `k`-schemes.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §1.3.2.
Catalogue: nt-def-twist-of-a-variety. -/
def twistSetoid (X : Over (Spec (.of k))) :
    Setoid (Σ Y : Over (Spec (.of k)),
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
        (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y) where
  r Y Z := Nonempty (Y.1 ≅ Z.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- The set of twists of the `k`-scheme `X` relative to the extension `k'/k`, defined as the
quotient by the setoid `twistSetoid k' X`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §1.3.2.
Catalogue: nt-def-twist-of-a-variety. -/
def Twists (X : Over (Spec (.of k))) : Type (u + 1) :=
  Quotient (twistSetoid k' X)

/-- The distinguished element of the pointed set of twists: the class of `X` itself.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (31 Oct 2019 draft), §1.3.2.
Catalogue: nt-def-twist-of-a-variety. -/
noncomputable instance (X : Over (Spec (.of k))) : One (Twists k' X) :=
  ⟨Quotient.mk _ ⟨X, Iso.refl _⟩⟩

/-- The left action of `Gal(k'/k)` on the scheme `X_{k'} = X ×_k Spec k'` by the semilinear
automorphisms `σ_X = 1 × Spec(σ⁻¹)`, a homomorphism `Gal(k'/k) → Aut(X_{k'})`. `σ_X` lies over
`Spec(σ⁻¹) : Spec k' → Spec k'`, not over `Spec k'`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Borovoi, Equivariant
models of spherical varieties, arXiv:1710.02471, Definition 1.5.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
noncomputable def galoisAut (X : Over (Spec (.of k))) :
    (k' ≃ₐ[k] k') →* Aut (pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k')))) where
  toFun σ :=
    { hom := pullback.map _ _ _ _ (𝟙 _)
        (Spec.map (CommRingCat.ofHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom)) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, ← Spec.map_comp]; congr 1; ext x; simp)
      inv := pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, ← Spec.map_comp]; congr 1; ext x; simp)
      hom_inv_id := by
        apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, Category.comp_id,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
        rw [← Spec.map_comp]; convert Category.comp_id _
        rw [← Spec.map_id]; congr 1; ext x; exact (σ⁻¹ : k' ≃ₐ[k] k').apply_symm_apply x
      inv_hom_id := by
        apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, Category.comp_id,
          pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
        rw [← Spec.map_comp]; convert Category.comp_id _
        rw [← Spec.map_id]; congr 1; ext x; exact σ.apply_symm_apply x }
  map_one' := Iso.ext <| by
    show _ = 𝟙 _
    apply pullback.hom_ext <;> simp only [pullback.lift_fst, pullback.lift_snd, Category.comp_id,
      Category.id_comp]
    convert Category.comp_id _
    rw [← Spec.map_id]; congr 1
  map_mul' σ τ := Iso.ext <| by
    show _ = _ ≫ _
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, Category.comp_id,
      pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Spec.map_comp]; rfl

/-- `σ_X⁻¹ ∘ σ_X = 1`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Borovoi, Equivariant
models of spherical varieties, arXiv:1710.02471, Definition 1.5.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
@[reassoc (attr := simp)] lemma galoisAut_hom_inv_id (X : Over (Spec (.of k)))
    (σ : k' ≃ₐ[k] k') : (galoisAut k' X σ).hom ≫ (galoisAut k' X σ).inv = 𝟙 _ :=
  Iso.hom_inv_id _

/-- `σ_X ∘ σ_X⁻¹ = 1`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Borovoi, Equivariant
models of spherical varieties, arXiv:1710.02471, Definition 1.5.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
@[reassoc (attr := simp)] lemma galoisAut_inv_hom_id (X : Over (Spec (.of k)))
    (σ : k' ≃ₐ[k] k') : (galoisAut k' X σ).inv ≫ (galoisAut k' X σ).hom = 𝟙 _ :=
  Iso.inv_hom_id _

/-- The Galois conjugate `^σφ = σ_Y ∘ φ ∘ σ_X⁻¹ : X_{k'} ≅ Y_{k'}` of an isomorphism of
`k'`-schemes `φ : X_{k'} ≅ Y_{k'}`, again an isomorphism of `k'`-schemes.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Conrad, Reductive group
schemes.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
noncomputable def galoisConj (σ : k' ≃ₐ[k] k') {X Y : Over (Spec (.of k))}
    (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y) :
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y :=
  Over.isoMk (Iso.symm (galoisAut k' X σ) ≪≫ (Over.forget _).mapIso φ ≪≫ galoisAut k' Y σ) (by
    have h (Z : Over (Spec (.of k))) : (galoisAut k' Z σ).hom ≫ pullback.snd Z.hom _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom) :=
      pullback.lift_snd _ _ _
    have hφ : φ.hom.left ≫ pullback.snd Y.hom (Spec.map (CommRingCat.ofHom (algebraMap k k'))) =
        pullback.snd X.hom _ := Over.w φ.hom
    show ((galoisAut k' X σ).inv ≫ φ.hom.left ≫ (galoisAut k' Y σ).hom) ≫
      pullback.snd Y.hom _ = pullback.snd X.hom _
    simp only [Category.assoc]
    rw [h Y, reassoc_of% hφ, ← h X, galoisAut_inv_hom_id_assoc])

/-- The action `σ · a = ^σa = σ_X ∘ a ∘ σ_X⁻¹` of `Gal(k'/k)` on the group `Aut(X_{k'})` of
`k'`-automorphisms of `X_{k'}`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Borovoi, Equivariant
models of spherical varieties, arXiv:1710.02471, Definition 1.5.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
noncomputable instance galoisMulDistribMulAction (X : Over (Spec (.of k))) :
    MulDistribMulAction (k' ≃ₐ[k] k')
      (Aut ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X)) where
  smul σ a := galoisConj k' σ a
  one_smul a := Aut.ext <| Over.OverMorphism.ext <| by
    change (galoisAut k' X 1).inv ≫ a.hom.left ≫ (galoisAut k' X 1).hom = a.hom.left
    rw [map_one]; show 𝟙 _ ≫ a.hom.left ≫ 𝟙 _ = a.hom.left; simp
  mul_smul σ τ a := Aut.ext <| Over.OverMorphism.ext <| by
    change (galoisAut k' X (σ * τ)).inv ≫ a.hom.left ≫ (galoisAut k' X (σ * τ)).hom =
      (galoisAut k' X σ).inv ≫ ((galoisAut k' X τ).inv ≫ a.hom.left ≫ (galoisAut k' X τ).hom) ≫
        (galoisAut k' X σ).hom
    rw [map_mul]
    show ((galoisAut k' X σ).inv ≫ (galoisAut k' X τ).inv) ≫ a.hom.left ≫
      (galoisAut k' X τ).hom ≫ (galoisAut k' X σ).hom = _
    simp only [Category.assoc]
  smul_mul σ a b := Aut.ext <| Over.OverMorphism.ext <| by
    change (galoisAut k' X σ).inv ≫ (b.hom.left ≫ a.hom.left) ≫ (galoisAut k' X σ).hom =
      ((galoisAut k' X σ).inv ≫ b.hom.left ≫ (galoisAut k' X σ).hom) ≫
        (galoisAut k' X σ).inv ≫ a.hom.left ≫ (galoisAut k' X σ).hom
    simp only [Category.assoc, galoisAut_hom_inv_id_assoc]
  smul_one σ := Aut.ext <| Over.OverMorphism.ext <| by
    change (galoisAut k' X σ).inv ≫ 𝟙 _ ≫ (galoisAut k' X σ).hom = 𝟙 _
    simp

/-- The Galois action on `Aut(X_{k'})` is Galois conjugation.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Borovoi, Equivariant
models of spherical varieties, arXiv:1710.02471, Definition 1.5.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
@[simp] lemma smul_eq_galoisConj (X : Over (Spec (.of k))) (σ : k' ≃ₐ[k] k')
    (a : Aut ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X)) :
    σ • a = galoisConj k' σ a := rfl

/-- The 1-cocycle `σ ↦ f_σ = φ⁻¹ ∘ ^σφ ∈ Aut(X_{k'})` of a `k'/k`-twist `Y` of `X` with a chosen
isomorphism `φ : X_{k'} ≅ Y_{k'}`; it represents the class of `Y` in `H¹(Gal(k'/k), Aut X_{k'})`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Nguyễn, Non-abelian descent types, arXiv:2401.00340, §2.1 and (2.4); Conrad, Reductive group
schemes.
Catalogue: nt-con-1-cocycle-associated-to-a-twist. -/
noncomputable def twistCocycle {X Y : Over (Spec (.of k))}
    (φ : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X ≅
      (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj Y)
    (σ : k' ≃ₐ[k] k') :
    Aut ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k k')))).obj X) :=
  galoisConj k' σ φ ≪≫ φ.symm

variable (k) in
/-- Projective space `ℙⁿ_k = Proj k[x₀, …, xₙ]` (graded by total degree), a `k`-scheme through
`Spec` of the degree-zero part `k → k[x₀, …, xₙ]₀`.
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Stacks Project, Tag 01ND.
Catalogue: nt-def-severi-brauer-variety. -/
noncomputable def projectiveSpace (n : ℕ) : Over (Spec (.of k)) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Over.mk (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k _)))

/-- A Severi–Brauer variety over `k`: a twist (a `kˢ/k`-twist) of projective space `ℙⁿ_k` for some
`n ≥ 0` (Poonen's `ℙ^{n-1}_k`, `n ≥ 1`).
Original citation: Poonen, Rational Points on Varieties, §4.5.
See more: Stacks Project, Tag 01ND.
Catalogue: nt-def-severi-brauer-variety. -/
def IsSeveriBrauer (Y : Over (Spec (.of k))) : Prop :=
  ∃ n : ℕ, IsTwist (SeparableClosure k) (projectiveSpace k n) Y

end AlgebraicGeometry.Scheme
