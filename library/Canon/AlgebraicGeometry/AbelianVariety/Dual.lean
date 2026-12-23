import Canon.AlgebraicGeometry.AbelianVariety.Basic
import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite

namespace AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

/-- The multiplication-by-`n` map `n_A : A ⟶ A`, `a ↦ na`, of a group scheme `A` over `K`, for
`n ∈ ℤ`: the `n`-th power of `𝟙 A` in the group `A ⟶ A` (written multiplicatively), so that
`2_A = m ∘ Δ`, `(-1)_A = inv` and `0_A` is the constant map to the identity.
Original citation: Milne (2008), Abelian Varieties, §7.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (3.1).
Catalogue: nt-con-multiplication-by-n-map. -/
noncomputable def mulByInt (A : Over (Spec (.of K))) [GrpObj A] (n : ℤ) : A ⟶ A :=
  (𝟙 A) ^ n

/-- The degree of a morphism `α : A ⟶ B` of `K`-schemes with `A` irreducible (an isogeny of
abelian varieties in the usual definition): the degree `[K(A) : α^*K(B)]` of the function field extension,
Mathlib's residue degree `[κ(η_A) : κ(α(η_A))]` at the generic point (`0` if infinite).
Original citation: Milne (2008), Abelian Varieties, §7.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (5.3).
Catalogue: nt-def-degree-of-an-isogeny. -/
noncomputable def isogenyFunctionFieldDegree {A B : Over (Spec (.of K))} [IrreducibleSpace A.left]
    (α : A ⟶ B) : ℕ :=
  α.left.residueDegree (genericPoint A.left)

/-- An inverse `L⁻¹` of an `𝒪_X`-module `L` for the tensor product: a module `L'` with
`L ⊗ L' ≅ 𝒪_X` (for invertible `L`, the dual `ℋom(L, 𝒪_X)`).
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Schnell, Complex Manifolds (lecture notes, Fall 2024), Example 21.2.
Catalogue: nt-con-the-sheaf-m-l-p-l-1-on-a-a. -/
structure Scheme.Modules.TensorInverse {X : Scheme.{u}} (L : X.Modules) where
  /-- The module `L⁻¹`. -/ obj : X.Modules
  /-- `L ⊗ L⁻¹ ≅ 𝒪_X`. -/ iso : Scheme.Modules.tensorObj L obj ≅ SheafOfModules.unit X.ringCatSheaf

/-- The sheaf `m^*L ⊗ p^*L⁻¹` on `A × A` (`m` the group law, `p` the first projection), a family
of sheaves on the first factor parametrised by the second, with fibre `t_a^*L ⊗ L⁻¹` over `a`.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Schnell, Complex Manifolds (lecture notes, Fall 2024), Example 21.2.
Catalogue: nt-con-the-sheaf-m-l-p-l-1-on-a-a. -/
noncomputable def mumfordBundle (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) : (A ⊗ A).left.Modules :=
  Scheme.Modules.tensorObj ((Scheme.Modules.pullback μ[A].left).obj L)
    ((Scheme.Modules.pullback (fst A A).left).obj L'.obj)

/-- The translation
`t_a : x ↦ x + a` is Mathlib's `GrpObj.mulRight a`.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Schnell, Complex Manifolds (lecture notes, Fall 2024), Example 21.2.
Catalogue: nt-def-homomorphism-associated-to-a-line-bundle-on-an-abelian-varie. -/
noncomputable def lineBundleHom (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) :
    Quotient (isIsomorphicSetoid A.left.Modules) :=
  Quotient.mk _ (Scheme.Modules.tensorObj
    ((Scheme.Modules.pullback (GrpObj.mulRight a).hom.left).obj L) L'.obj)

/-- `K(L)`: the points `a ∈ A` over which the fibre `(m^*L ⊗ p^*L⁻¹)|_{A × {a}}` of the family
`mumfordBundle` (parametrised by the second factor) is trivial.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Schnell, Complex Manifolds (lecture notes, Fall 2024), Example 21.2.
Catalogue: nt-def-k-l-the-closed-subgroup-associated-to-an-invertible-sheaf. -/
def lineBundleKernel (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) : Set A.left :=
  {t | Nonempty (Scheme.Modules.familyFiber A.hom A.hom (mumfordBundle A L') t ≅
    SheafOfModules.unit _)}

/-- `Pic⁰(A)`: the classes of invertible sheaves `L` on `A` with `K(L) = A`.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Snowden, Course on Mazur's theorem (Math 679), Lecture 4, Definition of the dual; Edixhoven,
van der Geer, Moonen, Abelian Varieties (preliminary version), (2.16).
Catalogue: nt-def-pic-0-of-an-abelian-variety. -/
def picZero (A : Over (Spec (.of K))) [GrpObj A] : Set A.left.Pic :=
  {c | ∃ (L : A.left.Modules) (hL : L.IsInvertible) (L' : Scheme.Modules.TensorInverse L),
    c = Scheme.Pic.mk L hL ∧ lineBundleKernel A L' = Set.univ}

/-- `Λ(L) = m^*L ⊗ p^*L⁻¹ ⊗ q^*L⁻¹` on `A × A` (`q` the second projection), a family of sheaves on
the first factor parametrised by the second with fibre `φ_L(a)` over `a`.
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (2.15).
Catalogue: nt-con-the-three-factor-family-m-l-p-l-1-q-l-1-on-a-a. -/
noncomputable def threeFactorFamily (A : Over (Spec (.of K))) [GrpObj A] {L : A.left.Modules}
    (L' : Scheme.Modules.TensorInverse L) : (A ⊗ A).left.Modules :=
  Scheme.Modules.tensorObj (mumfordBundle A L')
    ((Scheme.Modules.pullback (snd A A).left).obj L'.obj)

/-- The characteristic-zero construction of the dual abelian variety from `L` with `K(L)` finite
(Milne: `L` ample): `A^∨ = A/K(L)` through the surjective homomorphism `φ_L : A ⟶ A^∨` with kernel
`K(L)`, and the Poincaré sheaf `P` on `A × A^∨` descended from `Λ(L)`: `(1 × φ_L)^*P ≅ Λ(L)`,
normalised by `P|_{0 × A^∨} ≅ 𝒪_{A^∨}` (without it `P ⊗ q^*N` with `φ_L^*N ≅ 𝒪` would also
qualify).
Original citation: Milne (2008), Abelian Varieties, §8.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (6.18) and the
paragraph before it; Snowden, Course on Mazur's theorem (Math 679), Lecture 4; Ribet, Stein, Modular
Forms, Hecke Operators, and Modular Abelian Varieties (2003) (construction of A^∨ in characteristic
zero).
Catalogue: nt-con-construction-of-the-dual-picard-abelian-variety. -/
structure DualConstruction (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety A] [CharZero K]
    {L : A.left.Modules} (L' : Scheme.Modules.TensorInverse L) where
  /-- `K(L)` is finite. -/ finite_lineBundleKernel : (lineBundleKernel A L').Finite
  /-- The quotient `A^∨ = A/K(L)`. -/ dual : Over (Spec (.of K))
  /-- The group law of `A^∨`. -/ [grpObj : GrpObj dual]
  /-- The quotient map `φ_L : A ⟶ A^∨`. -/ quotient : A ⟶ dual
  /-- `φ_L` is a homomorphism. -/ [isMonHom : IsMonHom quotient]
  /-- `φ_L` is surjective. -/ surjective : Surjective quotient.left
  /-- The kernel of `φ_L` is `K(L)`. -/ mem_lineBundleKernel_iff (x : A.left) :
    quotient.left.base x ∈ Set.range η[dual].left.base ↔ x ∈ lineBundleKernel A L'
  /-- The Poincaré sheaf `P` on `A × A^∨`. -/ poincare : (A ⊗ dual).left.Modules
  /-- `(1 × φ_L)^*P ≅ Λ(L)`. -/ pullbackPoincareIso :
    (Scheme.Modules.pullback (A ◁ quotient).left).obj poincare ≅ threeFactorFamily A L'
  /-- `P|_{0 × A^∨} ≅ 𝒪_{A^∨}`. -/ poincare_zero :
    (Scheme.Modules.pullback (lift (toUnit dual ≫ η[A]) (𝟙 dual)).left).obj poincare ≅
      SheafOfModules.unit dual.left.ringCatSheaf

attribute [instance] DualConstruction.grpObj DualConstruction.isMonHom

/-- The dual `α^∨ : B^∨ ⟶ A^∨` of a homomorphism `α : A ⟶ B`: a homomorphism sending the point of
`B^∨ = Pic⁰(B)` of a bundle `M` on `B_R` to the point of its pullback `(α_R)^*M` on `A_R`, for
every `K`-algebra `R` (so `(1 × α^∨)^*P_A ≅ (α × 1)^*P_B`).
Original citation: Milne (2008), Abelian Varieties, §9.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (6.19); Ribet,
Stein, Modular Forms, Hecke Operators, and Modular Abelian Varieties, 9.4.5.
Catalogue: nt-con-dual-transpose-homomorphism-of-abelian-varieties. -/
structure DualAbelianVariety.DualHom {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B]
    [IsAbelianVariety A] [IsAbelianVariety B] (α : A ⟶ B) [IsMonHom α]
    (DA : DualAbelianVariety A) (DB : DualAbelianVariety B) where
  /-- The map `α^∨ : B^∨ ⟶ A^∨`. -/ hom : DB.toOver ⟶ DA.toOver
  /-- `α^∨` is a homomorphism. -/ [isMonHom : IsMonHom hom]
  /-- On `R`-points, `α^∨` is the pullback of bundles along `α_R : A_R ⟶ B_R`. -/
  represents_comp (R : CommAlgCat.{u} K) (b : (algSpec (.of K)).obj (op R) ⟶ DB.toOver)
    (M : ((baseChangeFunctor B).obj (op R)).left.Modules) :
    (DB.picard.represents.hom.app R ⟨b ≫ DB.picard.overOpenι DB.identityComponent⟩).1 =
        Quotient.mk (isIsomorphicSetoid _) M →
      (DA.picard.represents.hom.app R ⟨(b ≫ hom) ≫ DA.picard.overOpenι DA.identityComponent⟩).1 =
        Quotient.mk (isIsomorphicSetoid _)
          ((Scheme.Modules.pullback (α ▷ (algSpec (.of K)).obj (op R)).left).obj M)

attribute [instance] DualAbelianVariety.DualHom.isMonHom

/-- An extension `0 → G → E → A → 0` of commutative group schemes over `K`: `G` is the kernel of
the faithfully flat homomorphism `E ⟶ A` (the fibre over the identity of `A`).
Original citation: Milne (2008), Abelian Varieties, §9.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), Ch. VIII §1,
paragraph before (8.7); (8.8); Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059.
Catalogue: nt-def-ext-1-in-the-category-of-commutative-group-schemes. -/
structure GroupScheme.Extension (A G : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A]
    [GrpObj G] [IsCommMonObj G] where
  /-- The middle term `E`. -/ obj : Over (Spec (.of K))
  /-- The group law of `E`. -/ [grpObj : GrpObj obj]
  /-- `E` is commutative. -/ [isCommMonObj : IsCommMonObj obj]
  /-- The inclusion `G ⟶ E`. -/ incl : G ⟶ obj
  /-- The inclusion is a homomorphism. -/ [isMonHom_incl : IsMonHom incl]
  /-- The projection `E ⟶ A`. -/ proj : obj ⟶ A
  /-- The projection is a homomorphism. -/ [isMonHom_proj : IsMonHom proj]
  /-- `G` is the kernel of `E ⟶ A`. -/ isPullback : IsPullback incl (toUnit G) proj η[A]
  /-- `E ⟶ A` is surjective. -/ surjective : Surjective proj.left
  /-- `E ⟶ A` is flat. -/ flat : Flat proj.left

attribute [instance] GroupScheme.Extension.grpObj GroupScheme.Extension.isCommMonObj
  GroupScheme.Extension.isMonHom_incl GroupScheme.Extension.isMonHom_proj

/-- Original citation: Milne (2008), Abelian Varieties, §9. See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), Ch. VIII §1,
paragraph before (8.7); (8.8); Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059.
Catalogue: nt-def-ext-1-in-the-category-of-commutative-group-schemes. -/
def GroupScheme.ExtOne (A G : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] [GrpObj G]
    [IsCommMonObj G] : Type (u + 1) :=
  Quot fun E F : GroupScheme.Extension A G => ∃ e : E.obj ≅ F.obj, IsMonHom e.hom ∧
    E.incl ≫ e.hom = F.incl ∧ e.hom ≫ F.proj = E.proj

/-- `Ext¹_K(A, 𝔾_m)`, with `𝔾_m = μ_0` of `Canon.AlgebraicGeometry.Group.FiniteFlat.Basic`.
Original citation: Milne (2008), Abelian Varieties, §9.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), Ch. VIII §1,
paragraph before (8.7); (8.8); Brion, Some structure theorems for algebraic groups,
arXiv:1509.03059.
Catalogue: nt-def-ext-1-in-the-category-of-commutative-group-schemes. -/
abbrev GroupScheme.extOneGm (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] : Type (u + 1) :=
  GroupScheme.ExtOne A (GroupScheme.mu (Spec (.of K)) 0).X

variable (K) in
/-- The category of abelian varieties over `K`, with homomorphisms.
Original citation: Milne (2008), Abelian Varieties.
See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (1.13), (12.6);
Poonen, Lectures on rational points on curves, Definition 4.1.1.
Catalogue: nt-con-motive-of-an-abelian-variety. -/
abbrev AbelianVarietyCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun G : CommGrp (Over (Spec (.of K))) => IsAbelianVariety G.X

end AlgebraicGeometry
