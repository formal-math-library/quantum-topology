import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Basic

universe u v

open CategoryTheory Limits

open scoped TensorProduct

/-- A finitely generated field extension `K` of `k` is regular if it remains a domain after
tensoring with an algebraic closure `kᵃ` over `k`, i.e. `kᵃ ⊗_k K` is an integral domain;
equivalently `K` is the function field of a (geometrically integral) variety over `k`.

Original citation: Milne, Abelian Varieties, p. 68.
See more: Wikipedia, Regular extension; Clark, Algebraic Curves: An Algebraic Approach.
Catalogue: nt-def-regular-extension-of-fields. -/
class Algebra.IsRegularExtension (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop where
  fg_top : (⊤ : IntermediateField k K).FG
  isDomain_tensor : IsDomain (AlgebraicClosure k ⊗[k] K)

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- A descent datum for a `k'`-scheme `f : X ⟶ Spec k'` relative to a finite Galois extension
`k' / k` with group `G`: isomorphisms `φ_σ : ^σX ≅ X` of `k'`-schemes, `σ ∈ G`, with
`φ_{στ} = φ_σ ∘ σ(φ_τ)`. Here `^σX` is `X` with structure morphism `f ≫ Spec(σ⁻¹)`, so `φ_σ` is
an automorphism of `X` with `φ_σ ≫ f = f ≫ Spec(σ⁻¹)`, and the cocycle is `φ_{στ} = φ_τ ≫ φ_σ`.

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
structure GaloisDescentDatum (k : Type u) {k' : Type u} [Field k] [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] (f : X ⟶ Spec (.of k')) where
  /-- The isomorphism `φ_σ : ^σX ≅ X`, as an automorphism of the scheme `X`. -/
  φ : (k' ≃ₐ[k] k') → (X ≅ X)
  hom_comp (σ : k' ≃ₐ[k] k') :
    (φ σ).hom ≫ f = f ≫ Spec.map (CommRingCat.ofHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom)
  mul (σ τ : k' ≃ₐ[k] k') : φ (σ * τ) = φ τ ≪≫ φ σ

namespace GaloisDescentDatum

variable {k' : Type u} [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k']
  {Z : Scheme.{u}} {f : X ⟶ Spec (.of k')} {g : Y ⟶ Spec (.of k')} {h : Z ⟶ Spec (.of k')}

/-- A morphism of descent data `(X, φ) ⟶ (Y, ψ)`: a `k'`-morphism `α : X ⟶ Y` preserving the
descent data, `α ∘ φ_σ = ψ_σ ∘ σ(α)` for all `σ`, i.e. `φ_σ ≫ α = α ≫ ψ_σ`.

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
@[ext]
structure Hom (D : GaloisDescentDatum k f) (E : GaloisDescentDatum k g) where
  /-- The underlying `k'`-morphism `α : X ⟶ Y`. -/
  hom : X ⟶ Y
  w : hom ≫ g = f
  comm (σ : k' ≃ₐ[k] k') : (D.φ σ).hom ≫ hom = hom ≫ (E.φ σ).hom

/-- The identity morphism of a descent datum.

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
def Hom.id (D : GaloisDescentDatum k f) : D.Hom D where
  hom := 𝟙 X
  w := Category.id_comp f
  comm σ := by rw [Category.comp_id, Category.id_comp]

/-- The composite of morphisms of descent data.

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
def Hom.comp {D : GaloisDescentDatum k f} {E : GaloisDescentDatum k g}
    {F : GaloisDescentDatum k h} (α : D.Hom E) (β : E.Hom F) : D.Hom F where
  hom := α.hom ≫ β.hom
  w := by rw [Category.assoc, β.w, α.w]
  comm σ := by rw [← Category.assoc, α.comm, Category.assoc, β.comm, Category.assoc]

variable (k) in
/-- The canonical descent datum on `V_{k'} = V ×_{Spec k} Spec k'` of a `k`-scheme
`h : V ⟶ Spec k`: `φ_σ = 1 × Spec(σ⁻¹)`.

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
noncomputable def baseChange {V : Scheme.{u}} (h : V ⟶ Spec (.of k)) :
    GaloisDescentDatum k (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap k k')))) where
  φ σ :=
    { hom := pullback.map _ _ _ _ (𝟙 V)
        (Spec.map (CommRingCat.ofHom (σ⁻¹ : k' ≃ₐ[k] k').toAlgHom.toRingHom)) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, ← Spec.map_comp]; congr 1; ext x; simp)
      inv := pullback.map _ _ _ _ (𝟙 V)
        (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (𝟙 _)
        (by rw [Category.comp_id, Category.id_comp])
        (by rw [Category.comp_id, ← Spec.map_comp]; congr 1; ext x; simp)
      hom_inv_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
          rw [← Spec.map_comp]
          convert Category.comp_id _
          rw [← Spec.map_id]; congr 1; ext x; exact (σ⁻¹ : k' ≃ₐ[k] k').apply_symm_apply x
      inv_hom_id := by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.id_comp]
          rw [← Spec.map_comp]
          convert Category.comp_id _
          rw [← Spec.map_id]; congr 1; ext x; exact σ.apply_symm_apply x }
  hom_comp σ := pullback.lift_snd _ _ _
  mul σ τ := Iso.ext <| by
    apply pullback.hom_ext
    · simp only [Iso.trans_hom, Category.assoc, pullback.lift_fst, Category.comp_id]
    · simp only [Iso.trans_hom, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [← Spec.map_comp]; rfl

end GaloisDescentDatum

/-- A descent datum on an `𝒪_X`-module `M` over a descent datum `D` on `X`: isomorphisms
`ψ_σ : σ^*M ≅ M`, where `σ : X → X` is `φ_σ⁻¹`, with `ψ_{στ} = ψ_σ ∘ σ^*(ψ_τ)` (through the
canonical isomorphisms `(στ)^* ≅ σ^* τ^*`).

Original citation: Milne, Abelian Varieties, §1.
See more: Colliot-Thélène–Skorobogatov, The Brauer–Grothendieck group, 1.3.2; González-Avilés, Some
remarks on descent data with applications to Galois descent, arXiv:1701.03688.
Catalogue: nt-def-descent-datum. -/
structure GaloisDescentDatum.ModuleDatum {k' : Type u} [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [IsGalois k k'] {f : X ⟶ Spec (.of k')}
    (D : GaloisDescentDatum k f) (M : X.Modules) where
  /-- The isomorphism `ψ_σ : σ^*M ≅ M`. -/
  ψ (σ : k' ≃ₐ[k] k') : (Scheme.Modules.pullback (D.φ σ).inv).obj M ≅ M
  cocycle (σ τ : k' ≃ₐ[k] k') : (ψ (σ * τ)).hom =
    (Scheme.Modules.pullbackCongr (f := (D.φ (σ * τ)).inv) (g := (D.φ σ).inv ≫ (D.φ τ).inv)
        (by rw [D.mul]; rfl)).hom.app M ≫
      (Scheme.Modules.pullbackComp (D.φ σ).inv (D.φ τ).inv).inv.app M ≫
      (Scheme.Modules.pullback (D.φ σ).inv).map (ψ τ).hom ≫ (ψ σ).hom

variable {G : Type v} [Group G] {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)}

/-- A `k`-morphism `π : X ⟶ Y` is the quotient of `X` by an action `ρ` of a group `G` by
`k`-automorphisms: `π` is `G`-invariant and finite, `Y` is the topological quotient `X / G`
(its points are the orbits and `U ⊆ Y` is open iff `π⁻¹(U)` is), and for every affine open
`U ⊆ Y` the map `𝒪(U) → 𝒪(π⁻¹U)` is injective with image the `G`-invariant sections.

See more: Edixhoven–van der Geer–Moonen, Abelian Varieties, Definition (4.12), Theorem (4.16) and
Proposition (4.8).
Catalogue: nt-con-quotient-of-a-variety-by-a-finite-group. -/
structure IsGroupQuotient (ρ : G →* Aut (Over.mk f)) (π : Over.mk f ⟶ Over.mk g) : Prop where
  comp_eq (σ : G) : (ρ σ).hom ≫ π = π
  isFinite : IsFinite π.left
  isQuotientMap : Topology.IsQuotientMap π.left.base
  fiber_iff (x y : X) : π.left.base x = π.left.base y ↔ ∃ σ : G, (ρ σ).hom.left.base x = y
  app_injective (U : Y.Opens) : IsAffineOpen U → Function.Injective (π.left.app U)
  mem_range (U : Y.Opens) : IsAffineOpen U → ∀ s : Γ(X, π.left ⁻¹ᵁ U),
    (∀ σ : G, (ρ σ).hom.left.appLE (π.left ⁻¹ᵁ U) (π.left ⁻¹ᵁ U)
      (congrArg (fun φ : Over.mk f ⟶ Over.mk g ↦ φ.left ⁻¹ᵁ U) (comp_eq σ)).ge s = s) →
    s ∈ Set.range (π.left.app U)

/-- A branch point of the quotient map `X → X / G` for an action `ρ` of `G` on a `k`-scheme:
a closed point `x` with nontrivial inertia, i.e. fixed by some `σ` acting nontrivially on `X`
whose induced map on the residue field `κ(x)` is the identity. At a closed point of a variety
over an algebraically closed `k` this is the usual condition of nontrivial stabiliser `Stab(x) ≠ 1`.

Original citation: Milne, Abelian Varieties, Remark 8.11(d).
See more: Stacks Project, Tag 09E3.
Catalogue: nt-def-branch-point. -/
def IsBranchPoint (ρ : G →* Aut (Over.mk f)) (x : X) : Prop :=
  IsClosed ({x} : Set X) ∧ ∃ σ : G, ρ σ ≠ 1 ∧ ∃ h : (ρ σ).hom.left.base x = x,
    (ρ σ).hom.left.residueFieldMap x = (X.residueFieldCongr h).hom

namespace Scheme

variable {K : Type u} [Field K] [Fintype K]

/-- The Frobenius map `π_X : X ⟶ X` of a scheme `f : X ⟶ Spec 𝔽_q`: the identity on the
underlying space and `s ↦ s^q`, `q = #𝔽_q`, on the sections of `𝒪_X`. On `Spec R` it is
`Spec` of `r ↦ r^q`; on `ℙⁿ` it is `(x₀ : … : xₙ) ↦ (x₀^q : … : xₙ^q)`.

See more: Edixhoven, van der Geer, Moonen, Abelian Varieties (preliminary version), (16.1); Liedtke,
Algebraic surfaces in positive characteristic, arXiv:0912.4291, 2.1; Stacks Project, Tag 0CC6.
Original citation: Milne, Lectures on Étale Cohomology, §27.
See more: Stacks Project, Tag 03SQ; Timashev, Homogeneous spaces and equivariant embeddings,
arXiv:math/0602228; Conrad, Finiteness theorems for algebraic groups over function fields.
Original citation: Arthur, Ellwood, Kottwitz, Harmonic analysis, the trace formula and Shimura varieties.
See more: Clay Math. Proc. 4, Harmonic analysis, the trace formula and Shimura varieties (Milne,
Introduction to Shimura varieties), p. 337, unnumbered (naming following Proposition 10.6).
See more: Milne, Introduction to Shimura varieties, p. 102, prose.
Catalogue: nt-def-frobenius-endomorphism. -/
noncomputable def frobenius (f : X ⟶ Spec (.of K)) : X ⟶ X :=
  let pow (U : X.Opensᵒᵖ) : X.presheaf.obj U →+* X.presheaf.obj U :=
    letI : Algebra K (X.presheaf.obj U) :=
      ((ΓSpecIso (.of K)).inv ≫ f.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom.toAlgebra
    (FiniteField.frobeniusAlgHom K (X.presheaf.obj U)).toRingHom
  have pow_apply (U : X.Opensᵒᵖ) (s) : pow U s = s ^ Fintype.card K := rfl
  ⟨{ base := 𝟙 _
     c := { app U := CommRingCat.ofHom (pow U)
            naturality U V i := by
              ext s
              exact (map_pow (X.presheaf.map i).hom s _).symm }
     prop x := ⟨fun t ht ↦ by
       obtain ⟨U, hx, s, rfl⟩ := X.presheaf.exists_germ_eq t
       rw [PresheafedSpace.stalkMap_germ_apply] at ht
       exact (isUnit_pow_iff Fintype.card_ne_zero).mp (by rw [← map_pow]; exact ht)⟩ }⟩

end Scheme

end AlgebraicGeometry
