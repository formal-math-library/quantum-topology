import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v} {Y : C}

/-- `Y` *corepresents* `F` via `φ : F ⟶ Y`: every `ψ : F ⟶ W` is `f ∘ φ` for a unique `f : Y ⟶ W`.
See more: simpson-moduli-i, p. 60, prose (§ Geometric invariant theory).
Catalogue: rt-def-corepresents-functor. -/
def Corepresents (φ : F ⟶ yoneda.obj Y) : Prop :=
  ∀ (W : C) (ψ : F ⟶ yoneda.obj W), ∃! f : Y ⟶ W, φ ≫ yoneda.map f = ψ

end CategoryTheory

namespace AlgebraicGeometry

/-- A *space* over a ring `k`: a functor from commutative `k`-algebras to sets.
See more: beilinson-drinfeld-hitchin, footnote 7, p. 29.
Catalogue: rt-not-functor-points. -/
abbrev Space (k : CommRingCat.{u}) : Type (u + 1) := CommAlgCat.{u} k ⥤ Type u

/-- The functor of points `A ↦ Hom_k(Spec A, X)` of a scheme `X` over `Spec k`.
See more: beilinson-drinfeld-hitchin, footnote 7, p. 29.
Catalogue: rt-not-functor-points. -/
noncomputable def Space.ofScheme {k : CommRingCat.{u}} (X : Over (Spec k)) : Space k :=
  (algSpec k).rightOp ⋙ yoneda.obj X

variable {S : Scheme.{u}} {G Z Y : Over S}

/-- The quotient functor `Y^♮_G`: the coequalizer of `σ, pr₂ : G ×_S Z ⇉ Z` in presheaves on
`S`-schemes, `S' ↦ Z(S')/G(S')`.
See more: simpson-moduli-i, p. 60, prose.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
noncomputable abbrev quotientFunctor (σ : G ⊗ Z ⟶ Z) : (Over S)ᵒᵖ ⥤ Type u :=
  coequalizer (yoneda.map σ) (yoneda.map (snd G Z))

/-- The transformation `Y^♮_G ⟶ Y` induced by a `G`-invariant `φ : Z ⟶ Y`.
See more: simpson-moduli-i, p. 60, prose.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
noncomputable def quotientFunctor.desc (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y)
    (h : σ ≫ φ = snd G Z ≫ φ) : quotientFunctor σ ⟶ yoneda.obj Y :=
  coequalizer.desc (yoneda.map φ) (by rw [← Functor.map_comp, ← Functor.map_comp, h])

/-- `φ : Z ⟶ Y` is a *categorical quotient*: `G`-invariant and `Y` corepresents `Y^♮_G`.
See more: simpson-moduli-i, p. 60, prose.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
structure IsCategoricalQuotient (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) : Prop where
  /-- `φ ∘ σ = φ ∘ pr₂`. -/
  invariant : σ ≫ φ = snd G Z ≫ φ
  /-- `Y` corepresents `Y^♮_G` via `φ`. -/
  corepresents : Corepresents (quotientFunctor.desc σ φ invariant)

/-- The action of `G` on `Z ×_Y Y'` induced by `σ` along `g : Y' ⟶ Y`.
See more: simpson-moduli-i, p. 60, prose.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
noncomputable def pullbackAction (σ : G ⊗ Z ⟶ Z) {φ : Z ⟶ Y} (h : σ ≫ φ = snd G Z ≫ φ)
    {Y' : Over S} (g : Y' ⟶ Y) : G ⊗ pullback φ g ⟶ pullback φ g :=
  pullback.lift (G ◁ pullback.fst φ g ≫ σ) (snd G _ ≫ pullback.snd φ g)
    (by simp only [Category.assoc, h, whiskerLeft_snd_assoc, pullback.condition])

/-- A *universal categorical quotient*: every base change `Z ×_Y Y' ⟶ Y'` is a categorical
quotient. See more: simpson-moduli-i, p. 60, prose.
Catalogue: rt-def-categorical-quotient-universal-categorical-quotient. -/
structure IsUniversalCategoricalQuotient (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) : Prop where
  /-- `φ ∘ σ = φ ∘ pr₂`. -/
  invariant : σ ≫ φ = snd G Z ≫ φ
  /-- Every base change along `Y' ⟶ Y` is a categorical quotient. -/
  universal : ∀ (Y' : Over S) (g : Y' ⟶ Y),
    IsCategoricalQuotient (pullbackAction σ invariant g) (pullback.snd φ g)

/-- Projective space `ℙⁿ_S = Proj ℤ[x₀, …, xₙ] ×_{Spec ℤ} S` (`Spec ℤ` is terminal).
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-good-quotient. -/
noncomputable def projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ULift.{u} ℤ)
  pullback (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))))
    (terminal.from S)

/-- `Y` is *quasi-projective* over `S`: a quasi-compact immersion `Y ⟶ ℙⁿ_S` over `S`.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-good-quotient. -/
def IsQuasiProjectiveOver (Y : Over S) : Prop :=
  ∃ (n : ℕ) (i : Y.left ⟶ projectiveSpaceOver n S),
    IsImmersion i ∧ QuasiCompact i ∧ i ≫ pullback.snd _ _ = Y.hom

/-- A *good quotient*: a universal categorical quotient, `φ` affine, `Y` quasi-projective.
See more: simpson-moduli-i, p. 61, prose.
Catalogue: rt-def-good-quotient. -/
structure IsGoodQuotient (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) : Prop
    extends IsUniversalCategoricalQuotient σ φ where
  /-- `φ` is affine. -/
  isAffineHom : IsAffineHom φ.left
  /-- `Y` is quasi-projective over `S`. -/
  isQuasiProjective : IsQuasiProjectiveOver Y

/-- A *geometric quotient* (Mumford, Def. 0.6): `φ` is invariant and surjective, `G ×_S Z` maps
onto `Z ×_Y Z`, `φ` is submersive, and `𝒪_Y = (φ_* 𝒪_Z)^G`.
See more: simpson-moduli-i, §Slice theorems, unnumbered (p. 73, prose), citing [Mu].
Catalogue: rt-def-geometric-quotient. -/
structure IsGeometricQuotient (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) : Prop where
  /-- `φ ∘ σ = φ ∘ pr₂`. -/
  invariant : σ ≫ φ = snd G Z ≫ φ
  /-- `φ` is surjective. -/
  surjective : Surjective φ.left
  /-- `(σ, pr₂) : G ×_S Z ⟶ Z ×_Y Z` is surjective. -/
  orbits : Surjective (pullback.lift σ (snd G Z) invariant : G ⊗ Z ⟶ pullback φ φ).left
  /-- `U ⊆ Y` is open iff `φ⁻¹ U` is open. -/
  isQuotientMap : Topology.IsQuotientMap φ.left
  /-- Every `G`-invariant section over `φ⁻¹ U` is `φ^* t` for a unique `t ∈ Γ(Y, U)`. -/
  invariants : ∀ (U : Y.left.Opens) (s : Γ(Z.left, φ.left ⁻¹ᵁ U)),
    σ.left.app _ s = (G ⊗ Z).left.presheaf.map
      (eqToHom (congrArg (fun f : G ⊗ Z ⟶ Y => f.left ⁻¹ᵁ U) invariant) :
        σ.left ⁻¹ᵁ φ.left ⁻¹ᵁ U ⟶ (snd G Z).left ⁻¹ᵁ φ.left ⁻¹ᵁ U).op
      ((snd G Z).left.app _ s) → ∃! t : Γ(Y.left, U), φ.left.app U t = s

/-- A *universal geometric quotient* (such as `Z^s/G`): every base change is geometric.
See more: simpson-moduli-i, §Slice theorems, unnumbered (p. 73, prose), citing [Mu].
Catalogue: rt-def-geometric-quotient. -/
structure IsUniversalGeometricQuotient (σ : G ⊗ Z ⟶ Z) (φ : Z ⟶ Y) : Prop where
  /-- `φ ∘ σ = φ ∘ pr₂`. -/
  invariant : σ ≫ φ = snd G Z ≫ φ
  /-- Every base change along `Y' ⟶ Y` is a geometric quotient. -/
  universal : ∀ (Y' : Over S) (g : Y' ⟶ Y),
    IsGeometricQuotient (pullbackAction σ invariant g) (pullback.snd φ g)

/-- The GIT quotient `Z/G` (e.g. `M_Dol = R_Dol/G`): a universal categorical quotient of `Z`.
See more: simpson-moduli-ii, §9, unnumbered, immediately before Proposition 9.7.
Catalogue: rt-con-git-quotient. -/
structure GITQuotient (σ : G ⊗ Z ⟶ Z) where
  /-- The quotient `Z/G`. -/
  obj : Over S
  /-- The quotient map `Z ⟶ Z/G`. -/
  π : Z ⟶ obj
  /-- `π` is a universal categorical quotient. -/
  isUniversalCategoricalQuotient : IsUniversalCategoricalQuotient σ π

section Adjoint

variable {k : Type u} [CommRing k] {H : Type v} [Group H] {𝔤 : Type w} [AddCommGroup 𝔤]
  [Module k 𝔤] (ρ : Representation k H 𝔤)

/-- The invariants `Sym(𝔤)^H` of the action induced by `ρ` (the adjoint action of `Ǧ` on `ǧ`).
See more: arinkin-gaitsgory-singular-support, §11.1.2.
Catalogue: rt-def-adjoint-quotient. -/
def symInvariants : Subalgebra k (SymmetricAlgebra k 𝔤) :=
  ⨅ h : H, AlgHom.equalizer (SymmetricAlgebra.lift (SymmetricAlgebra.ι k 𝔤 ∘ₗ ρ h)) (.id k _)

/-- The characteristic variety `c(𝔤) = Spec(Sym(𝔤)^H)`, the adjoint quotient.
See more: arinkin-gaitsgory-singular-support, §11.1.2.
Catalogue: rt-def-adjoint-quotient. -/
noncomputable def characteristicVariety : Scheme.{max u w} :=
  Spec (.of (symInvariants ρ))

/-- The Chevalley map `ϖ : 𝔤* = Spec(Sym 𝔤) ⟶ c(𝔤)`, induced by `Sym(𝔤)^H ⊆ Sym(𝔤)`.
See more: arinkin-gaitsgory-singular-support, §11.1.2.
Catalogue: rt-def-adjoint-quotient. -/
noncomputable def chevalleyMap :
    Spec (.of (SymmetricAlgebra k 𝔤)) ⟶ characteristicVariety ρ :=
  Spec.map (CommRingCat.ofHom (symInvariants ρ).val.toRingHom)

end Adjoint

namespace Space

variable {k : CommRingCat.{u}}

/-- The fibre `R ↦ {m ∈ M(R) | p m = x|_R}` of `p : M ⟶ X` over a `k`-point `x` of `X`.
See more: beilinson-drinfeld-hitchin, §2.8.3, unnumbered.
Catalogue: rt-con-g-acts-fiberwise-m. -/
def fibre {M X : Space k} (p : M ⟶ X) (x : X.obj (.of k k)) : Subfunctor M where
  obj A := {m | p.app A m = X.map (CommAlgCat.ofHom (Algebra.ofId k A)) x}
  map {A B} f m hm := by
    change p.app B (M.map f m) = _
    rw [NatTrans.naturality_apply, show p.app A m = _ from hm, ← Functor.map_comp_apply]
    exact congrArg (X.map · x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- An action of a group-valued space `Γ` (e.g. `R ↦ G(R((t)))`) on a space `F`, natural in `R`.
See more: beilinson-drinfeld-hitchin, §2.8.3, unnumbered.
Catalogue: rt-con-g-acts-fiberwise-m. -/
structure GroupAction (Γ : CommAlgCat.{u} k ⥤ GrpCat.{u}) (F : Space k) where
  /-- `g · x` for `g ∈ Γ(A)`, `x ∈ F(A)`. -/
  smul : ∀ A, Γ.obj A → F.obj A → F.obj A
  /-- `1 · x = x`. -/
  one_smul : ∀ A x, smul A 1 x = x
  /-- `(g h) · x = g · (h · x)`. -/
  mul_smul : ∀ A g h x, smul A (g * h) x = smul A g (smul A h x)
  /-- The action is natural in `A`. -/
  naturality : ∀ {A B} (f : A ⟶ B) g x, F.map f (smul A g x) = smul B (Γ.map f g) (F.map f x)

/-- The action of `G(K)` transported from `G(K_x)` along `e : G(K) ≅ G(K_x)` (from `K_x ≅ K`).
See more: beilinson-drinfeld-hitchin, §2.8.3, unnumbered.
Catalogue: rt-con-g-acts-fiberwise-m. -/
def GroupAction.transport {Γ Γ' : CommAlgCat.{u} k ⥤ GrpCat.{u}} {F : Space k}
    (e : Γ' ≅ Γ) (a : GroupAction Γ F) : GroupAction Γ' F where
  smul A g x := a.smul A (e.hom.app A g) x
  one_smul A x := by simp only [map_one, a.one_smul]
  mul_smul A g h x := by simp only [map_mul, a.mul_smul]
  naturality f g x := by rw [a.naturality, NatTrans.naturality_apply]

end Space

/-- The `ℂ`-points `X(ℂ)` of a scheme `X` over `Spec ℂ` (morphisms over `Spec ℂ`).
See more: simpson-moduli-ii, p. 13, prose, unnumbered.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
def ComplexPoints (X : Over (Spec (.of ℂ))) : Type := Over.mk (𝟙 (Spec (.of ℂ))) ⟶ X

/-- `{x ∈ X(ℂ) | x ∈ V, f(x) ∈ W}` for `f ∈ Γ(X, V)` and `W ⊆ ℂ`.
See more: simpson-moduli-ii, p. 13, prose, unnumbered.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
def ComplexPoints.evalSet (X : Over (Spec (.of ℂ))) (V : X.left.Opens) (f : Γ(X.left, V))
    (W : Set ℂ) : Set (ComplexPoints X) :=
  {x | ∃ h : ⊤ ≤ x.left ⁻¹ᵁ V, (Scheme.ΓSpecIso (.of ℂ)).hom
    ((Spec (.of ℂ)).presheaf.map (homOfLE h).op (x.left.app V f)) ∈ W}

/-- The analytic topology on `X(ℂ)`: generated by the sets `{x ∈ V | f(x) ∈ W}`, `W` open
(the Euclidean topology for `X` locally of finite type).
See more: simpson-moduli-ii, p. 13, prose, unnumbered.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
instance (X : Over (Spec (.of ℂ))) : TopologicalSpace (ComplexPoints X) :=
  .generateFrom {s | ∃ V f W, IsOpen W ∧ s = ComplexPoints.evalSet X V f W}

/-- The total analytic space `Z^an ⟶ T` of a local system of schemes `Z` over `T`: charts
`π⁻¹(Uᵢ) ≃ Uᵢ × Zᵢ(ℂ)^an` over a cover of `T`, glued by locally constant scheme isomorphisms.
See more: simpson-moduli-ii, p. 13, prose, unnumbered.
Catalogue: rt-con-total-analytic-space-z-complex-analytic-base. -/
structure TotalAnalyticSpace (T : Type) [TopologicalSpace T] where
  /-- The total space `Z^an`. -/
  E : Type
  /-- Its topology. -/
  [top : TopologicalSpace E]
  /-- The projection `Z^an ⟶ T`. -/
  proj : C(E, T)
  /-- The index set of the cover. -/
  ι : Type
  /-- An open cover of `T` on whose members `Z` is constant. -/
  cover : ι → TopologicalSpace.Opens T
  /-- The `Uᵢ` cover `T`. -/
  iSup_cover : ⨆ i, cover i = ⊤
  /-- The scheme `Zᵢ` over `Spec ℂ` on `Uᵢ`. -/
  fibre : ι → Over (Spec (.of ℂ))
  /-- Each `Zᵢ` is locally of finite type over `ℂ`. -/
  locallyOfFiniteType : ∀ i, LocallyOfFiniteType (fibre i).hom
  /-- The chart `π⁻¹(Uᵢ) ≃ Uᵢ × Zᵢ(ℂ)^an`. -/
  triv : ∀ i, proj ⁻¹' (cover i) ≃ₜ cover i × ComplexPoints (fibre i)
  /-- The charts lie over `T`. -/
  triv_fst : ∀ i e, ((triv i e).1 : T) = proj e
  /-- Near each point the transitions are `id × g` for an isomorphism `g : Zᵢ ≅ Zⱼ`. -/
  transition : ∀ i j (t : T), t ∈ cover i → t ∈ cover j → ∃ V : TopologicalSpace.Opens T,
    t ∈ V ∧ ∃ g : fibre i ≅ fibre j, ∀ (e : E) (hi : proj e ∈ cover i) (hj : proj e ∈ cover j),
      proj e ∈ V → ((triv j ⟨e, hj⟩).2 : Over.mk _ ⟶ _) = (triv i ⟨e, hi⟩).2 ≫ g.hom

attribute [instance] TotalAnalyticSpace.top

/-- The moduli functor `S' ↦ {families over S'}/≅` of a prestack of families `Fam`; for
`M(Λ,P)^an`, `Fam S'` is the groupoid of `ρ`-semistable `Λ'`-modules on `X'` flat over `S'` with
Hilbert polynomial `P`, over complex analytic spaces `S' ⟶ S^an`.
See more: simpson-moduli-i, p. 119, prose (definition of the analytic moduli functor M^an(Λ,P)).
Catalogue: rt-def-analytic-moduli-functor-m. -/
def moduliFunctor {C : Type u} [Category.{v} C] (Fam : Cᵒᵖ ⥤ Cat.{w, w}) : Cᵒᵖ ⥤ Type w :=
  Fam ⋙ isomorphismClasses

end AlgebraicGeometry
