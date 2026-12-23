import Canon.AlgebraicGeometry.IndCoh.Monoidal
import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.InfinityCat.AlgebraObjects

universe w v u u' w' u₀ v₁ u₁ v₂ u₂

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

namespace CategoryTheory

namespace EvenCentralAction

section General

variable {A : Type w} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ] (φ : EvenCentralAction 𝒜 E)

/-- `supp_A(t) ⊂ Y` for a conical Zariski-closed `Y ⊆ Spec(A)` means `t ∈ T_Y`: every map from
`t` to an object on which some homogeneous `a` vanishing on `Y` acts invertibly is zero.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, Definition 3.3.3.
Catalogue: rt-def-containment-support-closed-subset. -/
def SupportContainedIn (t : E) (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) : Prop :=
  φ.withSupport Y.1 t

/-- `C_Y ⊆ C`. For a DG category `C` with `Ho(C) ≃ T` acted on by `A`, it is the full DG
subcategory on the objects whose image in `T` lies in `T_Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §3.5.2.
Catalogue: rt-def-dg-subcategory-c-y. -/
def dgSupportSubcategory {V : SSet.{u'}} {μ : V.MonoidalData} (C : SSet.DGCat.{w'} V μ)
    (e : ((SSet.truncation 2).obj C.carrier).HomotopyCategory ≌ E)
    (Y : {Y // PrimeSpectrum.IsConicalClosed 𝒜 Y}) : C.carrier.Subcomplex :=
  C.carrier.fullSubcomplex fun c =>
    φ.SupportContainedIn (e.functor.obj (SSet.Truncated.HomotopyCategory.mk
      (V := (SSet.truncation 2).obj _) c)) Y

end General

section Hochschild

open AlgebraicGeometry

variable {k W : Type u₀} [CommRing k] [AddCommGroup W] [Module k W]
  {E : Type u} [Category.{v} E] [Preadditive E] [HasShift E ℤ]

/-- The support `supp(F) ⊆ V^*` of `F ∈ IndCoh(G_{pt/V}) ≃ HC(pt/V)^op-mod`, from the action of
`HC(pt/V) = Sym(V)` (`V` in degree `2`). It is the coarse support of `F`: the intersection of the
conical Zariski-closed `Y` such that `F` is supported on `Y`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §5.1.6.
Catalogue: rt-con-support-f-indcoh-support-subcategories-indcoh-y. -/
noncomputable def pointSupport
    (φ : EvenCentralAction (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) E)
    {V : SSet.{u'}} {μ : V.MonoidalData} (C : SSet.DGCat.{w'} V μ)
    (e : ((SSet.truncation 2).obj C.carrier).HomotopyCategory ≌ E) (F : C.carrier _⦋0⦌) :
    Set (PrimeSpectrum (HochschildActingAlgebra k W k)) :=
  φ.coarseSupport (e.functor.obj (SSet.Truncated.HomotopyCategory.mk
    (V := (SSet.truncation 2).obj _) F))

/-- `IndCoh(G_{pt/V})_Y ⊆ IndCoh(G_{pt/V})` for `Y ⊆ V^*` conical Zariski-closed: the objects
supported on `Y` for the action of `HC(pt/V) = Sym(V)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §5.1.6.
Catalogue: rt-con-support-f-indcoh-support-subcategories-indcoh-y. -/
noncomputable def pointSupportSubcategory
    (φ : EvenCentralAction (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) E)
    {V : SSet.{u'}} {μ : V.MonoidalData} (C : SSet.DGCat.{w'} V μ)
    (e : ((SSet.truncation 2).obj C.carrier).HomotopyCategory ≌ E)
    (Y : {Y // PrimeSpectrum.IsConicalClosed
      (fun i => (HochschildActingAlgebra.grading k W k i).toAddSubgroup) Y}) :
    C.carrier.Subcomplex :=
  φ.dgSupportSubcategory C e Y

/-- `HC(X/V)^op-mod_Y ⊆ HC(X/V)^op-mod` for a vector bundle `V` over a stack `X` and `Y ⊆ V^*`
conical Zariski-closed: the `F` whose pullback `π(F)` to an affine atlas `U` is supported on the
preimage `Y_U` of `Y`. On `U`, `V ≃ W × U` and `HC(U/V) = Sym(W) ⊗ Γ(U, O_U)` acts on `E'`. For
`X` affine, `π = 𝟭`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §9.1.6.
Catalogue: rt-con-support-subcategory-hc-op-mod-y. -/
def atlasSupportSubcategory {R : Type u₀} [CommRing R] [Algebra k R] {E' : Type u₁}
    [Category.{v₁} E'] [Preadditive E'] [HasShift E' ℤ]
    (φ : EvenCentralAction (fun i => (HochschildActingAlgebra.grading k W R i).toAddSubgroup) E')
    (π : E ⥤ E') (Y : {Y // PrimeSpectrum.IsConicalClosed
      (fun i => (HochschildActingAlgebra.grading k W R i).toAddSubgroup) Y}) :
    ObjectProperty E :=
  fun F => φ.SupportContainedIn (π.obj F) Y

end Hochschild

end EvenCentralAction

namespace Triangulated.TStructure

variable {Q : Type u₁} [Category.{v₁} Q] [Preadditive Q] [HasZeroObject Q] [HasShift Q ℤ]
  [∀ n : ℤ, (shiftFunctor Q n).Additive] [Pretriangulated Q] [MonoidalCategory Q]
  {Z : Type u₂} [Category.{v₂} Z] [Preadditive Z] [HasZeroObject Z] [HasShift Z ℤ]
  [∀ n : ℤ, (shiftFunctor Z n).Additive] [Pretriangulated Z]

/-- `QCoh(G)^bdd.Tor ⊆ QCoh(G)` for a groupoid `G ⇉ Z`: the `F` whose Tor amplitude relative to
`p₂` is bounded on the left. That is, `F'' ↦ F ⊗ p₂^*(F'')` sends `QCoh(Z)^{≥ 0}` into
`QCoh(G)^{≥ -n}` for some `n`. `⊗` is the pointwise tensor product of `QCoh(G)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §F.5.2, unnumbered.
Catalogue: rt-def-subcategory-qcoh-bdd-tor-bounded-tor-amplitude-objects. -/
def boundedTorAmplitude (tG : TStructure Q) (tZ : TStructure Z) (p₂ : Z ⥤ Q) :
    ObjectProperty Q :=
  fun F => ∃ n : ℤ, ∀ F'' : Z, tZ.ge 0 F'' → tG.ge (-n) (F ⊗ p₂.obj F'')

end Triangulated.TStructure

namespace Functor

/-- `IndCoh^!` on prestacks, with values in symmetric monoidal DG categories: the right Kan
extension of a functor `F : 𝒮 ⟶ CAlg(𝒟)` along `ι : 𝒮 ⟶ 𝒳`, where `𝒟` is a symmetric monoidal
∞-category, such that the underlying functor to `𝒟` is a right Kan extension too. These are
extensions of functors of ∞-categories, given by homotopy limits, so that the automorphisms of the
points of a prestack count.

In the source `𝒮` and `𝒳` are the opposites of the ∞-categories of schemes almost of finite type
and of prestacks locally almost of finite type, `ι` is the inclusion, `𝒟` consists of the DG
categories with their tensor product, and `F` sends a scheme `S` to `IndCoh(S)` with the product
`Δ_S^! ∘ ⊠` and the unit `ω_S`. The underlying functor is right-lax symmetric monoidal for the
products of prestacks by this lift to `CAlg(𝒟)`: two sheaves are pulled back to the product and
multiplied there.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry, vol. I, chapter 5, §4.1.4,
formulas (4.2) and (4.3).
Catalogue: rt-con-symmetric-monoidal-structure-indcoh-prestk-aft. -/
structure ShriekPrestackExtension {𝒮 𝒳 : SSet.{u}} (ι : 𝒮 ⟶ 𝒳)
    (𝒟 : InfinityCat.SymmetricMonoidalInfinityCategory.{u})
    (F : 𝒮 ⟶ InfinityCat.commutativeAlgebras 𝒟.proj) where
  /-- `Y ↦ IndCoh^!(Y)` as a commutative algebra of `𝒟`. -/
  toCommMon : 𝒳 ⟶ InfinityCat.commutativeAlgebras 𝒟.proj
  /-- The restriction map from `ι ≫ toCommMon` to `F`. -/
  counit : Δ[1] ⊗ 𝒮 ⟶ InfinityCat.commutativeAlgebras 𝒟.proj
  isRightKanExtension : SSet.IsRightKanExtension ι F toCommMon counit
  /-- The underlying objects `IndCoh^!(Y)` are the right Kan extension of the underlying objects
  of `F`. -/
  isRightKanExtension_forget : SSet.IsRightKanExtension ι
    (F ≫ InfinityCat.commutativeAlgebraForget 𝒟.proj)
    (toCommMon ≫ InfinityCat.commutativeAlgebraForget 𝒟.proj)
    (counit ≫ InfinityCat.commutativeAlgebraForget 𝒟.proj)

end Functor

end CategoryTheory

namespace AlgebraicGeometry.QuasiSmooth.CohomologicalOperators

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (d : CohomologicalOperators f E)

/-- `(HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(U))_Y` for `Y ⊆ V^* ×_X U = Sing(G_{X/V} ×_X U)` conical
Zariski-closed: the preimage of `IndCoh_Y(G_{X/V} ×_X U)` under the identification
`e : HC(X/V)-mod ⊗_{QCoh(X)} IndCoh(U) ≃ IndCoh(G_{X/V} ×_X U)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves, §9.2.4, equation (9.4).
Catalogue: rt-con-support-subcategory-mod-qcoh-indcoh-y. -/
def tensorSupportSubcategory {M : Type u₁} [Category.{v₁} M] (e : M ≌ E)
    (N : {N // IsConicalClosed f N}) : ObjectProperty M :=
  (d.indCohWithSupport N).inverseImage e.functor

end AlgebraicGeometry.QuasiSmooth.CohomologicalOperators
