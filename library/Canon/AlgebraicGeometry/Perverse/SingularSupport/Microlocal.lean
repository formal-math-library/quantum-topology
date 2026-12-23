import Canon.AlgebraicGeometry.Perverse.SingularSupport
import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Canon.AlgebraicGeometry.Perverse.Stack
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic

universe w v u

open ComplementaryLemmas CategoryTheory Limits MonoidalCategory MonoidalLeftAction

namespace AlgebraicGeometry

/-- A morphism `h : U ⟶ X` is transversal to `C ⊆ T*X` if its codifferential kills no nonzero
covector of `C`. -/
def _root_.ComplementaryLemmas.IsTransversal {k : Type u} [Field k] {U X : Over (Spec (.of k))} (h : U ⟶ X)
    (C : Set (CotangentVector X)) : Prop :=
  ∀ q : CotangentVectorAlong h, q.vector ∈ C → q.pullback ∈ CotangentVector.zeroSection U →
    q.vector ∈ CotangentVector.zeroSection X

/-- The test-pair data of a sheaf theory: the pullback `h^* : Shv(X) ⥤ Shv(U)` and the vanishing
cycles `Φ_f : Shv(U) ⥤ Shv(U)` of `f ∈ Γ(U, 𝒪)` along all its fibres, additive and
triangulated, with `(𝟙_X)^* ≅ 𝟭` and `(g ≫ h)^* ≅ g^* h^*` (the coherence of these isomorphisms
is not imposed), and tied, for algebraically closed `k`, to the theory's `SingSupp` in Beilinson's
smooth setting:
`SingSupp(h^*G) ⊆ h°SingSupp(G)` for `SingSupp(G)`-transversal `h` with `X` and `U` smooth,
`Φ_f G ≅ 0` for `U` smooth when `df` avoids `SingSupp(G)`, and, for `X` smooth, a covector of
`SingSupp(G)` outside a closed conical `C` is detected by a `C`-transversal test pair `(h, f)` with
`Φ_f(h^*G) ≠ 0`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.1, unnumbered (citing [Bei16]).
See more: agkrrv-restricted-variation, §H.1.2.
Catalogue: rt-def-singular-support-7. -/
structure SheafTheoreticContext.TestPairs {k : Type u} [Field k]
    (𝒞 : SheafTheoreticContext.{w, v, u} k) where
  /-- The pullback `h^*`. -/
  inverseImage {U X : Over (Spec (.of k))} (h : U ⟶ X) : 𝒞.Shv X ⥤ 𝒞.Shv U
  /-- The vanishing cycles `Φ_f`. -/
  vanishingCycles {U : Over (Spec (.of k))} (f : Γ(U.left, ⊤)) : 𝒞.Shv U ⥤ 𝒞.Shv U
  /-- `h^*` is additive. -/
  [inverseImage_additive {U X : Over (Spec (.of k))} (h : U ⟶ X) : (inverseImage h).Additive]
  /-- `Φ_f` is additive. -/
  [vanishingCycles_additive {U : Over (Spec (.of k))} (f : Γ(U.left, ⊤)) :
    (vanishingCycles f).Additive]
  /-- `(𝟙_X)^* ≅ 𝟭`. -/
  inverseImageId (X : Over (Spec (.of k))) : inverseImage (𝟙 X) ≅ 𝟭 (𝒞.Shv X)
  /-- `(g ≫ h)^* ≅ g^* ∘ h^*`. -/
  inverseImageComp {V U X : Over (Spec (.of k))} (g : V ⟶ U) (h : U ⟶ X) :
    inverseImage (g ≫ h) ≅ inverseImage h ⋙ inverseImage g
  /-- `h^*` commutes with the shift. -/
  [inverseImage_commShift {U X : Over (Spec (.of k))} (h : U ⟶ X) : (inverseImage h).CommShift ℤ]
  /-- `h^*` is triangulated. -/
  inverseImage_isTriangulated {U X : Over (Spec (.of k))} (h : U ⟶ X) :
    (inverseImage h).IsTriangulated
  /-- `Φ_f` commutes with the shift. -/
  [vanishingCycles_commShift {U : Over (Spec (.of k))} (f : Γ(U.left, ⊤)) :
    (vanishingCycles f).CommShift ℤ]
  /-- `Φ_f` is triangulated. -/
  vanishingCycles_isTriangulated {U : Over (Spec (.of k))} (f : Γ(U.left, ⊤)) :
    (vanishingCycles f).IsTriangulated
  /-- `SingSupp(h^*G) ⊆ h°SingSupp(G)` for `X` and `U` smooth and `h` killing no nonzero covector of
  `SingSupp(G)` (Beilinson's smooth setting). -/
  singSupp_inverseImage_subset [IsAlgClosed k] {U X : Over (Spec (.of k))} [Smooth X.hom]
    [Smooth U.hom] (h : U ⟶ X) (G : 𝒞.Shv X) : IsTransversal h (𝒞.singSupp G) →
      𝒞.singSupp ((inverseImage h).obj G) ⊆
        MicrolocalSheafTheory.codiffImage h (𝒞.singSupp G)
  /-- `Φ_f G ≅ 0` for `U` smooth when `df_u ∉ SingSupp(G)` for every `u`. -/
  isZero_vanishingCycles [IsAlgClosed k] {U : Over (Spec (.of k))} [Smooth U.hom] (f : Γ(U.left, ⊤))
    (G : 𝒞.Shv U) (hf : ∀ x, CotangentVector.differential f x ∉ 𝒞.singSupp G) :
    IsZero ((vanishingCycles f).obj G)
  /-- Non-vanishing at characteristic points: for `X` smooth, `ξ ∈ SingSupp(G)` outside a closed
  conical `C` gives a `C`-transversal test pair `(h, f)` with `Φ_f(h^*G) ≠ 0`. -/
  exists_not_isZero_of_mem_singSupp [IsAlgClosed k] {X : Over (Spec (.of k))} [Smooth X.hom]
    (G : 𝒞.Shv X) {C : Set (CotangentVector X)} (hC : IsClosed C)
    (hCc : MicrolocalSheafTheory.IsConical C) {ξ : CotangentVector X} (hξ : ξ ∈ 𝒞.singSupp G)
    (hξC : ξ ∉ C) :
    ∃ (U : Over (Spec (.of k))) (h : U ⟶ X) (f : Γ(U.left, ⊤)), Smooth U.hom ∧ IsTransversal h C ∧
      (∀ x, CotangentVector.differential f x ∉ MicrolocalSheafTheory.codiffImage h C) ∧
      ¬ IsZero ((vanishingCycles f).obj ((inverseImage h).obj G))

attribute [instance] SheafTheoreticContext.TestPairs.inverseImage_additive
  SheafTheoreticContext.TestPairs.vanishingCycles_additive
  SheafTheoreticContext.TestPairs.inverseImage_commShift
  SheafTheoreticContext.TestPairs.vanishingCycles_commShift

namespace SheafTheoreticContext.TestPairs

variable {k : Type u} [Field k] {𝒞 : SheafTheoreticContext.{w, v, u} k}
  (D : 𝒞.TestPairs) {X : Over (Spec (.of k))}

/-- `F` is micro-supported on `C ⊆ T*X`: every `C`-transversal test pair `(h, f)` is `F`-acyclic,
i.e. `Φ_f(h^*F) ≅ 0` for `h : U ⟶ X` with `U` smooth, `dh*` killing no nonzero covector of `C`, and
`df_u ∉ h°C` for every `u`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.1, unnumbered (citing [Bei16]).
See more: agkrrv-restricted-variation, §H.1.2.
Catalogue: rt-def-singular-support-7. -/
def IsMicroSupportedOn (F : 𝒞.Shv X) (C : Set (CotangentVector X)) : Prop :=
  ∀ ⦃U : Over (Spec (.of k))⦄ (h : U ⟶ X) (f : Γ(U.left, ⊤)), Smooth U.hom → IsTransversal h C →
    (∀ x, CotangentVector.differential f x ∉ MicrolocalSheafTheory.codiffImage h C) →
      IsZero ((D.vanishingCycles f).obj ((D.inverseImage h).obj F))

/-- Beilinson's singular support `SS(F) ⊆ T*X`: the intersection of the closed conical subsets on
which `F` is micro-supported.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.1, unnumbered (citing [Bei16]).
See more: agkrrv-restricted-variation, §H.1.2.
Catalogue: rt-def-singular-support-7. -/
def singularSupport (F : 𝒞.Shv X) : Set (CotangentVector X) :=
  ⋂₀ {C | IsClosed C ∧ MicrolocalSheafTheory.IsConical C ∧ D.IsMicroSupportedOn F C}

/-- `SHV_Λ(X) ⊆ SHV(X)` for a conical Lagrangian `Λ ⊆ T*X`: the `F` with `SS(F) ⊆ Λ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.1, unnumbered (citing [Bei16]).
See more: agkrrv-restricted-variation, §H.1.2.
Catalogue: rt-def-singular-support-7. -/
def withSingularSupport
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    ObjectProperty (𝒞.Shv X) :=
  fun F => D.singularSupport F ⊆ Λ.1

/-- `Shv_Λ(X) ⊆ Shv(X)^constr`: the constructible `F` with `SS(F) ⊆ Λ`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §B.4.1, unnumbered (citing [Bei16]).
See more: agkrrv-restricted-variation, §H.1.2.
Catalogue: rt-def-singular-support-7. -/
def constrWithSingularSupport
    (Λ : {Λ : Set (CotangentVector X) // MicrolocalSheafTheory.IsConicalLagrangian Λ}) :
    ObjectProperty (𝒞.Shv X) :=
  𝒞.constr X ⊓ D.withSingularSupport Λ

end SheafTheoreticContext.TestPairs

namespace MicrolocalSheafTheory

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k)

/-- `Perv_N(Y) ⊆ Perv(Y)` for a scheme `Y` and `N ⊆ T*Y` conical Zariski-closed: the
constructible (compact) perverse `F` with `SingSupp(F) ⊆ N`.
See more: agkrrv-restricted-variation, §E.5.1, unnumbered.
Catalogue: rt-def-perverse-sheaves-prescribed-singular-support. -/
def perverseWithSingSupp (Y : Over (Spec (.of k)))
    (N : {N : Set (CotangentVector Y) // IsClosed N ∧ IsConical N}) : ObjectProperty (P.Shv Y) :=
  fun F => IsHomCoproductCompact F ∧ P.perverseLE Y 0 F ∧ P.perverseGE Y 0 F ∧
    P.singSupp F ⊆ N.1

end MicrolocalSheafTheory

set_option linter.checkUnivs false in
/-- Microlocal data of a quasi-smooth `Y`: the monoidal category `H(Y)` (preadditive in each
variable) with its shift `[1]`, the `ℤ`-graded functions `A = 𝒪(T*[1]Y)` with the homogeneous
ideal `I` of the zero section `Y ⊆ T*[1]Y` (cut out by the fibre coordinates of the cone
`T*[1]Y → Y`: `I` is spanned by the homogeneous elements of positive degree), and the graded
central action: `a ∈ A_n` acts by
`Hom(𝟙_{H(Y)}, 𝟙_{H(Y)}[n])`, additively, with `1 ↦ 𝟙` and products to composites.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-singular-support-2. -/
structure QuasiSmoothMicrolocalData where
  /-- The category `H(Y)`. -/
  H : Type w
  /-- The category structure of `H(Y)`. -/
  [category : Category.{v} H]
  /-- `H(Y)` is preadditive. -/
  [preadditive : Preadditive H]
  /-- The monoidal structure `⊗` of `H(Y)`. -/
  [monoidal : MonoidalCategory H]
  /-- `⊗` is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive H]
  /-- The shift `[1]` of `H(Y)`. -/
  [hasShift : HasShift H ℤ]
  /-- Each shift `[n]` of `H(Y)` is additive. -/
  [shiftFunctor_additive : ∀ n : ℤ, (shiftFunctor H n).Additive]
  /-- The ring `𝒪(T*[1]Y)`. -/
  A : Type u
  /-- `𝒪(T*[1]Y)` is a commutative ring. -/
  [commRing : CommRing A]
  /-- The cohomological grading of `𝒪(T*[1]Y)`. -/
  grading : ℤ → AddSubgroup A
  /-- `𝒪(T*[1]Y)` is graded by `grading`. -/
  [gradedRing : GradedRing grading]
  /-- The ideal of the zero section. -/
  zeroSectionIdeal : HomogeneousIdeal grading
  /-- The zero section is cut out by the fibre coordinates: `I` is spanned by the homogeneous
  elements of positive degree. -/
  zeroSectionIdeal_eq :
    zeroSectionIdeal.toIdeal = Ideal.span {a | ∃ n > (0 : ℤ), a ∈ grading n}
  /-- The central action of `𝒪(T*[1]Y)_n` on `H(Y)`, through `Hom(𝟙, 𝟙[n])`. -/
  act (n : ℤ) : grading n →+ ShiftedHom (𝟙_ H) (𝟙_ H) n
  /-- `1` acts by the identity. -/
  act_one : act 0 ⟨1, SetLike.GradedOne.one_mem⟩ = ShiftedHom.mk₀ 0 rfl (𝟙 (𝟙_ H))
  /-- Products act by composites. -/
  act_mul {m n : ℤ} (a : grading m) (b : grading n) :
    act (m + n) ⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ = (act m a).comp (act n b) (add_comm n m)

attribute [instance] QuasiSmoothMicrolocalData.category QuasiSmoothMicrolocalData.preadditive
  QuasiSmoothMicrolocalData.monoidal QuasiSmoothMicrolocalData.monoidalPreadditive
  QuasiSmoothMicrolocalData.hasShift QuasiSmoothMicrolocalData.shiftFunctor_additive
  QuasiSmoothMicrolocalData.commRing QuasiSmoothMicrolocalData.gradedRing

namespace QuasiSmoothMicrolocalData

variable (Y : QuasiSmoothMicrolocalData.{w, v, u}) {M : Type*} [Category.{v} M] [Preadditive M]
  [MonoidalLeftAction Y.H M]

/-- The action `a · id_F = (a ⊙ F) ∘ λ_F⁻¹ : F ⟶ 𝟙[n] ⊙ F` of `a ∈ 𝒪(T*[1]Y)_n` on `F` in an
`H(Y)`-module (an additive action of `H(Y)`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-singular-support-2. -/
def smulId (F : M) {n : ℤ} (a : Y.grading n) : F ⟶ (𝟙_ Y.H)⟦n⟧ ⊙ₗ F :=
  (λₗ F).inv ≫ ((Y.act n a : 𝟙_ Y.H ⟶ (𝟙_ Y.H)⟦n⟧) ⊵ₗ F)

/-- The annihilator `Ann_A(id_F)`: the homogeneous ideal generated by the homogeneous `a` with
`a · id_F = 0`, for an action additive in `H(Y)` (so that each `a ↦ a · id_F` is additive).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
def annihilator [∀ F : M, (actionRight Y.H F).Additive] (F : M) : HomogeneousIdeal Y.grading where
  toSubmodule := Ideal.span {a | ∃ (n : ℤ) (ha : a ∈ Y.grading n), Y.smulId F ⟨a, ha⟩ = 0}
  is_homogeneous' := Ideal.homogeneous_span _ _ fun _ ⟨n, ha, _⟩ => ⟨n, ha⟩

/-- The support in `T*[1]Y = Spec A` of the classical microlocalization `End^*(F)` of `F`:
`V(Ann_A(id_F))`, conical since `Ann_A(id_F)` is homogeneous.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
def microlocalSupport [∀ F : M, (actionRight Y.H F).Additive] (F : M) : Set (PrimeSpectrum Y.A) :=
  PrimeSpectrum.zeroLocus ((Y.annihilator F).toIdeal : Set Y.A)

variable (M) in
/-- The singular support of an `H(Y)`-module `M` in `T*[1]Y`: the union of the supports of its
objects.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-singular-support-2. -/
def singSupp [∀ F : M, (actionRight Y.H F).Additive] : Set (PrimeSpectrum Y.A) :=
  ⋃ F : M, Y.microlocalSupport F

/-- The functor `h ↦ Hom(h ⊙ F, F)` on `H(Y)`, represented by `End_{H(Y)}(F)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
def endFunctor (F : M) : Y.Hᵒᵖ ⥤ Type v where
  obj h := h.unop ⊙ₗ F ⟶ F
  map f := ↾fun g => (f.unop ⊵ₗ F) ≫ g
  map_id _ := by ext; simp only [unop_id, id_actionHomLeft, Category.id_comp]; rfl
  map_comp _ _ := by ext; simp only [unop_comp, comp_actionHomLeft, Category.assoc]; rfl

/-- The chain-level microlocalization `End_{H(Y)}(F) ∈ H(Y)`, the internal endomorphisms of `F`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
noncomputable abbrev chainMicrolocalization (F : M) [(Y.endFunctor F).IsRepresentable] : Y.H :=
  (Y.endFunctor F).reprX

/-- The algebra structure on an object `E` with `Hom(h, E) ≃ Hom(h ⊙ F, F)` natural in `h`: the
unit corresponds to `λ_F : 𝟙 ⊙ F ⟶ F`, the multiplication to `(E ⊗ E) ⊙ F ≅ E ⊙ (E ⊙ F) ⟶ E ⊙ F
⟶ F` (the action's associator and twice the evaluation `ev : E ⊙ F ⟶ F`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
abbrev monObjOfHomEquiv {F : M} {E : Y.H} (e : ∀ h : Y.H, (h ⟶ E) ≃ (h ⊙ₗ F ⟶ F))
    (he : ∀ {h h' : Y.H} (f : h ⟶ h') (g : h' ⟶ E), e h (f ≫ g) = (f ⊵ₗ F) ≫ e h' g) : MonObj E :=
  have hg : ∀ {h : Y.H} (g : h ⟶ E), e h g = (g ⊵ₗ F) ≫ e E (𝟙 E) := fun g => by
    rw [← he, Category.comp_id]
  { one := (e _).symm (λₗ F).hom
    mul := (e _).symm ((αₗ E E F).hom ≫ E ⊴ₗ e E (𝟙 E) ≫ e E (𝟙 E))
    one_mul := by
      apply (e _).injective
      rw [hg, hg (λ_ E).hom, comp_actionHomLeft, Category.assoc, ← hg, Equiv.apply_symm_apply,
        whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← action_exchange_assoc, ← hg, Equiv.apply_symm_apply, leftUnitor_actionHom,
        Category.assoc, ← actionUnitIso_hom_naturality]
    mul_one := by
      apply (e _).injective
      rw [hg, hg (ρ_ E).hom, comp_actionHomLeft, Category.assoc, ← hg, Equiv.apply_symm_apply,
        whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← actionHomRight_comp_assoc, ← hg, Equiv.apply_symm_apply, rightUnitor_actionHom,
        Category.assoc]
    mul_assoc := by
      apply (e _).injective
      rw [hg, hg (_ ≫ _ ≫ _), comp_actionHomLeft, Category.assoc, ← hg, Equiv.apply_symm_apply,
        whiskerRight_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, ← hg ((e _).symm _),
        Equiv.apply_symm_apply, whiskerLeft_actionHomLeft]
      have h2 : (e _).symm ((αₗ E E F).hom ≫ E ⊴ₗ e E (𝟙 E) ≫ e E (𝟙 E)) ⊵ₗ F ≫ e E (𝟙 E) =
          (αₗ E E F).hom ≫ E ⊴ₗ e E (𝟙 E) ≫ e E (𝟙 E) := by
        rw [← hg, Equiv.apply_symm_apply]
      have nat : (E ⊗ E) ⊴ₗ e E (𝟙 E) ≫ (αₗ E E F).hom =
          (αₗ E E (E ⊙ₗ F)).hom ≫ E ⊴ₗ E ⊴ₗ e E (𝟙 E) := by
        have := actionAssocIso_hom_naturality (𝟙 E) (𝟙 E) (e E (𝟙 E))
        rwa [id_tensorHom_id, id_actionHom, id_actionHom, id_actionHom] at this
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← action_exchange_assoc, h2,
        ← actionHomRight_comp_assoc, h2, actionHomRight_comp, actionHomRight_comp]
      simp only [Category.assoc, associator_actionHom_assoc, reassoc_of% nat] }

/-- The algebra object `End_{H(Y)}(F)` of `H(Y)` (the representing object `chainMicrolocalization F`
of `endFunctor F`): unit and multiplication from the left unitor
of `F`, the action's associator and evaluation (`monObjOfHomEquiv`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 18.1.7.
Catalogue: rt-con-chain-level-microlocalization-algebra-end-h. -/
noncomputable instance monObjChainMicrolocalization (F : M) [(Y.endFunctor F).IsRepresentable] :
    MonObj (Y.endFunctor F).reprX :=
  Y.monObjOfHomEquiv (fun _ => (Y.endFunctor F).representableBy.homEquiv)
    fun f g => (Y.endFunctor F).representableBy.homEquiv_comp f g

end QuasiSmoothMicrolocalData

end AlgebraicGeometry
