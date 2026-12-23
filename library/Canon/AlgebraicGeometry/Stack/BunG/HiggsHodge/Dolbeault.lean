import Canon.AlgebraicGeometry.Modules.KaehlerSheaf
import Canon.AlgebraicGeometry.Stack.BunG.HiggsBundle.Semiharmonic

/-!
# The Dolbeault moduli space

The moduli space `M_Dol` of semistable Higgs bundles of rank `n` with vanishing rational Chern
classes on a polarised scheme `X` over an algebraically closed field `k ⊆ ℂ`. It is universal among
the `k`-schemes to which the base of each family of such bundles is mapped.

## Main definitions

* `ComplementaryLemmas.HiggsFamily H n T`: the families of Higgs bundles of rank `n` on `X` over `T`.
* `AlgebraicGeometry.Scheme.DolbeaultModuliSpace X H n`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory TensorProduct
open PresheafOfModules.DifferentialsConstruction (relativeDifferentials')

noncomputable section

namespace ComplementaryLemmas

open Scheme

section InverseImage

variable {Y Y' : Scheme.{u}} {S : Y.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ : S ⟶ Y.presheaf)
  {S' : Y'.Opensᵒᵖ ⥤ CommRingCat.{u}} (φ' : S' ⟶ Y'.presheaf)

/-- The section `∑ e_i ⊗ d f_i` of `E ⊗ Ω¹`. -/
def sumTensorD (E : Y.Modules) {U : Y.Opens} {n : ℕ} (e : Fin n → Γ(E, U))
    (f : Fin n → Γ(Y, U)) : Γ((Modules.twist (relativeDifferentials' φ)).obj E, U) :=
  ((@PresheafOfModules.sheafificationAdjunction.{u} _ _ _ _ _ (𝟙 Y.ringCatSheaf.obj)
    (Presheaf.isLocallyInjective_of_injective _ _ fun _ => Function.injective_id)
    (Presheaf.isLocallySurjective_of_surjective _ _ fun _ => Function.surjective_id) _ _).unit.app
      (tensorObj (C := PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat))
        E.val (relativeDifferentials' φ))).app (op U)
    (∑ i, e i ⊗ₜ[Γ(Y, U)] CommRingCat.KaehlerDifferential.d (f := φ.app (op U)) (f i))

/-- The sheaf `E'` on `Y'` with `θ' : E' → E' ⊗ Ω¹` is the **inverse image** along `g : Y' → Y` of
the sheaf `E` on `Y` with `θ : E → E ⊗ Ω¹`. That is, there is an isomorphism `g^* E ≅ E'`, and
`θ e = ∑ e_i ⊗ d f_i` implies `θ' (g^* e) = ∑ g^* e_i ⊗ d (g^* f_i)`. -/
def IsInverseImage (g : Y' ⟶ Y) {E : Y.Modules}
    (θ : E ⟶ (Modules.twist (relativeDifferentials' φ)).obj E) {E' : Y'.Modules}
    (θ' : E' ⟶ (Modules.twist (relativeDifferentials' φ')).obj E') : Prop :=
  ∃ i : (Modules.pullback g).obj E ≅ E',
    let a (U : Y.Opens) (e : Γ(E, U)) : Γ(E', g ⁻¹ᵁ U) :=
      ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _ i.hom).app U e
    ∀ {U : Y.Opens} {n : ℕ} (e₀ : Γ(E, U)) (e : Fin n → Γ(E, U)) (f : Fin n → Γ(Y, U)),
      θ.app U e₀ = sumTensorD φ E e f → θ'.app (g ⁻¹ᵁ U) (a U e₀) =
        sumTensorD φ' E' (fun j => a U (e j)) fun j => g.app U (f j)

end InverseImage

variable {X : Scheme.{u}} (H : X.HilbertPolynomialData) (n : ℕ)

/-- A **family of Higgs bundles** of rank `n` on `X` over the `k`-scheme `T`: a vector bundle `E` of
rank `n` on `T × X` and `θ : E → E ⊗ Ω¹` with `θ ∧ θ = 0`, for the differentials relative to `T`. -/
structure HiggsFamily (T : Over (Spec (.of H.baseField))) where
  /-- The sheaf `E` of sections. -/
  sheaf : ((Over.pullback H.structureMorphism).obj T).left.Modules
  isLocallyFreeOfRank : Modules.IsLocallyFreeOfRank n sheaf
  /-- The Higgs field `θ`. -/
  field : sheaf ⟶ (Modules.twist (relativeDifferentials'
    (pullback.fst T.hom H.structureMorphism).inverseImageAdjunct)).obj sheaf
  integrable : Modules.IsIntegrableOperator _ field

namespace HiggsFamily

variable {H n} {T T' : Over (Spec (.of H.baseField))}

/-- The family `E'` over `T'` is the inverse image of the family `E` along `h : T' → T`. -/
def IsPullback (E' : HiggsFamily H n T') (h : T' ⟶ T) (E : HiggsFamily H n T) : Prop :=
  IsInverseImage _ _ ((Over.pullback H.structureMorphism).map h).left E.field E'.field

/-- The Higgs bundle `F` on `X` is the member of the family `E` at the `k`-point `t` of `T`. -/
def IsMember (E : HiggsFamily H n T) (t : Over.mk (𝟙 (Spec (.of H.baseField))) ⟶ T)
    (F : X.HiggsBundle H) : Prop :=
  IsInverseImage _ H.baseFieldToPresheaf
    (pullback.lift (f := T.hom) (g := H.structureMorphism) (H.structureMorphism ≫ t.left) (𝟙 X) (by
      rw [Category.assoc, Over.w t]
      exact (Category.comp_id _).trans (Category.id_comp _).symm)) E.field F.field

end HiggsFamily

end ComplementaryLemmas

namespace AlgebraicGeometry.Scheme

open ComplementaryLemmas

/-- Two Higgs sheaves are isomorphic: an isomorphism `e : E ≅ F` of sheaves with
`θ_E ≫ (e ⊗ Ω¹) = e ≫ θ_F`.
See more: simpson-moduli-i, p. 47-48, prose (Introduction).
See more: simpson-moduli-ii, p. 5, prose (Introduction).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
def HiggsSheaf.Isomorphic {X : Scheme.{u}} {H : X.HilbertPolynomialData} (E F : X.HiggsSheaf H) :
    Prop :=
  ∃ e : E.sheaf ≅ F.sheaf, E.field ≫ H.kaehlerTwist.map e.hom = e.hom ≫ F.field

variable (X : Scheme.{0}) (H : X.HilbertPolynomialData) [Algebra H.baseField ℂ] (n : ℕ)

/-- The Higgs bundles parametrised by `M_Dol`: of rank `n`, semistable, with vanishing rational
Chern classes (semiharmonic type).
See more: simpson-moduli-i, p. 47-48, prose (Introduction).
See more: simpson-moduli-ii, p. 5, prose (Introduction).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
abbrev DolbeaultObject : Type _ :=
  {E : X.HiggsBundle H // Modules.IsLocallyFreeOfRank n E.sheaf ∧ E.IsSemiharmonic}

/-- The families parametrised by `M_Dol`: Higgs bundles of rank `n` over a `k`-scheme `T` locally of
finite type, whose members at the `k`-points of `T` are of semiharmonic type.
See more: simpson-moduli-i, p. 47-48, prose (Introduction).
See more: simpson-moduli-ii, p. 5, prose (Introduction).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
structure DolbeaultFamily where
  /-- The base `T` of the family. -/
  base : Over (Spec (.of H.baseField))
  locallyOfFiniteType : LocallyOfFiniteType base.hom
  /-- The family. -/
  family : HiggsFamily H n base
  exists_member : ∀ t, ∃ F : X.DolbeaultObject H n, family.IsMember t F.1

/-- The **Dolbeault moduli space** `M_Dol` of `X` over an algebraically closed field `k`: a
`k`-scheme with a map `T → M_Dol` for each family over `T` of semistable Higgs bundles of rank `n`
with vanishing rational Chern classes, compatible with inverse images of families, which is
universal among the `k`-schemes with such maps. Its `k`-points are the isomorphism classes of the
polystable bundles, and an extension of two bundles has the point of their direct sum
(S-equivalence).
See more: simpson-moduli-i, p. 47-48, prose (Introduction).
See more: simpson-moduli-ii, p. 5, prose (Introduction).
Catalogue: rt-def-dolbeault-moduli-space-higgs-bundles. -/
structure DolbeaultModuliSpace [IsAlgClosed H.baseField] where
  /-- The scheme `M_Dol` over `Spec k`. -/
  space : Over (Spec (.of H.baseField))
  /-- The map `T → M_Dol` given by a family over `T`. -/
  classify : ∀ E : X.DolbeaultFamily H n, E.base ⟶ space
  classify_pullback : ∀ {E' E : X.DolbeaultFamily H n} (h : E'.base ⟶ E.base),
    E'.family.IsPullback h E.family → classify E' = h ≫ classify E
  universal : ∀ (N : Over (Spec (.of H.baseField))) (r : ∀ E : X.DolbeaultFamily H n, E.base ⟶ N),
    (∀ {E' E : X.DolbeaultFamily H n} (h : E'.base ⟶ E.base),
      E'.family.IsPullback h E.family → r E' = h ≫ r E) →
    ∃! u : space ⟶ N, ∀ E, classify E ≫ u = r E
  /-- The `k`-point `[F]` of a Higgs bundle of semiharmonic type. -/
  point : X.DolbeaultObject H n → (Over.mk (𝟙 (Spec (.of H.baseField))) ⟶ space)
  classify_member : ∀ (E : X.DolbeaultFamily H n) t (F : X.DolbeaultObject H n),
    E.family.IsMember t F.1 → t ≫ classify E = point F
  exists_polystable : ∀ x, ∃ E : X.DolbeaultObject H n, E.1.IsPolystable ∧ point E = x
  point_eq_iff : ∀ E F : X.DolbeaultObject H n, E.1.IsPolystable → F.1.IsPolystable →
    (point E = point F ↔ E.1.Isomorphic F.1.toHiggsSheaf)
  /-- S-equivalence: a `θ`-compatible extension `0 → E' → E → E'' → 0` has the point of every
  Higgs direct sum `D ≅ E' ⊕ E''` (so `[E] = [gr E]`). -/
  point_eq_of_shortExact : ∀ (E D : X.DolbeaultObject H n) (E' E'' : X.HiggsBundle H),
    E'.IsSemiharmonic → E''.IsSemiharmonic → ∀ (f : E'.sheaf ⟶ E.1.sheaf)
    (g : E.1.sheaf ⟶ E''.sheaf) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact →
    E'.field ≫ H.kaehlerTwist.map f = f ≫ E.1.field →
    E.1.field ≫ H.kaehlerTwist.map g = g ≫ E''.field →
    ∀ e : E'.sheaf ⊞ E''.sheaf ≅ D.1.sheaf,
    E'.field ≫ H.kaehlerTwist.map (biprod.inl ≫ e.hom) = (biprod.inl ≫ e.hom) ≫ D.1.field →
    E''.field ≫ H.kaehlerTwist.map (biprod.inr ≫ e.hom) = (biprod.inr ≫ e.hom) ≫ D.1.field →
    point E = point D

end AlgebraicGeometry.Scheme
