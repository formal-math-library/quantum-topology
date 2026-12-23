import Canon.Lemmas.Algebra.Homology.DerivedCategory.FiniteHom
import Canon.Lemmas.CategoryTheory.ChainConditionModuleCat
import Canon.Lemmas.CategoryTheory.SeparatingAdjunction
import Canon.Lemmas.EtaleDuality.Affine.Induction
import Canon.Lemmas.EtaleDuality.Duality
import Canon.Lemmas.EtaleDuality.Engine.SeparablyClosed
import Canon.Lemmas.EtaleDuality.Finiteness
import Canon.Lemmas.EtaleDuality.Integral.Complement
import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal

/-!
# Finite groups of extensions of étale sheaves

Let `X` be an affine scheme of finite type over an algebraically closed field. There are finitely
many morphisms from a constructible complex of étale sheaves on `X` to the shifts of another one. We
deduce this from duality for projective lines.

It suffices to consider affine spaces. There we use the induction for constructible complexes: the
complexes to whose shifts all constructible complexes have finitely many morphisms form a
triangulated subcategory, which contains the constant sheaves and can be lifted along projective
lines.

## Main results

* `EtaleDuality.EtaleComplex.isConstructible_le_finiteHomFrom`: affine spaces.
* `EtaleDuality.EtaleComplex.IsConstructible.finite_hom`: affine schemes.
* `EtaleDuality.finite_ext`: the groups of extensions of noetherian sheaves on `X` are finite.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits DerivedCategory Polynomial
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

/-- An affine scheme of finite type over a ring is a closed subscheme of an affine space. -/
theorem exists_isClosedImmersion_of_isAffine {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (s : X ⟶ Spec (.of R)) [LocallyOfFiniteType s] :
    ∃ (d : ℕ) (i : X ⟶ Spec (.of (MvPolynomial (Fin d) R))), IsClosedImmersion i := by
  let φ := Spec.preimage (X.isoSpec.inv ≫ s)
  have hφ : LocallyOfFiniteType (Spec.map φ) := by
    rw [Spec.map_preimage]
    infer_instance
  algebraize [φ.hom]
  have : Algebra.FiniteType R Γ(X, ⊤) := HasRingHomProperty.Spec_iff.1 hφ
  obtain ⟨d, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom p.toRingHom)) := .spec_of_surjective _ hp
  exact ⟨d, X.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom p.toRingHom), inferInstance⟩

namespace EtaleComplex

section

variable {κ : Type u} [CommRing κ] {U T X Y Z : Scheme.{u}}

/-- The inverse image of a constant sheaf is constant, so that constructible complexes have finitely
many morphisms to its shifts if they have finitely many to those of the constant sheaf. -/
theorem finiteHomFrom_pull_constantSheaf_iff (g : X ⟶ Y) {M : ModuleCat.{u} κ} :
    finiteHomFrom IsConstructible ((pull κ g).obj
      ((Plus.singleFunctor _ 0).obj ((constantSheaf Y.smallEtaleTopology _).obj M))) ↔
    finiteHomFrom IsConstructible
      ((Plus.singleFunctor _ 0).obj ((constantSheaf X.smallEtaleTopology _).obj M)) :=
  (finiteHomFrom _).prop_iff_of_iso ((pullSingleIso κ g 0).app _ ≪≫
    (Plus.singleFunctor _ 0).mapIso ((EtaleSheaf.pullConstantIso κ g).app M))

variable [Finite κ]

/-- If constructible complexes have finitely many morphisms to the shifts of a complex, then the
same holds for its inverse image along an étale morphism. -/
theorem finiteHomFrom_pull [IsLocallyNoetherian X] (u : U ⟶ X) [Etale u] {K : EtaleComplex κ X}
    (hK : finiteHomFrom IsConstructible K) : finiteHomFrom IsConstructible ((pull κ u).obj K) :=
  fun _ hL ↦ (finiteHomTo_obj_iff (shriekPullAdj κ u)).2 (hK _ (hL.shriek u))

/-- Constructible complexes have finitely many morphisms to the shifts of a complex if this holds on
an étale cover. -/
theorem finiteHomFrom_of_pull [IsNoetherian U] [IsLocallyNoetherian X] (u : U ⟶ X) [Etale u]
    [Surjective u] {K : EtaleComplex κ X} (hK : finiteHomFrom IsConstructible ((pull κ u).obj K)) :
    finiteHomFrom IsConstructible K := fun _ hL ↦ hL.prop <|
  Plus.finiteHomTo_single_of_isSeparating <|
    have : (EtaleSheaf.pull κ u).ReflectsIsomorphisms := ⟨fun φ _ ↦
      (EtaleSheaf.jointlyReflectIsomorphisms_pull κ (fun _ : Unit ↦ u) fun x ↦
        ⟨(), u.surjective x⟩).isIso φ⟩
    (EtaleSheaf.shriekPullAdj κ u).isSeparating isSeparating_isNoetherianObject fun A hA ↦
      have : IsNoetherianObject A := ⟨hA⟩
      ⟨isNoetherianObject.prop_of_is _, (finiteHomTo K).prop_of_iso ((shriekSingleIso κ u 0).app A)
        ((finiteHomTo_obj_iff (shriekPullAdj κ u)).1 (hK _ (isConstructible_single hA 0)))⟩

/-- Constructible complexes have finitely many morphisms to the shifts of a complex if they have
finitely many to those of its direct image to a base and of its restriction to the complement of a
closed subscheme that is finite over the base. -/
theorem finiteHomFrom_of_push_of_pull [IsNoetherian T] [IsNoetherian Y] {f : T ⟶ Y} {i : Z ⟶ T}
    [IsClosedImmersion i] [IsFinite (i ≫ f)] {j : U ⟶ T} [IsOpenImmersion j]
    (h : IsCompl (Set.range i) (Set.range j)) {K : EtaleComplex κ T}
    (hf : finiteHomFrom IsConstructible ((push κ f).obj K))
    (hj : finiteHomFrom IsConstructible ((pull κ j).obj K)) : finiteHomFrom IsConstructible K := by
  have := isNoetherian_of_finiteType i
  have := isNoetherian_of_finiteType j
  have h₁ (L : EtaleComplex κ T) (hL : IsConstructible L) :
      finiteHomTo K ((shriek κ j).obj ((pull κ j).obj L)) :=
    (finiteHomTo_obj_iff (shriekPullAdj κ j)).1 (hj _ (hL.pull j))
  have h₂ : ∀ M : EtaleSheaf κ Z, isNoetherianObject M →
      finiteHomTo ((upperShriek κ i).obj K) ((Plus.singleFunctor _ 0).obj M) :=
    Plus.finiteHomTo_single_of_isSeparating <| (EtaleSheaf.pullPushAdj κ (i ≫ f)).isSeparating
      isSeparating_isNoetherianObject fun A hA ↦ by
        have : IsNoetherianObject A := ⟨hA⟩
        have hA := isConstructible_single hA 0
        obtain ⟨δ, hT⟩ := exists_triangle_shriek κ h ((pull κ f).obj _)
        have h₃ := (finiteHomTo K).ext_of_isTriangulatedClosed₃ _ hT (h₁ _ (hA.pull f))
          ((finiteHomTo_obj_iff (pullPushAdj κ f)).1 (hf _ hA))
        exact ⟨isNoetherianObject.prop_of_is _, (finiteHomTo _).prop_of_iso
          ((pullComp rfl).symm.app _ ≪≫ (pullSingleIso κ (i ≫ f) 0).app A)
            ((finiteHomTo_obj_iff (upperShriekAdj κ i)).2 h₃)⟩
  intro L hL
  obtain ⟨δ, hT⟩ := exists_triangle_shriek κ h L
  exact (finiteHomTo K).ext_of_isTriangulatedClosed₂ _ hT (h₁ L hL)
    ((finiteHomTo_obj_iff (upperShriekAdj κ i)).1 ((hL.pull i).prop h₂))

variable {F : Type u} [Field F]

/-- On a separably closed point, noetherian sheaves have finitely many morphisms to constant sheaves
of finite modules. -/
theorem finite_hom_constantSheaf [IsSepClosed F] {G : EtaleSheaf κ (Spec (.of F))}
    (hG : isNoetherianObject G) (M : ModuleCat.{u} κ) [Finite M] :
    Finite (G ⟶ (constantSheaf _ _).obj M) := by
  let C := constantSheaf (Spec (.of F)).smallEtaleTopology (ModuleCat.{u} κ)
  let V := C.objPreimage G
  have : IsNoetherianObject (C.obj V) :=
    ⟨isNoetherianObject.prop_of_iso (C.objObjPreimageIso G).symm hG⟩
  have hC : JointlyReflectIsomorphisms fun _ : Unit ↦ C :=
    ⟨fun φ hφ ↦ have := hφ (); isIso_of_reflects_iso φ C⟩
  have := (ModuleCat.isNoetherianObject_iff_isNoetherian V).1 (hC.isNoetherianObject V)
  have : Finite V := Module.finite_of_finite κ
  have : Finite (V ⟶ M) := .of_injective (fun f v ↦ f v) fun _ _ h ↦
    ModuleCat.hom_ext (LinearMap.ext (congrFun h))
  exact .of_equiv (V ⟶ M) ((Functor.FullyFaithful.ofFullyFaithful C).homEquiv.trans
    ((C.objObjPreimageIso G).homCongr (.refl _)))

end

variable {F : Type u} [Field F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ] {T X Y : Scheme.{u}}

include hℓ

/-- The direct image of a constructible complex along a projective line is constructible. -/
theorem isConstructible_push_projectiveLine [IsNoetherian Y] [IsNoetherian T]
    (s : Y ⟶ Spec (.of F)) {f : T ⟶ Y} (L : ProjectiveLine f) {K : EtaleComplex κ T}
    (hK : IsConstructible K) : IsConstructible ((push κ f).obj K) := by
  obtain ⟨η, hη⟩ := exists_projectiveLine_duality hℓ s L K
  exact hK.of_injective (fun N ↦ (hη N).injective) isSeparating_isNoetherianObject
    isSeparating_isNoetherianObject

/-- Constructible complexes on a projective line have finitely many morphisms to the shifts of the
inverse image of a complex if this holds on the base. -/
theorem finiteHomFrom_pull_projectiveLine [IsNoetherian Y] [IsNoetherian T] (s : Y ⟶ Spec (.of F))
    {f : T ⟶ Y} (L : ProjectiveLine f) {N : EtaleComplex κ Y}
    (hN : finiteHomFrom IsConstructible N) :
    finiteHomFrom IsConstructible ((pull κ f).obj N) := fun K hK n ↦ by
  obtain ⟨η, hη⟩ := exists_projectiveLine_duality hℓ s L K
  have := hN _ (isConstructible_push_projectiveLine hℓ s L hK) (n - 2)
  exact .of_equiv ((push κ f).obj K ⟶ N⟦n - 2⟧) <| (Equiv.ofBijective _ (hη _)).trans <|
    (Iso.refl K).homCongr ((shiftFunctor _ (2 : ℤ)).mapIso (((pull κ f).commShiftIso (n - 2)).app N)
      ≪≫ (shiftFunctorAdd' _ (n - 2) 2 n (by lia)).symm.app _)

/-- If constructible complexes on an affine scheme have finitely many morphisms to the shifts of a
constant sheaf, then the same holds on the affine line over it. -/
theorem finiteHomFrom_constantSheaf_of_equiv {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [IsNoetherianRing B] (s : Spec (.of A) ⟶ Spec (.of F)) (e : B ≃+* A[X])
    {M : ModuleCat.{u} κ} (h : finiteHomFrom IsConstructible ((Plus.singleFunctor _ 0).obj
      ((constantSheaf (Spec (.of A)).smallEtaleTopology _).obj M))) :
    finiteHomFrom IsConstructible ((Plus.singleFunctor _ 0).obj
      ((constantSheaf (Spec (.of B)).smallEtaleTopology _).obj M)) := by
  obtain ⟨T, f, ⟨L⟩⟩ := exists_projectiveLine (Spec (.of A))
  have := L.isProper
  have := isNoetherian_of_finiteType f
  let ε : Spec (.of A[X]) ⟶ Spec (.of B) := Spec.map e.toCommRingCatIso.hom
  exact finiteHomFrom_of_pull ε ((finiteHomFrom_pull_constantSheaf_iff ε).2
    ((finiteHomFrom_pull_constantSheaf_iff (polynomialChart L)).1 (finiteHomFrom_pull _
      ((finiteHomFrom_pull_constantSheaf_iff f).1
        (finiteHomFrom_pull_projectiveLine hℓ s L h)))))

/-- Constructible complexes on an affine space have finitely many morphisms to the shifts of a
constant sheaf. -/
theorem finiteHomFrom_constantSheaf (d : ℕ) (M : ModuleCat.{u} κ) [Finite M] :
    finiteHomFrom IsConstructible ((Plus.singleFunctor _ 0).obj
      ((constantSheaf (Spec (.of (MvPolynomial (Fin d) F))).smallEtaleTopology _).obj M)) := by
  induction d with
  | zero =>
    let ε : Spec (.of F) ⟶ Spec (.of (MvPolynomial (Fin 0) F)) :=
      Spec.map (MvPolynomial.isEmptyAlgEquiv F (Fin 0)).toRingEquiv.toCommRingCatIso.hom
    have := injective_of_isSepClosed ((constantSheaf (Spec (.of F)).smallEtaleTopology _).obj M)
    exact finiteHomFrom_of_pull ε <| (finiteHomFrom_pull_constantSheaf_iff ε).2 <|
      Plus.finiteHomFrom_single_of_injective fun L hL n ↦ finite_hom_constantSheaf (hL.2 n) M
  | succ d ih =>
    exact finiteHomFrom_constantSheaf_of_equiv hℓ
      (Spec.map (CommRingCat.ofHom (algebraMap F (MvPolynomial (Fin d) F))))
      (MvPolynomial.finSuccEquiv F d).toRingEquiv ih

/-- There are finitely many morphisms between constructible complexes on an affine space. -/
theorem isConstructible_le_finiteHomFrom (d : ℕ) :
    IsConstructible (κ := κ) (X := Spec (.of (MvPolynomial (Fin d) F))) ≤
      finiteHomFrom IsConstructible :=
  have : Infinite F := IsAlgClosed.instInfinite
  isConstructible_le_of_projectiveLine (P := fun {X} _ ↦ finiteHomFrom (IsConstructible (X := X)))
    (fun _ u _ _ hK ↦ finiteHomFrom_pull u hK) (fun _ u _ _ _ _ hK ↦ finiteHomFrom_of_pull u hK)
    (fun x _ M _ ↦ (finiteHomFrom_pull_constantSheaf_iff x).1
      (finiteHomFrom_pull x (finiteHomFrom_constantSheaf hℓ _ M)))
    (fun s f L i _ _ j _ h hY K hK hU ↦ by
      have := L.isProper
      have := isNoetherian_of_finiteType f
      exact finiteHomFrom_of_push_of_pull h
        (hY _ (isConstructible_push_projectiveLine hℓ s L hK)) hU) d

/-- There are finitely many morphisms between constructible complexes on an affine scheme of finite
type. -/
theorem isConstructible_le_finiteHomFrom_of_isAffine [IsAffine X] (s : X ⟶ Spec (.of F))
    [LocallyOfFiniteType s] :
    IsConstructible (κ := κ) (X := X) ≤ finiteHomFrom IsConstructible := by
  obtain ⟨d, i, _⟩ := exists_isClosedImmersion_of_isAffine s
  intro K hK L hL n
  have := isConstructible_le_finiteHomFrom hℓ d _ (hK.push i) _ (hL.push i) n
  exact .of_equiv ((push κ i).obj L ⟶ ((push κ i).obj K)⟦n⟧)
    (((Iso.refl _).homCongr (((push κ i).commShiftIso n).symm.app K)).trans
      (Functor.FullyFaithful.ofFullyFaithful (push κ i)).homEquiv.symm)

end EtaleComplex

open EtaleComplex

variable {F : Type u} [Field F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0)
  {κ : Type u} [Field κ] [Finite κ] [Algebra (ZMod ℓ) κ]

variable {X : Scheme.{u}} [IsAffine X] (s : X ⟶ Spec (.of F)) [LocallyOfFiniteType s]

include hℓ s

/-- **Finiteness of morphisms**: there are finitely many morphisms from a constructible complex on
an affine scheme of finite type over an algebraically closed field to the shifts of another one. -/
theorem EtaleComplex.IsConstructible.finite_hom {K L : EtaleComplex κ X} (hK : IsConstructible K)
    (hL : IsConstructible L) (n : ℤ) : Finite (K ⟶ L⟦n⟧) :=
  isConstructible_le_finiteHomFrom_of_isAffine hℓ s L hL K hK n

/-- **Finiteness of extensions**: the groups of extensions of noetherian étale sheaves on an affine
scheme of finite type over an algebraically closed field are finite. -/
theorem finite_ext [HasExt (EtaleSheaf κ X)] (M N : EtaleSheaf κ X) [hM : IsNoetherianObject M]
    [hN : IsNoetherianObject N] (n : ℕ) : Finite (Abelian.Ext M N n) :=
  Plus.finite_ext ((isConstructible_single hM.prop 0).finite_hom hℓ s
    (isConstructible_single hN.prop 0)) n

end EtaleDuality
