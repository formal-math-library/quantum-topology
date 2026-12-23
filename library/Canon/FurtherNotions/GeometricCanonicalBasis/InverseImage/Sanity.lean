import Canon.Lemmas.GeometricCanonicalBasis.ConstructibleComplex
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Stalk
import Canon.Lemmas.GeometricCanonicalBasis.SimpleExamples
import Canon.Lemmas.GeometricCanonicalBasis.TensorPullback
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange

/-!
# Tests for inverse images of complexes of `ℓ`-adic sheaves

The inverse image is left adjoint to the derived direct image, it is functorial in the morphism of
schemes and it is computed term by term. At a geometric point it is the colimit of the sections over
the neighbourhoods of this point, and along a weakly étale morphism it is the restriction. A complex
on a closed subscheme is the inverse image of its direct image, which is zero on the complement.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.InverseImageSanity

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated TopologicalSpace

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y Z : Scheme.{u}} (f : Y ⟶ X)

/-- The inverse image is the left adjoint of the derived direct image. -/
theorem nonempty_iso_pullback_iff (F : AdicComplex ℓ X ⥤ AdicComplex ℓ Y) :
    Nonempty (F ≅ AdicComplex.pullback ℓ f) ↔ Nonempty (F ⊣ AdicComplex.pushforward ℓ f) :=
  ⟨fun ⟨e⟩ ↦ ⟨(AdicComplex.pullbackPushforwardAdjunction ℓ f).ofNatIsoLeft e.symm⟩,
    fun ⟨h⟩ ↦ ⟨h.leftAdjointUniq (AdicComplex.pullbackPushforwardAdjunction ℓ f)⟩⟩

/-- The inverse image is the derived functor of the inverse image of sheaves. -/
theorem nonempty_pullback_iso_rightDerivedFunctorPlus :
    Nonempty (AdicComplex.pullback ℓ f ≅ (AdicSheaf.pullback ℓ f).rightDerivedFunctorPlus) :=
  ⟨AdicComplex.pullbackIso ℓ f⟩

/-- The inverse image along the identity is the identity. -/
theorem nonempty_pullback_id : Nonempty (AdicComplex.pullback ℓ (𝟙 X) ≅ 𝟭 (AdicComplex ℓ X)) :=
  ⟨AdicComplex.pullbackId ℓ⟩

/-- The inverse image along a composition is the composition of the inverse images. -/
theorem nonempty_pullback_comp (g : Z ⟶ Y) : Nonempty (AdicComplex.pullback ℓ (g ≫ f) ≅
    AdicComplex.pullback ℓ f ⋙ AdicComplex.pullback ℓ g) :=
  ⟨(AdicComplex.pullbackComp ℓ g f).symm⟩

/-- The inverse image of the constant sheaf is the constant sheaf. -/
theorem nonempty_pullback_constant :
    Nonempty ((AdicComplex.pullback ℓ f).obj (.constant ℓ X) ≅ .constant ℓ Y) :=
  ⟨AdicComplex.pullbackConstantIso ℓ f⟩

/-- The inverse image of a complex of sheaves consists of the inverse images of the terms. -/
theorem nonempty_pullback_Q {K : AdicComplex ℓ X} {P : CochainComplex (AdicSheaf ℓ X) ℤ}
    (e : DerivedCategory.Q.obj P ≅ K.obj) : Nonempty (((AdicComplex.pullback ℓ f).obj K).obj ≅
      DerivedCategory.Q.obj (((AdicSheaf.pullback ℓ f).mapHomologicalComplex (.up ℤ)).obj P)) :=
  ⟨(pullbackObjIso f e).symm⟩

/-- The inverse image of a shifted complex is the shifted inverse image. -/
theorem nonempty_pullback_shift (K : AdicComplex ℓ X) (n : ℤ) : Nonempty
    ((AdicComplex.pullback ℓ f).obj (K⟦n⟧) ≅ ((AdicComplex.pullback ℓ f).obj K)⟦n⟧) :=
  ⟨((AdicComplex.pullback ℓ f).commShiftIso n).app K⟩

/-- The inverse image of an exact triangle is an exact triangle. -/
theorem exists_distinguished_pullback {K L M : AdicComplex ℓ X} {a : K ⟶ L} {b : L ⟶ M}
    {c : M ⟶ K⟦(1 : ℤ)⟧} (h : Triangle.mk a b c ∈ distTriang (AdicComplex ℓ X)) :
    ∃ c', Triangle.mk ((AdicComplex.pullback ℓ f).map a) ((AdicComplex.pullback ℓ f).map b) c' ∈
      distTriang (AdicComplex ℓ Y) :=
  ⟨_, (AdicComplex.pullback ℓ f).map_distinguished _ h⟩

/-- The inverse image commutes with derived tensor products of complexes bounded above. -/
theorem isTensorProduct_pullback {K L M : AdicComplex ℓ X} (h : K.IsTensorProduct L M) (m n : ℤ)
    [K.obj.IsLE m] [L.obj.IsLE n] :
    ((AdicComplex.pullback ℓ f).obj K).IsTensorProduct ((AdicComplex.pullback ℓ f).obj L)
      ((AdicComplex.pullback ℓ f).obj M) :=
  h.pullback f m n

/-- Inverse images of constructible complexes are constructible. -/
theorem isConstructible_pullback {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    ((AdicComplex.pullback ℓ f).obj K).IsConstructible :=
  hK.pullback f

/-- Let `U` be a weakly étale neighbourhood of a geometric point `x`. A section over `U` of
a cohomology sheaf of a complex has a value in the cohomology of the inverse image at `x`. All
elements are such values, and the value of a section is zero if and only if the section is zero on
a smaller neighbourhood. -/
theorem exists_germ {k : Type u} [Field k] [IsAlgClosed k] (x : Spec (.of k) ⟶ X)
    (K : AdicComplex ℓ X) (n : ℤ) :
    ∃ germ : ∀ (U : X.ProEt) (u : Spec (.of k) ⟶ U.left), u ≫ U.hom = x →
        (((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.presheaf.obj (op U) ⟶
          ((DerivedCategory.Plus.homologyFunctor _ n).obj
            ((AdicComplex.pullback ℓ x).obj K)).val.presheaf.obj (op (Scheme.ProEt.mk (𝟙 _)))),
      (∀ (U V : X.ProEt) u v hu hv (g : V ⟶ U), v ≫ g.left = u →
        ((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.presheaf.map g.op ≫ germ V v hv =
          germ U u hu) ∧
      (∀ s, ∃ U u hu t, germ U u hu t = s) ∧
      ∀ U u hu t, germ U u hu t = 0 → ∃ (V : X.ProEt) (v : Spec (.of k) ⟶ V.left) (g : V ⟶ U),
        v ≫ g.left = u ∧
          ((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.presheaf.map g.op t = 0 := by
  obtain ⟨germ, h₁, h₂, h₃⟩ :=
    GeometricCanonicalBasis.exists_germ x ((DerivedCategory.Plus.homologyFunctor _ n).obj K)
  let e := (SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj
    (op (Scheme.ProEt.mk (𝟙 _)))).mapIso ((AdicComplex.pullbackHomologyIso ℓ x n).app K)
  refine ⟨fun U u hu ↦ germ U u hu ≫ e.inv, fun U V u v hu hv g h ↦ ?_, fun s ↦ ?_,
    fun U u hu t h ↦ h₃ U u hu t ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) (h₁ U V u v hu hv g h))
  · obtain ⟨U, u, hu, t, ht⟩ := h₂ (e.hom s)
    exact ⟨U, u, hu, t, (congrArg e.inv ht).trans (e.hom_inv_id_apply s)⟩
  · exact (map_eq_zero_iff e.inv.hom ((ConcreteCategory.bijective_of_isIso e.inv).1)).1 h

/-- The inverse image along a weakly étale morphism is the restriction. -/
theorem nonempty_sections_pullback [WeaklyEtale f] (K : AdicComplex ℓ X) (n : ℤ) (g : Z ⟶ Y)
    [WeaklyEtale g] :
    Nonempty (((DerivedCategory.Plus.homologyFunctor _ n).obj
        ((AdicComplex.pullback ℓ f).obj K)).val.presheaf.obj (op (Scheme.ProEt.mk g)) ≅
      ((DerivedCategory.Plus.homologyFunctor _ n).obj K).val.presheaf.obj
        (op (Scheme.ProEt.mk (g ≫ f)))) :=
  ⟨(SheafOfModules.toSheaf _ ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj
    (op (Scheme.ProEt.mk g))).mapIso ((AdicComplex.pullbackHomologyIso ℓ f n).app K ≪≫
      (restrictionIsoPullback ℓ f).symm.app _)⟩

/-- The derived direct image commutes with the inverse image along a weakly étale morphism. -/
theorem nonempty_pullback_pushforward_of_isPullback {Y' X' : Scheme.{u}} {g' : Y' ⟶ Y}
    {f' : Y' ⟶ X'} {g : X' ⟶ X} (h : IsPullback g' f' f g) [WeaklyEtale g] (K : AdicComplex ℓ Y) :
    Nonempty ((AdicComplex.pullback ℓ g).obj ((AdicComplex.pushforward ℓ f).obj K) ≅
      (AdicComplex.pushforward ℓ f').obj ((AdicComplex.pullback ℓ g').obj K)) :=
  have := AdicComplex.isIso_baseChange_of_weaklyEtale h K
  ⟨asIso ((AdicComplex.baseChange h.w).app K)⟩

section Closed

variable [NoetherianSpace X] (i : Z ⟶ X) [IsClosedImmersion i] (K : AdicComplex ℓ Z)

/-- A complex on a closed subscheme is the inverse image of its direct image. -/
theorem nonempty_pullback_pushforward :
    Nonempty ((AdicComplex.pullback ℓ i).obj ((AdicComplex.pushforward ℓ i).obj K) ≅ K) := by
  obtain ⟨U, hU, hi⟩ := exists_isCompl_of_isClosedImmersion i
  have := (isRecollement (ℓ := ℓ) hi).full
  have := (isRecollement (ℓ := ℓ) hi).faithful
  exact ⟨(asIso (AdicComplex.pullbackPushforwardAdjunction ℓ i).counit).app K⟩

/-- The direct image of a complex on a closed subscheme is zero outside of this subscheme. -/
theorem isZero_pullback_pushforward (h : Disjoint (Set.range f) (Set.range i)) :
    IsZero ((AdicComplex.pullback ℓ f).obj ((AdicComplex.pushforward ℓ i).obj K)) :=
  isZero_pullback_pushforward_of_disjoint i f h K

end Closed

end ComparisonTheorems.GeometricCanonicalBasis.InverseImageSanity
