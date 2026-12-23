import Canon.AlgebraicGeometry.Morphisms.FunctorOfPoints
import Canon.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Topology.Sheaves.Functors

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- For affine schemes, `Spec S → Spec R` is faithfully flat exactly when the ring map `R → S`
is faithfully flat, i.e. `S` is a faithfully flat `R`-module. -/
theorem faithfullyFlat_Spec_map_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    FaithfullyFlat (Spec.map φ) ↔ φ.hom.FaithfullyFlat := by
  rw [← flat_and_surjective_SpecMap_iff]
  exact ⟨fun h => ⟨h.toFlat, h.toSurjective⟩,
    fun h => { toFlat := h.1, toSurjective := h.2 }⟩

/-- The inclusion of one component `Spec ℤ → Spec (ℤ × ℤ) = Spec ℤ ⊔ Spec ℤ` (from the first
projection `ℤ × ℤ → ℤ`) is flat (an open immersion) but not faithfully flat: it misses the other
component. -/
theorem not_faithfullyFlat_Spec_map_fst :
    ¬ FaithfullyFlat (Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))) := by
  intro h
  have hinj :=
    ((flat_and_surjective_SpecMap_iff _).1 ⟨h.toFlat, h.toSurjective⟩).injective
  have h01 := @hinj ((0 : ℤ), (1 : ℤ)) ((0 : ℤ), (0 : ℤ)) (by simp)
  simp at h01

/-- The reduction `Spec 𝔽₂ = Spec (ℤ/4)/(2) → Spec ℤ/4` is surjective (a homeomorphism, since
`2` is nilpotent) but not faithfully flat: the ring map `ℤ/4 → ℤ/4/(2)` is not injective. -/
theorem surjective_and_not_faithfullyFlat_Spec_map_reduction :
    Surjective (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)})))) ∧
      ¬ FaithfullyFlat
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(2 : ZMod 4)})))) := by
  refine ⟨(surjective_iff _).2 ?_, fun h => ?_⟩
  · exact (PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical
      (Ideal.span_le.2 (Set.singleton_subset_iff.2 (mem_nilradical.2 ⟨2, by decide⟩)))).2
  · have hinj :=
      ((flat_and_surjective_SpecMap_iff _).1 ⟨h.toFlat, h.toSurjective⟩).injective
    have h20 := @hinj (2 : ZMod 4) 0 (by simp)
    exact absurd h20 (by decide)

/-- The fold map `Spec (ℤ × ℤ) ⟶ Spec ℤ`, induced by `algebraMap ℤ (ℤ × ℤ)`, is faithfully flat:
`ℤ × ℤ` is a nonzero free `ℤ`-module. It is two-to-one on points, so it is not injective and not
an isomorphism. -/
theorem faithfullyFlat_Spec_map_algebraMap_prod :
    FaithfullyFlat (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))) := by
  have hff : (algebraMap ℤ (ℤ × ℤ)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  obtain ⟨h₁, h₂⟩ := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))).2 hff
  exact { toFlat := h₁, toSurjective := h₂ }

/-- The fold map `Spec (ℤ × ℤ) ⟶ Spec ℤ` is faithfully flat: a non-identity, non-injective
faithfully flat morphism (a restatement of `faithfullyFlat_Spec_map_algebraMap_prod` under a
shorter name).
Catalogue: ht-def-faithfully-flat-morphism. -/
theorem faithfullyFlat_Spec_fold :
    FaithfullyFlat (Spec.map (CommRingCat.ofHom (algebraMap ℤ (ℤ × ℤ)))) :=
  faithfullyFlat_Spec_map_algebraMap_prod

open Opposite TopologicalSpace Limits

/-- Goerss's inverse image: `f⁻¹F` is the sheafification of the presheaf whose value on `U` is
the colimit of `F(V)` over the opens `V` with `U ⊆ f⁻¹V`, i.e. `f(U) ⊆ V`. Mathlib's
`TopCat.Sheaf.pullback` is the sheafification of the presheaf pull-back, and the presheaf
pull-back at `U` is that colimit over the costructured arrows `(Opens.map f).op.obj V ⟶ op U`.
Catalogue: ht-con-pullback-of-a-sheaf. -/
theorem sheaf_pullback_agreement {A : Type*} [Category.{u} A] {FA : A → A → Type*}
    {CA : A → Type u} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{u} A FA]
    [HasColimits A] [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
    [PreservesFilteredColimits (CategoryTheory.forget A)]
    [(CategoryTheory.forget A).ReflectsIsomorphisms]
    {T₁ T₂ : TopCat.{u}} (f : T₁ ⟶ T₂) (F : TopCat.Sheaf A T₂) (U : Opens T₁) :
    Nonempty ((TopCat.Sheaf.pullback A f).obj F ≅
        (presheafToSheaf (Opens.grothendieckTopology T₁) A).obj
          ((TopCat.Presheaf.pullback A f).obj F.obj)) ∧
      Nonempty (((TopCat.Presheaf.pullback A f).obj F.obj).obj (op U) ≅
        colimit (CostructuredArrow.proj (Opens.map f).op (op U) ⋙ F.obj)) :=
  ⟨⟨(TopCat.Sheaf.pullbackIso A f).app F⟩,
    ⟨(Opens.map f).op.leftKanExtensionObjIsoColimit F.obj (op U)⟩⟩

/-- Goerss's push-forward: for `f : X ⟶ Y` a morphism of schemes and `F` a sheaf on `X`,
`(f_*F)(U) = F(U ×_Y X)` for `U` open in `Y`, and the open subscheme `U ×_Y X` of `X` is
`f ⁻¹ᵁ U`. Mathlib's `TopCat.Sheaf.pushforward` has exactly these sections.
Catalogue: ht-con-pushforward-of-a-sheaf. -/
theorem sheaf_pushforward_obj_agreement {C : Type*} [Category C] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (F : TopCat.Sheaf C X.carrier) (U : Y.Opens) :
    ((TopCat.Sheaf.pushforward C f.base).obj F).obj.obj (op U) = F.obj.obj (op (f ⁻¹ᵁ U)) :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Goerss's affine morphism: `f : X ⟶ Y` is affine iff for every `Spec B ⟶ Y` the fibre
product `X ×_Y Spec B` is an affine scheme. Mathlib's `IsAffineHom` (preimages of affine opens
are affine) agrees with it. Catalogue: ht-def-affine-morphism-2. -/
theorem isAffineHom_iff_forall_isAffine_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsAffineHom f ↔ ∀ (B : CommRingCat.{u}) (g : Spec B ⟶ Y), IsAffine (pullback f g) := by
  refine ⟨fun _ B g => inferInstance, fun h => ?_⟩
  have : ∀ i, IsAffine (Y.affineOpenCover.openCover.X i) := fun i =>
    inferInstanceAs (IsAffine (Spec (Y.affineOpenCover.X i)))
  refine HasAffineProperty.of_openCover (P := @IsAffineHom) (Q := fun X _ _ _ ↦ IsAffine X)
    Y.affineOpenCover.openCover fun i => ?_
  exact h _ (Y.affineOpenCover.f i)

set_option backward.isDefEq.respectTransparency.types false in
/-- Goerss's closed embedding: `f : X ⟶ Y` is affine and, for every flat `Spec B ⟶ Y`, the ring
map `B ≅ Γ(Spec B, ⊤) → Γ(X ×_Y Spec B, ⊤)` is surjective. Mathlib's `IsClosedImmersion` agrees
with it. Catalogue: ht-def-closed-immersion-3. -/
theorem isClosedImmersion_iff_forall_flat_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsClosedImmersion f ↔ IsAffineHom f ∧ ∀ (B : CommRingCat.{u}) (g : Spec B ⟶ Y), Flat g →
      Function.Surjective ((Scheme.ΓSpecIso B).inv ≫ (pullback.snd f g).appTop) := by
  constructor
  · intro _
    refine ⟨inferInstance, fun B g _ => ?_⟩
    have h₂ := (IsClosedImmersion.isAffine_surjective_of_isAffine (pullback.snd f g)).2
    have h₁ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).inv).2
    exact h₂.comp h₁
  · rintro ⟨_, h⟩
    refine IsZariskiLocalAtTarget.of_openCover Y.affineOpenCover.openCover
      fun (i : Y.affineOpenCover.I₀) => ?_
    show IsClosedImmersion (pullback.snd f (Y.affineOpenCover.f i))
    have key := h (Y.affineOpenCover.X i) (Y.affineOpenCover.f i) inferInstance
    have hs : Function.Surjective (⇑(pullback.snd f (Y.affineOpenCover.f i)).appTop ∘
        ⇑(Scheme.ΓSpecIso (Y.affineOpenCover.X i)).inv) := key
    exact IsClosedImmersion.of_surjective_of_isAffine _ hs.of_comp

/-- Goerss's finitely presented morphism, on affine schemes: `Spec S ⟶ Spec R` is finitely
presented iff the ring of global sections `S` is a finitely presented `R`-algebra (a quotient of
`R[x₁, …, xₙ]` by a finitely generated ideal). For non-affine opens Goerss's literal wording
differs from the EGA notion (see the module docstring); this is the case where they agree.
Catalogue: ht-def-finitely-presented-morphism. -/
theorem ofFinitePresentation_Spec_map_iff_finitePresentation {R S : CommRingCat.{u}}
    (φ : R ⟶ S) : OfFinitePresentation (Spec.map φ) ↔ φ.hom.FinitePresentation :=
  ⟨fun h ↦ (LocallyOfFinitePresentation.SpecMap_iff φ).mp h.toLocallyOfFinitePresentation,
    fun hφ ↦
      { toLocallyOfFinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff φ).mpr hφ
        toQuasiCompact := inferInstance
        toQuasiSeparated := inferInstance }⟩

/-- Goerss's separated morphism: `f : X ⟶ Y` is separated iff the diagonal `X ⟶ X ×_Y X` is a
closed embedding. Catalogue: ht-def-separated-morphism. -/
theorem isSeparated_iff_diagonal_isClosedImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) :
    IsSeparated f ↔ IsClosedImmersion (pullback.diagonal f) :=
  ⟨fun h => h.isClosedImmersion_diagonal, fun h => ⟨h⟩⟩

end AlgebraicGeometry
