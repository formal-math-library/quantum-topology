import Canon.Lemmas.ComplementaryLemmas.TrivialHiggsTorsor

/-!
# Tests for `HiggsTorsor`
-/

noncomputable section

namespace ComplementaryLemmas.HiggsTorsorTests

open CategoryTheory Limits AlgebraicGeometry Scheme MonoidalCategory

universe u

variable {X : Scheme.{u}} {H : X.HilbertPolynomialData} {A : Type u} [CommRing A]
  [HopfAlgebra H.baseField A]

attribute [local instance] modulesMonoidalCategory Abelian.hasFiniteBiproducts

/-- **The real example.** On a nonempty scheme every affine group has the trivial Higgs torsor: the
Higgs bundle of a representation `V` is the sum of `dim V` copies of the structure sheaf, with Higgs
field zero. -/
theorem exists_trivial [Nonempty X] (H : X.HilbertPolynomialData) (A : Type u) [CommRing A]
    [HopfAlgebra H.baseField A] : ∃ P : HiggsTorsor H A, ∀ V,
      (P.toFunctor.obj V).field = 0 ∧ Nonempty ((P.toFunctor.obj V).obj ≅
        (⨁ fun _ : Fin (Module.finrank H.baseField V.carrier) => 𝟙_ X.Modules : X.Modules)) :=
  ⟨TrivialHiggsTorsor.trivialTorsor H A, fun _ => ⟨rfl, ⟨Iso.refl _⟩⟩⟩

/-- **Scalars.** The functor of a Higgs torsor respects the multiplication of maps by numbers. On
the structure sheaf of a complex scheme this excludes the functor that conjugates all vector
spaces. -/
theorem map_smul (P : HiggsTorsor H A) {V W : AffineGroupScheme.Rep H.baseField A} (c : H.baseField)
    (f : V ⟶ W) : P.toFunctor.map (c • f) = c • P.toFunctor.map f :=
  P.toFunctor.map_smul c f

/-- **The trivial representation** has the structure sheaf with Higgs field zero as its bundle. -/
theorem unit_iso_and_field_eq_zero (P : HiggsTorsor H A) :
    Nonempty ((P.toFunctor.obj (𝟙_ _)).obj ≅ 𝟙_ X.Modules) ∧
      (P.toFunctor.obj (𝟙_ _)).field = 0 := by
  let e : 𝟙_ (HiggsSheafCategory H) ≅ P.toFunctor.obj (𝟙_ _) := Functor.Monoidal.εIso P.toFunctor
  have h : (P.toFunctor.obj (𝟙_ _)).field ≫ e.inv.hom ▷ cotangentSheaf H = e.inv.hom ≫ 0 :=
    e.inv.field_comp
  have : IsIso (e.inv.hom ▷ cotangentSheaf H) :=
    inferInstanceAs (IsIso (((HiggsSheafCategory.forget H).mapIso e).inv ▷ cotangentSheaf H))
  exact ⟨⟨((HiggsSheafCategory.forget H).mapIso e).symm⟩,
    (cancel_mono (e.inv.hom ▷ cotangentSheaf H)).1 ((h.trans comp_zero).trans zero_comp.symm)⟩

attribute [local instance] modulesSymmetricCategory modulesMonoidalPreadditive

/-- **Tensor products** of representations have the tensor products of the bundles, with Higgs field
`θ_V ⊗ 1 + 1 ⊗ θ_W`. -/
theorem exists_tensor_iso (P : HiggsTorsor H A) (V W : AffineGroupScheme.Rep H.baseField A) :
    ∃ e : (P.toFunctor.obj V).obj ⊗ (P.toFunctor.obj W).obj ≅ (P.toFunctor.obj (V ⊗ W)).obj,
      ((P.toFunctor.obj V).field ▷ (P.toFunctor.obj W).obj ≫ TwistedEndomorphism.past _ _ _ +
          (P.toFunctor.obj V).obj ◁ (P.toFunctor.obj W).field ≫ (α_ _ _ _).inv) ≫
        e.hom ▷ cotangentSheaf H = e.hom ≫ (P.toFunctor.obj (V ⊗ W)).field :=
  ⟨(HiggsSheafCategory.forget H).mapIso (Functor.Monoidal.μIso P.toFunctor V W),
    (Functor.Monoidal.μIso P.toFunctor V W).hom.field_comp⟩

/-- **Exclusion.** The empty scheme has no Higgs torsor: a torsor is faithful. -/
theorem isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (HiggsTorsor H A) := by
  refine ⟨fun P => ?_⟩
  have hE (E : X.Modules) : 𝟙 E = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext s
    have : Subsingleton Γ(X, U) := inferInstance
    exact (Module.subsingleton Γ(X, U) Γ(E, U)).elim _ _
  have h : (𝟙 (𝟙_ (AffineGroupScheme.Rep H.baseField A))) = 0 := by
    apply P.toFunctor.map_injective
    rw [CategoryTheory.Functor.map_id, Functor.map_zero]
    exact TwistedEndomorphism.hom_ext (hE _)
  exact one_ne_zero (α := H.baseField) (congrArg (fun f => f.hom (1 : H.baseField)) h)

end ComplementaryLemmas.HiggsTorsorTests

end
