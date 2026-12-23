import Canon.AlgebraicTopology.SimplicialSpace.SmoothDCategory.Globular.NonSmoothModelClasses

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory

namespace NonSmoothModelClassesSanity

/-- The bisimplex `([a], [b])`. -/
def bi (a b : ℕ) : Multisimplex 2 := fun i => if i = 0 then ⦋a⦌ else ⦋b⦌

/-- The constant presheaf on `Γ × Δ^{×2}` at the discrete simplicial set on `K`. -/
def constPresheaf (K : Type) : GammaMultisimplicialPresheaf (Fin 2) :=
  (Functor.const _).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)

/-- The collapse of the two-point constant presheaf onto the one-point one. -/
def collapse : constPresheaf Bool ⟶ constPresheaf Unit :=
  (Functor.const _).map ((Functor.const SimplexCategoryᵒᵖ).map (TypeCat.ofHom fun _ => ()))

/-- Localising at more maps gives more local weak equivalences. -/
theorem localWeakEquivalences_mono {J : Type} [SmallCategory J]
    {S T : MorphismProperty (J ⥤ SSet.{0})} (h : S ≤ T) :
    SimplicialPresheaf.localWeakEquivalences S ≤ SimplicialPresheaf.localWeakEquivalences T :=
  fun _ _ _ hf Z hZ => hf Z ⟨hZ.1, fun _ _ s hs => hZ.2 s (h s hs)⟩

/-- The maps localised at are local weak equivalences. -/
theorem le_localWeakEquivalences {J : Type} [SmallCategory J]
    (S : MorphismProperty (J ⥤ SSet.{0})) : S ≤ SimplicialPresheaf.localWeakEquivalences S :=
  fun _ _ s hs _ hZ => hZ.2 s hs

/-- The weak equivalences of the uple bundle are the sibling `upleWeakEquivalences`. -/
theorem upleModelClasses_weakEquivalences (ι : Type) :
    (GammaMultisimplicialPresheaf.upleModelClasses ι).weakEquivalences =
      GammaMultisimplicialPresheaf.upleWeakEquivalences ι :=
  rfl

/-- The weak equivalences of the globular bundle are the sibling `globularWeakEquivalences`. -/
theorem globularModelClasses_weakEquivalences (d : ℕ) :
    (GammaMultisimplicialPresheaf.globularModelClasses d).weakEquivalences =
      GammaMultisimplicialPresheaf.globularWeakEquivalences d :=
  rfl

/-- Uple fibrations lift against the cofibrations that are uple weak equivalences. -/
theorem upleModelClasses_fibrations (ι : Type) :
    (GammaMultisimplicialPresheaf.upleModelClasses ι).fibrations =
      ((GammaMultisimplicialPresheaf.upleModelClasses ι).cofibrations ⊓
        (GammaMultisimplicialPresheaf.upleModelClasses ι).weakEquivalences).rlp :=
  rfl

/-- Globular fibrations lift against the cofibrations that are globular weak equivalences. -/
theorem globularModelClasses_fibrations (d : ℕ) :
    (GammaMultisimplicialPresheaf.globularModelClasses d).fibrations =
      ((GammaMultisimplicialPresheaf.globularModelClasses d).cofibrations ⊓
        (GammaMultisimplicialPresheaf.globularModelClasses d).weakEquivalences).rlp :=
  rfl

/-- Both structures have the same cofibrations, the injective ones. -/
theorem globular_cofibrations_eq_uple (d : ℕ) :
    (GammaMultisimplicialPresheaf.globularModelClasses d).cofibrations =
      (GammaMultisimplicialPresheaf.upleModelClasses (Fin d)).cofibrations :=
  rfl

/-- Identities are uple cofibrations (monomorphisms). -/
theorem uple_cofibration_id (ι : Type) (X : GammaMultisimplicialPresheaf ι) :
    (GammaMultisimplicialPresheaf.upleModelClasses ι).cofibrations (𝟙 X) := by
  show SimplicialPresheaf.injectiveCofibrations _ (𝟙 X)
  rw [SimplicialPresheaf.injectiveCofibrations, MorphismProperty.functorCategory_monomorphisms]
  exact (MorphismProperty.monomorphisms.iff _).2 inferInstance

/-- Test (`d = 2`): collapsing two points to one is not a cofibration (not a monomorphism). -/
theorem uple_not_cofibration_collapse :
    ¬ (GammaMultisimplicialPresheaf.upleModelClasses (Fin 2)).cofibrations collapse := by
  intro h
  have h1 : Mono (collapse.app (FinPointed.of 0, op fun _ => ⦋0⦌)) := h _
  rw [NatTrans.mono_iff_mono_app] at h1
  have h2 := (mono_iff_injective _).1 (h1 (op ⦋0⦌))
  exact Bool.noConfusion (h2 (a₁ := true) (a₂ := false) rfl)

/-- Test (`d = 2`): the collapse is not a globular cofibration either. -/
theorem globular_not_cofibration_collapse :
    ¬ (GammaMultisimplicialPresheaf.globularModelClasses 2).cofibrations collapse :=
  uple_not_cofibration_collapse

/-- Globular fibrations are uple fibrations (fewer fibrations after localising further). -/
theorem globular_fibrations_le_uple (d : ℕ) :
    (GammaMultisimplicialPresheaf.globularModelClasses d).fibrations ≤
      (GammaMultisimplicialPresheaf.upleModelClasses (Fin d)).fibrations :=
  fun _ _ _ hp _ _ i hi => hp i ⟨hi.1, localWeakEquivalences_mono le_sup_left i hi.2⟩

/-- Uple weak equivalences are globular weak equivalences. -/
theorem uple_weakEquivalences_le_globular (d : ℕ) :
    (GammaMultisimplicialPresheaf.upleModelClasses (Fin d)).weakEquivalences ≤
      (GammaMultisimplicialPresheaf.globularModelClasses d).weakEquivalences :=
  localWeakEquivalences_mono le_sup_left

/-- Test (`d = 2`): `Y_⟨1⟩ ⊠ ψ_{([0],[1])}`, which collapses the vertical `[1]`, is a globular
weak equivalence. -/
theorem globular_weakEquivalence_globularMap :
    (GammaMultisimplicialPresheaf.globularModelClasses 2).weakEquivalences
      ((Functor.prod' (Prod.fst FinPointed (Multisimplex 2)ᵒᵖ)
          (Prod.snd FinPointed (Multisimplex 2)ᵒᵖ)).whiskerLeft
        ((externalProductBifunctor FinPointed (Multisimplex 2)ᵒᵖ SSet.{0}).map
          (Prod.mkHom (𝟙 (discreteCorepr (FinPointed.of 1)))
            (Multisimplex.globularMap (bi 0 1))))) :=
  le_localWeakEquivalences _ _ (Or.inr (MorphismProperty.ofHoms.mk
    (⟨FinPointed.of 1, ⟨Arrow.mk (Multisimplex.globularMap (bi 0 1)),
        MorphismProperty.ofHoms.mk (bi 0 1)⟩⟩ :
      FinPointed × {f : Arrow ((Multisimplex 2)ᵒᵖ ⥤ SSet.{0}) //
        (MorphismProperty.ofHoms fun m : Multisimplex 2 => Multisimplex.globularMap m) f.hom})))

end NonSmoothModelClassesSanity

end CategoryTheory

