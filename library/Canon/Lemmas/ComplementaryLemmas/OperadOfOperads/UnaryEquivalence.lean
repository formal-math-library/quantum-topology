import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ComplementaryLemmas.InftyCat.RetractSegal
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.Fibrant
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.SmashFunctors
import Canon.Lemmas.ComplementaryLemmas.OperadOfOperads.UnaryOperations
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Canon.Lemmas.FurtherNotions.OverLink.NerveEquivalence

/-!
# The ∞-category of ∞-operads and the operations with one input

The operations with one input form a Kan fibration over the groupoid of smash product functors of
one variable, which is contractible, and the maps of ∞-operads are its fibre.  So the operations
deform to the maps, and the ∞-category of ∞-operads is equivalent to the coherent nerve of the
simplicial category of operations with one input.

## Main results

* `ComplementaryLemmas.UnaryEquivalence.isEquivalence_functor`: the equivalence.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open SSet.InfinityOperad SSet.InfinityOperad.Aux ComplementaryLemmas.UnaryOperations

noncomputable section

namespace ComplementaryLemmas.UnaryEquivalence

attribute [local instance 2000] Classical.decEq

/-! ### The groupoid of smash product functors of one variable is contractible -/

open FinPointed

/-- The morphisms of smash product functors of one variable to the identity. -/
def toUnit : 𝟭 (SmashProductFunctors PUnit) ⟶ (Functor.const _).obj SmashProductFunctors.unit where
  app F := (SmashFunctors.nonempty_unique_hom F _).some.default
  naturality _ _ _ := Subsingleton.elim _ _

/-- The vertex of the identity functor. -/
def unitVertex : (smashFunctorsNerve.{u} PUnit) _⦋0⦌ :=
  ULift.up (ComposableArrows.mk₀ SmashProductFunctors.unit)

/-- The contraction to the identity functor. -/
def contraction : smashFunctorsNerve.{u} PUnit ⊗ Δ[1] ⟶ smashFunctorsNerve.{u} PUnit where
  app _ := ↾fun st ↦ ULift.up
    ((SimplexCategory.toCat.map (stdSimplex.objEquiv st.2)).toFunctor.prod' st.1.down ⋙
      InfinityCat.transformationFunctor toUnit)
  naturality _ _ _ := rfl

/-- The contraction begins with the identity. -/
theorem ι₀_contraction : ι₀ ≫ contraction.{u} = 𝟙 _ := by
  ext n ⟨σ⟩
  exact ULift.ext _ _ (InfinityCat.prod'_comp_transformationFunctor_zero toUnit _ (fun _ ↦ rfl) σ)

/-- The contraction ends in the identity functor. -/
theorem ι₁_contraction : ι₁ ≫ contraction.{u} = const unitVertex := by
  ext n ⟨σ⟩
  refine ULift.ext _ _ ((InfinityCat.prod'_comp_transformationFunctor_one toUnit _
    (fun _ ↦ rfl) σ).trans ?_)
  exact Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

/-- The contraction fixes the identity functor. -/
theorem const_contraction (K : SSet.{u}) :
    const unitVertex ▷ Δ[1] ≫ contraction.{u} = (const unitVertex : K ⊗ Δ[1] ⟶ _) := by
  ext n ⟨x, t⟩
  have h (i : Fin 2) : (InfinityCat.transformationFunctor toUnit).obj
      (i, SmashProductFunctors.unit) = SmashProductFunctors.unit := by
    fin_cases i <;> rfl
  exact ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ ↦ h _) fun _ _ _ ↦ Subsingleton.elim _ _)

/-! ### Maps of ∞-operads as a fibre -/

variable (X Y : InfinityOperad.{u})

/-- The maps of ∞-operads lie over the identity functor. -/
theorem onMaps_comp_proj :
    onMaps X Y ≫ multimorphismSpace.proj (fun _ : PUnit ↦ X) Y = const unitVertex := by
  ext d σ
  exact congrArg ULift.up (congrArg MulSimplex.fn (MulSimplex.ofSimplex_toSimplex (mulSimplex
    (m := d.unop) σ)))

variable {X Y}

/-- A simplicial set as a product with one factor. -/
def toProduct (A : SSet.{u}) : A ⟶ ∏ᶜ fun _ : PUnit.{1} ↦ A :=
  Pi.lift fun _ ↦ 𝟙 A

/-- The factor of a product with one factor. -/
theorem π_app_toProduct {A : SSet.{u}} {k : SimplexCategoryᵒᵖ} (x : A.obj k) (i : PUnit.{1}) :
    (Pi.π (fun _ : PUnit.{1} ↦ A) i).app k ((toProduct A).app k x) = x :=
  congrArg (fun φ : A ⟶ A ↦ φ.app k x)
    (show toProduct A ≫ Pi.π (fun _ : PUnit.{1} ↦ A) i = 𝟙 A from Pi.lift_π _ _)

/-- A product with one factor is that factor. -/
theorem π_comp_toProduct (A : SSet.{u}) :
    Pi.π (fun _ : PUnit.{1} ↦ A) PUnit.unit ≫ toProduct A = 𝟙 _ :=
  Pi.hom_ext _ _ fun _ ↦ by
    rw [toProduct, Category.assoc, Pi.lift_π, Category.comp_id, Category.id_comp]

/-- An operation with one input over the identity functor is a map of ∞-operads. -/
theorem exists_mulSimplex_eq {m : SimplexCategory} (D : MulSimplex (fun _ : PUnit ↦ X) Y m)
    (hD : D.fn = (Functor.const _).obj SmashProductFunctors.unit) :
    ∃ σ : X.toPreoperad.tensor.obj (SSet.stdSimplex.obj m) ⟶ Y.toPreoperad, mulSimplex σ = D := by
  refine ⟨⟨⟨toProduct X.toSSet ▷ SSet.stdSimplex.obj m ≫ D.hom, fun e he ↦
    Or.inl (D.inert ((toProduct X.toSSet).app _ e.1) e.2 fun i ↦
      (congrArg (IsInertOver X.proj) (π_app_toProduct e.1 i)).mpr
        (isInertOver_of_mem_marked he.1))⟩, ?_⟩, MulSimplex.ext ?_ hD.symm⟩
  · ext k ⟨x, α⟩
    refine (D.comm_app ((toProduct X.toSSet).app _ x) α).trans (ULift.ext _ _ ?_)
    rw [hD]
    refine (congrArg (fun P ↦ (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv α)).toFunctor ⋙
      (Functor.const _).obj SmashProductFunctors.unit).prod' (Functor.pi' P)) ⋙ smashEvaluation)
        (funext fun i ↦ congrArg (fun y ↦ (X.proj.app k y).down) (π_app_toProduct x i))).trans ?_
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (Category.id_comp _).symm
  · change (Pi.π (fun _ : PUnit ↦ X.toSSet) PUnit.unit ▷ SSet.stdSimplex.obj m) ≫
      toProduct X.toSSet ▷ SSet.stdSimplex.obj m ≫ D.hom = D.hom
    rw [← Category.assoc, ← comp_whiskerRight, π_comp_toProduct]
    exact (congrArg (· ≫ D.hom) (id_whiskerRight _ _)).trans (Category.id_comp _)

/-! ### The deformation -/

variable (X Y)

/-- Different maps of ∞-operads are different operations. -/
instance mono_onMaps : Mono (onMaps X Y) :=
  have (d : SimplexCategoryᵒᵖ) : Mono ((onMaps X Y).app d) :=
    (mono_iff_injective _).2 (onMaps_app_injective d)
  NatTrans.mono_of_mono_app _

/-- A map factors through a monomorphism whose image contains its values. -/
theorem exists_comp_eq {A B K : SSet.{u}} (i : A ⟶ B) [Mono i] (f : K ⟶ B)
    (h : ∀ d k, ∃ a, i.app d a = f.app d k) : ∃ g : K ⟶ A, g ≫ i = f := by
  choose g hg using h
  have hi (d : SimplexCategoryᵒᵖ) : Function.Injective (i.app d) :=
    (mono_iff_injective _).1 inferInstance
  refine ⟨{ app d := ↾(g d), naturality d d' φ := ?_ }, ?_⟩
  · ext k
    refine hi d' ((hg _ _).trans ?_)
    exact (NatTrans.naturality_apply f φ k).trans ((congrArg _ (hg d k).symm).trans
      (NatTrans.naturality_apply i φ (g d k)).symm)
  · ext d k
    exact hg d k

/-- A map to the operations with one input over the identity functor is a map to the maps of
∞-operads. -/
theorem exists_comp_onMaps {K : SSet.{u}} (f : K ⟶ multimorphismSpace (fun _ : PUnit ↦ X) Y)
    (hf : f ≫ multimorphismSpace.proj (fun _ : PUnit ↦ X) Y = const unitVertex) :
    ∃ g : K ⟶ Preoperad.mapSpace X.toPreoperad Y.toPreoperad, g ≫ onMaps X Y = f :=
  exists_comp_eq _ f fun d k ↦ by
    obtain ⟨σ, hσ⟩ := exists_mulSimplex_eq (MulSimplex.ofSimplex (m := d.unop) (f.app d k))
      (congrArg ULift.down (congrArg (fun φ ↦ φ.app d k) hf))
    exact ⟨σ, (congrArg MulSimplex.toSimplex hσ).trans (MulSimplex.toSimplex_ofSimplex _)⟩

/-- The operations with one input deform to the maps of ∞-operads. -/
theorem exists_deformation :
    ∃ (ψ : (multimorphismSpace (fun _ : PUnit ↦ X) Y : SSet.{u}) ⟶
        Preoperad.mapSpace X.toPreoperad Y.toPreoperad)
      (K : (multimorphismSpace (fun _ : PUnit ↦ X) Y : SSet.{u}) ⊗ Δ[1] ⟶
        multimorphismSpace (fun _ : PUnit ↦ X) Y),
      onMaps X Y ≫ ψ = 𝟙 _ ∧ ι₀ ≫ K = 𝟙 _ ∧ ι₁ ≫ K = ψ ≫ onMaps X Y := by
  let p := multimorphismSpace.proj (fun _ : PUnit ↦ X) Y
  have h : (fst _ Δ[1] ≫ onMaps X Y) ≫ p = onMaps X Y ▷ Δ[1] ≫ p ▷ Δ[1] ≫ contraction := by
    rw [Category.assoc, onMaps_comp_proj, ← comp_whiskerRight_assoc, onMaps_comp_proj,
      const_contraction, comp_const]
  obtain ⟨L, hL, hL', hL₀⟩ := (Fibrant.leftFibrations_proj _ Y).exists_homotopy_lift (onMaps X Y) _
    _ (𝟙 _) h (by rw [Category.id_comp, ι₀_comp_assoc, ι₀_contraction, Category.comp_id])
      (by rw [Category.comp_id, ι₀_fst_assoc])
  obtain ⟨ψ, hψ⟩ := exists_comp_onMaps X Y (ι₁ ≫ L) (by
    rw [Category.assoc, hL, ι₁_comp_assoc, ι₁_contraction, comp_const])
  refine ⟨ψ, L, (cancel_mono (onMaps X Y)).1 ?_, hL₀, hψ.symm⟩
  rw [Category.assoc, hψ, Category.id_comp, ← ι₁_comp_assoc, hL', ι₁_fst_assoc]

/-- The maps of ∞-operads form a Kan complex. -/
theorem kanComplex_mapSpace : KanComplex (Preoperad.mapSpace X.toPreoperad Y.toPreoperad) := by
  obtain ⟨ψ, -, hψ, -⟩ := exists_deformation X Y
  exact InftyCat.kanComplex_of_retract ⟨onMaps X Y, ψ, hψ⟩
    (Fibrant.kanComplex_multimorphismSpace (fun _ : PUnit ↦ X) Y)

/-! ### The equivalence -/

open SimplicialCategory InfinityCat FurtherNotions.SimplicialOperad

/-- The mapping spaces of the simplicial category of ∞-operads are Kan complexes. -/
instance kanComplex_sHom (X Y : InfinityOperad.SimplicialCat.{u}) : KanComplex (sHom X Y) :=
  kanComplex_mapSpace _ _

/-- The spaces of operations with one input are Kan complexes. -/
instance kanComplex_sHom_underlying (X Y : Underlying simplicialColoredOperad.{u}) :
    KanComplex (sHom X Y) :=
  Fibrant.kanComplex_multimorphismSpace _ _

/-- **The ∞-category of ∞-operads is equivalent to that of the operations with one input.** -/
theorem isEquivalence_functor : IsEquivalence (CoherentNerve.mapOfEnriched functor.{u}) :=
  FurtherNotions.isEquivalence_mapOfEnriched _ (fun _ _ ↦ exists_deformation _ _)
    fun Y ↦ ⟨_, ⟨Iso.refl Y⟩⟩

end ComplementaryLemmas.UnaryEquivalence
