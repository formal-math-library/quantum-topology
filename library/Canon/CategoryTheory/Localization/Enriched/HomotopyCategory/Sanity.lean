import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.ModelCategory.Sanity
import Canon.CategoryTheory.Enriched.Ordinary.Basic.Sanity
import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Canon.Lemmas.CategoryTheory.Localization.Enriched.DerivedTensor
import Canon.Lemmas.CategoryTheory.Localization.Enriched.GapChain
import Canon.Lemmas.CategoryTheory.Localization.Enriched.Isomorphisms
import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.End

/-!
# Tests of the homotopy category of an enriched category and of weighted homotopy limits

Composition in the homotopy category `hM` is unital and associative, and `M ⥤ hM` preserves it, for
every localization. For sets with the bijections inverted `hM` has the maps that `M` has.

Under the standing hypotheses for weighted homotopy limits and colimits the terms of the two-sided
bar and cobar constructions exist, and simplicial objects have a realization. Simplicial sets
satisfy the hypotheses over themselves, and a chain with a gap does not.
-/

namespace AdditionalLemmas.HomotopyLawsSanity

universe u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory MonoidalLeftAction HomotopicalAlgebra DerivedTensor

section Module

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction V M] (C : ClosedModule V M)

/-- Maps `v ⊙ x ⟶ y` correspond to maps `v ⟶ hom(x, y)`. -/
def transpose {v : V} {x y : M} : (v ⊙ₗ x ⟶ y) ≃ (v ⟶ C.homObj x y) :=
  C.twoVariableAdjunction.adj₂.homEquiv (X₁ := x) (X₂ := v) (X₃ := y)

/-- Back from `v ⟶ hom(x, y)` one goes by evaluation. -/
theorem transpose_symm_apply {v : V} {x y : M} (a : v ⟶ C.homObj x y) :
    (transpose C).symm a = a ⊵ₗ x ≫ C.ev x y :=
  (congrArg (transpose C).symm (Category.comp_id a)).symm.trans
    (C.twoVariableAdjunction.adj₂.homEquiv_symm_naturality_two (X₁ := x) a (𝟙 (C.homObj x y)))

/-- Composition followed by evaluation is evaluation twice. -/
theorem homComp_ev (x y z : M) : C.homComp x y z ⊵ₗ x ≫ C.ev x z =
    (αₗ _ _ x).hom ≫ C.homObj y z ⊴ₗ C.ev x y ≫ C.ev y z := by
  rw [← transpose_symm_apply]
  exact (transpose C).symm_apply_apply _

/-- The identity followed by evaluation is the unit isomorphism. -/
theorem homId_ev (x : M) : C.homId x ⊵ₗ x ≫ C.ev x x = (λₗ x).hom := by
  rw [← transpose_symm_apply]
  exact (transpose C).symm_apply_apply _

/-- The identity is a left unit of the composition of hom-objects. -/
theorem homId_comp (x y : M) :
    C.homId y ▷ C.homObj x y ≫ C.homComp x y y = (λ_ (C.homObj x y)).hom := by
  apply (transpose C).symm.injective
  rw [transpose_symm_apply, transpose_symm_apply, comp_actionHomLeft, Category.assoc, homComp_ev,
    whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← action_exchange_assoc, homId_ev, leftUnitor_actionHom, Category.assoc,
    actionUnitIso_hom_naturality]

/-- The identity is a right unit of the composition of hom-objects. -/
theorem comp_homId (x y : M) :
    C.homObj x y ◁ C.homId x ≫ C.homComp x x y = (ρ_ (C.homObj x y)).hom := by
  apply (transpose C).symm.injective
  rw [transpose_symm_apply, transpose_symm_apply, comp_actionHomLeft, Category.assoc, homComp_ev,
    whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← actionHomRight_comp_assoc, homId_ev, rightUnitor_actionHom, Category.assoc]

/-- The composition of hom-objects is associative. -/
theorem homComp_assoc (x y z t : M) :
    C.homComp y z t ▷ C.homObj x y ≫ C.homComp x y t =
      (α_ _ _ _).hom ≫ C.homObj z t ◁ C.homComp x y z ≫ C.homComp x z t := by
  apply (transpose C).symm.injective
  rw [transpose_symm_apply, transpose_symm_apply, comp_actionHomLeft, comp_actionHomLeft,
    comp_actionHomLeft, Category.assoc, Category.assoc, Category.assoc, homComp_ev, homComp_ev,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc,
    ← action_exchange_assoc, homComp_ev, ← actionHomRight_comp_assoc, homComp_ev,
    tensor_actionHomRight, actionHomRight_comp, actionHomRight_comp]
  simp

/-- The name of a composite is the composite of the names. -/
theorem transpose_comp {x y z : M} (f : x ⟶ y) (g : y ⟶ z) :
    (λ_ (𝟙_ V)).inv ≫ (transpose C ((λₗ y).hom ≫ g) ⊗ₘ transpose C ((λₗ x).hom ≫ f)) ≫
      C.homComp x y z = transpose C ((λₗ x).hom ≫ f ≫ g) := by
  have h {x y : M} (f : x ⟶ y) :
      transpose C ((λₗ x).hom ≫ f) ⊵ₗ x ≫ C.ev x y = (λₗ x).hom ≫ f := by
    rw [← transpose_symm_apply, Equiv.symm_apply_apply]
  apply (transpose C).symm.injective
  rw [Equiv.symm_apply_apply, transpose_symm_apply, tensorHom_def', Category.assoc,
    comp_actionHomLeft, comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc,
    Category.assoc, homComp_ev, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, h, ← actionHomRight_comp_assoc, h,
    ← actionUnitIso_hom_naturality_assoc, ← leftUnitor_actionHom_assoc,
    inv_hom_actionHomLeft_assoc, Category.assoc]

variable [SymmetricCategory V] [MonoidalClosed V] [HomotopicalCategory V]
  [ClosedSymmetricMonoidalHomotopicalCategory V] {Ho : Type u₃} [Category.{v₃} Ho] (L : V ⥤ Ho)
  [L.IsLocalization (weakEquivalences V)]

/-- The isomorphism `γ𝟙 ⊗ᴸ γ𝟙 ≅ γ𝟙` is the lax structure map followed by the unitor. -/
theorem derivedUnitIso_hom : (ClosedModule.derivedUnitIso L).hom =
    laxμ L (𝟙_ V) (𝟙_ V) ≫ L.map (λ_ _).hom := by
  have h {W : Ho} {X₀ X₁ X₂ X₃ X₄ : V} (A : W ⟶ L.obj X₀) (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
      (c : X₂ ⟶ X₄) (d : X₁ ⟶ X₃) (e : X₃ ⟶ X₄) (h : b ≫ c = d ≫ e) :
      A ≫ L.map ((a ≫ b) ≫ c) = (A ≫ L.map a ≫ L.map d) ≫ L.map e := by
    rw [Category.assoc a, h]
    simp
  exact h _ _ _ _ _ _ (leftUnitor_naturality _).symm

/-- Composition in `hM` is the product of two maps out of the unit, followed by the composition of
hom-objects. -/
theorem underlyingComp_eq {x y z : M} (f : L.obj (𝟙_ V) ⟶ L.obj (C.homObj x y))
    (g : L.obj (𝟙_ V) ⟶ L.obj (C.homObj y z)) :
    C.underlyingComp L f g = unitProd L g f ≫ L.map (C.homComp x y z) := by
  have : (ClosedModule.derivedUnitIso L).inv = inv (laxμ L (𝟙_ V) (𝟙_ V) ≫ L.map (λ_ _).hom) :=
    IsIso.eq_inv_of_hom_inv_id (by rw [← derivedUnitIso_hom, Iso.hom_inv_id])
  rw [ClosedModule.underlyingComp, this, unitProd, Category.assoc, Category.assoc, Category.assoc]
  rfl

/-- The laws hold for every closed module and every localization: `hM` is a category, and `M ⥤ hM`
is a functor. -/
theorem hasHomotopyLaws : C.HasHomotopyLaws L where
  id_comp f := by
    rw [underlyingComp_eq, ← Category.id_comp (L.map (C.homId _)), unitProd_comp_map_right,
      unitProd_id_right, Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, comp_homId]
    simp
  comp_id f := by
    rw [underlyingComp_eq, ← Category.id_comp (L.map (C.homId _)), unitProd_comp_map_left,
      unitProd_id_left, Category.assoc, Category.assoc, ← L.map_comp, ← L.map_comp, homId_comp]
    simp
  assoc f g h := by
    rw [underlyingComp_eq, underlyingComp_eq, underlyingComp_eq, underlyingComp_eq,
      unitProd_comp_map_left, unitProd_comp_map_right, Category.assoc, Category.assoc,
      ← L.map_comp, ← L.map_comp, homComp_assoc, ← unitProd_assoc L h g f]
    simp
  map_comp {x y z} f g := by
    rw [underlyingComp_eq]
    refine Eq.trans ?_ (congrArg (· ≫ L.map (C.homComp x y z)) (unitProd_map_map L _ _)).symm
    rw [← L.map_comp, Category.assoc]
    exact congrArg L.map (transpose_comp C f g).symm

end Module

section Sets

attribute [local instance] isoHomotopicalCategory isoClosedSymmetricMonoidalHomotopicalCategory
  isLocalization_id

/-- For sets with the bijections as weak equivalences the laws hold along the identity. -/
theorem hasHomotopyLaws_sets (C : ClosedModule Type Type) : C.HasHomotopyLaws (𝟭 Type) :=
  hasHomotopyLaws C _

/-- For sets with the bijections as weak equivalences `hM(x, y)` consists of the maps from `x` to
`y`. -/
theorem bijective_localizationMap (C : ClosedModule Type Type) (x y : Type) :
    Function.Bijective (C.localizationMap (𝟭 Type) : (x ⟶ y) → _) :=
  (((λₗ x).homFromEquiv (Z := y)).symm.trans (transpose C)).bijective

end Sets

end AdditionalLemmas.HomotopyLawsSanity

namespace AdditionalLemmas.WeightedHomotopyLimitSanity

universe w u₁ v₁ u₂ v₂ u

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite Limits HomotopicalAlgebra

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V] {M : Type u₂} [Category.{v₂} M] [ModelCategory M]
  [MonoidalLeftAction V M] {D : Type w} [SmallCategory D]

/-- The tensor product of `V` is a left Quillen bifunctor: it preserves colimits in each variable
and satisfies the pushout-product condition. -/
theorem isLeftQuillenBifunctor_tensor
    (h : WeightedHomotopyLimitHypotheses.{w, u₁, v₁, u₂, v₂, u} V M D) :
    CategoryTheory.Functor.IsLeftQuillenBifunctor (curriedTensor V) where
  preservesColimits_obj X := inferInstanceAs (PreservesColimits (tensorLeft X))
  preservesColimits_flip_obj X :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  leibniz := h.tensor_isLeftQuillen

/-- The `n`-th term `∐ G(dₙ) ⊙ F(d₀)` of the two-sided bar construction `B(G, D, F)`, over the
chains `d₀ ⟶ ⋯ ⟶ dₙ` of `D`, exists. -/
theorem hasCoproduct_bar (h : WeightedHomotopyLimitHypotheses.{w, u₁, v₁, u₂, v₂, u} V M D)
    (G : Dᵒᵖ ⥤ V) (F : D ⥤ M) (n : ℕ) :
    HasCoproduct fun σ : ComposableArrows D n => G.obj (op σ.right) ⊙ₗ F.obj σ.left :=
  have := h.hasColimits
  inferInstance

/-- The `n`-th term `∏ {H(d₀), F(dₙ)}` of the two-sided cobar construction `C(H, D, F)`, over the
chains `d₀ ⟶ ⋯ ⟶ dₙ` of `D`, exists. -/
theorem hasProduct_cobar (h : WeightedHomotopyLimitHypotheses.{w, u₁, v₁, u₂, v₂, u} V M D)
    (H : D ⥤ V) (F : D ⥤ M) (n : ℕ) :
    HasProduct fun σ : ComposableArrows D n =>
      (h.closedModule.cotensor.obj (op (H.obj σ.left))).obj (F.obj σ.right) :=
  have := h.hasLimits
  inferInstance

/-- A simplicial object `X` of `M` has a realization, the coend of `|Δⁿ| ⊙ Xₙ`. -/
theorem hasCoend_realization (h : WeightedHomotopyLimitHypotheses.{w, u₁, v₁, u₂, v₂, u} V M D)
    (X : SimplicialObject M) :
    HasCoend (X ⋙ (curriedAction V M).flip ⋙ (Functor.whiskeringLeft SimplexCategory V M).obj
      (SSet.stdSimplex ⋙ h.realization)) :=
  have := h.hasColimits
  have : HasColimitsOfSize.{0, 0} M := hasColimitsOfSizeShrink.{0, 0, w, w} M
  inferInstance

/-- The hom-objects of the free `V`-category on `D` are cofibrant. -/
theorem isCofibrant_hom (h : WeightedHomotopyLimitHypotheses.{w, u₁, v₁, u₂, v₂, u} V M D)
    (d d' : D) :
    have := h.hasColimits_base
    IsCofibrant (∐ fun _ : d ⟶ d' => 𝟙_ V) := by
  have := h.hasColimits_base
  have := h.isCofibrant_unit
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro A B p hp
  rw [mem_trivialFibrations_iff] at hp
  obtain ⟨_, _⟩ := hp
  refine ⟨fun {f g} sq => ⟨⟨?_⟩⟩⟩
  have sq' (i : d ⟶ d') : CommSq (initial.to A) (initial.to (𝟙_ V)) p
      (Sigma.ι (fun _ : d ⟶ d' => 𝟙_ V) i ≫ g) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact
    { l := Sigma.desc fun i => (sq' i).lift
      fac_left := initialIsInitial.hom_ext _ _
      fac_right := Sigma.hom_ext _ _ fun i => by simp }

/-- Simplicial sets satisfy the hypotheses over themselves, for every small `D`, with the identity
as realization, as soon as the monomorphisms, the Kan fibrations and the weak homotopy equivalences
form a model structure. -/
theorem nonempty_simplicialSets (Q : ModelCategory SSet.{u})
    (hcof : cofibrations SSet.{u} = MorphismProperty.monomorphisms SSet.{u})
    (hfib : fibrations SSet.{u} = SSet.modelCategoryQuillen.J.rlp)
    (hweq : weakEquivalences SSet.{u} = SSet.weakHomotopyEquivalences)
    (D : Type u) [SmallCategory D] :
    Nonempty (WeightedHomotopyLimitHypotheses.{u, u + 1, u, u + 1, u, u} SSet.{u} SSet.{u} D) := by
  have hcof' {X Y : SSet.{u}} (f : X ⟶ Y) : Cofibration f ↔ Mono f := by
    rw [cofibration_iff, hcof, MorphismProperty.monomorphisms.iff]
  have hcofibrant (X : SSet.{u}) : IsCofibrant X := (hcof' _).2 inferInstance
  have htriv : trivialCofibrations SSet.{u} = SSet.anodyneExtensions := by
    rw [← fibrations_llp, hfib, SSet.anodyneExtensions_eq_llp_rlp]
  have hweak {X Y : SSet.{u}} (f : X ⟶ Y) (hf : Cofibration f) :
      WeakEquivalence f ↔ SSet.anodyneExtensions f := by
    rw [← htriv, mem_trivialCofibrations_iff, and_iff_right hf]
  have : MonoidalModelCategory SSet.{u} := by
    refine ⟨fun X₁ Y₁ X₂ Y₂ f₁ f₂ h₁ h₂ => ?_⟩
    have := (hcof' f₁).1 h₁
    have := (hcof' f₂).1 h₂
    let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) f₁ f₂
    have hι : Cofibration sq.ι :=
      (hcof' _).2 (FoundationalLemmas.Joyal.mono_pushoutProduct f₁ f₂)
    refine ⟨hι, fun h => (hweak _ hι).2 (h.elim (fun h => ?_) fun h => ?_)⟩
    · exact SSet.anodyneExtensions_pushoutObjObjι' sq ((hweak f₁ h₁).1 h)
    · exact SSet.anodyneExtensions_pushoutObjObjι sq ((hweak f₂ h₂).1 h)
  have : SymmetricMonoidalModelCategory SSet.{u} :=
    SymmetricMonoidalBasicSanity.symmetricMonoidalModelCategory_of_isCofibrant_unit
  obtain ⟨R, η, hR, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
  have hunit {P X : SSet.{u}} (q : P ⟶ 𝟙_ SSet.{u}) (hq : WeakEquivalence q) :
      WeakEquivalence (q ▷ X ≫ (λ_ X).hom) :=
    have := hcofibrant P
    have := hcofibrant X
    SymmetricMonoidalBasicSanity.unit_axiom_unitor q X
  exact ⟨{
    hasLimits_base := inferInstance
    hasColimits_base := inferInstance
    hasLimits := inferInstance
    hasColimits := inferInstance
    realization := 𝟭 _
    sing := 𝟭 _
    adj := Adjunction.id
    monoidal := inferInstance
    cofibration_map := fun f => (hcof' f).2
    weakEquivalence_map := fun f _ hf => by
      rw [weakEquivalence_iff, hweq]
      exact hf
    tensor_isLeftQuillen := MonoidalModelCategory.isLeftQuillenBifunctor_tensor
    unit_tensor := fun q _ hq _ => hunit q hq
    unit_tensor_right := fun {P X} q _ hq _ => by
      have := hcofibrant P
      have := hcofibrant X
      have := SymmetricMonoidalBasicSanity.unit_axiom_right q X
      infer_instance
    closedModule := (EnrichedOrdinaryBasicSanity.self_closedModule SSet.{u}).some
    action_isLeftQuillen := MonoidalModelCategory.isLeftQuillenBifunctor_tensor
    unit_action := fun q _ hq _ => hunit q hq
    cofibrantDiagram := 𝟭 _
    cofibrantDiagramπ := 𝟙 _
    cofibrantDiagram_spec := fun F d =>
      ⟨hcofibrant _, inferInstanceAs (WeakEquivalence (𝟙 (F.obj d)))⟩
    fibrantDiagram := (Functor.whiskeringRight D _ _).obj R
    fibrantDiagramι :=
      { app := fun F =>
          { app := fun d => η.app (F.obj d)
            naturality := fun _ _ f => η.naturality (F.map f) }
        naturality := fun _ _ α => NatTrans.ext (funext fun d => η.naturality (α.app d)) }
    fibrantDiagram_spec := fun F d => ⟨by
        rw [isFibrant_iff, fibration_iff, hfib]
        exact (hR (F.obj d)).mem, ⟨(htriv.ge _ (hη (F.obj d))).2⟩⟩
    cofibrantWeight := 𝟭 _
    cofibrantWeightπ := 𝟙 _
    cofibrantWeight_spec := fun G d =>
      ⟨hcofibrant _, inferInstanceAs (WeakEquivalence (𝟙 (G.obj d)))⟩
    isCofibrant_unit := hcofibrant _ }⟩

/-- The chain of order type `ω + ω*` with a gap in the middle does not satisfy the hypotheses over
itself, for countably many objects: they have no coproduct in it. -/
theorem isEmpty_gapChain : IsEmpty
    (WeightedHomotopyLimitHypotheses.{0, 0, 0, 0, 0, 0} GapChain GapChain (Discrete ℕ)) :=
  ⟨fun h => have := h.hasColimits; GapChain.not_hasCoproduct_low inferInstance⟩

end AdditionalLemmas.WeightedHomotopyLimitSanity
