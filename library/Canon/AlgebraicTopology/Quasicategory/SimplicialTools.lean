import Canon.AlgebraicTopology.Quasicategory.Calculus.Excisive
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Tools for simplicial objects and fibrations

The file defines the translation of simplicial and augmented simplicial objects of an ∞-category,
flat fibrations, adjoints relative to a base, and pushforwards of simplicial sets.  From a
pushforward it builds the diagrams on finite pointed sets that take products to products.  At the
end stands the comparison of the nerve of a partial order with the singular simplices of the order.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Topology Bicategory

namespace AugmentedSimplexCategory

/-- The functor that adds to a finite linear order, which may be empty, a new element below all
others. -/
abbrev shift : AugmentedSimplexCategory ⥤ AugmentedSimplexCategory :=
  tensorLeft (WithInitial.of ⦋0⦌)

/-- The inclusion of a finite linear order into the one with the new element, as a natural
transformation. -/
def shiftIncl : 𝟭 AugmentedSimplexCategory ⟶ shift where
  app J := inr (WithInitial.of ⦋0⦌) J
  naturality _ _ f := (inr_comp_tensorHom (𝟙 _) f).symm

/-- The linear order `shift J`, which is not empty, as an object of the simplex category. -/
def shiftObj (J : AugmentedSimplexCategory) : SimplexCategory :=
  match shift.obj J with
  | .of x => x
  | .star => ⦋0⦌

/-- The functor `shift` with values in the simplex category. -/
noncomputable def shiftSimplex : AugmentedSimplexCategory ⥤ SimplexCategory where
  obj := shiftObj
  map {J K} f := WithInitial.incl.preimage
    (eqToHom (by cases J <;> rfl : WithInitial.incl.obj (shiftObj J) = shift.obj J) ≫
      shift.map f ≫
        eqToHom (by cases K <;> rfl : WithInitial.incl.obj (shiftObj K) = shift.obj K).symm)
  map_id _ := WithInitial.incl.map_injective (by simp only [Functor.map_preimage,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl])
  map_comp _ _ := WithInitial.incl.map_injective (by simp only [Functor.map_preimage,
    CategoryTheory.Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp])

end AugmentedSimplexCategory

namespace SSet

/-- The nerve of the opposite of the augmented simplex category. -/
abbrev augmentedDeltaOpNerve : SSet.{u} := uliftFunctor.obj (nerve AugmentedSimplexCategoryᵒᵖ)

/-- The translation of augmented simplicial objects of `C`: precomposition with the opposite of
`AugmentedSimplexCategory.shift`. -/
noncomputable def translation (C : SSet.{u}) :
    (ihom augmentedDeltaOpNerve.{u}).obj C ⟶ (ihom augmentedDeltaOpNerve.{u}).obj C :=
  (pre (uliftFunctor.map (nerveMap AugmentedSimplexCategory.shift.op))).app C

/-- The translation of simplicial objects of `C`, with its augmentation: precomposition with the
opposite of `AugmentedSimplexCategory.shiftSimplex`. -/
noncomputable def simplicialTranslation (C : SSet.{u}) :
    (ihom deltaOpNerve.{u}).obj C ⟶ (ihom augmentedDeltaOpNerve.{u}).obj C :=
  (pre (uliftFunctor.map (nerveMap AugmentedSimplexCategory.shiftSimplex.op))).app C

/-- The natural transformation from the opposite of `AugmentedSimplexCategory.shift` to the
identity, as a map of nerves from the product with the 1-simplex. -/
def shiftHomotopy : Δ[1] ⊗ augmentedDeltaOpNerve.{u} ⟶ augmentedDeltaOpNerve.{u} where
  app _ := ↾fun x ↦ ULift.up
    (((stdSimplex.objEquiv x.1).toOrderHom.monotone.functor.prod' x.2.down) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ (NatTrans.op AugmentedSimplexCategory.shiftIncl)))
  naturality _ _ _ := rfl

/-- The natural transformation from the translation of augmented simplicial objects to the identity,
as a map from the product with the 1-simplex. -/
noncomputable def translationEdge (C : SSet.{u}) :
    Δ[1] ⊗ (ihom augmentedDeltaOpNerve.{u}).obj C ⟶ (ihom augmentedDeltaOpNerve.{u}).obj C :=
  curry (lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _) ≫
    shiftHomotopy ▷ _ ≫ (ihom.ev _).app C)

/-- The maps of simplicial sets with the right lifting property against the monomorphisms that are
categorical equivalences. -/
def categoricalFibrations : MorphismProperty SSet.{u} :=
  (MorphismProperty.monomorphisms SSet.{u} ⊓ fun _ _ f => IsWeakCategoricalEquivalence f).rlp

/-- The map `p` is flat over the 2-simplex `σ`: in the pullback of `p` along `σ` the part over the
inner horn includes by a categorical equivalence. -/
def IsFlatOver {X S : SSet.{u}} (p : X ⟶ S) (σ : Δ[2] ⟶ S) : Prop :=
  IsWeakCategoricalEquivalence (pullback.fst (pullback.snd p σ) Λ[2, 1].ι)

/-- An inner fibration that is flat over every 2-simplex of the base. -/
def IsFlatInnerFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  innerFibrations p ∧ ∀ σ : Δ[2] ⟶ S, IsFlatOver p σ

/-- A categorical fibration that is also a flat inner fibration. -/
def IsFlatCategoricalFibration {X S : SSet.{u}} (p : X ⟶ S) : Prop :=
  categoricalFibrations p ∧ IsFlatInnerFibration p

/-- A right adjoint of `F` relative to `E`: it commutes with the maps to `E`, and `p` takes the
counit to an identity. -/
structure RelativeRightAdjoint {C D E : QCat.{u}} (q : C ⟶ E) (p : D ⟶ E) (F : C ⟶ D)
    (_hF : F ≫ p = q) where
  /-- The right adjoint. -/
  right : D ⟶ C
  /-- The adjunction. -/
  adj : Bicategory.Adjunction F right
  right_comp : right ≫ q = p
  counit_whiskerRight : ∀ h : (right ≫ F) ≫ p = 𝟙 D ≫ p, adj.counit ▷ p = eqToHom h

/-- A pushforward of `φ` along `π`: a simplicial set over `Z` such that the maps to it over `Z` from
`f : K ⟶ Z` correspond, naturally in `K`, to the maps to `X` over `Y` from the pullback of `π` along
`f`. -/
structure Pushforward {X Y Z : SSet.{u}} (φ : X ⟶ Y) (π : Y ⟶ Z) where
  /-- The simplicial set. -/
  obj : SSet.{u}
  /-- Its map to `Z`. -/
  proj : obj ⟶ Z
  /-- The correspondence of maps. -/
  homEquiv (K : SSet.{u}) (f : K ⟶ Z) :
    {g : K ⟶ obj // g ≫ proj = f} ≃ {s : pullback f π ⟶ X // s ≫ φ = pullback.snd f π}
  homEquiv_naturality {K' K : SSet.{u}} (h : K' ⟶ K) (f : K ⟶ Z)
      (g : {g : K ⟶ obj // g ≫ proj = f}) :
    (homEquiv K' (h ≫ f) ⟨h ≫ g.1, by rw [Category.assoc, g.2]⟩).1 =
      pullback.map _ _ _ _ h (𝟙 Y) (𝟙 Z) (by simp only [Category.comp_id])
        (by simp only [Category.id_comp, Category.comp_id]) ≫ (homEquiv K f g).1

end SSet

namespace CategoryTheory

/-- A finite set with a subset. A morphism is a map of the sets with a base point added such that
the preimage of the second subset lies in the first. -/
structure GammaTimes : Type where
  /-- The number of elements. -/
  n : ℕ
  /-- The subset. -/
  S : Set (Fin n)

instance : Category GammaTimes where
  Hom a b := {f : FinPointed.of a.n ⟶ FinPointed.of b.n //
    ∀ i j, f.hom.toFun (some i) = some j → j ∈ b.S → i ∈ a.S}
  id a := ⟨𝟙 _, fun _ _ h hj => Option.some_injective _ h ▸ hj⟩
  comp f g := ⟨f.1 ≫ g.1, fun i k h hk => by
    change g.1.hom.toFun (f.1.hom.toFun (some i)) = some k at h
    cases hf : f.1.hom.toFun (some i) with
    | none => rw [hf] at h; exact absurd (h.symm.trans g.1.hom.map_point) (Option.some_ne_none k)
    | some j => rw [hf] at h; exact f.2 i j hf (g.2 j k h hk)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- The functor that forgets the subsets. -/
def GammaTimes.forget : GammaTimes ⥤ FinPointed where
  obj a := FinPointed.of a.n
  map f := f.1

/-- The subsets of a set of `n` elements in the reverse order of inclusion, with the morphisms over
the identity. -/
def GammaTimes.fibre (n : ℕ) : (ULift.{u} (Finset (Fin n)))ᵒᵈ ⥤ GammaTimes where
  obj U := ⟨n, ↑(OrderDual.ofDual U).down⟩
  map h := ⟨𝟙 _, fun _ _ hij hj => (Option.some_injective _ hij) ▸ h.le hj⟩

end CategoryTheory

namespace SSet

/-- The pushforwards of the projection from `C × GammaTimes` to `GammaTimes` along the functor
`GammaTimes.forget`, on nerves. -/
abbrev CartesianStructureTilde (C : SSet.{u}) : Type (u + 1) :=
  Pushforward (snd C (uliftFunctor.obj (nerve GammaTimes)))
    (uliftFunctor.map (nerveMap GammaTimes.forget))

/-- The functor `GammaTimes.fibre n` on nerves. -/
def gammaTimesFibreNerve (n : ℕ) :
    nerve (ULift.{u} (Finset (Fin n)))ᵒᵈ ⟶ uliftFunctor.obj.{0, u} (nerve GammaTimes) where
  app _ := ↾fun x ↦ ULift.up ((GammaTimes.fibre n).mapComposableArrows _ |>.obj x)
  naturality _ _ _ := rfl

/-- The part of the pushforward `P` spanned by the vertices whose diagram on the subsets of a finite
set takes every subset to the product of the values at its elements. -/
noncomputable def cartesianStructure {C : SSet.{u}} (P : CartesianStructureTilde C) :
    P.obj.Subcomplex :=
  fullSubcomplex _ fun x ↦ ∀ (n : ℕ)
    (w : stdSimplex.isTerminalObj₀.from _ ≫ yonedaEquiv.symm x ≫ P.proj =
      gammaTimesFibreNerve n ≫ uliftFunctor.map (nerveMap GammaTimes.forget))
    (S : Finset (Fin n)),
    IsLimitOver (pullback.lift _ _ w ≫
        (P.homEquiv Δ[0] (yonedaEquiv.symm x ≫ P.proj) ⟨yonedaEquiv.symm x, rfl⟩).1 ≫ fst _ _)
      {U | ∃ j ∈ S, OrderDual.ofDual U = ⟨{j}⟩} (OrderDual.toDual ⟨S⟩)
      fun a ⟨j, hj, h⟩ ↦ by
        change OrderDual.ofDual a ≤ ⟨S⟩
        rw [h]
        exact Finset.singleton_subset_iff.2 hj

/-- The diagrams in `C₁ ⊗ C₂` that are a diagram of `R₁` or `R₂` in one factor and constant in the
other. -/
def diagramBoxtimes {C₁ C₂ : SSet.{u}} (R₁ : Set (Σ K : SSet.{u}, rightCone K ⟶ C₁))
    (R₂ : Set (Σ K : SSet.{u}, rightCone K ⟶ C₂)) : Set (Σ K : SSet.{u}, rightCone K ⟶ C₁ ⊗ C₂) :=
  {r | ∃ p ∈ R₁, ∃ c : C₂ _⦋0⦌, r = ⟨p.1, lift p.2 (const c)⟩} ∪
    {r | ∃ q ∈ R₂, ∃ c : C₁ _⦋0⦌, r = ⟨q.1, lift (const c) q.2⟩}

/-- The diagrams in the product of the `C i` that are a diagram of `R i` in one factor and constant
in the others. -/
def diagramBoxtimesPi {ι : Type u} [DecidableEq ι] (C : ι → SSet.{u})
    (R : ∀ i, Set (Σ K : SSet.{u}, rightCone K ⟶ C i)) :
    Set (Σ K : SSet.{u}, rightCone K ⟶ ∏ᶜ C) :=
  {r | ∃ i, ∃ p ∈ R i, ∃ c : ∀ j, C j _⦋0⦌,
    r = ⟨p.1, Pi.lift (Function.update (fun j => const (c j)) i p.2)⟩}

/-- The last vertex at which the barycentric coordinate of `t` is not zero. -/
noncomputable def _root_.stdSimplex.lastSupport {n : ℕ} (t : _root_.stdSimplex ℝ (Fin (n + 1))) :
    Fin (n + 1) :=
  (Finset.univ.filter fun i => t i ≠ 0).max' (by
    by_contra h
    have h0 : ∀ i, t i = 0 := fun i => by_contra fun hi =>
      h ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    have h1 := _root_.stdSimplex.sum_eq_one t
    simp only [h0, Finset.sum_const_zero, zero_ne_one] at h1)

/-- The map from the nerve of a partial order to the singular simplices of the order, with the upper
sets as open sets: the simplex of a chain takes a point to the last element of the chain at which
its coordinate is not zero. -/
noncomputable def nerveToSing (A : Type) [PartialOrder A] :
    nerve A ⟶ TopCat.toSSet.obj (TopCat.of (WithUpperSet A)) where
  app n := ↾fun a => ULift.up (TopCat.ofHom ⟨fun t =>
      WithUpperSet.toUpperSet (a.obj (stdSimplex.lastSupport (t.down : _root_.stdSimplex ℝ _))), by
    refine continuous_def.2 fun U hU => isOpen_iff_forall_mem_open.2 fun t ht => ?_
    rw [IsUpperSet.isOpen_iff_isUpperSet] at hU
    have hle : ∀ t' : SimplexCategory.toTop.obj n.unop, (Subtype.val (p := (· ∈ _root_.stdSimplex ℝ
        (Fin (n.unop.len + 1)))) t'.down) (stdSimplex.lastSupport t.down) ≠ 0 →
        stdSimplex.lastSupport t.down ≤ stdSimplex.lastSupport t'.down := fun t' ht' =>
      Finset.le_max' (Finset.univ.filter fun i => (Subtype.val (p := (· ∈ _root_.stdSimplex ℝ
        (Fin (n.unop.len + 1)))) t'.down) i ≠ 0) _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩)
    refine ⟨{t' | (Subtype.val (p := (· ∈ _root_.stdSimplex ℝ (Fin (n.unop.len + 1)))) t'.down)
      (stdSimplex.lastSupport t.down) ≠ 0}, fun t' ht' =>
        hU (WithUpperSet.toUpperSet_le_iff.2 (a.monotone (hle t' ht'))) ht,
      isOpen_ne_fun (((continuous_apply (stdSimplex.lastSupport t.down)).comp
        (continuous_subtype_val (p := (· ∈ _root_.stdSimplex ℝ (Fin (n.unop.len + 1)))))).comp
          continuous_uliftDown)
        continuous_const, (Finset.mem_filter.1 (Finset.max'_mem (Finset.univ.filter fun i =>
          (Subtype.val (p := (· ∈ _root_.stdSimplex ℝ (Fin (n.unop.len + 1)))) t.down) i ≠ 0)
            _)).2⟩⟩)
  naturality m n θ := by
    have key : ∀ {k l : ℕ} (f : Fin (k + 1) → Fin (l + 1)), Monotone f →
        ∀ s : _root_.stdSimplex ℝ (Fin (k + 1)),
          stdSimplex.lastSupport (_root_.stdSimplex.map f s) = f (stdSimplex.lastSupport s) := by
      intro k l f hf s
      have hval : ∀ j, (_root_.stdSimplex.map f s) j =
          (Finset.univ.filter fun i => f i = j).sum s := fun j => by
        rw [_root_.stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      have hmem : stdSimplex.lastSupport s ∈ Finset.univ.filter fun i => s i ≠ 0 :=
        Finset.max'_mem _ _
      refine le_antisymm (Finset.max'_le _ _ _ fun j hj => ?_) (Finset.le_max' _ _ ?_)
      · obtain ⟨i, hi, hsi⟩ : ∃ i, f i = j ∧ s i ≠ 0 := by
          by_contra! h
          refine (Finset.mem_filter.1 hj).2 ?_
          rw [hval]
          exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_filter.1 hi).2
        have hle : i ≤ stdSimplex.lastSupport s :=
          Finset.le_max' (Finset.univ.filter fun i => s i ≠ 0) i
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsi⟩)
        exact hi ▸ hf hle
      · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [hval]
        refine (Finset.sum_pos' (fun i _ => _root_.stdSimplex.zero_le s i) ?_).ne'
        exact ⟨stdSimplex.lastSupport s, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩,
          lt_of_le_of_ne (_root_.stdSimplex.zero_le s _) (Finset.mem_filter.1 hmem).2.symm⟩
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    refine ULift.ext _ _ (ConcreteCategory.hom_ext _ _ fun t => ?_)
    exact congrArg (fun i => WithUpperSet.toUpperSet (a.obj i))
      (key _ θ.unop.toOrderHom.monotone t.down).symm

end SSet

/-- The product of a space with the unit interval. -/
abbrev CollarCylinder (C : Type*) [TopologicalSpace C] : Type _ := C × unitInterval
