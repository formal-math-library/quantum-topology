import Canon.AlgebraicTopology.Quasicategory.TStructure
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.ObjectProperty.Equivalence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

universe w v v' u u'

open CategoryTheory Limits Pretriangulated Opposite CartesianMonoidalCategory MonoidalCategory
  ZeroObject Simplicial SimplicialCategory

namespace CategoryTheory.Triangulated.Sanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The t-structure in which every object is connective (`C_{≥0} = C`, `C_{≤-1} = 0`). -/
noncomputable def tTop : TStructure C where
  le _ := ⊤
  ge _ := fun X => IsZero X
  le_isClosedUnderIsomorphisms _ := ⟨fun _ _ => trivial⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  le_shift _ _ _ _ _ _ := trivial
  ge_shift _ a _ _ _ hX := (shiftFunctor C a).map_isZero hX
  zero' _ _ _ _ hY := hY.eq_of_tgt _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one A :=
    ⟨A, 0, trivial, isZero_zero C, 𝟙 A, 0, 0, contractible_distinguished A⟩

/-- The t-structure in which only zero objects are connective (`C_{≥0} = 0`). -/
noncomputable def tBot : TStructure C where
  le _ := fun X => IsZero X
  ge _ := ⊤
  le_isClosedUnderIsomorphisms _ := ⟨fun e h => h.of_iso e.symm⟩
  ge_isClosedUnderIsomorphisms _ := ⟨fun _ _ => trivial⟩
  le_shift _ a _ _ _ hX := (shiftFunctor C a).map_isZero hX
  ge_shift _ _ _ _ _ _ := trivial
  zero' _ _ _ hX _ := hX.eq_of_src _ _
  le_zero_le := le_rfl
  ge_one_le := le_rfl
  exists_triangle_zero_one A :=
    ⟨0, A, isZero_zero C, trivial, 0, 𝟙 A, 0, contractible_distinguished₁ A⟩

/-- The identity functor is right t-exact for any t-structure. -/
theorem isRightTExact_id (t : TStructure C) : (𝟭 C).IsRightTExact t t where
  le_zero _ h := h

/-- The identity from ⸢nothing connective⸣ to ⸢everything connective⸣ is right t-exact. -/
theorem isRightTExact_id_tBot_tTop : (𝟭 C).IsRightTExact tBot tTop where
  le_zero _ _ := trivial

/-- If `C` has a nonzero object, the identity from ⸢everything connective⸣ to "nothing
connective" is not right t-exact. -/
theorem not_isRightTExact_id_tTop_tBot (X : C) (hX : ¬ IsZero X) :
    ¬ (𝟭 C).IsRightTExact tTop tBot :=
  fun h => hX (h.le_zero X trivial)

/-- The empty family generates the t-structure whose connective part is the zero objects. -/
theorem tBot_isGeneratedBy_empty :
    (tBot : TStructure C).IsGeneratedBy (PEmpty.elim : PEmpty.{w + 1} → C) := by
  funext Y
  apply propext
  constructor
  · intro hY P _ _ hCoprod _ _
    have := hCoprod PEmpty
    let c : Cocone (Functor.empty.{v} C) :=
      { pt := Y
        ι := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
    have hc : IsColimit c := (isColimitEquivIsInitialOfIsEmpty C c).symm hY.isInitial
    exact P.prop_of_isColimit hc (fun j => j.as.elim)
  · intro hY
    refine hY (fun X => IsZero X) (fun i => i.elim) ⟨fun e h => h.of_iso e.symm⟩
      (fun J => ⟨fun Z ⟨h⟩ => ?_⟩) ⟨fun T hT h₁ h₂ => ?_⟩ ⟨fun T hT h₁ h₃ => ?_⟩
    · rw [IsZero.iff_id_eq_zero]
      exact h.isColimit.hom_ext (fun j => (h.prop_diag_obj j).eq_of_src _ _)
    · exact ⟨T.obj₃, Triangle.isZero₃_of_isZero₁₂ T hT h₁ h₂, ⟨Iso.refl _⟩⟩
    · exact ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃, ⟨Iso.refl _⟩⟩

/-- The generators of a generated t-structure are connective. -/
theorem IsGeneratedBy.le_zero {t : TStructure C} {ι : Type w} {X : ι → C}
    (h : t.IsGeneratedBy X) (i : ι) : t.le 0 (X i) := by
  rw [h]
  exact fun _ hP _ _ _ _ => hP i

/-- The extension-and-colimit closure is closed under extensions. -/
theorem connectiveClosure_ext₂ {ι : Type w} (X : ι → C) (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : connectiveClosure X T.obj₁)
    (h₃ : connectiveClosure X T.obj₃) : connectiveClosure X T.obj₂ := by
  intro P hX hIso hCo h₃' h₂'
  obtain ⟨Z, hZ, ⟨e⟩⟩ := h₂'.ext₂' T hT (h₁ P hX hIso hCo h₃' h₂') (h₃ P hX hIso hCo h₃' h₂')
  exact hIso.of_iso e.symm hZ

/-- `Hom(j_! Y, i_* X) = 0`. -/
theorem hom_jLowerShriek_iLowerStar_eq_zero (R : StableRecollement (C := C))
    (Y : R.C₁.FullSubcategory) (X : R.C₀.FullSubcategory)
    (f : R.jLowerShriek.obj Y ⟶ R.iLowerStar.obj X) : f = 0 := by
  apply (R.adjJShriek.homEquiv _ _).injective
  exact (R.isZero_jUpperStar X).eq_of_tgt _ _

/-- `i^! j_* = 0`. -/
theorem isZero_iUpperShriek_jLowerStar (R : StableRecollement (C := C))
    (Y : R.C₁.FullSubcategory) :
    IsZero (R.iLowerStar.obj (R.iUpperShriek.obj (R.jLowerStar.obj Y))) := by
  have hsub : ∀ (W : R.C₀.FullSubcategory)
      (a b : W ⟶ R.iUpperShriek.obj (R.jLowerStar.obj Y)), a = b := by
    intro W a b
    apply (R.adjIShriek.homEquiv _ _).symm.injective
    apply (R.adjJ.homEquiv _ _).symm.injective
    exact (R.isZero_jUpperStar W).eq_of_src _ _
  rw [IsZero.iff_id_eq_zero]
  calc 𝟙 _ = R.iLowerStar.map (𝟙 _) := (R.iLowerStar.map_id _).symm
    _ = R.iLowerStar.map (R.iLowerStar.preimage 0) := by
      rw [hsub _ (𝟙 _) (R.iLowerStar.preimage 0)]
    _ = 0 := R.iLowerStar.map_preimage _

/-- An object killed by both `i^*` and `j^*` is zero. -/
theorem isZero_of_isZero_iUpperStar_jUpperStar (R : StableRecollement (C := C)) (X : C)
    (h₀ : IsZero (R.iUpperStar.obj X)) (h₁ : IsZero (R.jUpperStar.obj X)) : IsZero X := by
  have := R.isIso_of_isIso (0 : X ⟶ X) (h₀.isIso h₀ _) (h₁.isIso h₁ _)
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object of the full subcategory of zero objects is zero there. -/
theorem isZero_of_zeroObjects (X : ObjectProperty.FullSubcategory (IsZero (C := C))) :
    IsZero X :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) X X.property

/-- The trivial stable recollement, with closed part `C₀` the zero objects and open part
`C₁ = C`; `i^*`, `i^!` are zero and `j^*`, `j_!` are the identity of `C`. -/
noncomputable def trivialRecollement : StableRecollement (C := C) where
  C₀ := (IsZero : ObjectProperty C)
  C₁ := ⊤
  isClosedUnderIsomorphisms₀ := ⟨fun e h => h.of_iso e.symm⟩
  isClosedUnderIsomorphisms₁ := inferInstance
  isTriangulated₀ :=
    { isStableUnderShiftBy := fun a => ⟨fun X hX => (shiftFunctor C a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃, ⟨Iso.refl _⟩⟩ }
  isTriangulated₁ :=
    { isStableUnderShiftBy := fun _ => ⟨fun _ _ => trivial⟩
      ext₂' := fun T _ _ _ => ⟨T.obj₂, trivial, ⟨Iso.refl _⟩⟩ }
  iUpperStar := (Functor.const C).obj ⟨0, isZero_zero C⟩
  adjI := Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun _ => 0
          invFun := fun _ => (isZero_of_zeroObjects _).to_ Y
          left_inv := fun _ => (isZero_of_zeroObjects _).eq_of_src _ _
          right_inv := fun _ => Y.property.eq_of_tgt _ _ } }
  iUpperShriek := (Functor.const C).obj ⟨0, isZero_zero C⟩
  adjIShriek := Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun _ => (isZero_of_zeroObjects _).from_ X
          invFun := fun _ => 0
          left_inv := fun _ => X.property.eq_of_src _ _
          right_inv := fun _ => (isZero_of_zeroObjects _).eq_of_tgt _ _ } }
  jUpperStar := (ObjectProperty.topEquivalence C).inverse
  adjJ := (ObjectProperty.topEquivalence C).symm.toAdjunction
  jLowerShriek := (ObjectProperty.topEquivalence C).functor
  adjJShriek := (ObjectProperty.topEquivalence C).toAdjunction
  isZero_jUpperStar X := IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ X.property
  isIso_of_isIso f _ _ := isIso_of_reflects_iso f (ObjectProperty.topEquivalence C).inverse

/-- Non-vacuity: every pretriangulated category has a stable recollement, the trivial one with
`C₀` the zero objects and `C₁` everything. -/
theorem exists_stableRecollement_trivial :
    ∃ R : StableRecollement (C := C), (∀ X, R.C₀ X ↔ IsZero X) ∧ ∀ X, R.C₁ X :=
  ⟨trivialRecollement, fun _ => Iff.rfl, fun _ => trivial⟩

/-- What the axioms exclude: if `C` has a nonzero object, the closed and open parts of a stable
recollement cannot both consist of zero objects (joint conservativity of `i^*`, `j^*`). -/
theorem not_forall_isZero_C₀_C₁ (X : C) (hX : ¬ IsZero X) (R : StableRecollement (C := C)) :
    ¬ ((∀ Y, R.C₀ Y → IsZero Y) ∧ ∀ Y, R.C₁ Y → IsZero Y) := by
  rintro ⟨h₀, h₁⟩
  have e₀ := IsZero.of_full_of_faithful_of_isZero R.C₀.ι _ (h₀ _ (R.iUpperStar.obj X).property)
  have e₁ := IsZero.of_full_of_faithful_of_isZero R.C₁.ι _ (h₁ _ (R.jUpperStar.obj X).property)
  exact hX (isZero_of_isZero_iUpperStar_jUpperStar R X e₀ e₁)

end CategoryTheory.Triangulated.Sanity

namespace CategoryTheory.Sanity

open MonoidalClosed

/-- The unit of a closed monoidal category `V` is compact projective in `V` enriched over itself
(`k` in `Vect_k`, the point in `Set`). -/
theorem isCompactProjective_unit (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [MonoidalClosed V] : IsEnrichedCompactProjective V (𝟙_ V) := by
  have e₁ : (eHomFunctor V V).obj (op (𝟙_ V)) ≅ ihom (𝟙_ V) :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun g => by
        simp [enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  have e₂ : ihom (𝟙_ V) ≅ 𝟭 V :=
    Adjunction.rightAdjointUniq ((ihom.adjunction (𝟙_ V)).ofNatIsoLeft (leftUnitorNatIso V))
      Adjunction.id
  exact preservesColimits_of_natIso (e₁ ≪≫ e₂).symm

/-- An empty set is not compact projective in `Set`: `Hom(∅, -)` sends `∅` to a point. -/
theorem not_isCompactProjective_of_isEmpty (X : Type u) [IsEmpty X] :
    ¬ IsEnrichedCompactProjective (Type u) X := by
  intro h
  have h' : PreservesColimits ((eHomFunctor (Type u) (Type u)).obj (op X)) := h
  let c : Cocone (Functor.empty.{u} (Type u)) :=
    { pt := PEmpty
      ι := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  have hc : IsColimit c := (isColimitEquivIsInitialOfIsEmpty (Type u) c).symm Types.isInitialPEmpty
  have hF := (isColimitEquivIsInitialOfIsEmpty (Type u) _) (isColimitOfPreserves
    ((eHomFunctor (Type u) (Type u)).obj (op X)) hc)
  have hE := (Types.initial_iff_empty _).1 ⟨hF⟩
  exact hE.false (ConcreteCategory.hom (eHomEquiv (Type u) (TypeCat.ofHom isEmptyElim :
    X ⟶ PEmpty)) (ConcreteCategory.hom (toUnit (PUnit.{u + 1})) PUnit.unit))

/-- Every object of `Comp(Set)` is a nonempty set. -/
theorem nonempty_of_compactProjectives (x : CompactProjectives (Type u) (Type u)) :
    Nonempty x.obj := by
  by_contra hx
  have := not_nonempty_iff.1 hx
  exact not_isCompactProjective_of_isEmpty x.obj x.property

/-- The unit of a closed monoidal category `V` is an object of `Comp(V)`. -/
theorem exists_compactProjectives_unit (V : Type u') [Category.{v'} V] [MonoidalCategory V]
    [MonoidalClosed V] : ∃ x : CompactProjectives V V, x.obj = 𝟙_ V :=
  ⟨⟨𝟙_ V, isCompactProjective_unit V⟩, rfl⟩

end CategoryTheory.Sanity

namespace SSet.Sanity

/-- Orientation of the gluing: a vertex `(y, u, y → F u)` has its arrow ending at `F u`. -/
theorem gluing_toArrow_evVertex_one {U Y : SSet.{u}} (F : U ⟶ Y) :
    (comma.toArrow (𝟙 Y) F : gluing F ⟶ _) ≫ Y.evVertex 1 =
      (comma.toProd (𝟙 Y) F : gluing F ⟶ Y ⊗ U) ≫ snd _ _ ≫ F ≫ Y.toEHomStdSimplexZero := by
  have h := pullback.condition (f := lift (Y.evVertex 0) (Y.evVertex 1))
    (g := (𝟙 Y ≫ Y.toEHomStdSimplexZero) ⊗ₘ (F ≫ Y.toEHomStdSimplexZero)) =≫ snd _ _
  simp at h
  exact h

/-- Orientation of the gluing: a vertex `(y, u, y → F u)` has its arrow starting at `y`. -/
theorem gluing_toArrow_evVertex_zero {U Y : SSet.{u}} (F : U ⟶ Y) :
    (comma.toArrow (𝟙 Y) F : gluing F ⟶ _) ≫ Y.evVertex 0 =
      (comma.toProd (𝟙 Y) F : gluing F ⟶ Y ⊗ U) ≫ fst _ _ ≫ Y.toEHomStdSimplexZero := by
  have h := pullback.condition (f := lift (Y.evVertex 0) (Y.evVertex 1))
    (g := (𝟙 Y ≫ Y.toEHomStdSimplexZero) ⊗ₘ (F ≫ Y.toEHomStdSimplexZero)) =≫ fst _ _
  simp at h
  exact h

/-- Degenerate case: the gluing along `F : U ⟶ Y` has no simplices when `U` has none. -/
theorem gluing_isEmpty_of_left {U Y : SSet.{u}} (F : U ⟶ Y) (hU : ∀ n, IsEmpty (U.obj n))
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((gluing F).obj n) :=
  ⟨fun x => (hU n).false ((comma.toProd (𝟙 Y) F ≫ snd Y U).app n x)⟩

/-- Degenerate case: the gluing along `F : U ⟶ Y` has no simplices when `Y` has none. -/
theorem gluing_isEmpty_of_right {U Y : SSet.{u}} (F : U ⟶ Y) (hY : ∀ n, IsEmpty (Y.obj n))
    (n : SimplexCategoryᵒᵖ) : IsEmpty ((gluing F).obj n) :=
  ⟨fun x => (hY n).false ((comma.toProd (𝟙 Y) F ≫ fst Y U).app n x)⟩

/-- Maps into `sHom K Δ[0]` are unique. -/
theorem hom_sHom_stdSimplex_zero_ext {A K : SSet.{u}} (f g : A ⟶ sHom K Δ[0]) : f = g := by
  apply (Functor.functorHomEquiv K Δ[0] A).injective
  ext ⟨n⟩ a x
  exact SSet.yonedaEquiv.symm.injective (stdSimplex.ext₀)

/-- Non-empty case: the gluing of the point along the identity has a vertex. -/
theorem nonempty_gluing_id_stdSimplex_zero :
    Nonempty ((gluing (𝟙 (Δ[0] : SSet.{u}))).obj (op ⦋0⦌)) := by
  let v : Δ[0] ⟶ gluing (𝟙 (Δ[0] : SSet.{u})) :=
    pullback.lift (toEHomStdSimplexZero _ ≫
        eHomWhiskerRight SSet (stdSimplex.isTerminalObj₀.from Δ[1]) Δ[0])
      (lift (𝟙 _) (𝟙 _))
      (CartesianMonoidalCategory.hom_ext _ _ (hom_sHom_stdSimplex_zero_ext _ _)
        (hom_sHom_stdSimplex_zero_ext _ _))
  exact ⟨v.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))⟩

end SSet.Sanity

namespace CategoryTheory.Triangulated.Sanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The composite `i_* i^! X → X → j_* j^* X` of the counit of `i_* ⊣ i^!` and the unit of
`j^* ⊣ j_*` vanishes (the second fiber sequence of HA A.8.20). Catches `i^!` taken on the wrong
side of `i_*` (left instead of right adjoint): the counit then lives on `C₀`, not on `C`.
Catalogue: qt-not-notation-for-the-six-functors-of-a-stable-recollement. -/
theorem adjIShriek_counit_comp_adjJ_unit (R : StableRecollement (C := C)) (X : C) :
    R.adjIShriek.counit.app X ≫ R.adjJ.unit.app X = 0 := by
  apply (R.adjJ.homEquiv _ _).symm.injective
  exact (R.isZero_jUpperStar _).eq_of_src _ _

/-- A right t-exact functor restricts to the connective parts: it sends an object of `C_{≥0}`
(Mathlib's `t₁.le 0`) to an object of `C'_{≥0}` (`t₂.le 0`). Catches the indexing flip
(`t.ge 0`, Lurie's `C_{≤0}`, in place of `t.le 0`: left instead of right t-exact).
Catalogue: qt-def-right-t-exact-functor. -/
theorem isRightTExact_restrict_obj {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {F : C ⥤ D} [F.CommShift ℤ] {t₁ : TStructure C} {t₂ : TStructure D}
    (h : F.IsRightTExact t₁ t₂) (X : (t₁.le 0).FullSubcategory) :
    (⟨F.obj X.obj, h.le_zero X.obj X.property⟩ : (t₂.le 0).FullSubcategory).obj = F.obj X.obj :=
  rfl

end CategoryTheory.Triangulated.Sanity

namespace CategoryTheory.Triangulated.Sanity.Prep

section Product

variable (D : Type u) [Category.{v} D] (D' : Type u') [Category.{v'} D']

instance prodPreadditive [Preadditive D] [Preadditive D'] : Preadditive (D × D') where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _)

variable {D D'} in
/-- A pair is a zero object iff both components are. -/
theorem prod_isZero_iff [Preadditive D] [Preadditive D'] (X : D × D') :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h
    exact ⟨congrArg _root_.Prod.fst h, congrArg _root_.Prod.snd h⟩
  · rintro ⟨h₁, h₂⟩
    exact Prod.ext h₁ h₂

instance prodHasZeroObject [Preadditive D] [Preadditive D'] [HasZeroObject D]
    [HasZeroObject D'] : HasZeroObject (D × D') :=
  ⟨⟨((0 : D), (0 : D')), (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩⟩⟩

variable [HasShift D ℤ] [HasShift D' ℤ]

/-- The componentwise shift on `D × D'`. -/
noncomputable def prodShiftCore : ShiftMkCore (D × D') ℤ where
  F n := (shiftFunctor D n).prod (shiftFunctor D' n)
  zero := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorZero D ℤ).app X.1) ((shiftFunctorZero D' ℤ).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  add a b := NatIso.ofComponents
    (fun X ↦ Iso.prod ((shiftFunctorAdd D a b).app X.1) ((shiftFunctorAdd D' a b).app X.2))
    (fun f ↦ Prod.ext (by simp) (by simp))
  assoc_hom_app m₁ m₂ m₃ X := Prod.ext
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.1)
    (by simpa [shiftFunctorAdd'] using shiftFunctorAdd_assoc_hom_app m₁ m₂ m₃ X.2)
  zero_add_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.1)
    (by simpa using shiftFunctorAdd_zero_add_hom_app n X.2)
  add_zero_hom_app n X := Prod.ext
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.1)
    (by simpa using shiftFunctorAdd_add_zero_hom_app n X.2)

noncomputable instance prodHasShift : HasShift (D × D') ℤ :=
  hasShiftMk (D × D') ℤ (prodShiftCore D D')

variable {D D'}

variable [Preadditive D] [Preadditive D'] [HasZeroObject D] [HasZeroObject D']
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]

instance prodShiftAdditive (n : ℤ) : (shiftFunctor (D × D') n).Additive where
  map_add := Prod.ext (Functor.map_add _) (Functor.map_add _)

/-- The first component of a triangle in `D × D'`. -/
noncomputable def triFst (T : Triangle (D × D')) : Triangle D :=
  Triangle.mk T.mor₁.1 T.mor₂.1 T.mor₃.1

/-- The second component of a triangle in `D × D'`. -/
noncomputable def triSnd (T : Triangle (D × D')) : Triangle D' :=
  Triangle.mk T.mor₁.2 T.mor₂.2 T.mor₃.2

/-- An isomorphism of triangles of `D × D'` gives one of first components. -/
noncomputable def triFstIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triFst T₁ ≅ triFst T₂ :=
  Triangle.isoMk _ _ ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.fst D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg _root_.Prod.fst e.hom.comm₁) (by exact congrArg _root_.Prod.fst e.hom.comm₂)
    (by exact congrArg _root_.Prod.fst e.hom.comm₃)

/-- An isomorphism of triangles of `D × D'` gives one of second components. -/
noncomputable def triSndIso {T₁ T₂ : Triangle (D × D')} (e : T₁ ≅ T₂) :
    triSnd T₁ ≅ triSnd T₂ :=
  Triangle.isoMk _ _ ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₁.mapIso e))
    ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₂.mapIso e))
    ((CategoryTheory.Prod.snd D D').mapIso (Triangle.π₃.mapIso e))
    (by exact congrArg _root_.Prod.snd e.hom.comm₁) (by exact congrArg _root_.Prod.snd e.hom.comm₂)
    (by exact congrArg _root_.Prod.snd e.hom.comm₃)

variable [Pretriangulated D] [Pretriangulated D']

/-- `D × D'` is pretriangulated, a triangle being distinguished when both of its components
are. -/
noncomputable instance prodPretriangulated : Pretriangulated (D × D') where
  distinguishedTriangles := {T | triFst T ∈ distTriang D ∧ triSnd T ∈ distTriang D'}
  isomorphic_distinguished T₁ h T₂ e :=
    ⟨isomorphic_distinguished _ h.1 _ (triFstIso e),
      isomorphic_distinguished _ h.2 _ (triSndIso e)⟩
  contractible_distinguished X := by
    have h₀ := (prod_isZero_iff _).1 (isZero_zero (D × D'))
    exact ⟨isomorphic_distinguished _ (contractible_distinguished X.1) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.1.iso (isZero_zero D)) (by rfl)
        ((isZero_zero D).eq_of_tgt _ _) (h₀.1.eq_of_src _ _)),
      isomorphic_distinguished _ (contractible_distinguished X.2) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (h₀.2.iso (isZero_zero D')) (by rfl)
        ((isZero_zero D').eq_of_tgt _ _) (h₀.2.eq_of_src _ _))⟩
  distinguished_cocone_triangle {X Y} f := by
    obtain ⟨Z₁, g₁, h₁, H₁⟩ := distinguished_cocone_triangle f.1
    obtain ⟨Z₂, g₂, h₂, H₂⟩ := distinguished_cocone_triangle f.2
    exact ⟨(Z₁, Z₂), (g₁, g₂), (h₁, h₂), H₁, H₂⟩
  rotate_distinguished_triangle T :=
    and_congr (rotate_distinguished_triangle (triFst T))
      (rotate_distinguished_triangle (triSnd T))
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm := by
    obtain ⟨c₁, hc₁, hc₁'⟩ := complete_distinguished_triangle_morphism _ _ h₁.1 h₂.1 a.1 b.1
      (congrArg _root_.Prod.fst comm)
    obtain ⟨c₂, hc₂, hc₂'⟩ := complete_distinguished_triangle_morphism _ _ h₁.2 h₂.2 a.2 b.2
      (congrArg _root_.Prod.snd comm)
    exact ⟨(c₁, c₂), Prod.ext hc₁ hc₂, Prod.ext hc₁' hc₂'⟩

variable (D D')

/-- The closed part `D × 0` of the split recollement of `D × D'`. -/
def closedPart : ObjectProperty (D × D') := fun X => IsZero X.2

/-- The open part `0 × D'` of the split recollement of `D × D'`. -/
def openPart : ObjectProperty (D × D') := fun X => IsZero X.1

/-- The projection `X ↦ (X.1, 0)` onto the closed part. -/
noncomputable def projClosed : D × D' ⥤ (closedPart D D').FullSubcategory :=
  (closedPart D D').lift ((CategoryTheory.Prod.fst D D').prod' ((Functor.const _).obj 0))
    (fun _ => isZero_zero D')

/-- The projection `X ↦ (0, X.2)` onto the open part. -/
noncomputable def projOpen : D × D' ⥤ (openPart D D').FullSubcategory :=
  (openPart D D').lift (((Functor.const _).obj 0).prod' (CategoryTheory.Prod.snd D D'))
    (fun _ => isZero_zero D)

/-- The projection onto the closed part is left adjoint to its inclusion. -/
noncomputable def projClosedAdj : projClosed D D' ⊣ (closedPart D D').ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun f => (f.hom.1, 0)
          invFun := fun g => ObjectProperty.homMk (g.1, 0)
          left_inv := fun f => ObjectProperty.hom_ext _
            (Prod.ext rfl ((isZero_zero D').eq_of_src _ _))
          right_inv := fun g => Prod.ext rfl (Y.property.eq_of_tgt _ _) } }

/-- The projection onto the closed part is right adjoint to its inclusion. -/
noncomputable def closedAdjProj : (closedPart D D').ι ⊣ projClosed D D' :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun f => ObjectProperty.homMk (f.1, 0)
          invFun := fun g => (g.hom.1, 0)
          left_inv := fun f => Prod.ext rfl (X.property.eq_of_src _ _)
          right_inv := fun g => ObjectProperty.hom_ext _
            (Prod.ext rfl ((isZero_zero D').eq_of_tgt _ _)) } }

/-- The projection onto the open part is left adjoint to its inclusion. -/
noncomputable def projOpenAdj : projOpen D D' ⊣ (openPart D D').ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ Y =>
        { toFun := fun f => (0, f.hom.2)
          invFun := fun g => ObjectProperty.homMk (0, g.2)
          left_inv := fun f => ObjectProperty.hom_ext _
            (Prod.ext ((isZero_zero D).eq_of_src _ _) rfl)
          right_inv := fun g => Prod.ext (Y.property.eq_of_tgt _ _) rfl } }

/-- The projection onto the open part is right adjoint to its inclusion. -/
noncomputable def openAdjProj : (openPart D D').ι ⊣ projOpen D D' :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun f => ObjectProperty.homMk (0, f.2)
          invFun := fun g => (0, g.hom.2)
          left_inv := fun f => Prod.ext (X.property.eq_of_src _ _) rfl
          right_inv := fun g => ObjectProperty.hom_ext _
            (Prod.ext ((isZero_zero D).eq_of_tgt _ _) rfl) } }

end Product

attribute [local instance] HasDerivedCategory.standard

/-- `D(ℤ)`, the derived category of abelian groups (`ℤ`-modules). -/
abbrev DZ : Type 1 := DerivedCategory (ModuleCat.{0} ℤ)

/-- `ℤ[0]`, the group `ℤ` placed in degree `0`, as an object of `D(ℤ)`. -/
noncomputable abbrev intZero : DZ :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

/-- `ℤ[0]` is a nonzero object of `D(ℤ)`. -/
theorem not_isZero_single_int : ¬ IsZero intZero := by
  intro h
  have h' : IsZero (ModuleCat.of ℤ ℤ) := by
    rw [IsZero.iff_id_eq_zero]
    apply (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_injective
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact h.eq_of_src _ _
  have : (1 : ℤ) = 0 := by
    simpa using congrArg (fun φ => (φ : ModuleCat.of ℤ ℤ ⟶ _).hom (1 : ℤ))
      (h'.eq_of_src (𝟙 _) 0)
  exact one_ne_zero this

end CategoryTheory.Triangulated.Sanity.Prep

namespace CategoryTheory.Triangulated.Sanity.Prep

variable (D : Type u) [Category.{v} D] (D' : Type u') [Category.{v'} D']
  [Preadditive D] [Preadditive D'] [HasZeroObject D] [HasZeroObject D']
  [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D']

/-- The split stable recollement of `D × D'`: closed part `D × 0`, open part `0 × D'`,
`i^* = i^!` the projection onto the first factor and `j^* = j_!` onto the second.
Catalogue: qt-not-notation-for-the-six-functors-of-a-stable-recollement. -/
noncomputable def splitRecollement : StableRecollement (C := D × D') where
  C₀ := closedPart D D'
  C₁ := openPart D D'
  isClosedUnderIsomorphisms₀ :=
    ⟨fun e h => h.of_iso ((CategoryTheory.Prod.snd D D').mapIso e).symm⟩
  isClosedUnderIsomorphisms₁ :=
    ⟨fun e h => h.of_iso ((CategoryTheory.Prod.fst D D').mapIso e).symm⟩
  isTriangulated₀ :=
    { exists_zero := ⟨((0 : D), (0 : D')),
        (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩, isZero_zero D'⟩
      isStableUnderShiftBy := fun a => ⟨fun _ hX => (shiftFunctor D' a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ (triSnd T) hT.2 h₁ h₃, ⟨Iso.refl _⟩⟩ }
  isTriangulated₁ :=
    { exists_zero := ⟨((0 : D), (0 : D')),
        (prod_isZero_iff _).2 ⟨isZero_zero D, isZero_zero D'⟩, isZero_zero D⟩
      isStableUnderShiftBy := fun a => ⟨fun _ hX => (shiftFunctor D a).map_isZero hX⟩
      ext₂' := fun T hT h₁ h₃ =>
        ⟨T.obj₂, Triangle.isZero₂_of_isZero₁₃ (triFst T) hT.1 h₁ h₃, ⟨Iso.refl _⟩⟩ }
  iUpperStar := projClosed D D'
  adjI := projClosedAdj D D'
  iUpperShriek := projClosed D D'
  adjIShriek := closedAdjProj D D'
  jUpperStar := projOpen D D'
  adjJ := projOpenAdj D D'
  jLowerShriek := (openPart D D').ι
  adjJShriek := openAdjProj D D'
  isZero_jUpperStar X := IsZero.of_full_of_faithful_of_isZero (openPart D D').ι _
    ((prod_isZero_iff _).2 ⟨isZero_zero D, X.property⟩)
  isIso_of_isIso {X Y} f h₀ h₁ := by
    have i₁ : IsIso f.1 := Functor.map_isIso
      ((closedPart D D').ι ⋙ CategoryTheory.Prod.fst D D') ((projClosed D D').map f)
    have i₂ : IsIso f.2 := Functor.map_isIso
      ((openPart D D').ι ⋙ CategoryTheory.Prod.snd D D') ((projOpen D D').map f)
    exact ⟨⟨(inv f.1, inv f.2), Prod.ext (IsIso.hom_inv_id f.1) (IsIso.hom_inv_id f.2),
      Prod.ext (IsIso.inv_hom_id f.1) (IsIso.inv_hom_id f.2)⟩⟩

attribute [local instance] HasDerivedCategory.standard

/-- The split stable recollement of `D(ℤ) × D(ℤ)` (the derived category of `ℤ × ℤ`-modules):
closed part `D(ℤ) × 0`, open part `0 × D(ℤ)`, the six functors the projections and inclusions
of the factors; both parts contain a nonzero object (`dZ_splitRecollement_nontrivial`).
Catalogue: qt-not-notation-for-the-six-functors-of-a-stable-recollement. -/
noncomputable def dZ_splitRecollement_prepWitness : StableRecollement (C := DZ × DZ) :=
  splitRecollement DZ DZ

/-- Non-degeneracy of `dZ_splitRecollement_prepWitness`: its closed part contains the nonzero
object `(ℤ[0], 0)` and its open part the nonzero object `(0, ℤ[0])`.
Catalogue: qt-not-notation-for-the-six-functors-of-a-stable-recollement. -/
theorem dZ_splitRecollement_nontrivial :
    (∃ X : DZ × DZ, dZ_splitRecollement_prepWitness.C₀ X ∧ ¬ IsZero X) ∧
      ∃ X : DZ × DZ, dZ_splitRecollement_prepWitness.C₁ X ∧ ¬ IsZero X :=
  ⟨⟨(intZero, 0), (isZero_zero DZ :),
      fun h => not_isZero_single_int ((prod_isZero_iff _).1 h).1⟩,
    ⟨(0, intZero), (isZero_zero DZ :),
      fun h => not_isZero_single_int ((prod_isZero_iff _).1 h).2⟩⟩

/-- The functor `D(ℚ) ⥤ D(ℤ)` induced by the exact functor restriction of scalars along
`ℤ → ℚ` is right t-exact for the canonical t-structures: it carries a complex concentrated in
degrees `≤ 0` to one. Catalogue: qt-def-right-t-exact-functor. -/
theorem restrictScalars_isRightTExact_prepWitness :
    (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)).mapDerivedCategory.IsRightTExact
      DerivedCategory.TStructure.t DerivedCategory.TStructure.t where
  le_zero X := by
    rintro ⟨K, e, hK⟩
    let F := ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)
    exact ⟨(F.mapHomologicalComplex _).obj K,
      F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app K,
      (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff (K := K) F 0).2 hK⟩

end CategoryTheory.Triangulated.Sanity.Prep

namespace CategoryTheory.Triangulated.Sanity

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The zero object lies in the extension-and-colimit closure of the empty family: it is the
empty coproduct. Catches the empty coproduct left out of the closure (closure under nonempty
coproducts only), under which the closure of the empty family is empty.
Catalogue: qt-con-t-structure-generated-by-a-set-of-objects. -/
theorem connectiveClosure_empty_zero :
    connectiveClosure (PEmpty.elim : PEmpty.{w + 1} → C) 0 := by
  intro P _ _ hCoprod _ _
  have := hCoprod PEmpty
  let c : Cocone (Functor.empty.{v} C) :=
    { pt := 0
      ι := { app := fun j => j.as.elim, naturality := fun j => j.as.elim } }
  have hc : IsColimit c := (isColimitEquivIsInitialOfIsEmpty C c).symm (isZero_zero C).isInitial
  exact P.prop_of_isColimit hc (fun j => j.as.elim)

/-- The identity is not right t-exact from a t-structure `t₁` with every object in every
`t₁.le n` to a t-structure `t₂` whose connective part `t₂.le 0` consists of zero objects, as
soon as `C` has a nonzero object. Catches the indexing flip (`t.ge 0`, Lurie's `C_{≤0}`, for
`t.le 0`): between these t-structures the identity is left t-exact.
Catalogue: qt-def-right-t-exact-functor. -/
theorem not_isRightTExact_id_of_le_top (X : C) (hX : ¬ IsZero X) (t₁ t₂ : TStructure C)
    (h₁ : ∀ (n : ℤ) (Y : C), t₁.le n Y) (h₂ : ∀ Y : C, t₂.le 0 Y → IsZero Y) :
    ¬ (𝟭 C).IsRightTExact t₁ t₂ :=
  fun h => hX (h₂ X (h.le_zero X (h₁ 0 X)))

end CategoryTheory.Triangulated.Sanity
