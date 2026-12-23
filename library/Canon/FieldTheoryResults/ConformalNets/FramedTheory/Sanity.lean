/-
Tests for symmetric monoidal models of the 3-category of conformal nets.
-/
import Canon.FieldTheoryResults.ConformalNets.FramedTheory
import Canon.FieldTheoryResults.ConformalNets.Presentation.Sanity
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Sanity
import Canon.HigherCat.HoMonoidal.Sanity
import Canon.Lemmas.HigherCat.HoCatMonoid

/-!
# Tests for symmetric monoidal models of the 3-category of conformal nets

That a model exists is the assumption of the source. The comparison of the tensor products is
tested on the constant `Γ`-object of a commutative monoid, whose three spaces of cells are those
of the monoid: the labels `0` are spatially monoidal, and in every spatially monoidal labelling
the trivial net has the element `0` and the label of a product is the sum, so that the labels `1`
of the natural numbers are not. On the lines a braided identity functor is induced exactly when
its comparisons have sign `0`. The space of cells of level `1` is the space of arrows of
presentations, and on the nerve of an arrow source and target differ.
-/

noncomputable section

namespace StatementNotions.ConformalNets.FramedTheoryTests

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open ConformalNet FieldTheoryResults.ConformalNets TensorCat
open AdditionalLemmas.ConformalNets (objMap_homSpaceArrow_idHom_eq)

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Level `1` is the space of arrows.** -/
theorem levelFunctor_one (n : ℕ) :
    levelFunctor n ⦋1⦌ = TensorCat.TCPresentation.arrowsFunctor n :=
  rfl

/-- **Level `0` is the space of objects**: it has the same objects. -/
theorem bijective_constPoint (Y : NUpleSimplicialSpace.{0} (1 + 1)) :
    Function.Bijective (constPoint Y) := by
  have hi : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) = zeroIndex (1 + 1) :=
    funext fun i => by fin_cases i <;> rfl
  have : IsIso (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) := by
    have key : ∀ x : Fin (1 + 1) → SimplexCategory, x = zeroIndex (1 + 1) → IsIso (toZero x) := by
      rintro x rfl
      exact ⟨𝟙 _, funext fun i => Subsingleton.elim _ _, funext fun i => Subsingleton.elim _ _⟩
    exact key _ hi
  exact (isIso_iff_bijective _).1
    (inferInstance : IsIso ((Y.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app
      (op ⦋0⦌)))

variable {M : Type} [AddCommMonoid M]

/-- The nerve of `0 ≤ 1` in one of three directions, constant in the other two and in `Γ`. -/
abbrev axis (i : Fin 3) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3 :=
  (Functor.const SegalGamma).obj
    ((Pi.eval (fun _ : Fin 3 => SimplexCategory) i).op ⋙ nerve (Fin 2) ⋙ discrete)

/-- **Source and target of a 1-cell differ**: those of the edge `0 ≤ 1` of the first direction. -/
theorem exists_defectEnd_ne :
    ∃ a : ((cellSpace (axis 0) ⦋1⦌ ⦋0⦌).obj (1 : ℕ)).Obj,
      objMap ((defectEnd (axis 0) 0).app (1 : ℕ)) a ≠
        objMap ((defectEnd (axis 0) 1).app (1 : ℕ)) a :=
  ⟨(show ComposableArrows (Fin 2) 1 from
      ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))),
    fun h => absurd (congrArg (fun u : ComposableArrows (Fin 2) 0 => u.obj 0) h) (by decide)⟩

/-- **Source and target of a 2-cell differ**: those of the edge `0 ≤ 1` of the second
direction. -/
theorem exists_sectorEnd_ne :
    ∃ a : ((cellSpace (axis 1) ⦋1⦌ ⦋1⦌).obj (1 : ℕ)).Obj,
      objMap ((sectorEnd (axis 1) 0).app (1 : ℕ)) a ≠
        objMap ((sectorEnd (axis 1) 1).app (1 : ℕ)) a :=
  ⟨(show ComposableArrows (Fin 2) 1 from
      ComposableArrows.mk₁ (homOfLE (show (0 : Fin 2) ≤ 1 by decide))),
    fun h => absurd (congrArg (fun u : ComposableArrows (Fin 2) 0 => u.obj 0) h) (by decide)⟩

/-- The homotopy category of each space of cells of a monoid is thin. -/
theorem subsingleton_cells (p q : hoCat ((gammaOne M).obj (1 : ℕ))) : Subsingleton (p ⟶ q) :=
  hoCat.subsingleton_hom_of_discrete (Fin 1 → M) p q

/-- The element of an object. -/
def el (p : hoCat ((gammaOne M).obj (1 : ℕ))) : M :=
  (show Fin 1 → M from p.as) 0

/-- Morphisms join only equal elements. -/
theorem el_eq_of_hom {p q : hoCat ((gammaOne M).obj (1 : ℕ))} (f : p ⟶ q) : el p = el q :=
  congrArg el (hoCat.exists_eq_eqToHom_of_discrete (Fin 1 → M) f).1

/-- In a structure read off the monoid the unit is `0` and products are sums. -/
theorem el_tensor {m : MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))}
    {s : @SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ))) _ m}
    (C : @InducedComparisons 0 (gammaOne M) m s) :
    el (𝟙_ (hoCat ((gammaOne M).obj (1 : ℕ)))) = 0 ∧
      ∀ p q : hoCat ((gammaOne M).obj (1 : ℕ)), el (p ⊗ q) = el p + el q := by
  obtain ⟨h₁, h₂⟩ := (@inducedComparisons_gammaOne_iff M _ m s).1 ⟨C⟩
  refine ⟨(congrArg el h₂).trans rfl, fun p q => ?_⟩
  obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 q
  have hu : (show Fin 1 → M from u) = fun _ => u 0 :=
    funext fun j => by rw [Subsingleton.elim j 0]
  have hv : (show Fin 1 → M from v) = fun _ => v 0 :=
    funext fun j => by rw [Subsingleton.elim j 0]
  exact ((congrArg₂ (fun a b => el (hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) a ⊗
    hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) b)) hu hv).trans (congrArg el (h₁ _ _))).trans rfl

section Intertwiners

open TensorCat.TCPresentation (doubleArrowMap)

/-- Morphisms that are those of a functor compose as the functor does. -/
theorem comp_eq_of_heq {C : Type*} [Category C] {a b c a' b' c' : C} (ha : a = a') (hb : b = b')
    (hc : c = c') {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    {h' : a' ⟶ c'} (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (e : h = f ≫ g) :
    h' = f' ≫ g' := by
  subst ha hb hc
  exact eq_of_heq hh ▸ eq_of_heq hf ▸ eq_of_heq hg ▸ e

/-- **The classes of the labels of intertwiners compose as the intertwiners do.** -/
theorem homMk_three_comp {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {ℓ : CellLabels A}
    (F : CellFunctors ℓ) {X Y : FiniteNet} {D E : Defect X Y} {H K L : DefectSector D E}
    (f : Sector.Hom H.sector K.sector) (g : Sector.Hom K.sector L.sector)
    (h : Sector.Hom H.sector L.sector)
    (e : intertwinerHom h = intertwinerHom f ≫ intertwinerHom g) :
    hoCat.homMk (objMap (homSpaceMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) _ _) (ℓ.three h)) =
      hoCat.homMk (objMap (homSpaceMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) _ _) (ℓ.three f)) ≫
        hoCat.homMk
          (objMap (homSpaceMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) _ _) (ℓ.three g)) :=
  comp_eq_of_heq (F.sectors_obj ⟨X, Y, D, E, H⟩) (F.sectors_obj ⟨X, Y, D, E, K⟩)
    (F.sectors_obj ⟨X, Y, D, E, L⟩) (F.sectors_map f) (F.sectors_map g) (F.sectors_map h)
    ((congrArg F.sectors.map e).trans (F.sectors.map_comp _ _))

end Intertwiners

section Spatial

open PresentationTests (identityLabels)

variable {ℓ : CellLabels (ConstantMonoidal.functor M)}

/-- The element of the label of a net is that of its image. -/
theorem el_nets_obj (F : CellFunctors ℓ) (X : FiniteNet) :
    el (M := M) (F.nets.obj X) = (show Fin 1 → M from ℓ.obj X) 0 :=
  (congrArg (el (M := M)) (F.nets_obj X)).trans rfl

/-- **Isomorphic nets have equal elements as labels.** -/
theorem obj_eq_of_netIso (F : CellFunctors ℓ) {X Y : FiniteNet} (e : X ⟶ Y) :
    (show Fin 1 → M from ℓ.obj X) 0 = (show Fin 1 → M from ℓ.obj Y) 0 :=
  (el_nets_obj F X).symm.trans ((el_eq_of_hom (M := M) (F.nets.map e)).trans (el_nets_obj F Y))

/-- **In a spatially monoidal labelling the trivial net is `0` and products of nets are sums.** -/
theorem obj_eq_of_isSpatiallyMonoidal {F : CellFunctors ℓ} {T : SpatialTensor}
    (h : F.IsSpatiallyMonoidal T) :
    (show Fin 1 → M from ℓ.obj (letI := T.monoidalNet; 𝟙_ FiniteNet)) 0 = 0 ∧
      ∀ X Y : FiniteNet,
        (show Fin 1 → M from ℓ.obj (letI := T.monoidalNet; X ⊗ Y)) 0 =
          (show Fin 1 → M from ℓ.obj X) 0 + (show Fin 1 → M from ℓ.obj Y) 0 := by
  let := T.monoidalNet
  let := T.symmetricNet
  obtain ⟨m, s, -, -, -, -, C, -, -, hn, -⟩ := h
  let := hn
  obtain ⟨hε, hμ⟩ := el_tensor (M := M) C
  refine ⟨(el_nets_obj F _).symm.trans ?_, fun X Y => (el_nets_obj F _).symm.trans ?_⟩
  · exact (el_eq_of_hom (M := M) (Functor.LaxMonoidal.ε F.nets)).symm.trans hε
  · exact (el_eq_of_hom (M := M) (Functor.LaxMonoidal.μ F.nets X Y)).symm.trans
      ((hμ _ _).trans (congrArg₂ (· + ·) (el_nets_obj F X) (el_nets_obj F Y)))

/-- **The labels `1` of the natural numbers are not spatially monoidal.** -/
theorem not_isSpatiallyMonoidal_one (ℓ : CellLabels (ConstantMonoidal.functor ℕ))
    (hℓ : ∀ X, ℓ.obj X = (fun _ => 1 : Fin 1 → ℕ)) (F : CellFunctors ℓ) (T : SpatialTensor) :
    ¬ F.IsSpatiallyMonoidal T :=
  fun h => one_ne_zero (α := ℕ)
    ((congrFun (hℓ _).symm 0).trans (obj_eq_of_isSpatiallyMonoidal h).1)

/-- **In a model on the monoid the functor on nets carries products to sums.** -/
theorem el_tensor_of_cnModel (P : CNModel (ConstantMonoidal.functor M)) (X Y : FiniteNet) :
    el (M := M) (P.cells.1.nets.obj (@MonoidalCategoryStruct.tensorObj FiniteNet _
        P.tensor.monoidalNet.toMonoidalCategoryStruct X Y)) =
      (show Fin 1 → M from P.obj X) 0 + (show Fin 1 → M from P.obj Y) 0 :=
  (el_nets_obj P.cells.1 _).trans ((obj_eq_of_isSpatiallyMonoidal P.cells.2).2 X Y)

/-- **A defect goes to the element of its label**: identities of `1` go to `1`. -/
theorem el_defects_obj {ℓ : CellLabels (ConstantMonoidal.functor ℕ)} (F : CellFunctors ℓ)
    (D : DefectObj)
    (hD : objMap (TensorCat.TCPresentation.homSpaceArrow _ (ℓ.obj D.src) (ℓ.obj D.tgt))
      (ℓ.one D.defect) = ((ConstantMonoidal.functor ℕ).obj (1 : ℕ)).idArrow
        (fun _ => 1 : Fin 1 → ℕ)) :
    el (M := ℕ) (F.defects.obj D) = 1 :=
  (congrArg (el (M := ℕ)) ((F.defects_obj D).trans
    (congrArg (fun v => hoCat.mk (X := (gammaOne ℕ).obj (1 : ℕ)) v) hD))).trans rfl

/-- The object of the cells `0`. -/
def zeroObj : hoCat ((gammaOne M).obj (1 : ℕ)) :=
  hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) (fun _ => 0 : Fin 1 → M)

/-- In a thin category morphisms between equal objects are equal. -/
theorem heq_of_thin {C : Type*} [Category C] (hC : ∀ p q : C, Subsingleton (p ⟶ q))
    {p q p' q' : C}
    (hp : p = p') (hq : q = q') (f : p ⟶ q) (g : p' ⟶ q') : HEq f g := by
  subst hp hq
  exact heq_of_eq ((hC _ _).elim _ _)

open TensorCat.TCPresentation in
/-- The identity arrow of an object, in the space of all arrows, is the degenerate arrow. -/
private theorem objMap_homSpaceArrow_idHom_eq {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))
    (x : X.Obj) : objMap (homSpaceArrow X x x) (X.idHom x) = X.idArrow x :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (hoPullback.lift_fst _))

/-- The constant functors on the cells `0`. -/
def zeroFunctors :
    CellFunctors (identityLabels (ConstantMonoidal.functor M) (fun _ => 0 : Fin 1 → M)) where
  nets := (Functor.const _).obj (zeroObj (M := M))
  defects := (Functor.const _).obj (zeroObj (M := M))
  sectors := (Functor.const _).obj (zeroObj (M := M))
  nets_obj _ := rfl
  defects_obj _ :=
    (congrArg (fun v => hoCat.mk (X := (gammaOne M).obj (1 : ℕ)) v)
      (objMap_homSpaceArrow_idHom_eq ((ConstantMonoidal.functor M).obj (1 : ℕ))
        (fun _ => 0 : Fin 1 → M))).symm
  sectors_obj _ :=
    (congrArg hoCat.mk (PresentationTests.objMap_doubleArrowMap_idHom
      ((ConstantMonoidal.functor M).obj (1 : ℕ)) (fun _ => 0 : Fin 1 → M))).symm
  sectors_map _ := heq_of_thin (subsingleton_cells (M := M))
    (congrArg hoCat.mk (PresentationTests.objMap_doubleArrowMap_idHom
      ((ConstantMonoidal.functor M).obj (1 : ℕ)) (fun _ => 0 : Fin 1 → M))).symm
    (congrArg hoCat.mk (PresentationTests.objMap_doubleArrowMap_idHom
      ((ConstantMonoidal.functor M).obj (1 : ℕ)) (fun _ => 0 : Fin 1 → M))).symm _ _

/-- A functor into the thin category of a monoid that adds elements is braided. -/
theorem nonempty_braided {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [MonoidalCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((gammaOne M).obj (1 : ℕ)))]
    (G : C ⥤ hoCat ((gammaOne M).obj (1 : ℕ))) (hε : 𝟙_ _ = G.obj (𝟙_ C))
    (hμ : ∀ X Y, G.obj X ⊗ G.obj Y = G.obj (X ⊗ Y)) : Nonempty G.Braided :=
  have hh := subsingleton_cells (M := M)
  ⟨@Functor.Braided.mk _ _ _ _ _ _ _ _ G
    (Functor.CoreMonoidal.toMonoidal
      { εIso := eqToIso hε
        μIso := fun X Y => eqToIso (hμ X Y)
        μIso_hom_natural_left := fun _ _ => (hh _ _).elim _ _
        μIso_hom_natural_right := fun _ _ => (hh _ _).elim _ _
        associativity := fun _ _ _ => (hh _ _).elim _ _
        left_unitality := fun _ => (hh _ _).elim _ _
        right_unitality := fun _ => (hh _ _).elim _ _ })
    (fun _ _ => (hh _ _).elim _ _)⟩

/-- Transformations into a thin category are monoidal. -/
theorem isMonoidal_of_thin {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] (hD : ∀ p q : D, Subsingleton (p ⟶ q)) {G G' : C ⥤ D} [G.LaxMonoidal]
    [G'.LaxMonoidal] (θ : G ⟶ G') : NatTrans.IsMonoidal θ where
  unit := (hD _ _).elim _ _
  tensor _ _ := (hD _ _).elim _ _

/-- Objects with one element are equal. -/
theorem obj_eq {p q : hoCat ((gammaOne M).obj (1 : ℕ))} (h : el p = el q) : p = q := by
  obtain ⟨u, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 q
  exact congrArg hoCat.mk (funext fun j => by rw [Subsingleton.elim j 0]; exact h)

/-- **The labels `0` are spatially monoidal for the chosen tensor products.** -/
theorem isSpatiallyMonoidal_zero :
    (zeroFunctors (M := M)).IsSpatiallyMonoidal spatialTensor := by
  obtain ⟨-, -, m, s, hobj, ⟨C⟩⟩ := exists_inducedComparisons_gammaOne (M := M)
  obtain ⟨hε, hμ⟩ := el_tensor (M := M) C
  let := m
  let := s
  have hh := subsingleton_cells (M := M)
  have h0 : el (zeroObj (M := M)) = 0 := rfl
  refine ⟨m, s, m, s, m, s, C, C, C, ?_⟩
  obtain ⟨bn⟩ := @nonempty_braided M _ FiniteNet _ spatialTensor.monoidalNet
    spatialTensor.symmetricNet.toBraidedCategory m s
    (zeroFunctors (M := M)).nets (obj_eq (hε.trans h0.symm))
    (fun _ _ => obj_eq ((hμ _ _).trans ((congrArg₂ (· + ·) h0 h0).trans
      ((add_zero 0).trans h0.symm))))
  obtain ⟨bd⟩ := @nonempty_braided M _ DefectObj _ spatialTensor.monoidalDefect
    spatialTensor.symmetricDefect.toBraidedCategory m s
    (zeroFunctors (M := M)).defects (obj_eq (hε.trans h0.symm))
    (fun _ _ => obj_eq ((hμ _ _).trans ((congrArg₂ (· + ·) h0 h0).trans
      ((add_zero 0).trans h0.symm))))
  obtain ⟨bs⟩ := @nonempty_braided M _ SectorObj _ spatialTensor.monoidalSector
    spatialTensor.symmetricSector.toBraidedCategory m s
    (zeroFunctors (M := M)).sectors (obj_eq (hε.trans h0.symm))
    (fun _ _ => obj_eq ((hμ _ _).trans ((congrArg₂ (· + ·) h0 h0).trans
      ((add_zero 0).trans h0.symm))))
  have hC : IsSymmetricMonoidal (gammaOne M) := C.isSymmetricMonoidal
  obtain ⟨f₀⟩ := InducedComparisons.nonempty_braided_map (A := gammaOne M) (A' := gammaOne M)
    ⟨C⟩ hC ⟨C⟩ (defectEnd (ConstantMonoidal.functor M) 0)
  obtain ⟨f₁⟩ := InducedComparisons.nonempty_braided_map (A := gammaOne M) (A' := gammaOne M)
    ⟨C⟩ hC ⟨C⟩ (defectEnd (ConstantMonoidal.functor M) 1)
  obtain ⟨g₀⟩ := InducedComparisons.nonempty_braided_map (A := gammaOne M) (A' := gammaOne M)
    ⟨C⟩ hC ⟨C⟩ (sectorEnd (ConstantMonoidal.functor M) 0)
  obtain ⟨g₁⟩ := InducedComparisons.nonempty_braided_map (A := gammaOne M) (A' := gammaOne M)
    ⟨C⟩ hC ⟨C⟩ (sectorEnd (ConstantMonoidal.functor M) 1)
  let := spatialTensor.monoidalNet
  let := spatialTensor.symmetricNet
  let := spatialTensor.monoidalDefect
  let := spatialTensor.symmetricDefect
  let := spatialTensor.monoidalSector
  let := spatialTensor.symmetricSector
  let := spatialTensor.srcBraided
  let := spatialTensor.tgtBraided
  let := spatialTensor.upperBraided
  let := spatialTensor.lowerBraided
  let : MonoidalCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋0⦌ ⦋0⦌).obj (1 : ℕ))) :=
    m
  let : SymmetricCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋0⦌ ⦋0⦌).obj (1 : ℕ))) :=
    s
  let : MonoidalCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋1⦌ ⦋0⦌).obj (1 : ℕ))) :=
    m
  let : SymmetricCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋1⦌ ⦋0⦌).obj (1 : ℕ))) :=
    s
  let : MonoidalCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋1⦌ ⦋1⦌).obj (1 : ℕ))) :=
    m
  let : SymmetricCategory (hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋1⦌ ⦋1⦌).obj (1 : ℕ))) :=
    s
  have bn' : (zeroFunctors (M := M)).nets.Braided := bn
  have bd' : (zeroFunctors (M := M)).defects.Braided := bd
  have bs' : (zeroFunctors (M := M)).sectors.Braided := bs
  have f₀' : (hoCat.map ((defectEnd (ConstantMonoidal.functor M) 0).app (1 : ℕ))).Braided := f₀
  have f₁' : (hoCat.map ((defectEnd (ConstantMonoidal.functor M) 1).app (1 : ℕ))).Braided := f₁
  have g₀' : (hoCat.map ((sectorEnd (ConstantMonoidal.functor M) 0).app (1 : ℕ))).Braided := g₀
  have g₁' : (hoCat.map ((sectorEnd (ConstantMonoidal.functor M) 1).app (1 : ℕ))).Braided := g₁
  have hh₀ : ∀ p q : hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋0⦌ ⦋0⦌).obj (1 : ℕ)),
      Subsingleton (p ⟶ q) := hh
  have hh₁ : ∀ p q : hoCat ((cellSpace (ConstantMonoidal.functor M) ⦋1⦌ ⦋0⦌).obj (1 : ℕ)),
      Subsingleton (p ⟶ q) := hh
  refine ⟨bn', bd', bs', f₀', f₁', g₀', g₁', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact fun _ => (hh _ _).elim _ _
  · exact fun _ => (hh _ _).elim _ _
  · exact fun _ => (hh _ _).elim _ _
  · exact fun _ => (hh _ _).elim _ _
  · exact ⟨NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => (hh₀ _ _).elim _ _,
      isMonoidal_of_thin hh₀ _⟩
  · exact ⟨NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => (hh₀ _ _).elim _ _,
      isMonoidal_of_thin hh₀ _⟩
  · exact ⟨NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => (hh₁ _ _).elim _ _,
      isMonoidal_of_thin hh₁ _⟩
  · exact ⟨NatIso.ofComponents (fun _ => eqToIso rfl) fun _ => (hh₁ _ _).elim _ _,
      isMonoidal_of_thin hh₁ _⟩

end Spatial

section Induced

attribute [local instance] lineMonoidal lineSymmetric

open Functor.LaxMonoidal (μ)

/-- The identity of the lines as a braided functor whose comparisons all have the sign `s`. -/
theorem exists_braided_sign (G : hoCat (lineGamma.obj (1 : ℕ)) ⥤ hoCat (lineGamma.obj (1 : ℕ)))
    (hG : G = 𝟭 _) (s : ZMod 2) :
    ∃ F : G.Braided, letI := F; ∀ X Y, lineSgn 0 (μ G X Y) = s := by
  subst hG
  refine ⟨@Functor.Braided.mk _ _ _ _ _ _ _ _ _ (Functor.CoreMonoidal.toMonoidal
    { εIso := lineLoopIso _ s
      μIso := fun X Y => lineLoopIso (X ⊗ Y) s
      μIso_hom_natural_left := fun _ _ => lineHom_ext ?_
      μIso_hom_natural_right := fun _ _ => lineHom_ext ?_
      associativity := fun _ _ _ => lineHom_ext ?_
      left_unitality := fun _ => lineHom_ext ?_
      right_unitality := fun _ => lineHom_ext ?_ }) (fun _ _ => lineHom_ext ?_),
    fun X Y => lineSgn_lineLoop _ _⟩
  all_goals simp [lineSgn_comp, lineSgn_lineLoopIso_hom, lineSgn_whiskerLeft,
    lineSgn_whiskerRight, lineSgn_associator_hom, lineSgn_leftUnitor_hom,
    lineSgn_rightUnitor_hom, lineSgn_braiding_hom, add_comm, CharTwo.add_self_eq_zero]
  exact (lineSgn_lineLoop _ _).trans (lineSgn_lineLoop _ _).symm

/-- The sign of an image under a functor equal to the identity. -/
theorem lineSgn_map_eq {G : hoCat (lineGamma.obj (1 : ℕ)) ⥤ hoCat (lineGamma.obj (1 : ℕ))}
    (hG : G = 𝟭 _) {p q : hoCat (lineGamma.obj (1 : ℕ))} (f : p ⟶ q) :
    lineSgn 0 (G.map f) = lineSgn 0 f := by
  subst hG
  rfl

/-- **Relative to given comparisons the identity of the lines is induced with the comparisons of
sign `0` and is not with those of sign `1`.** -/
theorem isInducedBraided_id_iff (C : InducedComparisons lineGamma)
    (F : (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))).Braided) (s : ZMod 2)
    (hF : letI := F
      ∀ X Y, lineSgn 0 (μ (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))) X Y) =
        s) :
    IsInducedBraided C C (𝟙 lineGamma) F ↔ s = 0 := by
  have hG : hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ)) = 𝟭 _ := hoCat.map_id _
  have hT : ∀ T : hoCat (lineGamma.obj (2 : ℕ)),
      (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (2 : ℕ))).obj T = T :=
    fun T => Functor.congr_obj (hoCat.map_id _) T
  have at_eq : ∀ {S T : hoCat (lineGamma.obj (2 : ℕ))}, S = T →
      lineSgn 0 (C.tensorIso.hom.app S) = lineSgn 0 (C.tensorIso.hom.app T) := by
    rintro S _ rfl
    rfl
  constructor
  · intro h
    have key := congrArg (lineSgn 0) (h (lineObj fun _ => (0, 0)))
    rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, lineSgn_map_eq hG, hF, lineSgn_tensorHom,
      lineSgn_eqToHom, lineSgn_eqToHom, lineSgn_eqToHom, at_eq (hT _)] at key
    simpa using key
  · rintro rfl
    intro T
    refine lineHom_ext ?_
    rw [lineSgn_comp, lineSgn_comp, lineSgn_comp, lineSgn_map_eq hG, hF, lineSgn_tensorHom,
      lineSgn_eqToHom, lineSgn_eqToHom, lineSgn_eqToHom, at_eq (hT _)]
    simp

/-- **An induced structure exists on the identity of the lines, and not every braided structure
is induced.** -/
theorem exists_isInducedBraided_and_not :
    ∃ (C : InducedComparisons lineGamma)
      (F F' : (hoCat.map ((𝟙 lineGamma : lineGamma ⟶ lineGamma).app (1 : ℕ))).Braided),
      IsInducedBraided C C (𝟙 lineGamma) F ∧ ¬ IsInducedBraided C C (𝟙 lineGamma) F' := by
  obtain ⟨C⟩ := inducedComparisons_lineSymmetric
  obtain ⟨F, hF⟩ := exists_braided_sign _ (hoCat.map_id _) 0
  obtain ⟨F', hF'⟩ := exists_braided_sign _ (hoCat.map_id _) 1
  exact ⟨C, F, F', (isInducedBraided_id_iff C F 0 hF).2 rfl,
    fun h => one_ne_zero ((isInducedBraided_id_iff C F' 1 hF').1 h)⟩

/-- **Two induced structures have the same tensorator at the images of objects over `⟨2⟩`.** -/
theorem μ_eq_of_isInducedBraided {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B'.obj (1 : ℕ)))]
    {C : InducedComparisons B} {C' : InducedComparisons B'} {θ : B ⟶ B'}
    {F F' : (hoCat.map (θ.app (1 : ℕ))).Braided} (h : IsInducedBraided C C' θ F)
    (h' : IsInducedBraided C C' θ F') (T : hoCat (B.obj (2 : ℕ))) :
    (letI := F; μ (hoCat.map (θ.app (1 : ℕ)))
        ((hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).obj T)
        ((hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).obj T)) =
      (letI := F'; μ (hoCat.map (θ.app (1 : ℕ)))
        ((hoCat.map (B.map (SegalGamma.segalMorphism 2 0))).obj T)
        ((hoCat.map (B.map (SegalGamma.segalMorphism 2 1))).obj T)) :=
  (cancel_mono ((hoCat.map (θ.app (1 : ℕ))).map (C.tensorIso.hom.app T))).1
    ((h T).trans (h' T).symm)

end Induced

/-- **The point is no model.** -/
theorem isEmpty_cnModel_point :
    IsEmpty (CNModel ((gammaConst 3).obj (AddCommMonCat.of Unit))) :=
  ⟨fun P => PresentationTests.isEmpty_cnPresentation_point.false P.toCNPresentation⟩

end StatementNotions.ConformalNets.FramedTheoryTests

end
