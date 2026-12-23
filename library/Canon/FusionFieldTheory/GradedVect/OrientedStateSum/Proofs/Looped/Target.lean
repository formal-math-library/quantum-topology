/-
The looped target of a presentation that is strict at the unit.
-/
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Scalar.Product

/-!
# The bimodule functors of `Vect` as the closed cells of dimension two

For a presentation strict at the unit, the bimodule functors from `Vect` to itself and their
transformations are the homotopy category of the twofold looping at the unit, so of the closed
cells of dimension two of the target and, along its resolution, of the resolution.

## Main definitions and results

* `FusionFieldTheory.loopToResolution`: the twofold looping at the unit in the closed cells of
  the resolution.
* `FusionFieldTheory.loopedTarget`: the bimodule functors of `Vect` in these closed cells.
* `FusionFieldTheory.isSegalSpace_and_isEquivalence_loopToResolution`: the map from the twofold
  looping is an equivalence into a Segal space.
* `FusionFieldTheory.isEquivalence_loopedTarget`: it is an equivalence.
* `FusionFieldTheory.loopedTarget_obj_id`, `FusionFieldTheory.loopedTarget_map`: its values at
  the identity functor and at a transformation of it.
* `FusionFieldTheory.loopedTarget_map_scalar`: its value at a scalar, by the loop of the scalar.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

universe w

namespace FusionFieldTheory

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (e : (A.obj (0 : ℕ)).Obj)

/-- The twofold looping at the unit, in the closed cells of dimension two of the resolution. -/
def loopToResolution : iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶
    closedCells 2 (n := 1) (symmMonoidalFun.resolution A) :=
  closedCells.ofLoop 2 (n := 1) A e ≫
    closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit A)

/-- The image of the iterated identity of the unit is the image of the unit closed cell. -/
theorem objMap_loopToResolution
    (b : (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    objMap (loopToResolution A e) b =
      objMap (closedCellsMap 2 (n := 1) (symmMonoidalFun.resolutionUnit (n := 1 + 2) A))
        (objMap (closedCells.ofLoop 2 (n := 1) A e) b) :=
  rfl

variable {A e}

/-- After transport along an equality of pointed diagrams and a map, the distinguished object and
its arrows go to the classes of their images. -/
theorem hoCat_map_eqToHom_comp {C : Type*} [Category C] {V W Y : NUpleSimplicialSpace.{w} 1}
    {v : V.Obj} {b : W.Obj}
    (h : (⟨V, v⟩ : Σ U : NUpleSimplicialSpace.{w} 1, U.Obj) = ⟨W, b⟩) (p : V = W) (g : W ⟶ Y)
    (F : C ⥤ hoCat V) {c : C} (hc : F.obj c = hoCat.mk v) :
    (F ⋙ hoCat.map (eqToHom p ≫ g)).obj c = hoCat.mk (objMap g b) ∧
      ∀ (u : c ⟶ c) (a : (V.homSpace v v).Obj), HEq (F.map u) (hoCat.homMk a) →
        ∀ l : (W.homSpace b b).Obj, HEq l a →
          HEq ((F ⋙ hoCat.map (eqToHom p ≫ g)).map u)
            (hoCat.homMk (objMap (homSpaceMap g b b) l)) := by
  cases h
  refine ⟨?_, fun u a hu l hl => ?_⟩ <;>
    simp only [eqToHom_refl, Category.id_comp, Functor.comp_obj, Functor.comp_map]
  · rw [hc]
    rfl
  · cases hl
    have key : ∀ {d d' : hoCat V} (r : d ⟶ d') (q : hoCat.mk v ⟶ hoCat.mk v),
        d = hoCat.mk v → d' = hoCat.mk v → HEq r q →
          HEq ((hoCat.map g).map r) ((hoCat.map g).map q) := by
      rintro _ _ r q rfl rfl h'
      cases h'
      rfl
    exact (key _ _ hc hc hu).trans (heq_of_eq (hoCat.map_map_homMk g a))

variable {k : Type w} [Field k] [PerfectField k] (P : TCPresentation k A)
  (hP : P.IsStrictAtUnit e)

include hP in
/-- The identity functor of `Vect` is labelled by the iterated identity of the unit in the
twofold looping. -/
theorem sigma_twoHom_unit :
    (⟨twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
        (P.one (FinBimodCat.regular (FinTensorCat.vect k))),
      P.two (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))⟩ :
        Σ W : NUpleSimplicialSpace.{w} 1, W.Obj) =
      ⟨iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)),
        iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))⟩ :=
  (sigma_iteratedLooping_two (A.obj (1 : ℕ)) hP.1 hP.2.1 hP.2.2).symm

include hP in
/-- The space of 2-morphisms from the unit to itself is the twofold looping at the unit. -/
theorem twoHom_unit :
    twoHom (A.obj (1 : ℕ)) (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
        (P.one (FinBimodCat.regular (FinTensorCat.vect k))) =
      iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) :=
  congrArg Sigma.fst (sigma_twoHom_unit P hP)

/-- The bimodule functors from `Vect` to itself, read in the closed cells of dimension two of the
resolution of the target. -/
def loopedTarget : (FinBimodCat.regular (FinTensorCat.vect k) ⟶
      FinBimodCat.regular (FinTensorCat.vect k)) ⥤
    hoCat (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)) :=
  threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k)) ⋙
    hoCat.map (eqToHom (twoHom_unit P hP) ≫ loopToResolution A e)

include hP in
/-- The closed cells of dimension two of the resolution of the target are a Segal space, and the
map to them from the twofold looping at the unit is an equivalence of homotopy categories. -/
theorem isSegalSpace_and_isEquivalence_loopToResolution :
    IsSegalSpace (closedCells 2 (n := 1) (symmMonoidalFun.resolution A)).zeroSlice ∧
      (hoCat.map (eqToHom (twoHom_unit P hP) ≫ loopToResolution A e)).IsEquivalence := by
  have hX := isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_oneHom P (FinTensorCat.vect k) (FinTensorCat.vect k))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
    (P.one (FinBimodCat.regular (FinTensorCat.vect k)))
  have kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M) :=
    fun m M => (P.monoidal.1.1 m).1.kanComplex_obj 0 M.unop
  have kR := kanComplex_closedCells_obj 2 (n := 1) (symmMonoidalFun.resolution A)
    fun _ _ => inferInstance
  have h := isEquivalence_hoCat_map_of_levelwise
    (eqToHom (twoHom_unit P hP) ≫ loopToResolution A e)
    (fun K => hX.2.1 K.unop) kR fun K =>
      (isWeakEquivalence_of_isIso _).comp
        ((closedCells.isWeakEquivalence_ofLoop_app 2 (n := 1) A e kA
          P.monoidal.1.isWeakEquivalence_toUnit_obj_zero K).comp
          (isWeakEquivalence_closedCellsMap_app 2 (n := 1) _ kA (fun _ _ => inferInstance)
            (fun _ _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _) K))
  exact ⟨h.1.1 hX.1.isSegalSpace_zeroSlice, h.2 (h.1.1 hX.1.isSegalSpace_zeroSlice)⟩

/-- The looped target is an equivalence. -/
theorem isEquivalence_loopedTarget : (loopedTarget P hP).IsEquivalence := by
  have := (isSegalSpace_and_isEquivalence_loopToResolution P hP).2
  have := isEquivalence_threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
    (FinBimodCat.regular (FinTensorCat.vect k))
  exact Functor.isEquivalence_trans _ _

/-- The identity functor goes to the unit closed cell. -/
theorem loopedTarget_obj_id :
    (loopedTarget P hP).obj (𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) =
      hoCat.mk (objMap (loopToResolution A e)
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) :=
  (hoCat_map_eqToHom_comp (sigma_twoHom_unit P hP) (twoHom_unit P hP) (loopToResolution A e)
    (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k)))
    (c := 𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) rfl).1

/-- A transformation of the identity functor goes to the class of its 3-morphism, read as an
arrow of the twofold looping and carried to the closed cells of the resolution. -/
theorem loopedTarget_map (η : (𝟙 (FinBimodCat.regular (FinTensorCat.vect k)) :
      FinBimodCat.regular (FinTensorCat.vect k) ⟶ FinBimodCat.regular (FinTensorCat.vect k)) ⟶
        𝟙 (FinBimodCat.regular (FinTensorCat.vect k)))
    (l : ((iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
      (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
      (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))).Obj)
    (hl : HEq l (P.three η)) :
    (loopedTarget P hP).map η = eqToHom (loopedTarget_obj_id P hP) ≫
      hoCat.homMk (objMap (homSpaceMap (loopToResolution A e)
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))) l) ≫
      eqToHom (loopedTarget_obj_id P hP).symm :=
  (conj_eqToHom_iff_heq _ _ (loopedTarget_obj_id P hP) (loopedTarget_obj_id P hP)).2
    ((hoCat_map_eqToHom_comp (sigma_twoHom_unit P hP) (twoHom_unit P hP) (loopToResolution A e)
      (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
        (FinBimodCat.regular (FinTensorCat.vect k)))
      (c := 𝟙 (FinBimodCat.regular (FinTensorCat.vect k))) rfl).2 η (P.three η) HEq.rfl l hl)

/-- The threefold looping consists of the arrows from the iterated identity to itself in the
twofold looping. -/
theorem iteratedLooping_three_eq_homSpace (X : NUpleSimplicialSpace.{w} 3) (x : X.Obj) :
    iteratedLooping 3 (n := 0) X x = (iteratedLooping 2 (n := 1) X x).homSpace
      (iteratedLooping.base 2 (n := 1) X x) (iteratedLooping.base 2 (n := 1) X x) :=
  rfl

omit [Field k] [PerfectField k] in
/-- The threefold looping at the unit, as values at loops read it, in the twofold looping. -/
theorem iteratedLooping_three_gammaBase_eq_homSpace :
    iteratedLooping 3 (n := 0) (Functor.obj (D := NUpleSimplicialSpace.{w} (0 + 3)) A (1 : ℕ))
        (gammaBase (n := 0 + 3) A e (1 : ℕ)) =
      (iteratedLooping 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).homSpace
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) :=
  iteratedLooping_three_eq_homSpace (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))

/-- A scalar goes to the class of its threefold loop, carried to the closed cells of the
resolution. -/
theorem loopedTarget_map_scalar (z : k) :
    (loopedTarget P hP).map
        (TCPresentation.IsScalarValue.scalar (FinBimodCat.regular (FinTensorCat.vect k)) z) =
      eqToHom (loopedTarget_obj_id P hP) ≫
      hoCat.homMk (objMap (homSpaceMap (loopToResolution A e)
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)))
        (iteratedLooping.base 2 (n := 1) (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))))
        (cast (congrArg NUpleSimplicialSpace.Obj iteratedLooping_three_gammaBase_eq_homSpace)
          (scalarLoop P hP z))) ≫
      eqToHom (loopedTarget_obj_id P hP).symm :=
  loopedTarget_map P hP _ _ ((cast_heq _ _).trans (heq_scalarLoop P hP z))

end FusionFieldTheory
