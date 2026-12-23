import Canon.Lemmas.CobordismGeneral.GeneralLinear.Basic
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ConstantChains
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.UniversalSpaceFiller

/-!
# Maps into a homotopy colimit made free

Let `G` act freely on the values of a diagram `F` on a category with an initial object `j₀`, let
`φ : H ⟶ G` be a map of simplicial groups, and let `a : P ⟶ F j₀` and `e : P ⟶ EG` be semilinear
along `φ`. The constant chains on `a`, paired with `e`, form a semilinear map `q` into the
homotopy colimit times `EG`. It is a weak homotopy equivalence when the composites of `a` to all
values are monomorphisms and weak homotopy equivalences, and so is its map of orbits when those
of the composites are: the product with `EG` changes neither the homotopy type nor, the action
being free, that of the orbits.

## Main results

* `CobordismGeneral.borelChain`: the map `q`, semilinear (`isSemilinear_borelChain`).
* `CobordismGeneral.isWeakEquivalence_borelChain`: it is a weak homotopy equivalence.
* `CobordismGeneral.mono_semilinearOrbitMap_borelChain`,
  `CobordismGeneral.isWeakEquivalence_semilinearOrbitMap_borelChain`: its map of orbits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HigherCat

open HigherCat.homotopyFixedPoints (universalSpace)

namespace CobordismGeneral

variable {G H : SSet.{u}} [GrpObj G] [GrpObj H] {φ : H ⟶ G}

/-- A semilinear map followed by an equivariant map of simplicial sets with an action is
semilinear. -/
theorem isSemilinear_comp_hom {P : SSet.{u}} [ModObj H P] {A B : Mod SSet.{u} G} {a : P ⟶ A.X}
    (ha : IsSemilinear φ a) (f : A ⟶ B) : IsSemilinear φ (a ≫ f.hom) := fun c h p =>
  (congrArg (f.hom.app c) (ha c h p)).trans
    ((isModHom_iff_smulApp G _ _ f.hom).1 inferInstance c (φ.app c h) (a.app c p))

/-- The projection forgetting the universal space of a simplicial group is a weak homotopy
equivalence, since the universal space contracts to its unit vertex. -/
theorem isWeakEquivalence_fst_universalSpace (X : SSet.{u}) :
    IsWeakEquivalence (fst X (universalSpace G)) := by
  have hc : IsWeakEquivalence (toUnit (universalSpace G)) :=
    isWeakEquivalence_of_homotopyInverse _
      (SSet.const (universalSpaceUnit G) : 𝟙_ SSet.{u} ⟶ universalSpace G)
      (HomotopyClass.mk_eq_of_homotopy (universalSpaceHomotopy G)).symm
      (congrArg HomotopyClass.mk (toUnit_unique _ _))
  rw [← whiskerLeft_toUnit_comp_rightUnitor_hom]
  exact (hc.tensor_left X).comp (isWeakEquivalence_of_isIso _)

variable {J : Type u} [SmallCategory J] (F : J ⥤ Mod SSet.{u} G) {j₀ : J} (hj₀ : IsInitial j₀)
  {P : SSet.{u}} [ModObj H P] (a : P ⟶ (F.obj j₀).X) (e : P ⟶ universalSpace G)

/-- The constant chains on `a`, paired with `e`: a map into the homotopy colimit made free. -/
def borelChain : P ⟶ ((borelHomotopyColimit J G).obj F).X :=
  lift (a ≫ ofObj (F ⋙ Mod.forget G) j₀) e

/-- A semilinear map followed by the constant chains is semilinear. -/
theorem isSemilinear_comp_ofObj (ha : IsSemilinear φ a) :
    IsSemilinear φ (a ≫ ofObj (F ⋙ Mod.forget G) j₀) := fun c h p =>
  (congrArg ((ofObj (F ⋙ Mod.forget G) j₀).app c) (ha c h p)).trans
    (ofObj_smulApp F j₀ (φ.app c h) (a.app c p))

variable {F a e} (ha : IsSemilinear φ a) (he : IsSemilinear φ e)

include ha he in
/-- The map into the homotopy colimit made free is semilinear. -/
theorem isSemilinear_borelChain : IsSemilinear φ (borelChain F a e) := fun c h p =>
  Prod.ext (isSemilinear_comp_ofObj F a ha c h p) (he c h p)

include hj₀ in
/-- **The map into the homotopy colimit made free is a weak homotopy equivalence** when the
composites of `a` to all values are monomorphisms and weak homotopy equivalences. -/
theorem isWeakEquivalence_borelChain (hmono : ∀ j, Mono (a ≫ (F.map (hj₀.to j)).hom))
    (hw : ∀ j, IsWeakEquivalence (a ≫ (F.map (hj₀.to j)).hom)) :
    IsWeakEquivalence (borelChain F a e) :=
  (isWeakEquivalence_fst_universalSpace _).of_comp_right
    ((congrArg IsWeakEquivalence (lift_fst (a ≫ ofObj (F ⋙ Mod.forget G) j₀) e)).mpr
      (isWeakEquivalence_comp_ofObj (F := F ⋙ Mod.forget G) hj₀ a hmono hw))

/-- The map of orbits of `a` followed by the map of orbits of a structure map is the map of
orbits of the composite. -/
theorem semilinearOrbitMap_comp_orbitDiagram_map {j : J} (f : j₀ ⟶ j) :
    semilinearOrbitMap a ha ≫ (orbitDiagram G F).map f =
      semilinearOrbitMap (a ≫ (F.map f).hom) (isSemilinear_comp_hom ha (F.map f)) := by
  ext c x
  induction x using Quot.ind with
  | _ p => rfl

/-- The map of orbits of the constant chains on `a`, read in the homotopy colimit of the orbits,
is the constant chains on the map of orbits of `a`. -/
theorem semilinearOrbitMap_comp_orbitHocolim :
    semilinearOrbitMap (a ≫ ofObj (F ⋙ Mod.forget G) j₀) (isSemilinear_comp_ofObj F a ha) ≫
        orbitHocolim G F =
      semilinearOrbitMap a ha ≫ ofObj (orbitDiagram G F) j₀ := by
  ext c x
  induction x using Quot.ind with
  | _ p => exact orbitHocolim_ofObj G F j₀ (a.app c p)

/-- The map of orbits of the map into the homotopy colimit made free, followed by the projection
forgetting the universal space, is that of the constant chains on `a`. -/
theorem semilinearOrbitMap_borelChain_comp_orbitFst :
    semilinearOrbitMap (borelChain F a e) (isSemilinear_borelChain ha he) ≫
        orbitFst G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) (universalSpace G) =
      semilinearOrbitMap (a ≫ ofObj (F ⋙ Mod.forget G) j₀) (isSemilinear_comp_ofObj F a ha) := by
  ext c x
  induction x using Quot.ind with
  | _ p => rfl

include hj₀ in
/-- **The map of orbits of the map into the homotopy colimit made free is a monomorphism** when
those of the composites of `a` are. -/
theorem mono_semilinearOrbitMap_borelChain
    (hmono : ∀ j, Mono (semilinearOrbitMap (a ≫ (F.map (hj₀.to j)).hom)
      (isSemilinear_comp_hom ha (F.map (hj₀.to j))))) :
    Mono (semilinearOrbitMap (borelChain F a e) (isSemilinear_borelChain ha he)) := by
  have : Mono (semilinearOrbitMap a ha) :=
    @mono_of_mono _ _ _ _ _ (semilinearOrbitMap a ha) ((orbitDiagram G F).map (hj₀.to j₀))
      ((congrArg Mono (semilinearOrbitMap_comp_orbitDiagram_map ha (hj₀.to j₀))).mpr (hmono j₀))
  have h : Mono (semilinearOrbitMap (a ≫ ofObj (F ⋙ Mod.forget G) j₀)
      (isSemilinear_comp_ofObj F a ha) ≫ orbitHocolim G F) := by
    rw [semilinearOrbitMap_comp_orbitHocolim ha]
    exact @mono_comp_ofObj _ _ (orbitDiagram G F) j₀ _ (semilinearOrbitMap a ha) this
  have h' : Mono (semilinearOrbitMap (borelChain F a e) (isSemilinear_borelChain ha he) ≫
      orbitFst G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) (universalSpace G)) := by
    exact (congrArg Mono (semilinearOrbitMap_borelChain_comp_orbitFst ha he)).mpr
      (mono_of_mono _ (orbitHocolim G F))
  exact mono_of_mono _
    (orbitFst G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) (universalSpace G))

include hj₀ in
/-- **The map of orbits of the map into the homotopy colimit made free is a weak homotopy
equivalence** when the values are free and the maps of orbits of the composites of `a` are
monomorphisms and weak homotopy equivalences. -/
theorem isWeakEquivalence_semilinearOrbitMap_borelChain
    (hfree : ∀ (j : J) (k : SimplexCategoryᵒᵖ) (x : (F.obj j).X.obj k),
      Function.Injective fun g : G.obj k => smulApp G (F.obj j).X g x)
    (hmono : ∀ j, Mono (semilinearOrbitMap (a ≫ (F.map (hj₀.to j)).hom)
      (isSemilinear_comp_hom ha (F.map (hj₀.to j)))))
    (hw : ∀ j, IsWeakEquivalence (semilinearOrbitMap (a ≫ (F.map (hj₀.to j)).hom)
      (isSemilinear_comp_hom ha (F.map (hj₀.to j))))) :
    IsWeakEquivalence (semilinearOrbitMap (borelChain F a e) (isSemilinear_borelChain ha he)) := by
  refine (CobordismLow.isWeakEquivalence_of_rlp
    (p := orbitFst G ((homotopyColimit J).obj (F ⋙ Mod.forget G)) (universalSpace G))
    fun i _ => rlp_monomorphisms_orbitFst (smulSimplex_injective hfree)
      (exists_universalSpace_boundary_filler G) i
      (MorphismProperty.monomorphisms.infer_property i)).of_comp_right ?_
  refine (congrArg IsWeakEquivalence
    (semilinearOrbitMap_borelChain_comp_orbitFst ha he)).mpr ?_
  have := isIso_orbitHocolim G F
  refine (isWeakEquivalence_of_isIso (orbitHocolim G F)).of_comp_right ?_
  rw [semilinearOrbitMap_comp_orbitHocolim ha]
  refine isWeakEquivalence_comp_ofObj (F := orbitDiagram G F) hj₀ _ (fun j => ?_) (fun j => ?_)
  · exact (congrArg Mono (semilinearOrbitMap_comp_orbitDiagram_map ha (hj₀.to j))).mpr (hmono j)
  · exact (congrArg IsWeakEquivalence
      (semilinearOrbitMap_comp_orbitDiagram_map ha (hj₀.to j))).mpr (hw j)

end CobordismGeneral
