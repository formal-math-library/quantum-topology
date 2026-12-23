/-
The marked plane as a site modelled by the action of the category of the plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.ReadingLaws
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAttachments
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedMulBesideReading
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SiteModel

/-!
# The model of the marked plane

When a symmetric monoidal map on marked surfaces gives the marked plane a braided module category,
the site where planes attach at the end of the marked plane is modelled by the action, for every
isotopy of associativity homotopic to a lift of the standard one.

* `pointIn`, `planeObjIn`: objects at the marked plane and at one plane.
* `pointPairIn`, `pointTripleIn`, `twoPlanesIn`: objects beside discs and at two planes.
* `nonempty_pointFstIso`: keeping the marked plane is the first projection.
* `pointModel`: the model.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
  PrTensor PrTensor.PrOp.Fam
open scoped MonoidalRightAction

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor DiskFunctor.Elements

namespace DiskFunctor.Pairing

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor hC P} {X Y Z : {D : C // P D}} (π : F.Pairing X Y Z)

attribute [local instance] Pairing.isEquivalence

/-- A natural family with given parts is that of the pairs of the parts. -/
theorem exists_valueIso {J : Type*} [Category J] {G : J ⥤ F.obj Z} {G₁ : J ⥤ F.obj X}
    {G₂ : J ⥤ F.obj Y} (e₁ : G ⋙ F.app π.fst ≅ G₁) (e₂ : G ⋙ F.app π.snd ≅ G₂) :
    ∃ c : G₁.prod' G₂ ⋙ π.value ≅ G, ∀ x,
      lift (c.inv.app x) ≫ π.proj₂ (G₁.obj x) (G₂.obj x) =
        (⟨π.snd, e₂.hom.app x⟩ : (⟨Z, G.obj x⟩ : F.Elements) ⟶ ⟨Y, G₂.obj x⟩) := by
  let E := (F.app π.fst).prod' (F.app π.snd)
  let t : (x : J) → (E.obj (π.value.obj (G₁.obj x, G₂.obj x)) ≅ E.obj (G.obj x)) := fun x =>
    π.valueIso.app (G₁.obj x, G₂.obj x) ≪≫ (Iso.prod (e₁.app x) (e₂.app x)).symm
  let c : G₁.prod' G₂ ⋙ π.value ≅ G := NatIso.ofComponents (fun x => E.preimageIso (t x))
    fun {x y} f => E.map_injective (by
      rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        Functor.map_preimage, Functor.map_preimage]
      change E.map (π.value.map ((G₁.prod' G₂).map f)) ≫ π.valueIso.hom.app _ ≫
        (Iso.prod (e₁.app y) (e₂.app y)).inv = (π.valueIso.hom.app _ ≫
          (Iso.prod (e₁.app x) (e₂.app x)).inv) ≫ E.map (G.map f)
      rw [← Category.assoc, Category.assoc _ _ (E.map (G.map f))]
      refine (congrArg (· ≫ _) (π.valueIso.hom.naturality ((G₁.prod' G₂).map f))).trans
        ((Category.assoc _ _ _).trans (congrArg (π.valueIso.hom.app _ ≫ ·) ?_))
      exact Prod.ext (e₁.inv.naturality f) (e₂.inv.naturality f))
  refine ⟨c, fun x => ?_⟩
  refine (lift_comp _ _).trans
    (congrArg (Hom.mk (X := ⟨Z, G.obj x⟩) (Y := ⟨Y, G₂.obj x⟩) π.snd) ?_)
  have hmap : E.map (c.inv.app x) = (t x).inv := E.map_preimage _
  refine (congrArg (fun g => g.2 ≫ (π.valueIso.hom.app (G₁.obj x, G₂.obj x)).2) hmap).trans ?_
  change (e₂.hom.app x ≫ (π.valueIso.inv.app (G₁.obj x, G₂.obj x)).2) ≫
    (π.valueIso.hom.app (G₁.obj x, G₂.obj x)).2 = e₂.hom.app x
  rw [Category.assoc]
  exact (congrArg (e₂.hom.app x ≫ ·)
    (congrArg Prod.snd (π.valueIso.inv_hom_id_app (G₁.obj x, G₂.obj x)))).trans (Category.comp_id _)

end DiskFunctor.Pairing

section Model

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

/-- An object of the module at the marked plane. -/
abbrev pointIn : M.carrier ⥤ (markedReading 𝔾).obj markedPlaneObj :=
  singleIn M ⋙ totalCast (readObj_markedPlane hM).symm

/-- An object of the category at one plane. -/
abbrev planeObjIn : A.carrier ⥤ (markedReading 𝔾).obj planeObj :=
  singleIn A ⋙ totalCast (readObj_plane hM).symm

/-- An object of the module and one of the category at the marked plane beside a plane. -/
abbrev pointPairIn : M.carrier × A.carrier ⥤ (markedReading 𝔾).obj markedPlaneDisk :=
  pairFunctor M A ⋙ totalCast (readObj_markedPlaneDisk hM).symm

/-- An object of the module and two of the category at the marked plane beside two planes. -/
abbrev pointTripleIn :
    (M.carrier × A.carrier) × A.carrier ⥤ (markedReading 𝔾).obj markedPlaneDisks :=
  (prod.associator M.carrier A.carrier A.carrier ⋙ tripleFunctor A M) ⋙
    totalCast (readObj_markedPlaneDisks hM).symm

/-- Two objects of the category at two planes. -/
abbrev twoPlanesIn : A.carrier × A.carrier ⥤ (markedReading 𝔾).obj twoPlanes :=
  pairFunctor A A ⋙ totalCast (readObj_twoPlanes hM).symm

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier] in
theorem pairFunctor_comp_tensorHom
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    pairFunctor A A ⋙ Hom.functor (tensorHom A hA) = tensor A.carrier ⋙ singleIn A :=
  Functor.pi_ext _ _ fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f =>
      (MonoidalCategory.tensorHom_def f.1 f.2).symm.trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm

omit [BraidedCategory A.carrier] in
theorem tripleFunctor_comp_actionLeftHom (hA : IsCocontinuousMultilinear k
      (uncurry₂ (MonoidalRightAction.curriedAction A.carrier M.carrier).flip)) :
    (prod.associator M.carrier A.carrier A.carrier ⋙ tripleFunctor A M) ⋙
        Hom.functor (actionLeftHom A M hA) =
      actFirst A.carrier M.carrier ⋙ pairFunctor M A :=
  Functor.pi_ext _ _ fun j => by
    fin_cases j
    · exact CategoryTheory.Functor.ext (fun _ => rfl) fun p q f =>
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rfl

omit [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier] in
theorem tripleFunctor_comp_mulLast
    (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))) :
    (prod.associator M.carrier A.carrier A.carrier ⋙ tripleFunctor A M) ⋙
        Hom.functor (actionTensorHom A M hA) =
      mulLast A.carrier M.carrier ⋙ pairFunctor M A :=
  congrArg (prod.associator M.carrier A.carrier A.carrier ⋙ ·)
    (tripleFunctor_comp_actionTensorHom A M hA)

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] in
theorem tripleFunctor_comp_lastTwo :
    (prod.associator M.carrier A.carrier A.carrier ⋙ tripleFunctor A M) ⋙
        Hom.functor (Hom.tripleSndThd M A A) =
      lastTwo A.carrier M.carrier ⋙ pairFunctor A A :=
  Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl

/-- Attaching is acting. -/
def pointAttachIso : pointPairIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisk)
      (Y := markedPlaneObj) dotHom ≅ actPair A.carrier M.carrier ⋙ pointIn hM :=
  castIn (arr_dotHom hM) (readObj_markedPlaneDisk hM) (readObj_markedPlane hM)
    (G := pairFunctor M A) (H := actPair A.carrier M.carrier ⋙ singleIn M) rfl

/-- The product multiplies. -/
def planesMulIso : twoPlanesIn hM ⋙ (markedReading 𝔾).app (X := twoPlanes) (Y := planeObj)
      planesMulHom ≅ tensor A.carrier ⋙ planeObjIn hM :=
  castIn (arr_planesMulHom hM) (readObj_twoPlanes hM) (readObj_plane hM)
    (pairFunctor_comp_tensorHom hM.tensor)

/-- Keeping the disc is the second projection. -/
def pointSndIso : pointPairIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisk) (Y := planeObj)
      (inertTo (markedPair markedPlane plane) (1 : Fin 2)) ≅
    CategoryTheory.Prod.snd M.carrier A.carrier ⋙ planeObjIn hM :=
  castIn (f₀ := (Hom.proj (pair M A) 1 : pair M A ⟶ single A)) (arr_inertTo_one hM)
    (readObj_markedPlaneDisk hM) (readObj_plane (A := A) hM) (pairFunctor_comp_proj_one M A)

/-- Attaching the first disc acts by the first object. -/
def pointFirstIso : pointTripleIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisks)
      (Y := markedPlaneDisk) markedDotBeside ≅ actFirst A.carrier M.carrier ⋙ pointPairIn hM :=
  castIn (arr_markedDotBeside hM) (readObj_markedPlaneDisks hM) (readObj_markedPlaneDisk hM)
    (tripleFunctor_comp_actionLeftHom hM.act)

/-- Multiplying beside the marked plane takes the product of the two objects. -/
def pointProductIso : pointTripleIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisks)
      (Y := markedPlaneDisk) markedMulBeside ≅ mulLast A.carrier M.carrier ⋙ pointPairIn hM :=
  castIn (arr_markedMulBeside hM) (readObj_markedPlaneDisks hM) (readObj_markedPlaneDisk hM)
    (tripleFunctor_comp_mulLast hM.tensor)

/-- Forgetting the marked plane keeps the two objects. -/
def pointDiscsIso : pointTripleIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisks)
      (Y := twoPlanes) (keepLastTwo markedPlane plane plane) ≅
    lastTwo A.carrier M.carrier ⋙ twoPlanesIn hM :=
  castIn (arr_keepLastTwo hM) (readObj_markedPlaneDisks hM) (readObj_twoPlanes hM)
    tripleFunctor_comp_lastTwo

variable (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)

include h in
/-- Keeping the marked plane is the first projection. -/
theorem nonempty_pointFstIso :
    Nonempty (pointPairIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisk) (Y := markedPlaneObj)
        (inertTo (markedPair markedPlane plane) (0 : Fin 2)) ≅
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ pointIn hM) := by
  obtain ⟨g₀, hg⟩ := exists_arr_eq (readHom (markedData 𝔾) (X := markedPlaneDisk)
    (Y := markedPlaneObj) (inertTo (markedPair markedPlane plane) (0 : Fin 2)))
    (readObj_markedPlaneDisk hM) (readObj_markedPlane hM)
  have hkeep : ∀ i : Fin 2, Hom.index g₀ i = some (0 : Fin 1) → i = 0 := fun i hi => by
    have h' := (index_readHom_inertTo h markedPlaneDisk (0 : Fin 2) _).1
      ((index_ne_none_of_arr_eq hg (readObj_markedPlaneDisk hM) (readObj_markedPlane hM) i).1
        (by rw [hi]; exact Option.some_ne_none _))
    exact Fin.ext (congrArg Fin.val h' :)
  obtain ⟨G, hG⟩ := exists_eval_factor g₀ (0 : Fin 2) hkeep
  have eg : pairFunctor M A ⋙ Hom.functor g₀ =
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ G ⋙ singleIn M := by
    rw [functor_eq_multi_comp_singleIn g₀, hG]
    rfl
  let e₁ : pointPairIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneDisk) (Y := markedPlaneObj)
        (inertTo (markedPair markedPlane plane) (0 : Fin 2)) ≅
      CategoryTheory.Prod.fst M.carrier A.carrier ⋙ G ⋙ pointIn hM :=
    Functor.isoWhiskerLeft (pairFunctor M A)
        (castBack hg (readObj_markedPlaneDisk hM) (readObj_markedPlane hM)) ≪≫
      Functor.isoWhiskerRight (eqToIso eg) (totalCast (readObj_markedPlane hM).symm)
  have hw : markedEmptyBeside ≫ inertTo (markedPair markedPlane plane) (0 : Fin 2) =
      𝟙 (markedOne markedPlane) :=
    addEmpty_inertTo_zero markedPlane (Surface.plane.{w + 1} false)
  let eu : pointIn hM ⋙ (markedReading 𝔾).app (X := markedPlaneObj) (Y := markedPlaneDisk)
        markedEmptyBeside ≅ CategoryTheory.Prod.sectL M.carrier (𝟙_ A.carrier) ⋙ pointPairIn hM :=
    Functor.isoWhiskerLeft (singleIn M) (castBack (arr_markedEmptyBeside hM)
        (readObj_markedPlane hM) (readObj_markedPlaneDisk hM)) ≪≫
      Functor.isoWhiskerRight (eqToIso (Functor.pi_ext (singleIn M ⋙
          Hom.functor (actionUnitHom A M))
        (CategoryTheory.Prod.sectL M.carrier (𝟙_ A.carrier) ⋙ pairFunctor M A)
        fun j => by fin_cases j <;> rfl)) (totalCast (readObj_markedPlaneDisk hM).symm)
  let e₂ : pointIn hM ≅ G ⋙ pointIn hM :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (pointIn hM)
        (((markedReading 𝔾).mapId markedPlaneObj).symm ≪≫
          (markedReading 𝔾).mapComp (D := markedPlaneObj) (D' := markedPlaneDisk)
            (D'' := markedPlaneObj) markedEmptyBeside
            (inertTo (markedPair markedPlane plane) (0 : Fin 2)) _ hw) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eu _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁
  exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft _ e₂.symm⟩

variable (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
  (α : Path (markedDotBeside.{w + 1} ≫ dotHom) (markedMulBeside ≫ dotHom))
  (υ : Path (markedEmptyBeside.{w + 1} ≫ dotHom) (𝟙 (markedOne markedPlane)))
  (l : Path dotHom.{w + 1} dotHom)

section Mor

variable (m : M.carrier) (a b : A.carrier)

/-- Attaching, on values. -/
abbrev pointAttachMor :
    (⟨markedPlaneDisk, (pointPairIn hM).obj (m, a)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨markedPlaneObj, (pointIn hM).obj (m ⊙ᵣ a)⟩ :=
  familyMor (X := markedPlaneDisk) (Y := markedPlaneObj) (pointAttachIso hM) (m, a)

/-- Keeping the disc, on values. -/
abbrev pointSndMor :
    (⟨markedPlaneDisk, (pointPairIn hM).obj (m, a)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨planeObj, (planeObjIn hM).obj a⟩ :=
  familyMor (X := markedPlaneDisk) (Y := planeObj) (pointSndIso hM) (m, a)

/-- Attaching the first disc, on values. -/
abbrev pointFirstMor :
    (⟨markedPlaneDisks, (pointTripleIn hM).obj ((m, a), b)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨markedPlaneDisk, (pointPairIn hM).obj (m ⊙ᵣ a, b)⟩ :=
  familyMor (X := markedPlaneDisks) (Y := markedPlaneDisk) (pointFirstIso hM) ((m, a), b)

/-- Multiplying beside the marked plane, on values. -/
abbrev pointProductMor :
    (⟨markedPlaneDisks, (pointTripleIn hM).obj ((m, a), b)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨markedPlaneDisk, (pointPairIn hM).obj (m, a ⊗ b)⟩ :=
  familyMor (X := markedPlaneDisks) (Y := markedPlaneDisk) (pointProductIso hM) ((m, a), b)

/-- Forgetting the marked plane, on values. -/
abbrev pointDiscsMor :
    (⟨markedPlaneDisks, (pointTripleIn hM).obj ((m, a), b)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨twoPlanes, (twoPlanesIn hM).obj (a, b)⟩ :=
  familyMor (X := markedPlaneDisks) (Y := twoPlanes) (pointDiscsIso hM) ((m, a), b)

/-- The product of two planes, on values. -/
abbrev planesMulMor :
    (⟨twoPlanes, (twoPlanesIn hM).obj (a, b)⟩ : (markedReading 𝔾).Elements) ⟶
      ⟨planeObj, (planeObjIn hM).obj (a ⊗ b)⟩ :=
  familyMor (X := twoPlanes) (Y := planeObj) (planesMulIso hM) (a, b)

end Mor

/-- The readings of a composite with its long side renamed. -/
theorem tri_markedReadComp_eq {X Y Z : {_X : coveringClass.{w + 1}.Wide // True}} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1} (hw : f ≫ g = e) :
    (⟨readObj (markedData 𝔾) X, readObj (markedData 𝔾) Y, readObj (markedData 𝔾) Z,
        readHom (markedData 𝔾) f, readHom (markedData 𝔾) g, readHom (markedData 𝔾) e,
        readComp (markedData 𝔾) f g e hw⟩ : Tri k) =
      ⟨readObj (markedData 𝔾) X, readObj (markedData 𝔾) Y, readObj (markedData 𝔾) Z,
        readHom (markedData 𝔾) f, readHom (markedData 𝔾) g, readHom (markedData 𝔾) (f ≫ g),
        readComp (markedData 𝔾) f g (f ≫ g) rfl⟩ := by
  subst hw
  rfl

/-- Multiplying beside the marked plane and keeping the disc is keeping the discs and
multiplying. -/
theorem point_product_snd (m : M.carrier) (a b : A.carrier) :
    pointProductMor hM m a b ≫ pointSndMor hM m (a ⊗ b) =
      pointDiscsMor hM m a b ≫ planesMulMor hM a b := by
  have hw : markedMulBeside.{w + 1} ≫ inertTo (markedPair markedPlane plane) (1 : Fin 2) =
      keepLastTwo markedPlane plane plane ≫ planesMulHom :=
    joinLast_inertTo_one _ _ _ (hits_id _) _ disjoint_halves
      fun _ hq => absurd hq (Finset.notMem_empty _)
  refine (Hom.comp_eq _ _ hw).trans (Eq.trans (congrArg (Hom.mk _) ?_) (Hom.comp_eq _ _ rfl).symm)
  have key := castIn_composites_id
    ((tri_markedReadComp_eq (X := markedPlaneDisks) (Y := markedPlaneDisk) (Z := planeObj)
      hw).trans (tri_markedMul_forget hM)) (tri_forget_planesMul hM)
    (readObj_markedPlaneDisks hM) (readObj_markedPlaneDisk hM) (readObj_twoPlanes hM)
    (readObj_plane (A := A) hM) (arr_markedMulBeside hM) (arr_inertTo_one hM) (arr_keepLastTwo hM)
    (arr_planesMulHom hM) (G₁ := pairFunctor M A) (G₁' := pairFunctor A A)
    (N := mulLast A.carrier M.carrier) (N' := lastTwo A.carrier M.carrier)
    (tripleFunctor_comp_mulLast hM.tensor) (pairFunctor_comp_proj_one M A)
    tripleFunctor_comp_lastTwo (pairFunctor_comp_tensorHom hM.tensor) ((m, a), b) rfl
  refine Eq.trans ?_ key
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact ((congrArg (_ ≫ ·) (map_eqToHom_self (totalCast (readObj_plane hM).symm) rfl)).trans
    (Category.comp_id _)).symm

/-- A comparison taken out of the short side of two composites. -/
theorem composites_move_inv {D : Type*} [Category D] {x y₁ z₁ w₁ w₂ x' y₂ z₂ : D} {r : x ⟶ y₁}
    {l : y₁ ⟶ z₁} {l' : z₁ ⟶ w₁} {ζ : w₁ ⟶ w₂} {ζ' : w₂ ⟶ w₁} {p : x ⟶ x'} {r' : x' ⟶ y₂}
    {m : y₂ ⟶ z₂} {m' : z₂ ⟶ w₂} (key : r ≫ l ≫ l' ≫ ζ = p ≫ r' ≫ m ≫ m')
    (hζ : ζ ≫ ζ' = 𝟙 w₁) : (p ≫ r' ≫ m ≫ m') ≫ ζ' = r ≫ l ≫ l' := by
  rw [← key]
  simp only [Category.assoc, hζ, Category.comp_id]

variable {γ : Path (markedMulBeside.{w + 1} ≫ dotHom) (markedDotBeside ≫ dotHom)}
  (hγ : ∀ t, forgetFam.map (γ t).1 ≍ Mfld2Op.attachAssocPath _ Surface.isProperAtEnd_id t)
  (hα : α.symm.Homotopic γ)

include hγ hα in
/-- Along an isotopy homotopic to a lift of the standard one, attaching twice is attaching the
product up to the associator. -/
theorem point_assoc_eq (m : M.carrier) (a b : A.carrier) :
    Elements.move (pointFirstMor hM m a b ≫ pointAttachMor hM (m ⊙ᵣ a) b) α ≫
        Elements.lift ((pointIn hM).map (αᵣ m a b).inv) =
      pointProductMor hM m a b ≫ pointAttachMor hM m (a ⊗ b) := by
  refine (comp_lift _ _).trans (Eq.trans (congrArg (Hom.mk
    (X := (⟨markedPlaneDisks, (pointTripleIn hM).obj ((m, a), b)⟩ : (markedReading 𝔾).Elements))
    (Y := (⟨markedPlaneObj, (pointIn hM).obj (m ⊙ᵣ a ⊗ b)⟩ : (markedReading 𝔾).Elements))
    (markedMulBeside.{w + 1} ≫ dotHom)) ?_)
    (Hom.comp_eq (pointProductMor hM m a b) (pointAttachMor hM m (a ⊗ b)) rfl).symm)
  obtain ⟨e, u, hT, hT'⟩ := exists_tri_markedAssoc hM γ hγ
  have key := castIn_composites (κ := actionAssocCell A M hM.tensor hM.act) hT hT'
    (readObj_markedPlaneDisks hM) (readObj_markedPlaneDisk hM) (readObj_markedPlane hM)
    (arr_markedMulBeside hM) (arr_markedDotBeside hM) (arr_dotHom hM)
    (G₁ := pairFunctor M A) (H := actPair A.carrier M.carrier ⋙ singleIn M)
    (N := mulLast A.carrier M.carrier) (N₂ := actFirst A.carrier M.carrier)
    (tripleFunctor_comp_mulLast hM.tensor)
    (tripleFunctor_comp_actionLeftHom hM.act) rfl ((m, a), b)
    ((singleIn M).map (αᵣ m a b).hom) (singleIn_map_assoc hM.tensor hM.act m a b _ _)
  rw [cellApp_comp, Category.assoc] at key
  rw [← readPath_congr (markedData 𝔾) hα] at key
  exact composites_move_inv key ((pointIn hM).mapIso (αᵣ m a b)).hom_inv_id

/-- The marked plane modelled by the action, for coordinates of two planes. -/
def pointModel
    (c : (pointIn hM).prod (planeObjIn hM) ⋙
        (pairPairing h hG markedPlane plane).value ≅ pointPairIn hM)
    (hc : ∀ p : M.carrier × A.carrier,
      lift (c.inv.app p) ≫ (pairPairing h hG markedPlane plane).proj₂ ((pointIn hM).obj p.1)
          ((planeObjIn hM).obj p.2) =
        pointSndMor hM p.1 p.2)
    (dc : (planeObjIn hM).prod (planeObjIn hM) ⋙ (pairPairing h hG plane plane).value ≅
      twoPlanesIn hM) :
    (markedInSite h hG β α υ l).Model (planeObjIn hM) (pointIn hM) where
  pairModel := pointPairIn hM
  tripleModel := pointTripleIn hM
  discsModel := twoPlanesIn hM
  coord := c
  discCoord := dc
  attachIso := pointAttachIso hM
  mulMapIso := planesMulIso hM
  firstIso := pointFirstIso hM
  productIso := pointProductIso hM
  discsIso := pointDiscsIso hM
  product_snd m a b :=
    (congrArg (fun t => _ ≫ t) (hc (m, a ⊗ b))).trans (point_product_snd hM m a b)
  assoc_eq m a b := point_assoc_eq hM α hγ hα m a b

include h hG in
/-- There are coordinates at the marked plane beside a plane. -/
theorem exists_pointCoord :
    ∃ c : (pointIn hM).prod (planeObjIn hM) ⋙
        (pairPairing h hG markedPlane plane).value ≅ pointPairIn hM,
      ∀ p : M.carrier × A.carrier,
      lift (c.inv.app p) ≫ (pairPairing h hG markedPlane plane).proj₂ ((pointIn hM).obj p.1)
          ((planeObjIn hM).obj p.2) =
        pointSndMor hM p.1 p.2 := by
  obtain ⟨e₁⟩ := nonempty_pointFstIso hM h
  exact (pairPairing h hG markedPlane plane).exists_valueIso e₁ (pointSndIso hM)

end Model

end FactorizationHomology.Bridge

end
