/-
The product of labels of the planes as the tensor product at two planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.LabelTensor
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedDiscLabels
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSiteModel

/-!
# The product of labels at two planes

When the product at strips of coordinates is the tensor product of the reading, the product of
labelled planes is the tensor product of the module category at two planes, for a suitable choice
of the objects of pairs there.

* `pairObjFunctor`: two labels as labels of two planes.
* `exists_twoPlanesIso`: the tensor products at two planes agree.
* `exists_planesCoord`: the choice of objects of pairs.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve PrTensor
  PrTensor.PrOp.Fam FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor DiskFunctor.Elements PlaneCoordinates

/-- Two labels as labels of two planes. -/
def pairObjFunctor (A : Type*) [Category A] : A × A ⥤ (Fin 2 → A) where
  obj p := pairObj p.1 p.2
  map f := pairHom f.1 f.2
  map_id p := funext fun i => by fin_cases i <;> rfl
  map_comp f g := funext fun i => by fin_cases i <;> rfl

/-- Cancelling the last of four morphisms and replacing the second. -/
theorem comp_comp_cancel_eq {E : Type*} [Category E] {x y z z' t : E} {l : x ⟶ y} {P : y ⟶ z}
    {e' : z ⟶ z'} {e : z' ⟶ z} {q : y ⟶ t} {Q : t ⟶ z} {r : x ⟶ t} (he : e' ≫ e = 𝟙 z)
    (hP : P = q ≫ Q) (hr : l ≫ q = r) : ((l ≫ P) ≫ e') ≫ e = r ≫ Q := by
  rw [Category.assoc, he, Category.comp_id, hP, ← Category.assoc, hr]

section Generic

universe v vA uA vC uC

variable {C' : Type uC} [Category.{vC} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {F : DiskFunctor.{v, v + 1} hC' P'}
  {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {Φ : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) ⥤ C'}
  {hΦ : ∀ X Y : OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false), Continuous fun f : X ⟶ Y => Φ.map f}
  {hP : ∀ X, P X → P' (Φ.obj X)} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates (F.comap (hC := hC) Φ hΦ hP) A}

/-- The product at strips in given objects, as a morphism. -/
theorem comapHom_fibre_eq (T : StripMultiplication K)
    {J : (Fin 2 → A) ⥤ (F.comap (hC := hC) Φ hΦ hP).obj (K.planesObj 2)}
    {I : A ⥤ (F.comap (hC := hC) Φ hΦ hP).obj (K.planesObj 1)}
    {μ : J ⋙ (F.comap (hC := hC) Φ hΦ hP).app (X := K.planesObj 2) (Y := K.planesObj 1)
      mulMap.toHom ≅ tensorAt 0 1 ⋙ I} {η : K.one ≅ I} {η₂ : K.mult 2 ≅ J}
    (hx : ∀ x, T.mul.hom.app x =
      ((F.comap (hC := hC) Φ hΦ hP).app (X := K.planesObj 2) (Y := K.planesObj 1)
        mulMap.toHom).map (η₂.hom.app x) ≫ μ.hom.app x ≫
          η.inv.app ((tensorAt (0 : Fin 2) 1).obj x))
    (x : Fin 2 → A) :
    comapHom (T.mulS x) =
      (lift (F := F) (X := comapObj Φ hP (K.planesObj 2)) (η₂.hom.app x) ≫
          (⟨Φ.map mulMap.toHom, μ.hom.app x⟩ :
            (⟨comapObj Φ hP (K.planesObj 2), J.obj x⟩ : F.Elements) ⟶
              ⟨comapObj Φ hP (K.planesObj 1), I.obj ((tensorAt (0 : Fin 2) 1).obj x)⟩)) ≫
        lift (F := F) (X := comapObj Φ hP (K.planesObj 1))
          (η.inv.app ((tensorAt (0 : Fin 2) 1).obj x)) := by
  refine Eq.trans ?_ ((congrArg (· ≫ _) (lift_comp _ _)).trans (comp_lift _ _)).symm
  exact congrArg (Hom.mk (F := F) (X := comapElement (K.pt 2 x))
    (Y := comapElement (K.val _)) (Φ.map mulMap.toHom)) ((hx x).trans (Category.assoc _ _ _).symm)

variable {D : F.DiscOperations}

/-- Objects of pairs along which the product of labels is a given one. -/
theorem DiscLabels.exists_coord (L : DiscLabels D K) (S : StripMultiplication K)
    {I : A ⥤ F.obj D.disc} {G : A × A ⥤ F.obj D.two} (lη : L.label ≅ I)
    (μ : G ⋙ F.app D.mulMap ≅ tensor A ⋙ I)
    (ν : (pairObjFunctor A ⋙ K.mult 2) ⋙
      F.app (X := comapObj Φ hP (K.planesObj 2)) L.ofTwo ≅ G)
    (hν : ∀ a b : A, L.readLabel (a := a ⊗ b) (S.mulS (pairObj a b)) ≫ lift (lη.hom.app (a ⊗ b)) =
      familyMor (X := comapObj Φ hP (K.planesObj 2)) ν (a, b) ≫ familyMor μ (a, b)) :
    ∃ dc : I.prod I ⋙ D.pair.value ≅ G, ∀ a b : A,
      (D.mul.map (lη.hom.app a)).app (L.label.obj b) ≫
          (D.mul.obj (I.obj a)).map (lη.hom.app b) ≫
            (F.app D.mulMap).map (dc.hom.app (a, b)) ≫ μ.hom.app (a, b) =
        (L.mulIso S a b).hom ≫ lη.hom.app (a ⊗ b) := by
  let q : ∀ p : A × A, comapElement (K.pt 2 (pairObj p.1 p.2)) ⟶
      (⟨D.two, G.obj p⟩ : F.Elements) :=
    fun p => familyMor (X := comapObj Φ hP (K.planesObj 2)) ν p
  have hq : ∀ p, @IsIso _ _ (no_index _) (no_index _) (Hom.fibre (q p)) := fun p =>
    isIso_familyMor (X := comapObj Φ hP (K.planesObj 2)) ν p
  have hP' : ∀ a b, @IsIso _ _ (no_index _) (no_index _) (Hom.fibre (L.pairMor a b)) := fun a b =>
    L.isIso_pairMor a b
  let δ : ∀ p : A × A, D.pair.value.obj (L.label.obj p.1, L.label.obj p.2) ≅ G.obj p := fun p =>
    @pathCompare _ _ _ _ _ _ _ _ _ _ (L.pairMor p.1 p.2) (q p) (hP' p.1 p.2) (hq p) (Path.refl _)
  have hδ : ∀ p, L.pairMor p.1 p.2 ≫ lift (δ p).hom = q p := fun p => by
    have := hq p
    have := hP' p.1 p.2
    refine Eq.trans ?_ (move_comp_lift_pathCompare (n := L.pairMor p.1 p.2) (n' := q p)
      (Path.refl _))
    exact congrArg (· ≫ _) (move_refl (L.pairMor p.1 p.2)).symm
  let δn : L.label.prod L.label ⋙ D.pair.value ≅ G := NatIso.ofComponents δ fun {p p'} g => by
    have := hP' p.1 p.2
    refine lift_injective_comp (L.pairMor p.1 p.2) ?_
    refine (congrArg (_ ≫ ·) (lift_comp_lift _ _).symm).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (lift_comp_lift _ _))
    refine Eq.trans ?_ ((congrArg (· ≫ _) (hδ p)).symm.trans (Category.assoc _ _ _))
    refine Eq.trans ?_ (lift_familyMor ν g)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (hδ p'))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (· ≫ lift (δ p').hom) ((L.pairMor_natural g.1 g.2).symm.trans
      (congrArg (· ≫ _) (comapHom_lift _)))
  refine ⟨Functor.isoWhiskerRight (NatIso.prod lη.symm lη.symm) D.pair.value ≪≫ δn, fun a b => ?_⟩
  have hc : D.pair.value.map (show (L.label.obj a, L.label.obj b) ⟶ (I.obj a, I.obj b) from
        (lη.hom.app a, lη.hom.app b)) ≫
      (Functor.isoWhiskerRight (NatIso.prod lη.symm lη.symm) D.pair.value ≪≫ δn).hom.app (a, b) =
      (δ (a, b)).hom := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (δ (a, b)).hom) ?_).trans
      (Category.id_comp _))
    exact (D.pair.value.map_comp _ _).symm.trans ((congrArg D.pair.value.map
      (Prod.ext (lη.hom_inv_id_app a) (lη.hom_inv_id_app b))).trans (D.pair.value.map_id _))
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (D.pair.map_value_eq D.mulMap (lη.hom.app a) (lη.hom.app b)).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((F.app D.mulMap).map_comp _ _).symm).trans ?_)
  rw [hc]
  have := hP' a b
  refine lift_injective_comp (L.pairMor a b ≫ D.toMul _ _) ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (L.pairMor a b ≫ ·) ((comp_lift _ _).trans (Eq.trans
    (congrArg (Hom.mk (X := D.pair.pt (L.label.obj a) (L.label.obj b))
      (Y := ⟨D.disc, _⟩) D.mulMap) (Category.id_comp _))
    (lift_comp (δ (a, b)).hom (familyMor μ (a, b))).symm))).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ familyMor μ (a, b)) (hδ (a, b)))).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (L.pairMor a b ≫ _) ≫ t) (lift_comp_lift _ _))
  refine (hν a b).symm.trans ?_
  exact (congrArg (· ≫ _) ((L.comp_mulIso S a b).symm.trans (Category.assoc _ _ _).symm)).trans
    (Category.assoc _ _ _)

end Generic

variable {k : Type w} [Field k]

theorem pairObjFunctor_comp_pairLabels (A : CategoryTheory.Pr.{w, w, w + 1} k) :
    pairObjFunctor A.carrier ⋙ pairLabels A = pairFunctor A A :=
  Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl

/-- Casting at equal objects. -/
theorem castIn_app_congr {C C' : Type*} [Category C] [Category C'] {X X₀ Y Y₀ : PrOp.Fam.{w} k}
    {f : X ⟶ Y} {f₀ : X₀ ⟶ Y₀} (hm : (⟨X, Y, f⟩ : Arr k) = ⟨X₀, Y₀, f₀⟩) (hX : X = X₀)
    (hY : Y = Y₀) {G : C ⥤ X₀.total} {G' : C' ⥤ X₀.total} {H : C ⥤ Y₀.total}
    {H' : C' ⥤ Y₀.total} (hG : G ⋙ Hom.functor f₀ = H) (hG' : G' ⋙ Hom.functor f₀ = H')
    {x : C} {y : C'} (e : G.obj x = G'.obj y) (e' : H.obj x = H'.obj y) :
    (castIn hm hX hY hG).hom.app x ≫ (totalCast hY.symm).map (eqToHom e') =
      (Hom.functor f).map ((totalCast hX.symm).map (eqToHom e)) ≫
        (castIn hm hX hY hG').hom.app y := by
  subst hX hY
  obtain rfl : f = f₀ := by simpa using hm
  subst hG hG'
  simp [castIn, castBack_app_refl, eqToHom_map]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

/-- Morphisms out of equal families agree when their components do. -/
theorem markedHom_heq {n : ℕ} {Q Q' : Fin n → MarkedPointSurface.{w + 1}} (e : Q = Q')
    {Y : coveringClass.{w + 1}.Wide} {F : (⟨⟨n, Q⟩⟩ : coveringClass.{w + 1}.Wide) ⟶ Y}
    {G : (⟨⟨n, Q'⟩⟩ : coveringClass.{w + 1}.Wide) ⟶ Y} (h : ∀ i, F.1.1 i ≍ G.1.1 i) : F ≍ G := by
  subst e
  exact heq_of_eq (markedHom_ext fun i => eq_of_heq (h i))

/-- Two planes without marks are the pair of planes. -/
theorem unmarkedFamilies_planes_two :
    (fun i => (unmarkedFamilies.obj (planes.{w + 1} 2)).fam.2 i) =
      (markedPair plane.{w + 1} plane).fam.2 :=
  funext fun (i : Fin 2) => by fin_cases i <;> rfl

/-- The morphism to the pair of planes is an identity. -/
theorem planesPairHom_heq :
    planesPairHom.{w} ≍ 𝟙 (markedPair plane.{w + 1} plane) :=
  markedHom_heq unmarkedFamilies_planes_two fun (i : Fin 2) => by fin_cases i <;> exact HEq.rfl

theorem twoPlanes_eq :
    (⟨unmarkedFamilies.obj (planes.{w + 1} 2), trivial⟩ :
      {_X : coveringClass.{w + 1}.Wide // True}) = twoPlanes :=
  Subtype.ext (congrArg (fun Q => (⟨⟨2, Q⟩⟩ : coveringClass.{w + 1}.Wide))
    unmarkedFamilies_planes_two)

variable {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
  {A M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier}
  (hM : IsMarkedPointModuleOf ((Disk2MkdOp.{w + 1}).ι ≫ 𝔾) A M E)

/-- At a family equal to two planes, the tensor product read there is that of two planes. -/
theorem exists_twoPlanesIso {Z : {_X : coveringClass.{w + 1}.Wide // True}} (hZ : Z = twoPlanes)
    (u : Z.1 ⟶ markedPair plane.{w + 1} plane) (hu : u ≍ 𝟙 (markedPair plane.{w + 1} plane))
    (f : Z.1 ⟶ markedOne plane) (hw : u ≫ planesMulHom = f)
    {hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
    (hm : (⟨_, _, readHom (markedData 𝔾) (X := Z) (Y := planeObj) f⟩ : Arr k) =
      ⟨_, _, tensorHom A hA⟩)
    (e₂ : readObj (markedData 𝔾) Z = pair A A)
    (eA : readObj (markedData 𝔾) planeObj.{w} = single A) :
    ∃ ν : (pairObjFunctor A.carrier ⋙ pairLabels A ⋙ totalCast e₂.symm) ⋙
        (markedReading 𝔾).app (X := Z) (Y := twoPlanes) u ≅ twoPlanesIn hM,
      ∀ a b : A.carrier,
        familyMor (F := markedReading 𝔾) (X := Z) (Y := planeObj) (tensorIn hm e₂ eA)
            (pairObj a b) =
          familyMor (F := markedReading 𝔾) (X := Z) (Y := twoPlanes) ν (a, b) ≫
            planesMulMor hM a b := by
  subst hZ
  obtain rfl := eq_of_heq hu
  obtain rfl : f = planesMulHom := hw.symm.trans (Category.id_comp _)
  let e : pairObjFunctor A.carrier ⋙ pairLabels A ⋙ totalCast e₂.symm = twoPlanesIn hM :=
    congrArg (· ⋙ totalCast e₂.symm) (pairObjFunctor_comp_pairLabels A)
  refine ⟨Functor.isoWhiskerLeft (pairObjFunctor A.carrier ⋙ pairLabels A ⋙ totalCast e₂.symm)
    ((markedReading 𝔾).mapId twoPlanes) ≪≫ Functor.rightUnitor _ ≪≫ eqToIso e, fun a b => ?_⟩
  have hν : familyMor (F := markedReading 𝔾) (X := twoPlanes) (Y := twoPlanes)
      (Functor.isoWhiskerLeft (pairObjFunctor A.carrier ⋙ pairLabels A ⋙ totalCast e₂.symm)
        ((markedReading 𝔾).mapId twoPlanes) ≪≫ Functor.rightUnitor _ ≪≫ eqToIso e) (a, b) =
      lift ((totalCast e₂.symm).map
        (eqToHom (Functor.congr_obj (pairObjFunctor_comp_pairLabels A) (a, b)))) := by
    refine congrArg (Hom.mk (F := markedReading 𝔾) (X := ⟨twoPlanes, _⟩) (Y := ⟨twoPlanes, _⟩)
      (𝟙 twoPlanes.1)) ?_
    refine congrArg (_ ≫ ·) ((Category.id_comp _).trans ?_)
    exact (eqToHom_app (F := pairObjFunctor A.carrier ⋙ pairLabels A ⋙ totalCast e₂.symm)
      (G := twoPlanesIn hM) e (a, b)).trans (eqToHom_map (totalCast e₂.symm) _).symm
  rw [hν]
  refine Eq.trans ?_ (lift_comp _ _).symm
  refine congrArg (Hom.mk (F := markedReading 𝔾) (X := ⟨twoPlanes, _⟩) (Y := ⟨planeObj, _⟩)
    planesMulHom) ?_
  refine Eq.trans ?_ (castIn_app_congr hm e₂ eA (pairLabels_comp_tensorHom hA)
    (pairFunctor_comp_tensorHom hA) (y := (a, b))
    (Functor.congr_obj (pairObjFunctor_comp_pairLabels A) (a, b)) rfl)
  exact ((congrArg (_ ≫ ·) ((congrArg (totalCast eA.symm).map (eqToHom_refl _ rfl)).trans
    ((totalCast eA.symm).map_id _))).trans (Category.comp_id _)).symm

variable (h : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
  {K : PlaneCoordinates (unmarkedPart 𝔾) A.carrier}

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  [MonoidalRightAction A.carrier M.carrier] in
/-- A labelled plane in given objects at the plane. -/
theorem toLabel_comp_lift {I : A.carrier ⥤ (markedReading 𝔾).obj planeObj}
    (η : K.one ≅ I) (a : A.carrier) :
    (markedLabels h hG β K).toLabel a ≫ lift ((markedLabelIso h hG β K ≪≫ η).hom.app a) =
      lift (F := markedReading 𝔾) (X := planeObj) (η.hom.app a) :=
  (comp_lift _ _).trans (congrArg (Hom.mk (F := markedReading 𝔾) (X := ⟨planeObj, K.one.obj a⟩)
    (Y := ⟨planeObj, I.obj a⟩) (𝟙 (markedOne plane)))
    ((Category.id_comp _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.id_comp _)))))

variable (T : StripMultiplication K) (η : K.one ≅ planeObjIn hM)
  {hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  (hm : (⟨_, _, readHom (markedData 𝔾)
      (X := ⟨unmarkedFamilies.obj (planes.{w + 1} 2), trivial⟩) (Y := planeObj)
      (unmarkedFamilies.map mulMap.toHom)⟩ : Arr k) = ⟨_, _, tensorHom A hA⟩)
  (e₂ : readObj (markedData 𝔾) ⟨unmarkedFamilies.obj (planes.{w + 1} 2), trivial⟩ = pair A A)
  (hT : T.IsProductOf (tensorIn hm e₂ (readObj_plane hM)) η)

include hT in
/-- **The product of labelled planes is the tensor product at two planes**, for a choice of the
objects of pairs there. -/
theorem exists_planesCoord :
    ∃ dc : (planeObjIn hM).prod (planeObjIn hM) ⋙ (pairPairing h hG plane plane).value ≅
        twoPlanesIn hM,
      ∀ a b : A.carrier,
        ((planeOperations h hG β).mul.map
              ((markedLabelIso h hG β K ≪≫ η).hom.app a)).app
              ((markedLabels h hG β K).label.obj b) ≫
            ((planeOperations h hG β).mul.obj ((planeObjIn hM).obj a)).map
              ((markedLabelIso h hG β K ≪≫ η).hom.app b) ≫
            ((markedReading 𝔾).app (X := twoPlanes) (Y := planeObj) planesMulHom).map
              (dc.hom.app (a, b)) ≫ (planesMulIso hM).hom.app (a, b) =
          ((markedLabels h hG β K).mulIso T a b).hom ≫
            (markedLabelIso h hG β K ≪≫ η).hom.app (a ⊗ b) := by
  obtain ⟨η₂, hx⟩ := hT
  obtain ⟨ν, hν⟩ := exists_twoPlanesIso hM twoPlanes_eq planesPairHom planesPairHom_heq _
    planesPairHom_mul hm e₂ (readObj_plane hM)
  refine (markedLabels h hG β K).exists_coord T (markedLabelIso h hG β K ≪≫ η) (planesMulIso hM)
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (pairObjFunctor A.carrier) η₂) _ ≪≫ ν)
    fun a b => ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (comapHom (T.mulS (pairObj a b)) ≫ ·)
    (toLabel_comp_lift h hG β η (a ⊗ b))).trans ?_
  have h1 := (fun y => comapHom_fibre_eq (F := markedReading 𝔾) (K := K) T
    (μ := tensorIn hm e₂ (readObj_plane hM)) (η := η) (η₂ := η₂) (x := y)) (pairObj a b) hx
  rw [show comapHom (T.mulS (pairObj a b)) = _ from h1]
  refine comp_comp_cancel_eq ?_ (hν a b) ?_
  · exact (lift_comp_lift (F := markedReading 𝔾) (X := planeObj)
      (η.inv.app ((tensorAt (0 : Fin 2) 1).obj (pairObj a b))) (η.hom.app (a ⊗ b))).trans
      ((congrArg (lift (F := markedReading 𝔾) (X := planeObj))
        (η.inv_hom_id_app (a ⊗ b))).trans (lift_id (F := markedReading 𝔾) (X := planeObj) _))
  · exact lift_comp (F := markedReading 𝔾) (η₂.hom.app (pairObj a b)) (familyMor
      (F := markedReading 𝔾) (X := ⟨unmarkedFamilies.obj (planes 2), trivial⟩) (Y := twoPlanes)
      ν (a, b))

end FactorizationHomology.Bridge

end
