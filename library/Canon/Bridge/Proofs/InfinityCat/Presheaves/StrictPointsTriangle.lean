import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.StrictCoconeFamily
import Canon.Lemmas.InfinityCat.CoherentStrictCoconeElements
import Canon.Lemmas.InfinityCat.SpacesPointsComposition

/-!
# The triangle of the points of a labelled shape of spaces

Let a functor `G` to Kan complexes receive a natural map `β` from a functor of sets `H`, and let
a labelling of a shape under `G` with apex `T` be given. On the simplices with an element of `H` over
their chain, the points given by `β`, the legs of its cocone and their composites form a
triangle of transformations.

## Main definitions and results

* `InfinityCat.DiscretePoints.triangle`, with its faces `face_two_triangle`,
  `face_zero_triangle`, `face_one_triangle`.
* `InfinityCat.DiscretePoints.elementsPoints`: the composite points.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.DiscretePoints

/-- The one-point Kan complex of the vertex `kanComplexNerve.point`. -/
abbrev ptKan : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  kanComplexNerve.point.{u}.obj ⟨⟨0⟩⟩

variable {A : Type} [Category.{u} A] {H : A ⥤ Type u}
  {G : A ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
  (β : H ⋙ Functor.const SimplexCategoryᵒᵖ ⟶ G ⋙ ObjectProperty.ι _)

/-- The point of a value of `G` at an element of `H`. -/
def pointHom {b : A} (h : H.obj b) : ptKan.{u} ⟶ G.obj b :=
  ObjectProperty.homMk ({ app := fun _ => ↾fun _ => h } ≫ β.app b)

theorem pointHom_map {b b' : A} (f : b ⟶ b') (h : H.obj b) :
    pointHom β h ≫ G.map f = pointHom β (H.map f h) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d => ?_))
  refine ConcreteCategory.hom_ext _ _ fun _ => ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality f) d) h).symm

/-- The points at the elements of `H`, as a transformation out of the one-point space. -/
def pointTransformation :
    (Functor.const H.Elements).obj ptKan.{u} ⟶ CategoryOfElements.π H ⋙ G where
  app el := pointHom β el.2
  naturality el el' f := by
    exact (Category.id_comp _).trans
      ((congrArg (pointHom β) f.2.symm).trans (pointHom_map β f.1 el.2).symm)

/-- The one-point space over `0` and the values of `G` over `1`, on the elements of `H`. -/
abbrev spanFunctor :
    Fin 2 × H.Elements ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y :=
  Functor.uncurry.obj (ComposableArrows.mk₁ (pointTransformation β))

/-- The maps to the value of `G`. -/
def toValue : spanFunctor β ⟶ CategoryTheory.Prod.snd _ _ ⋙ CategoryOfElements.π H ⋙ G where
  app p := ((ComposableArrows.mk₁ (pointTransformation β)).map
    (homOfLE (Fin.le_last p.1))).app p.2
  naturality p p' m := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.naturality _ m.2)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
    exact (NatTrans.comp_app _ _ _).symm.trans (congrArg (NatTrans.app · p.2)
      ((ComposableArrows.mk₁ (pointTransformation β)).map_comp m.1
        (homOfLE (Fin.le_last p'.1))).symm)

/-- Maps of equal functors differ by the identifications of their ends. -/
theorem eqToHom_comp_map {B : Type} [Category.{u} B] {J : Type*} [Category* J] {F F' : J ⥤ B}
    (e : F = F') {i j : J} (f : i ⟶ j) (h : F.obj i = F'.obj i) (h' : F.obj j = F'.obj j) :
    eqToHom h ≫ F'.map f = F.map f ≫ eqToHom h' := by
  subst e
  simp

variable {L : SSet.{u}} {T : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
  (Q : PointsLabelling G T L)

theorem elements_head_eq {d : SimplexCategoryᵒᵖ} (z : (Q.elements H).obj d)
    (i : Fin (d.unop.len + 1)) : (z.1.2.obj i).1 = (Q.chain z.1.1).obj i :=
  Functor.congr_obj z.2 i

/-- The element of a simplex at a vertex, over its chain. -/
def elementAt {d : SimplexCategoryᵒᵖ} (z : (Q.elements H).obj d) (i : Fin (d.unop.len + 1)) :
    H.obj ((Q.chain z.1.1).obj i) :=
  H.map (eqToHom (elements_head_eq Q z i)) (z.1.2.obj i).2

/-- The elements are carried along the chain. -/
theorem map_elementAt {d : SimplexCategoryᵒᵖ} (z : (Q.elements H).obj d)
    {i j : Fin (d.unop.len + 1)} (h : i ≤ j) :
    H.map ((Q.chain z.1.1).map (homOfLE h)) (elementAt Q z i) = elementAt Q z j := by
  unfold elementAt
  rw [← Functor.map_comp_apply, ← (z.1.2.map (homOfLE h)).2, ← Functor.map_comp_apply]
  exact congrArg (fun g => H.map g (z.1.2.obj i).2) (eqToHom_comp_map z.2 (homOfLE h) _ _)

/-- The element at the first vertex is carried along a simplicial operator. -/
theorem elementAt_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (z : (Q.elements H).obj d) :
    H.map ((Q.chain z.1.1).map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))) ≫
        eqToHom (Q.chain_left θ z.1.1)) (elementAt Q z 0) =
      elementAt Q ((Q.elements H).map θ z) 0 := by
  rw [Functor.map_comp_apply, map_elementAt Q z]
  exact (Functor.map_comp_apply H _ _ _).symm.trans
    (congrArg (fun g => H.map g (z.1.2.obj (θ.unop.toOrderHom 0)).2) (eqToHom_trans _ _))

/-- The monotone map to `{0, 1}` of a simplex of `Δ[1]`, as a functor. -/
abbrev indexFunctor.{w} {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{w}).obj d) :
    Fin (d.unop.len + 1) ⥤ Fin 2 :=
  (SimplexCategory.toCat.map (stdSimplex.objEquiv s)).toFunctor

theorem indexFunctor_eq_of_forall.{w} {d : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{w}).obj d}
    (F : Fin (d.unop.len + 1) ⥤ Fin 2) (h : ∀ i, (stdSimplex.objEquiv s).toOrderHom i = F.obj i) :
    indexFunctor s = F :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The map that leaves the start of a triangle and collapses its end. -/
abbrev collapseEnd : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ 1)

/-- The map that marks the end of a triangle. -/
abbrev markEnd : (Δ[2] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.map (SimplexCategory.σ 0)

/-- The labelling of the triangle. -/
def triangleLabelling : PointsLabelling (spanFunctor β) T (Q.elements H ⊗ Δ[2]) where
  chain {d} x := (indexFunctor (collapseEnd.app d x.2)).prod' x.1.1.2
  chain_map θ x := rfl
  point {d} x := sComp (constSimplex ((toValue β).app
      ((((indexFunctor (collapseEnd.app d x.2)).prod' x.1.1.2)).obj 0) ≫
        G.map (eqToHom (elements_head_eq Q x.1 0))) d) (Q.point x.1.1.1)
  map_point {d d'} θ x h := by
    rw [sComp_map, map_constSimplex, Q.map_point θ x.1.1.1 (Q.chain_left θ _), ← sComp_assoc,
      sComp_constSimplex]
    refine Eq.trans ?_ (Eq.trans (congrArg (sComp · _) (sComp_constSimplex _ _ d').symm)
      (sComp_assoc _ _ _))
    refine congrArg (fun g => sComp (constSimplex g d') _) ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (congrArg (spanFunctor β).map (Category.comp_id
      (((indexFunctor (collapseEnd.app d x.2)).prod' x.1.1.2).map
        (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).symm))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) ((toValue β).naturality _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (G.map_comp _ _).symm.trans (Eq.trans ?_ (G.map_comp _ _))
    refine congrArg G.map ?_
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) (eqToHom_comp_map x.1.2 _ _
      (elements_head_eq Q x.1 (θ.unop.toOrderHom 0)))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- The triangle on a shape, read in the universe of the shape. -/
def lowerTriangle (Z : SSet.{u}) : SSet.uliftFunctor.{u + 1, u}.obj Z ⊗ Δ[2] ⟶
    SSet.uliftFunctor.{u + 1, u}.obj (Z ⊗ Δ[2]) where
  app _ := ↾fun z => ⟨(z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
  naturality _ _ _ := rfl

/-- The triangle. -/
def triangle : SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ⊗ Δ[2] ⟶ kanComplexNerve.{u} :=
  lowerTriangle _ ≫ (triangleLabelling β Q).nerveMap (snd _ _ ≫ markEnd)

/-- A face of the triangle is the map of a labelling of the cylinder. -/
theorem whiskerLeft_δ_triangle (i : Fin 3) :
    (SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ◁ SSet.stdSimplex.δ i) ≫ triangle β Q =
      StrictCocone.lowerCylinder _ ≫
        ((triangleLabelling β Q).comap (Q.elements H ◁ SSet.stdSimplex.δ i)).nerveMap
          ((Q.elements H ◁ SSet.stdSimplex.δ i) ≫ snd _ _ ≫ markEnd) := by
  rw [← PointsLabelling.comp_nerveMap]
  rfl

/-- The cylinder of the points. -/
def pointsCylinder : SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ⊗ Δ[1] ⟶
    nerve (ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) where
  app d := ↾fun x => (indexFunctor x.2).prod' x.1.down.1.2 ⋙ spanFunctor β
  naturality _ _ _ := rfl

/-- The composite points. -/
def elementsPoints : SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ⟶ liftedHom ptKan.{u} T where
  app d := ↾fun z => ULift.up (sComp (constSimplex (pointHom β (elementAt Q z.down 0)) d)
    (Q.point z.down.1.1))
  naturality d d' θ := by
    ext ⟨z⟩
    apply ULift.ext
    change sComp (constSimplex (pointHom β (elementAt Q ((Q.elements H).map θ z) 0)) d')
        (Q.point (L.map θ z.1.1)) =
      (sHom ptKan.{u} T).map θ
        (sComp (constSimplex (pointHom β (elementAt Q z 0)) d) (Q.point z.1.1))
    rw [sComp_map, map_constSimplex, Q.map_point θ z.1.1 (Q.chain_left θ _), ← sComp_assoc,
      sComp_constSimplex, pointHom_map, elementAt_map]
    rfl

/-- Over `0` the span is constant at the one-point space. -/
theorem sigma_spanFunctor_map_zero {p p' : Fin 2 × H.Elements} (m : p ⟶ p') (h : p'.1 = 0) :
    (⟨_, _, (spanFunctor β).map m⟩ : Σ P R : ObjectProperty.FullSubcategory
      fun Y : SSet.{u} => KanComplex Y, P ⟶ R) = ⟨ptKan.{u}, ptKan.{u}, 𝟙 _⟩ := by
  obtain ⟨ε, el⟩ := p
  obtain ⟨ε', el'⟩ := p'
  obtain rfl : ε' = 0 := h
  obtain rfl : ε = 0 := le_antisymm (leOfHom m.1) (Fin.zero_le _)
  exact congrArg (fun g => (⟨_, _, g⟩ : Σ P R : ObjectProperty.FullSubcategory
    fun Y : SSet.{u} => KanComplex Y, P ⟶ R)) (Category.id_comp (𝟙 ptKan.{u}))

/-- The second face of the triangle is the cylinder of the points. -/
theorem face_two_triangle :
    (SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ◁ SSet.stdSimplex.δ 2) ≫ triangle β Q =
      pointsCylinder β Q ≫ ofNerve _ := by
  have key : ∀ i : Fin 2, (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = 0 := by decide
  have key' : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom i) = i := by decide
  refine (whiskerLeft_δ_triangle β Q 2).trans ?_
  ext d x
  refine (PointsLabelling.nerveMap_app_of_zero _ _
    (show (Q.elements H ⊗ Δ[1] : SSet.{u}).obj d from
      (x.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.2))) fun a => key _).trans ?_
  exact congrArg (fun F : Fin (d.unop.len + 1) ⥤ Fin 2 =>
      (ofNerve _).app d (F.prod' x.1.down.1.2 ⋙ spanFunctor β))
    (indexFunctor_eq_of_forall _ fun i => key' _)

/-- The composite with the end of the triangle is the mark of a cylinder. -/
theorem whiskerLeft_δ_markEnd (i : Fin 2) (Z : SSet.{u}) :
    (Z ◁ SSet.stdSimplex.δ i.castSucc) ≫ snd _ _ ≫ markEnd.{u} = snd Z Δ[1] := by
  have key : ∀ (i : Fin 2) (j : Fin 2), (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      ((SimplexCategory.δ i.castSucc).toOrderHom j) = j := by decide
  ext d x
  exact stdSimplex.objEquiv.injective
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => key i _)))

/-- The first face of the triangle is the cocone on the elements. -/
theorem face_zero_triangle :
    (SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ◁ SSet.stdSimplex.δ 0) ≫ triangle β Q =
      (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H) ▷ Δ[1]) ≫
        Q.toStrictCocone.cylinder := by
  have key' : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (0 : Fin 3)).toOrderHom i) = 1 := by decide
  have hlow : (SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H) ▷ Δ[1]) ≫
      StrictCocone.lowerCylinder L = StrictCocone.lowerCylinder _ ≫
        SSet.uliftFunctor.{u + 1, u}.map (Q.elementsProj H ▷ Δ[1]) := rfl
  rw [whiskerLeft_δ_triangle, PointsLabelling.cylinder_toStrictCocone, reassoc_of% hlow,
    PointsLabelling.comp_nerveMap, CartesianMonoidalCategory.whiskerRight_snd]
  erw [whiskerLeft_δ_markEnd 0]
  congr 1
  refine PointsLabelling.nerveMap_congr _ _ _ (fun {d} x => ?_) fun {d} x => ?_
  · refine Eq.trans ?_ ((congrArg (· ⋙ G) x.1.2))
    refine (congrArg (fun F : Fin (d.unop.len + 1) ⥤ Fin 2 => F.prod' x.1.1.2 ⋙ spanFunctor β)
      (indexFunctor_eq_of_forall ((Functor.const _).obj 1) fun i => key' _)).trans ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b f =>
      heq_of_eq (Category.id_comp (G.map (x.1.1.2.map f).1))
  · have e : ∀ (p : Fin 2 × H.Elements) (B : A) (h : p.1 = 1) (e : p.2.1 = B)
        (q : (sHom (G.obj B) T).obj d),
        (⟨_, sComp (constSimplex ((toValue β).app p ≫ G.map (eqToHom e)) d) q⟩ :
          Σ R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y,
            (sHom R T).obj d) = ⟨G.obj B, q⟩ := by
      rintro ⟨ε, el⟩ B h e q
      obtain rfl : ε = 1 := h
      subst e
      exact congrArg (Sigma.mk (G.obj el.1)) ((congrArg (sComp · q) ((congrArg (constSimplex · d)
        ((congrArg (_ ≫ ·) (G.map_id el.1)).trans (Category.id_comp _))).trans
          (constSimplex_id _ d))).trans (sId_comp q))
    exact e _ _ (key' _) (elements_head_eq Q x.1 0) _

/-- The middle face of the triangle is the family of the composite points. -/
theorem face_one_triangle :
    (SSet.uliftFunctor.{u + 1, u}.obj (Q.elements H) ◁ SSet.stdSimplex.δ 1) ≫ triangle β Q =
      BottomAction.nerveMap (fst _ Δ[1] ≫ elementsPoints β Q)
        (KanExtensions.isConstantAtZero_const T (snd _ Δ[1])) := by
  have key' : ∀ i : Fin 2, (SimplexCategory.σ (1 : Fin 2)).toOrderHom
      ((SimplexCategory.δ (1 : Fin 3)).toOrderHom i) = i := by decide
  rw [whiskerLeft_δ_triangle]
  erw [whiskerLeft_δ_markEnd 1]
  refine PointsLabelling.nerveMap_snd_eq_bottomAction _ _ (fun {d} x i j h hj => ?_)
    fun {d} x hx => ?_
  · exact sigma_spanFunctor_map_zero β _ ((key' _).trans hj)
  · have e : ∀ (p : Fin 2 × H.Elements) (B : A) (h : p.1 = 0) (e : p.2.1 = B)
        (q : (sHom (G.obj B) T).obj d),
        (⟨_, sComp (constSimplex ((toValue β).app p ≫ G.map (eqToHom e)) d) q⟩ :
          Σ R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y,
            (sHom R T).obj d) =
          ⟨ptKan.{u}, sComp (constSimplex (pointHom β (H.map (eqToHom e) p.2.2)) d) q⟩ := by
      rintro ⟨ε, el⟩ B h e q
      obtain rfl : ε = 0 := h
      exact congrArg (fun g => (⟨ptKan.{u}, sComp (constSimplex g d) q⟩ :
        Σ R : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y,
          (sHom R T).obj d)) (pointHom_map β (eqToHom e) el.2)
    exact e _ _ ((key' _).trans hx) (elements_head_eq Q x.1 0) _

/-- The cylinder of the points starts at the one-point space. -/
theorem ι₀_pointsCylinder :
    ι₀ ≫ pointsCylinder β Q = SSet.const (nerveEquiv.symm ptKan.{u}) := by
  ext d z
  exact eq_const_of_forall_map _ fun i j h =>
    sigma_spanFunctor_map_zero β (p := (0, z.down.1.2.obj i)) (p' := (0, z.down.1.2.obj j))
      (show ((0, z.down.1.2.obj i) : Fin 2 × H.Elements) ⟶ (0, z.down.1.2.obj j) from
        ⟨homOfLE le_rfl, z.down.1.2.map (homOfLE h)⟩) rfl

end InfinityCat.DiscretePoints

end
