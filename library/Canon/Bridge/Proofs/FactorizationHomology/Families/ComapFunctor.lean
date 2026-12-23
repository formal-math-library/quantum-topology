/-
Coherent data on a class of morphisms of families along a functor.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.AllMorphisms
import Canon.Lemmas.InfinityCat.CoherentNerveMap

/-!
# Coherent data along a functor

A continuous functor that sends every morphism of families into a class restricts coherent data
on the class to coherent data on all morphisms of families of its source.

* `FamPseudoOn.imageIn`, `FamPseudoOn.imageMap`: the image of a family and of a morphism.
* `FamPseudoOn.comapFunctor`: the restricted data.
* `FamPseudoOn.comapFunctor_toMap`: their map is that of the data after the map of nerves.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.FamPseudoOn

open PrTensor PrTensor.PrOp.Fam FamClass

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {Q : FamClass U hC} {P : C → Prop} (V : FamPseudoOn k Q P)

/-- The comparison at a morphism equal to a composite. -/
abbrev compEq {X Y Z : Q.In P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) {h : X.1 ⟶ Z.1}
    (e : f ≫ g = h) : (V.val X Z).obj ⟨h⟩ ⟶ (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Z).obj ⟨g⟩ :=
  eqToHom (V.val_congr e.symm) ≫ V.comp f g

theorem compEq_assoc {X Y Z T : Q.In P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {h : Z.1 ⟶ T.1}
    {fg : X.1 ⟶ Z.1} {gh : Y.1 ⟶ T.1} {t t' : X.1 ⟶ T.1} (h₁ : f ≫ g = fg) (h₂ : g ≫ h = gh)
    (h₃ : fg ≫ h = t) (h₄ : f ≫ gh = t') (et : t = t') (x : (V.obj X).total) :
    cellApp (V.compEq fg h h₃) x ≫
        (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨h⟩)).map (cellApp (V.compEq f g h₁) x) =
      eqToHom (congrArg (fun s => (PrOp.Fam.Hom.functor ((V.val X T).obj ⟨s⟩)).obj x) et) ≫
        cellApp (V.compEq f gh h₄) x ≫
          cellApp (V.compEq g h h₂) ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f⟩)).obj x) := by
  subst h₁ h₂ h₃ h₄
  simp only [compEq, eqToHom_refl, Category.id_comp]
  exact V.comp_assoc f g h x

theorem compEq_id_left {X Y : Q.In P} {i : X.1 ⟶ X.1} (hi : i = 𝟙 X.1) {g h : X.1 ⟶ Y.1}
    (e : i ≫ g = h) (e' : (V.val X Y).obj ⟨h⟩ = (V.val X X).obj ⟨i⟩ ≫ (V.val X Y).obj ⟨g⟩) :
    V.compEq i g e = eqToHom e' := by
  subst hi e
  simp [compEq, V.comp_id_left]

theorem compEq_id_right {X Y : Q.In P} {i : Y.1 ⟶ Y.1} (hi : i = 𝟙 Y.1) {f h : X.1 ⟶ Y.1}
    (e : f ≫ i = h) (e' : (V.val X Y).obj ⟨h⟩ = (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Y).obj ⟨i⟩) :
    V.compEq f i e = eqToHom e' := by
  subst hi e
  simp [compEq, V.comp_id_right]

theorem compEq_natural {X Y Z : Q.In P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    {h h' : X.1 ⟶ Z.1} (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    (e : f ≫ g = h) (e' : f' ≫ g' = h') (x : (V.obj X).total) :
    cellApp ((V.val X Z).map (X := ⟨h⟩) (Y := ⟨h'⟩)
        ((homClassComp Q.continuous_comp α β).cast e.symm e'.symm)) x ≫
          cellApp (V.compEq f' g' e') x =
      cellApp (V.compEq f g e) x ≫
        (PrOp.Fam.Hom.functor ((V.val Y Z).obj ⟨g⟩)).map
          (cellApp ((V.val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) ≫
        cellApp ((V.val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f'⟩)).obj x) := by
  subst e e'
  simp only [compEq, eqToHom_refl, Category.id_comp, Path.Homotopic.Quotient.cast_rfl_rfl]
  exact V.comp_natural α β x

/-! ### The functor -/

variable (G : C' ⥤ C) (hcont : ∀ X Y : C', Continuous fun f : X ⟶ Y => G.map f)
  (hQ : ∀ {X Y : Fam (G ⋙ U) hC'} (f : X ⟶ Y), Q.mem ((famFunctor (hC' := hC) G).map f))
  {P' : C' → Prop} (hP : ∀ M, P' M → P (G.obj M))

/-- The image of a family. -/
abbrev imageIn (X : FamIn (G ⋙ U) hC' P') : Q.In P :=
  ⟨⟨(famFunctor (hC' := hC) G).obj X.1⟩, fun i => hP _ (X.2 i)⟩

/-- The image of a morphism of families. -/
def imageMap (X Y : FamIn (G ⋙ U) hC' P') :
    C(X.1 ⟶ Y.1, (imageIn (Q := Q) G hP X).1 ⟶ (imageIn (Q := Q) G hP Y).1) :=
  ⟨fun f => ⟨(famFunctor (hC' := hC) G).map f, hQ f⟩,
    continuous_induced_rng.2 (continuous_famFunctor_map G hcont X.1 Y.1)⟩

theorem imageMap_id (X : FamIn (G ⋙ U) hC' P') :
    imageMap G hcont hQ hP X X (𝟙 X.1) = 𝟙 _ :=
  wide_ext ((famFunctor (hC' := hC) G).map_id X.1)

theorem imageMap_comp {X Y Z : FamIn (G ⋙ U) hC' P'} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    imageMap G hcont hQ hP X Y f ≫ imageMap G hcont hQ hP Y Z g =
      imageMap G hcont hQ hP X Z (f ≫ g) :=
  wide_ext ((famFunctor (hC' := hC) G).map_comp f g).symm

theorem index_imageMap {X Y : FamIn (G ⋙ U) hC' P'} (f : X.1 ⟶ Y.1) :
    Fam.Hom.index (imageMap (Q := Q) G hcont hQ hP X Y f).1 = Fam.Hom.index f :=
  funext fun i => by
    change Sum.elim (fun _ => none) (fun p => some p.1) (mapComponent (hC' := hC) G (f.1 i)) =
      Sum.elim (fun _ => none) (fun p => some p.1) (f.1 i)
    rcases f.1 i with z | z <;> rfl

theorem map_classComp_imageMap {X Y Z : FamIn (G ⋙ U) hC' P'} {f f' : X.1 ⟶ Y.1}
    {g g' : Y.1 ⟶ Z.1} (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') :
    (classComp α β).map (imageMap (Q := Q) G hcont hQ hP X Z) =
      (homClassComp Q.continuous_comp (α.map (imageMap G hcont hQ hP X Y))
        (β.map (imageMap G hcont hQ hP Y Z))).cast (imageMap_comp G hcont hQ hP f g).symm
          (imageMap_comp G hcont hQ hP f' g').symm := by
  induction α using Quotient.ind with | _ γ =>
  induction β using Quotient.ind with | _ δ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun t =>
    (imageMap_comp G hcont hQ hP (γ t) (δ t)).symm)

/-- The data restricted along the functor. -/
def comapFunctor : FamPseudo k (G ⋙ U) hC' P' where
  value M h := V.value (G.obj M) (hP M h)
  val X Y := FundamentalGroupoid.map (imageMap G hcont hQ hP X Y) ⋙
    V.val (imageIn G hP X) (imageIn G hP Y)
  index_val {X Y} f := (V.index_val _).trans (index_imageMap G hcont hQ hP f)
  val_id X := (V.val_congr (imageMap_id G hcont hQ hP X)).trans (V.val_id _)
  comp {X Y Z} f g := V.compEq (imageMap G hcont hQ hP X Y f) (imageMap G hcont hQ hP Y Z g)
    (imageMap_comp G hcont hQ hP f g)
  comp_natural {X Y Z f f' g g'} α β x := by
    refine Eq.trans ?_ (V.compEq_natural (α.map (imageMap G hcont hQ hP X Y))
      (β.map (imageMap G hcont hQ hP Y Z)) (imageMap_comp G hcont hQ hP f g)
      (imageMap_comp G hcont hQ hP f' g') x)
    rw [← map_classComp_imageMap G hcont hQ hP α β]
    rfl
  comp_assoc {X Y Z T} f g h x :=
    V.compEq_assoc (imageMap_comp G hcont hQ hP f g) (imageMap_comp G hcont hQ hP g h)
      (imageMap_comp G hcont hQ hP (f ≫ g) h) (imageMap_comp G hcont hQ hP f (g ≫ h))
      (congrArg (imageMap G hcont hQ hP X T) (Category.assoc f g h)) x
  comp_id_left {X Y} g := V.compEq_id_left (imageMap_id G hcont hQ hP X) _ _
  comp_id_right {X Y} f := V.compEq_id_right (imageMap_id G hcont hQ hP Y) _ _

/-! ### The map -/

theorem triangleCell_comapFunctor {X Y Z : FamIn (G ⋙ U) hC' P'} {f : X.1 ⟶ Y.1}
    {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1} (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (V.comapFunctor G hcont hQ hP).triangleCell c =
      V.triangleCell (Y := imageIn G hP Y)
        ((c.map (imageMap G hcont hQ hP X Z)).cast rfl (imageMap_comp G hcont hQ hP f g)) := by
  have key : ∀ {A B D : Q.In P} {a : A.1 ⟶ B.1} {b : B.1 ⟶ D.1} {h ab : A.1 ⟶ D.1}
      (q : Path.Homotopic.Quotient h ab) (r : a ≫ b = ab),
      (V.val A D).map (X := ⟨h⟩) (Y := ⟨ab⟩) q ≫ V.compEq a b r =
        V.triangleCell (q.cast rfl r) := by
    intro A B D a b h ab q r
    subst r
    simp [triangleCell, compEq]
  exact key (c.map (imageMap G hcont hQ hP X Z)) (imageMap_comp G hcont hQ hP f g)

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam (G ⋙ U) hC'))

/-- The image of a simplex. -/
abbrev imageSimplex : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J)
    (OperadicNerve.Fam U hC) :=
  S.comp SSet
    { obj := (famFunctor (hC' := hC) G).obj
      map := fun X Y => TopCat.toSSet.map
        (TopCat.ofHom ⟨_, continuous_famFunctor_map G hcont X Y⟩)
      map_id := toSSetMap_id G hcont
      map_comp := toSSetMap_comp G hcont }

theorem pointHom_imageSimplex {i j : SimplicialThickening J} (p : i ⟶ j) :
    pointHom (imageSimplex (hC := hC) G hcont S) p =
      (famFunctor (hC' := hC) G).map (pointHom S p) := by
  rw [pointHom_eq, pointHom_eq]
  rfl

theorem thickClass_imageSimplex {i j : SimplicialThickening J} {p q : i ⟶ j} (v : p ⟶ q) :
    thickClass (imageSimplex (hC := hC) G hcont S) v =
      ((thickClass S v).map
        ⟨_, continuous_famFunctor_map (hC' := hC) G hcont (S.obj i) (S.obj j)⟩).cast
          (pointHom_imageSimplex G hcont S p) (pointHom_imageSimplex G hcont S q) :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

theorem triangleClass_imageSimplex {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    FamPseudo.triangleClass (imageSimplex (hC := hC) G hcont S) h h' =
      ((FamPseudo.triangleClass S h h').map
        ⟨_, continuous_famFunctor_map (hC' := hC) G hcont (S.obj ⟨i⟩) (S.obj ⟨l⟩)⟩).cast
          (pointHom_imageSimplex G hcont S _)
          ((congrArg₂ (· ≫ ·) (pointHom_imageSimplex G hcont S _)
            (pointHom_imageSimplex G hcont S _)).trans
              ((famFunctor (hC' := hC) G).map_comp _ _).symm) := by
  rw [FamPseudo.triangleClass, FamPseudo.triangleClass, thickClass_imageSimplex]
  generalize thickClass S _ = q
  induction q using Quotient.ind with | _ γ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve (G ⋙ U) hC')
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P' ((OperadicNerve.family (j.app _ v)).2 l))
  (hjE : ∀ e : K _⦋1⦌, Q.mem ((CoherentNerve.underlying
    ((j ≫ nerveMap (hC' := hC) G hcont).app _ e)).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))

/-- The map of the restricted data is that of the data after the map of nerves. -/
theorem comapFunctor_toMap :
    (V.comapFunctor G hcont hQ hP).toMap j hj =
      V.toMap (j ≫ nerveMap (hC' := hC) G hcont) (fun v l => hP _ (hj v l)) hjE := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri fun a b c hab hbc => ?_)
  let S : EnrichedFunctor SSet.{w + 1}
    (SimplicialThickening (ULift.{w + 1} (Fin (d.unop.len + 1))))
      (OperadicNerve.Fam (G ⋙ U) hC') := j.app _ σ
  let hS := FamPseudo.mem_simplex j hj σ
  let F := fun {a b : ULift.{w + 1} (Fin (d.unop.len + 1))} (h : a ≤ b) =>
    imageMap (Q := Q) G hcont hQ hP (FamPseudo.vertexFam S hS a) (FamPseudo.vertexFam S hS b)
      (pointHom S (CoherentNerve.edgePath a b h))
  have hF : ∀ {a b : ULift.{w + 1} (Fin (d.unop.len + 1))} (h : a ≤ b),
      pointHom (imageSimplex (hC := hC) G hcont S) (CoherentNerve.edgePath a b h) = (F h).1 :=
    fun h => pointHom_imageSimplex G hcont S _
  refine Eq.trans (b := (⟨_, _, _,
      (V.val (imageIn G hP (FamPseudo.vertexFam S hS a))
        (imageIn G hP (FamPseudo.vertexFam S hS b))).obj ⟨F hab⟩,
      (V.val (imageIn G hP (FamPseudo.vertexFam S hS b))
        (imageIn G hP (FamPseudo.vertexFam S hS c))).obj ⟨F hbc⟩,
      (V.val (imageIn G hP (FamPseudo.vertexFam S hS a))
        (imageIn G hP (FamPseudo.vertexFam S hS c))).obj ⟨F (hab.trans hbc)⟩,
      V.triangleCell (Y := imageIn G hP (FamPseudo.vertexFam S hS b))
        (((FamPseudo.triangleClass S hab hbc).map (imageMap G hcont hQ hP
          (FamPseudo.vertexFam S hS a) (FamPseudo.vertexFam S hS c))).cast rfl
            (imageMap_comp G hcont hQ hP _ _))⟩ : Tri k))
    (congrArg (fun t : _ ⟶ _ => (⟨_, _, _, _, _, _, t⟩ : Tri k))
      (V.triangleCell_comapFunctor G hcont hQ hP _)) ?_
  refine V.tri_congr (X := imageIn G hP (FamPseudo.vertexFam S hS a))
    (Y := imageIn G hP (FamPseudo.vertexFam S hS b))
    (Z := imageIn G hP (FamPseudo.vertexFam S hS c)) (wide_ext (hF hab).symm)
    (wide_ext (hF hbc).symm) (wide_ext (hF (hab.trans hbc)).symm) (class_ext ?_)
  refine (valClass_cast _ _ _).trans (Eq.trans ?_ (valClass_cast _ _ _).symm)
  refine Eq.trans ?_ (congrArg (fun q => Path.Homotopic.Quotient.cast q _ _)
    ((valClass_liftClass _).trans (triangleClass_imageSimplex G hcont S hab hbc)).symm)
  generalize FamPseudo.triangleClass S hab hbc = q
  induction q using Quotient.ind with | _ γ =>
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl)

end FactorizationHomology.Bridge.FamPseudoOn

end
