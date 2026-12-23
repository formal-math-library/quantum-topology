/-
Coherent morphisms of families on the morphisms of families of objects and their paths.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.SimplexData

/-!
# Coherent data on families

* `FamPseudo`: presentable linear categories for the objects with a property, morphisms of
  families for the morphisms of families of these objects, isomorphisms for their classes of paths
  and coherent comparisons for composites, strict on identities.
* `FamPseudo.orderData`: the diagram of a simplex of such families.
* `FamPseudo.toMap`: the map to presentable linear categories on a simplicial set over the
  operadic nerve whose families consist of such objects.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam OperadicNerve

universe w

variable (k : Type w) [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] (U : C ⥤ Type (w + 1))
  (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

/-- The families all of whose members have the property. -/
abbrev FamIn (P : C → Prop) : Type (w + 2) :=
  {X : OperadicNerve.Fam U hC // ∀ i, P (X.2 i)}

set_option linter.checkUnivs false in
/-- Presentable linear categories for the objects with a property, morphisms of their families
for the morphisms of families and their classes of paths, with coherent comparisons. -/
structure FamPseudo (P : C → Prop) where
  /-- The category of an object. -/
  value : ∀ M : C, P M → Pr.{w, w, w+1} k
  /-- The morphisms and the isomorphisms of classes of paths. -/
  val : ∀ X Y : FamIn U hC P, FundamentalGroupoid (X.1 ⟶ Y.1) ⥤
    ((PrOp.Fam.of fun i => value (X.1.2 i) (X.2 i)) ⟶
      (PrOp.Fam.of fun i => value (Y.1.2 i) (Y.2 i)))
  index_val : ∀ {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1),
    PrOp.Fam.Hom.index ((val X Y).obj ⟨f⟩) = OperadicNerve.Fam.Hom.index f
  val_id : ∀ X : FamIn U hC P, (val X X).obj ⟨𝟙 X.1⟩ = 𝟙 _
  /-- The comparison for a composite. -/
  comp : ∀ {X Y Z : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1),
    (val X Z).obj ⟨f ≫ g⟩ ⟶ (val X Y).obj ⟨f⟩ ≫ (val Y Z).obj ⟨g⟩
  comp_natural : ∀ {X Y Z : FamIn U hC P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g')
    (x : (PrOp.Fam.of fun i => value (X.1.2 i) (X.2 i)).total),
    cellApp ((val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩) (classComp α β)) x ≫
        cellApp (comp f' g') x =
      cellApp (comp f g) x ≫
        (PrOp.Fam.Hom.functor ((val Y Z).obj ⟨g⟩)).map
          (cellApp ((val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α) x) ≫
        cellApp ((val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β)
          ((PrOp.Fam.Hom.functor ((val X Y).obj ⟨f'⟩)).obj x)
  comp_assoc : ∀ {X Y Z T : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : Z.1 ⟶ T.1)
    (x : (PrOp.Fam.of fun i => value (X.1.2 i) (X.2 i)).total),
    cellApp (comp (f ≫ g) h) x ≫
        (PrOp.Fam.Hom.functor ((val Z T).obj ⟨h⟩)).map (cellApp (comp f g) x) =
      eqToHom (by rw [Category.assoc]) ≫ cellApp (comp f (g ≫ h)) x ≫
        cellApp (comp g h) ((PrOp.Fam.Hom.functor ((val X Y).obj ⟨f⟩)).obj x)
  comp_id_left : ∀ {X Y : FamIn U hC P} (g : X.1 ⟶ Y.1),
    comp (𝟙 X.1) g = eqToHom (by rw [val_id, Category.id_comp, Category.id_comp])
  comp_id_right : ∀ {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1),
    comp f (𝟙 Y.1) = eqToHom (by rw [val_id, Category.comp_id, Category.comp_id])

variable {k} {U} {hC} {P : C → Prop} (V : FamPseudo k U hC P)

namespace FamPseudo

/-- The rearrangement of the equation of four vertices. -/
theorem cocycle_square {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {a₀ a₁ a₂ : A}
    {p₀ p₁ p₂ p₃ p₄ q q' : B} {c₁ : p₀ ⟶ p₁} {b₁ : p₁ ⟶ F.obj a₀} {m : a₀ ⟶ a₁} {d : a₁ ⟶ a₂}
    {c₂ : p₀ ⟶ p₂} {b₂ : p₂ ⟶ q} {m₀ : q ⟶ q'} {d₀ : q' ⟶ F.obj a₂} {n₁ : p₁ ⟶ p₃}
    {t₁ : p₃ ⟶ F.obj a₁} {n₂ : p₂ ⟶ p₄} {t₂ : p₄ ⟶ q'} {e : p₄ = p₃}
    (h₁ : n₁ ≫ t₁ = b₁ ≫ F.map m) (h₂ : n₂ ≫ t₂ = b₂ ≫ m₀)
    (hq : c₁ ≫ n₁ = (c₂ ≫ n₂) ≫ eqToHom e)
    (ha : t₁ ≫ F.map d = eqToHom e.symm ≫ t₂ ≫ d₀) :
    (c₁ ≫ b₁) ≫ F.map (m ≫ d) = (c₂ ≫ b₂) ≫ m₀ ≫ d₀ := by
  subst e
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hq ha
  rw [F.map_comp, Category.assoc, ← reassoc_of% h₁, ha, reassoc_of% hq, reassoc_of% h₂,
    Category.assoc]

/-- The family of categories of a family of objects. -/
abbrev obj (X : FamIn U hC P) : PrOp.Fam.{w} k :=
  PrOp.Fam.of fun i => V.value (X.1.2 i) (X.2 i)

theorem val_map_cast {X Y : FamIn U hC P} {f g f' g' : X.1 ⟶ Y.1}
    (c : Path.Homotopic.Quotient f g) (hf : f' = f) (hg : g' = g) :
    (V.val X Y).map (X := ⟨f'⟩) (Y := ⟨g'⟩) (c.cast hf hg) =
      eqToHom (by rw [hf]) ≫ (V.val X Y).map (X := ⟨f⟩) (Y := ⟨g⟩) c ≫ eqToHom (by rw [hg]) := by
  subst hf hg
  simp

theorem val_map_refl {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) :
    (V.val X Y).map (X := ⟨f⟩) (Y := ⟨f⟩) (Path.Homotopic.Quotient.refl f) = 𝟙 _ :=
  (V.val X Y).map_id ⟨f⟩

theorem val_map_trans {X Y : FamIn U hC P} {f g h : X.1 ⟶ Y.1}
    (α : Path.Homotopic.Quotient f g) (β : Path.Homotopic.Quotient g h) :
    (V.val X Y).map (X := ⟨f⟩) (Y := ⟨h⟩) (α.trans β) =
      (V.val X Y).map (X := ⟨f⟩) (Y := ⟨g⟩) α ≫ (V.val X Y).map (X := ⟨g⟩) (Y := ⟨h⟩) β :=
  (V.val X Y).map_comp (X := ⟨f⟩) (Y := ⟨g⟩) (Z := ⟨h⟩) α β

/-- The isomorphism of a triangle of morphisms and a class of paths. -/
def triangleCell {X Y Z : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1} {e : X.1 ⟶ Z.1}
    (c : Path.Homotopic.Quotient e (f ≫ g)) :
    (V.val X Z).obj ⟨e⟩ ⟶ (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Z).obj ⟨g⟩ :=
  (V.val X Z).map (X := ⟨e⟩) (Y := ⟨f ≫ g⟩) c ≫ V.comp f g

theorem triangleCell_unit_left {X Z : FamIn U hC P} {f : X.1 ⟶ X.1} (hf : f = 𝟙 X.1)
    {g e : X.1 ⟶ Z.1} {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : (V.val X Z).obj ⟨e⟩ = (V.val X X).obj ⟨f⟩ ≫ (V.val X Z).obj ⟨g⟩) :
    V.triangleCell c = eqToHom h' := by
  subst hf hc
  rw [triangleCell, V.val_map_cast, V.val_map_refl, V.comp_id_left]
  simp

theorem triangleCell_unit_right {X Y : FamIn U hC P} {f e : X.1 ⟶ Y.1} {g : Y.1 ⟶ Y.1}
    (hg : g = 𝟙 Y.1) {c : Path.Homotopic.Quotient e (f ≫ g)} (he : e = f ≫ g)
    (hc : c = (Path.Homotopic.Quotient.refl (f ≫ g)).cast he rfl)
    (h' : (V.val X Y).obj ⟨e⟩ = (V.val X Y).obj ⟨f⟩ ≫ (V.val Y Y).obj ⟨g⟩) :
    V.triangleCell c = eqToHom h' := by
  subst hg hc
  rw [triangleCell, V.val_map_cast, V.val_map_refl, V.comp_id_right]
  simp

/-- The equation of four vertices. -/
theorem triangleCell_cocycle {X Y Z T : FamIn U hC P} {f : X.1 ⟶ Y.1} {g : Y.1 ⟶ Z.1}
    {l : Z.1 ⟶ T.1} {fg : X.1 ⟶ Z.1} {gl : Y.1 ⟶ T.1} {e : X.1 ⟶ T.1}
    (c₃ : Path.Homotopic.Quotient fg (f ≫ g)) (c₀ : Path.Homotopic.Quotient gl (g ≫ l))
    (c₁ : Path.Homotopic.Quotient e (fg ≫ l)) (c₂ : Path.Homotopic.Quotient e (f ≫ gl))
    (hc : c₁.trans (classComp c₃ (.refl l)) =
      (c₂.trans (classComp (.refl f) c₀)).cast rfl (Category.assoc f g l))
    (x : (V.obj X).total) :
    cellApp (V.triangleCell c₁) x ≫
        (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨l⟩)).map (cellApp (V.triangleCell c₃) x) =
      cellApp (V.triangleCell c₂) x ≫
        cellApp (V.triangleCell c₀) ((PrOp.Fam.Hom.functor ((V.val X Y).obj ⟨f⟩)).obj x) := by
  have h₁ := V.comp_natural c₃ (.refl l) x
  have h₂ := V.comp_natural (.refl f) c₀ x
  rw [val_map_refl, cellApp_id] at h₁ h₂
  replace h₁ := h₁.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  replace h₂ := h₂.trans (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) ((PrOp.Fam.Hom.functor _).map_id _)).trans (Category.id_comp _)))
  have hq := congrArg (fun q => cellApp ((V.val X T).map (X := ⟨e⟩) q) x) hc
  simp only [val_map_trans, val_map_cast, cellApp_comp, cellApp_eqToHom, eqToHom_refl,
    Category.id_comp] at hq
  exact cocycle_square (PrOp.Fam.Hom.functor ((V.val Z T).obj ⟨l⟩)) h₁ h₂ hq
    (V.comp_assoc f g l x)

theorem tri_congr {X Y Z : FamIn U hC P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    {e e' : X.1 ⟶ Z.1} (hf : f = f') (hg : g = g') (he : e = e')
    {c : Path.Homotopic.Quotient e (f ≫ g)} {c' : Path.Homotopic.Quotient e' (f' ≫ g')}
    (hc : c = c'.cast he (congrArg₂ (· ≫ ·) hf hg)) :
    (⟨_, _, _, (V.val X Y).obj ⟨f⟩, (V.val Y Z).obj ⟨g⟩, (V.val X Z).obj ⟨e⟩,
        V.triangleCell c⟩ : Tri k) =
      ⟨_, _, _, (V.val X Y).obj ⟨f'⟩, (V.val Y Z).obj ⟨g'⟩, (V.val X Z).obj ⟨e'⟩,
        V.triangleCell c'⟩ := by
  subst hf hg he
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  subst hc
  rfl

/-! ### Simplices -/

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (OperadicNerve.Fam U hC))
  (hS : ∀ i l, P ((S.obj i).2 l))

include hS in
/-- The family of a vertex, with the property. -/
abbrev vertexFam (i : J) : FamIn U hC P :=
  ⟨S.obj ⟨i⟩, hS ⟨i⟩⟩

/-- The class of paths of a triangle. -/
def triangleClass {i j l : J} (h : i ≤ j) (h' : j ≤ l) :
    Path.Homotopic.Quotient (pointHom S (CoherentNerve.edgePath i l (h.trans h')))
      (pointHom S (CoherentNerve.edgePath i j h) ≫ pointHom S (CoherentNerve.edgePath j l h')) :=
  (thickClass S (OrderData.pathHom (OrderData.edgePath_subset_comp h h'))).cast rfl
    (pointHom_comp S _ _).symm

theorem pointHom_edgePath_self (i : J) :
    pointHom S (CoherentNerve.edgePath i i le_rfl) = 𝟙 (S.obj ⟨i⟩) :=
  (congrArg (pointHom S) (CoherentNerve.edgePath_self i _)).trans
    ((CoherentNerve.underlying S).map_id _)

theorem thickClass_congr {i j : SimplicialThickening J} {p p' q q' : i ⟶ j} (hp : p = p')
    (hq : q = q') (v : p ⟶ q) (v' : p' ⟶ q') :
    thickClass S v = (thickClass S v').cast (congrArg (pointHom S) hp)
      (congrArg (pointHom S) hq) := by
  subst hp hq
  rw [OrderData.subsingleton_pathHom v v', Path.Homotopic.Quotient.cast_rfl_rfl]

theorem triangleClass_of_eq {i j l : J} (h : i ≤ j) (h' : j ≤ l)
    (e : CoherentNerve.edgePath i l (h.trans h') =
      CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j l h')
    (e' : pointHom S (CoherentNerve.edgePath i l (h.trans h')) =
      pointHom S (CoherentNerve.edgePath i j h) ≫ pointHom S (CoherentNerve.edgePath j l h')) :
    triangleClass S h h' = (Path.Homotopic.Quotient.refl _).cast e' rfl := by
  rw [triangleClass, thickClass_congr S e rfl _ (𝟙 _), thickClass_id,
    Path.Homotopic.Quotient.cast_cast]
  exact IsUnarySimplex.triangleClass_of_eq.refl_cast (pointHom_comp S _ _).symm e' rfl

/-- The classes of the triangles satisfy the equation of four vertices. -/
theorem triangleClass_cocycle {i j l m : J} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m) :
    (triangleClass S (h₁.trans h₂) h₃).trans
        (classComp (triangleClass S h₁ h₂) (.refl _)) =
      ((triangleClass S h₁ (h₂.trans h₃)).trans
        (classComp (.refl _) (triangleClass S h₂ h₃))).cast rfl (Category.assoc _ _ _) := by
  have hl : thickClass S (OrderData.pathHom (OrderData.edgePath_subset_comp (h₁.trans h₂) h₃) ≫
      OrderData.compHom (OrderData.pathHom (OrderData.edgePath_subset_comp h₁ h₂))
        (𝟙 (CoherentNerve.edgePath l m h₃))) = _ :=
    thickClass_congr S rfl (Category.assoc _ _ _) _
      (OrderData.pathHom (OrderData.edgePath_subset_comp h₁ (h₂.trans h₃)) ≫
        OrderData.compHom (𝟙 (CoherentNerve.edgePath i j h₁))
          (OrderData.pathHom (OrderData.edgePath_subset_comp h₂ h₃)))
  rw [thickClass_trans, thickClass_trans,
    thickClass_comp S _ (𝟙 (CoherentNerve.edgePath l m h₃)),
    thickClass_comp S (𝟙 (CoherentNerve.edgePath i j h₁)) _, thickClass_id, thickClass_id] at hl
  exact IsUnarySimplex.triangleClass_cocycle.cast_cocycle
    (fun X Y Z => OperadicNerve.Fam.continuous_comp_hom X Y Z) (e₃ := pointHom_comp S _ _)
    (e₀ := pointHom_comp S _ _) hl

/-- The diagram of a simplex of families with the property. -/
@[implicit_reducible] def orderData : OrderData k J where
  obj i := V.obj (vertexFam S hS i)
  map {i j} h := (V.val (vertexFam S hS i) (vertexFam S hS j)).obj
    ⟨pointHom S (CoherentNerve.edgePath i j h)⟩
  cell {i j l} h h' := V.triangleCell (Y := vertexFam S hS j) (triangleClass S h h')
  map_refl i := (congrArg (fun f => (V.val (vertexFam S hS i) (vertexFam S hS i)).obj ⟨f⟩)
    (pointHom_edgePath_self S i)).trans (V.val_id _)
  cell_refl_left {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i i le_rfl ≫ CoherentNerve.edgePath i j h := by
      rw [CoherentNerve.edgePath_self, Category.id_comp]
    have he : pointHom S (CoherentNerve.edgePath i j h) =
        pointHom S (CoherentNerve.edgePath i i le_rfl) ≫
          pointHom S (CoherentNerve.edgePath i j h) := by
      rw [pointHom_edgePath_self, Category.id_comp]
    exact V.triangleCell_unit_left (X := vertexFam S hS i) (pointHom_edgePath_self S i) he
      (triangleClass_of_eq S (le_refl i) h hp he) _
  cell_refl_right {i j} h := by
    have hp : CoherentNerve.edgePath i j h =
        CoherentNerve.edgePath i j h ≫ CoherentNerve.edgePath j j le_rfl := by
      rw [CoherentNerve.edgePath_self, Category.comp_id]
    have he : pointHom S (CoherentNerve.edgePath i j h) =
        pointHom S (CoherentNerve.edgePath i j h) ≫
          pointHom S (CoherentNerve.edgePath j j le_rfl) := by
      rw [pointHom_edgePath_self, Category.comp_id]
    exact V.triangleCell_unit_right (Y := vertexFam S hS j) (pointHom_edgePath_self S j) he
      (triangleClass_of_eq S h (le_refl j) hp he) _
  cocycle {i j l m} h₁ h₂ h₃ x :=
    V.triangleCell_cocycle (Y := vertexFam S hS j) (Z := vertexFam S hS l)
      (T := vertexFam S hS m) (triangleClass S h₁ h₂) (triangleClass S h₂ h₃)
      (triangleClass S (h₁.trans h₂) h₃) (triangleClass S h₁ (h₂.trans h₃))
      (triangleClass_cocycle S h₁ h₂ h₃) x

/-- The diagrams of equal functors are equal. -/
theorem orderData_congr {S' : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J)
    (OperadicNerve.Fam U hC)} (hS' : ∀ i l, P ((S'.obj i).2 l)) (h : S = S') :
    V.orderData S hS = V.orderData S' hS' := by
  subst h
  rfl

theorem pointHom_edgePath_comap {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J) {i j : J'}
    (h : i ≤ j) :
    pointHom ((SimplicialThickening.functor f).comp SSet S) (CoherentNerve.edgePath i j h) =
      pointHom S (CoherentNerve.edgePath (f i) (f j) (f.monotone h)) :=
  (pointHom_comp_functor S f _).trans
    (congrArg (pointHom S) (IsUnarySimplex.functorMap_edgePath f h))

theorem triangleClass_comap {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J) {i j l : J'}
    (h : i ≤ j) (h' : j ≤ l) :
    triangleClass ((SimplicialThickening.functor f).comp SSet S) h h' =
      (triangleClass S (f.monotone h) (f.monotone h')).cast
        (pointHom_edgePath_comap S f (h.trans h'))
        (congrArg₂ (· ≫ ·) (pointHom_edgePath_comap S f h) (pointHom_edgePath_comap S f h')) := by
  unfold triangleClass
  rw [thickClass_comp_functor,
    thickClass_congr S (IsUnarySimplex.functorMap_edgePath f (h.trans h'))
      (IsUnarySimplex.functorMap_edgePath_comp f h h') _
      (OrderData.pathHom (OrderData.edgePath_subset_comp _ _))]
  exact (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
    ((Path.Homotopic.Quotient.cast_cast _ _ _ _ _).trans
      (Path.Homotopic.Quotient.cast_cast _ _ _ _ _).symm)

/-- The diagrams are compatible with monotone maps. -/
theorem orderData_comap {J' : Type (w + 1)} [LinearOrder J'] (f : J' →o J) :
    V.orderData ((SimplicialThickening.functor f).comp SSet S) (fun i l => hS ⟨f i.as⟩ l) =
      (V.orderData S hS).comap f :=
  OrderData.ext_of_tri fun i j l h h' =>
    V.tri_congr (X := vertexFam S hS (f i)) (Y := vertexFam S hS (f j))
      (Z := vertexFam S hS (f l)) (pointHom_edgePath_comap S f h)
      (pointHom_edgePath_comap S f h') (pointHom_edgePath_comap S f (h.trans h'))
      (triangleClass_comap S f h h')

/-! ### The map -/

variable {K : SSet.{w + 2}} (j : K ⟶ OperadicNerve U hC)
  (hj : ∀ (v : K _⦋0⦌) (l : Fin (OperadicNerve.family (j.app _ v)).1),
    P ((OperadicNerve.family (j.app _ v)).2 l))

include hj in
theorem mem_simplex {n : ℕ} (σ : K _⦋n⦌) (i : SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
    (l : Fin ((show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
      (OperadicNerve.Fam U hC) from j.app _ σ).obj i).1) :
    P (((show EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
      (OperadicNerve.Fam U hC) from j.app _ σ).obj i).2 l) := by
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin (n + 1))))
    (OperadicNerve.Fam U hC) := j.app _ σ
  have h : OperadicNerve.family (j.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op σ)) =
      S.obj i :=
    congrArg OperadicNerve.family
      (NatTrans.naturality_apply j (SimplexCategory.const ⦋0⦌ ⦋n⦌ i.as.down).op σ)
  exact (show ∀ l, P ((S.obj i).2 l) from h ▸ hj _) l

/-- The diagram of a simplex of the simplicial set. -/
@[implicit_reducible] def simplexData {n : ℕ} (σ : K _⦋n⦌) :
    OrderData k (ULift.{w + 1} (Fin (n + 1))) :=
  V.orderData (j.app _ σ) (mem_simplex j hj σ)

theorem simplexData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) :
    V.simplexData j hj (K.map g.op σ) = (V.simplexData j hj σ).comap g.toOrderHom.uliftMap :=
  (V.orderData_congr _ _ _ (NatTrans.naturality_apply j g.op σ)).trans
    (V.orderData_comap (j.app _ σ) (mem_simplex j hj σ) g.toOrderHom.uliftMap)

/-- The map to presentable linear categories. -/
def toMap : K ⟶ PrOp.{w} k where
  app d := ↾fun σ => OrderData.toFunctor (V.simplexData j hj (n := d.unop.len) σ)
  naturality d d' g := by
    ext σ
    exact (congrArg OrderData.toFunctor (V.simplexData_map j hj g.unop σ)).trans
      (OrderData.toFunctor_comap _ _)

/-- The map is over pointed finite sets. -/
theorem toMap_proj : V.toMap j hj ≫ PrOp.proj k = j ≫ OperadicNerve.proj U hC := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i i' f => ?_
  refine Eq.trans ?_ (Eq.trans (Category.id_comp _) (Category.comp_id _)).symm
  exact (congrArg (PrOp.Fam.indexFunctor k).map (CellMap.underlying_toFunctor_map
    (V.simplexData j hj (n := d.unop.len) σ) (i := ULift.up i) (j := ULift.up i')
      (show i ≤ i' from leOfHom f))).trans (funext fun x => congrFun (V.index_val _) x)

end FamPseudo

end FactorizationHomology.Bridge

end
