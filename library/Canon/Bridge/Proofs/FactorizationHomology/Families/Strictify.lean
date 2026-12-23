/-
Coherent data on families with given morphisms in place of their values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Framed

/-!
# Replacement of values by isomorphic morphisms

A gauge of coherent data gives for each morphism of families a morphism of the categories with an
isomorphism from the value, the identity at identities.  Along it the data can be made to have
these morphisms as values.

* `FamPseudo.frameOf`: a family with its own values.
* `FamPseudo.Gauge`, `FamPseudo.strictify`: the gauge and the replaced data.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w + 1} C]
  [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type (w + 1)}
  {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2} {P : C → Prop}

namespace FamPseudo

namespace Reading

variable {V : FamPseudo k U hC P} {F G : V.Frame}

/-- The isomorphism of equal readings given by the constant class. -/
theorem cell_of_eq {r r' : F ⟶ G} (h : r = r') :
    cell r r' ((Path.Homotopic.Quotient.refl r.hom).cast rfl (congrArg Reading.hom h).symm) =
      eqToHom (congrArg Reading.read h) := by
  subst h
  exact cell_refl r

theorem refl_trans_classComp {X Y Z : OperadicNerve.Fam U hC} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Path.Homotopic.Quotient.refl (a ≫ b)).trans
      (classComp (.refl a) (.refl b)) = .refl (a ≫ b) :=
  (Path.Homotopic.Quotient.refl_trans _).trans
    (Path.Homotopic.Quotient.eq.2 (homotopic_of_forall_eq fun _ => rfl))

theorem refl_eq_cast {X Y : OperadicNerve.Fam U hC} {a b : X ⟶ Y} (h : a = b) :
    Path.Homotopic.Quotient.refl a = (Path.Homotopic.Quotient.refl b).cast h h := by
  subst h
  simp

end Reading

variable (V : FamPseudo k U hC P)

/-- A family with the values of its members. -/
abbrev frameOf (X : FamIn U hC P) : V.Frame :=
  ⟨X.1.1, X.1.2, X.2, fun i => V.value (X.1.2 i) (X.2 i), fun _ => rfl⟩

/-- A morphism of the categories with an isomorphism from the value, for each morphism of
families, the identity at identities. -/
structure Gauge where
  /-- The morphism of the categories. -/
  read : ∀ {X Y : FamIn U hC P}, (X.1 ⟶ Y.1) → (V.obj X ⟶ V.obj Y)
  /-- The isomorphism from the value. -/
  iso : ∀ {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1), (V.val X Y).obj ⟨f⟩ ⟶ read f
  read_id : ∀ X : FamIn U hC P, read (𝟙 X.1) = 𝟙 (V.obj X)
  iso_id : ∀ X : FamIn U hC P,
    iso (𝟙 X.1) = eqToHom ((V.val_id X).trans (read_id X).symm)

variable {V} (G : V.Gauge)

namespace Gauge

/-- The reading of a morphism of families by a gauge. -/
def reading {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) : V.frameOf X ⟶ V.frameOf Y :=
  ⟨f, G.read f, G.iso f⟩

theorem reading_id (X : FamIn U hC P) : G.reading (𝟙 X.1) = 𝟙 (V.frameOf X) :=
  Reading.ext' rfl (G.read_id X) <| by
    change G.iso (𝟙 X.1) ≫ _ = eqToHom _ ≫ eqToHom (Frame.val_id (V.frameOf X))
    rw [G.iso_id]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

theorem reading_congr {X Y : FamIn U hC P} {f g : X.1 ⟶ Y.1} (h : f = g) :
    G.reading f = G.reading g := by
  subst h
  rfl

/-- The isomorphisms of the readings given by the classes of paths. -/
def val (X Y : FamIn U hC P) : FundamentalGroupoid (X.1 ⟶ Y.1) ⥤ (V.obj X ⟶ V.obj Y) where
  obj f := G.read f.as
  map {f g} c := Reading.cell (G.reading f.as) (G.reading g.as) c
  map_id f := Reading.cell_refl (G.reading f.as)
  map_comp {f g h} c c' :=
    Reading.cell_trans (G.reading f.as) (G.reading g.as) (G.reading h.as) c c'

/-- The comparison of the reading of a composite with the composite of the readings. -/
def comp {X Y Z : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    G.read (f ≫ g) ⟶ G.read f ≫ G.read g :=
  Reading.cell (G.reading (f ≫ g)) (G.reading f ≫ G.reading g) (.refl _)

theorem comp_natural {X Y Z : FamIn U hC P} {f f' : X.1 ⟶ Y.1} {g g' : Y.1 ⟶ Z.1}
    (α : Path.Homotopic.Quotient f f') (β : Path.Homotopic.Quotient g g') :
    (G.val X Z).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩) (classComp α β) ≫ G.comp f' g' =
      G.comp f g ≫ hcomp ((G.val X Y).map (X := ⟨f⟩) (Y := ⟨f'⟩) α)
        ((G.val Y Z).map (X := ⟨g⟩) (Y := ⟨g'⟩) β) := by
  refine (Reading.cell_trans (G.reading (f ≫ g)) (G.reading (f' ≫ g'))
    (G.reading f' ≫ G.reading g') (classComp α β) (.refl _)).symm.trans ?_
  refine Eq.trans ?_ (congrArg (G.comp f g ≫ ·) (Reading.cell_comp (r := G.reading f)
    (r' := G.reading f') (s := G.reading g) (s' := G.reading g') α β))
  refine Eq.trans ?_ (Reading.cell_trans (G.reading (f ≫ g)) (G.reading f ≫ G.reading g)
    (G.reading f' ≫ G.reading g') (.refl _) (classComp α β))
  exact congrArg (Reading.cell _ _)
    ((Path.Homotopic.Quotient.trans_refl _).trans (Path.Homotopic.Quotient.refl_trans _).symm)

theorem comp_assoc {X Y Z T : FamIn U hC P} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) (h : Z.1 ⟶ T.1) :
    G.comp (f ≫ g) h ≫ whiskerRight (G.comp f g) (G.read h) =
      eqToHom (congrArg (G.read (X := X) (Y := T)) (Category.assoc f g h)) ≫
        G.comp f (g ≫ h) ≫ whiskerLeft (G.read f) (G.comp g h) ≫
          eqToHom (Category.assoc _ _ _).symm := by
  refine (congrArg (G.comp (f ≫ g) h ≫ ·)
    (Reading.cell_whiskerRight (r := G.reading (f ≫ g)) (r' := G.reading f ≫ G.reading g)
      (.refl _) (G.reading h))).symm.trans ?_
  refine (Reading.cell_trans _ _ ((G.reading f ≫ G.reading g) ≫ G.reading h) _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg (fun e => eqToHom _ ≫ G.comp f (g ≫ h) ≫ e ≫ eqToHom _)
    (Reading.cell_whiskerLeft (G.reading f) (r := G.reading (g ≫ h))
      (r' := G.reading g ≫ G.reading h) (.refl _)))
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ _) (Reading.cell_trans
    (G.reading (f ≫ g ≫ h)) (G.reading f ≫ G.reading (g ≫ h))
    (G.reading f ≫ G.reading g ≫ G.reading h) _ _)).trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (Reading.cell_congr (G.reading_congr (Category.assoc f g h))
    (Category.assoc (G.reading f) (G.reading g) (G.reading h)) _)
  refine congrArg (Reading.cell _ _) ?_
  exact (Reading.refl_trans_classComp (f ≫ g) h).trans ((Reading.refl_eq_cast
    (Category.assoc f g h)).trans (congrArg (fun q : Path.Homotopic.Quotient (f ≫ g ≫ h)
      (f ≫ g ≫ h) => q.cast (Category.assoc f g h) (Category.assoc f g h))
        (Reading.refl_trans_classComp f (g ≫ h)).symm))

theorem comp_id_left {X Y : FamIn U hC P} (g : X.1 ⟶ Y.1) :
    G.comp (𝟙 X.1) g = eqToHom (by rw [G.read_id, Category.id_comp, Category.id_comp]) :=
  Reading.cell_of_eq ((G.reading_congr (Category.id_comp g)).trans
    ((Category.id_comp _).symm.trans (congrArg (· ≫ G.reading g) (G.reading_id X).symm)))

theorem comp_id_right {X Y : FamIn U hC P} (f : X.1 ⟶ Y.1) :
    G.comp f (𝟙 Y.1) = eqToHom (by rw [G.read_id, Category.comp_id, Category.comp_id]) :=
  Reading.cell_of_eq ((G.reading_congr (Category.comp_id f)).trans
    ((Category.comp_id _).symm.trans (congrArg (G.reading f ≫ ·) (G.reading_id Y).symm)))

end Gauge

/-- The data with the morphisms of a gauge as values. -/
def strictify : FamPseudo k U hC P where
  value := V.value
  val := G.val
  index_val {X Y} f := (funext fun i => (congrFun (G.iso f).2 (some i)).symm).trans
    (V.index_val f)
  val_id := G.read_id
  comp := G.comp
  comp_natural {X Y Z f f' g g'} α β x :=
    ((cellApp_comp _ _ x).symm.trans (congrArg (fun e => cellApp e x) (G.comp_natural α β))).trans
      ((cellApp_comp _ _ x).trans (congrArg (_ ≫ ·) (cellApp_hcomp' _ _ x)))
  comp_assoc {X Y Z T} f g h x := by
    refine ((congrArg (_ ≫ ·) (cellApp_whiskerRight _ _ x)).symm.trans
      (cellApp_comp _ _ x).symm).trans
      ((congrArg (fun e => cellApp e x) (G.comp_assoc f g h)).trans ?_)
    simp only [cellApp_comp, cellApp_whiskerLeft, cellApp_eqToHom, eqToHom_refl, Category.comp_id]
    rfl
  comp_id_left := G.comp_id_left
  comp_id_right := G.comp_id_right

end FamPseudo

end FactorizationHomology.Bridge

end
