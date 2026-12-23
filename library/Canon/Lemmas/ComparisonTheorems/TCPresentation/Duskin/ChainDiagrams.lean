/-
Diagrams of chains of 2-cells of a bicategory.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Choices
import Canon.TensorCat.TC.Presentation.ChainRows

/-!
# Diagrams of chains of 2-cells

A diagram in the bicategory of chains of `l` composable 2-cells of a bicategory `B` is a chain of
`l + 1` diagrams in `B` with the same objects.

* `ComparisonTheorems.TCPresentation.Chains.eval`: the diagrams in the chain.
* `ComparisonTheorems.TCPresentation.firstRow`: the map from the Duskin nerve of a bicategory to that of
  its chains of length zero.
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- The inclusion of a simplicial set at a vertex of the second factor. -/
def inclAt (K : SSet.{u}) (t : L _⦋0⦌) : K ⟶ tensorObj K L :=
  CartesianMonoidalCategory.lift (𝟙 K) (SSet.const t)

section Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- A functor with the values of an isomorphic functor and the comparison as isomorphisms is this
functor. -/
theorem copyObj_eq {F F' : C ⥤ D} (E : F ≅ F') {obj : C → D} {e : ∀ X, F.obj X ≅ obj X}
    (h : ∀ X, F'.obj X = obj X) (H : ∀ X, (e X).hom = E.hom.app X ≫ eqToHom (h X)) :
    F.copyObj obj e = F' := by
  obtain rfl : F'.obj = obj := funext h
  obtain rfl : e = fun X => E.app X := funext fun X => Iso.ext (by simpa using H X)
  refine Functor.hext (fun _ => rfl) fun X Y f => heq_of_eq ?_
  change E.inv.app X ≫ F.map f ≫ E.hom.app Y = F'.map f
  simp

/-- The comparison of a functor with given values with an isomorphic functor. -/
theorem isoCopyObj_hom_eq {F F' : C ⥤ D} (E : F ≅ F') {obj : C → D} {e : ∀ X, F.obj X ≅ obj X}
    (h : ∀ X, F'.obj X = obj X) (H : ∀ X, (e X).hom = E.hom.app X ≫ eqToHom (h X)) :
    (F.isoCopyObj obj e).hom = E.hom ≫ eqToHom (copyObj_eq E h H).symm := by
  ext X
  rw [NatTrans.comp_app, eqToHom_app]
  exact H X

/-- Isomorphisms from one object to equal objects, as morphisms. -/
theorem hom_eq_of_heq {a b b' : C} (h : b' = b) {α : a ≅ b} {α' : a ≅ b'} (H : α ≍ α') :
    α.hom = α'.hom ≫ eqToHom h := by
  subst h H
  simp

/-- Functors with the same values that are isomorphic to a third functor, by the same isomorphisms,
are equal. -/
theorem functor_eq_of_iso {F G G' : C ⥤ D} (θ : F ≅ G) (θ' : F ≅ G')
    (h : ∀ X, G'.obj X = G.obj X) (H : ∀ X, θ.app X ≍ θ'.app X) : G = G' :=
  (copyObj_eq (e := fun X => θ.app X) θ (fun _ => rfl) fun X => by simp).symm.trans
    (copyObj_eq θ' h fun X => hom_eq_of_heq (h X) (H X))

end Functor

namespace Chains

/-- The diagram at a place of a diagram of chains. -/
@[simps]
def eval (i : Fin (l.len + 1)) (X : Diagram K (Chains B l)) : Diagram K B where
  obj x := (X.obj x).as
  map e := (X.map e).obj i
  comp t := (X.comp t).app i
  map_id x := congrArg (fun F => F.obj i) (X.map_id x)
  comp_idComp e := by
    refine (congrArg (fun η => η.app i) (X.comp_idComp e)).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl
  comp_compId e := by
    refine (congrArg (fun η => η.app i) (X.comp_compId e)).trans ?_
    rw [NatTrans.comp_app, eqToHom_app]
    rfl
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (fun η => η.app i) (X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

/-- The functor of evaluation. -/
abbrev evalObj (i : Fin (l.len + 1)) (X : Diagrams K (Chains B l)) : Diagrams K B where
  as := eval i X.as

variable {X Y Z : Diagrams K (Chains B l)}

/-- The transformation at a place of a transformation of diagrams of chains. -/
abbrev evalMap (i : Fin (l.len + 1)) (σ : X ⟶ Y) : evalObj i X ⟶ evalObj i Y :=
  Diagrams.Trans.mk (fun x => (σ.app x).obj i) (fun e => (σ.naturality e).app i)
    fun t => congrArg (fun η => η.app i) (σ.naturality_comp t)

/-- The modification at a place of a modification of transformations of diagrams of chains. -/
@[simps]
def evalFunctor (i : Fin (l.len + 1)) (X Y : Diagrams K (Chains B l)) :
    (X ⟶ Y) ⥤ (evalObj i X ⟶ evalObj i Y) where
  obj σ := evalMap i σ
  map α := Diagrams.Modification.mk (fun x => (α.app x).app i)
    fun e => congrArg (fun η => η.app i) (α.naturality e)

/-- The diagram of diagrams at a place of a diagram of diagrams of chains. -/
@[simps]
def evalDiagram (i : Fin (l.len + 1)) (W : Diagram L (Diagrams K (Chains B l))) :
    Diagram L (Diagrams K B) where
  obj a := evalObj i (W.obj a)
  map a := evalMap i (W.map a)
  comp T := (evalFunctor i _ _).mapIso (W.comp T)
  map_id a := congrArg (evalMap i) (W.map_id a)
  comp_idComp a := (congrArg (evalFunctor i _ _).map (W.comp_idComp a)).trans
    (((evalFunctor i _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (evalFunctor i _ _) _)))
  comp_compId a := (congrArg (evalFunctor i _ _).map (W.comp_compId a)).trans
    (((evalFunctor i _ _).map_comp _ _).trans
      (congrArg (· ≫ _) (eqToHom_map (evalFunctor i _ _) _)))
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ :=
    congrArg (evalFunctor i _ _).map (W.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

variable {W : Diagram L (Diagrams K (Chains B l))}
  (G : ∀ i : Fin (l.len + 1), Choices (evalDiagram i W))

variable (W) in
/-- The comparison that is prescribed at an edge of the second factor. -/
def rightUnitIso (x : K _⦋0⦌) {a b : L _⦋0⦌} (f : Edge a b) :
    (W.map f).app x ≫ (W.obj b).as.map (.id x) ≅ (W.map f).app x :=
  eqToIso (by rw [(W.obj b).as.map_id]) ≪≫ ρ_ ((W.map f).app x)

variable (W) in
/-- The comparison that is prescribed at an edge of the first factor. -/
def leftUnitIso {x y : K _⦋0⦌} (e : Edge x y) (a : L _⦋0⦌) :
    (W.map (.id a)).app x ≫ (W.obj a).as.map e ≅ (W.obj a).as.map e :=
  eqToIso (by rw [W.map_id]; rfl) ≪≫ λ_ ((W.obj a).as.map e)

/-- The prescribed choice at an edge of the second factor, at all places. -/
theorem iso_id_left_app (x : K _⦋0⦌) {a b : L _⦋0⦌} (f : Edge a b) (i : Fin (l.len + 1)) :
    ((G i).iso (.id x) f).hom =
      (rightUnitIso W x f).hom.app i ≫ eqToHom ((G i).map_id_left x f).symm := by
  refine ((G i).iso_id_left x f).trans ?_
  rw [rightUnitIso, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app]
  exact (Category.assoc _ _ _).symm

/-- The prescribed choice at an edge of the first factor, at all places. -/
theorem iso_id_right_app {x y : K _⦋0⦌} (e : Edge x y) (a : L _⦋0⦌) (i : Fin (l.len + 1)) :
    ((G i).iso e (.id a)).hom =
      (leftUnitIso W e a).hom.app i ≫ eqToHom ((G i).map_id_right e a).symm := by
  refine ((G i).iso_id_right e a).trans ?_
  rw [leftUnitIso, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, eqToHom_app]
  exact (Category.assoc _ _ _).symm

/-- Choices for a diagram of diagrams of chains, from choices at all places. -/
@[simps]
def choices : Choices W where
  map {x _} e {_ m} a := ((W.map a).app x ≫ (W.obj m).as.map e : _ ⟶ _).copyObj
    (fun i => (G i).map e a) fun i => (G i).iso e a
  iso {x _} e {_ m} a := ((W.map a).app x ≫ (W.obj m).as.map e : _ ⟶ _).isoCopyObj
    (fun i => (G i).map e a) fun i => (G i).iso e a
  map_id_left x _ _ a := copyObj_eq _ (fun i => ((G i).map_id_left x a).symm)
    (iso_id_left_app G x a)
  map_id_right e a := copyObj_eq _ (fun i => ((G i).map_id_right e a).symm)
    (iso_id_right_app G e a)
  iso_id_left x _ _ a := (isoCopyObj_hom_eq _ _ (iso_id_left_app G x a)).trans
    (Category.assoc _ _ _)
  iso_id_right e a := (isoCopyObj_hom_eq _ _ (iso_id_right_app G e a)).trans
    (Category.assoc _ _ _)

/-- The diagram at a place of the diagram of chains that choices give. -/
theorem eval_uncurry_choices (i : Fin (l.len + 1)) :
    eval i (choices G).uncurry = (G i).uncurry :=
  Diagram.ext_heq (fun _ => rfl) (fun _ => HEq.rfl) fun _ => heq_of_eq (Iso.ext rfl)

/-- A diagram of chains on a product can be found from its diagram of diagrams and the diagrams at
its places. -/
theorem exists_curry_eq_and_eval_eq (W : Diagram L (Diagrams K (Chains B l)))
    (Z : Fin (l.len + 1) → Diagram (tensorObj K L) B) (h : ∀ i, curry (Z i) = evalDiagram i W) :
    ∃ H : Diagram (tensorObj K L) (Chains B l), curry H = W ∧ ∀ i, eval i H = Z i := by
  choose G hG using fun i => Choices.exists_uncurry_eq (Z i) (h i)
  exact ⟨(choices G).uncurry, (choices G).curry_uncurry,
    fun i => (eval_uncurry_choices G i).trans (hG i)⟩

/-! ### Chains with given places -/

/-- The values of a diagram of chains on the edges of a triangle: the value on the long edge is
determined by the other two and by the diagrams at all places. -/
theorem hcomp_ext {x y z x' y' z' : Chains B l} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} {h' : x' ⟶ z'}
    (hf : f ≍ f') (hg : g ≍ g') {θ : f ≫ g ≅ h} {θ' : f' ≫ g' ≅ h'}
    (hh : ∀ i : Fin (l.len + 1), h.obj i ≍ h'.obj i)
    (H : ∀ i : Fin (l.len + 1), θ.app i ≍ θ'.app i) : h ≍ h' := by
  subst hx hy hz hf hg
  exact heq_of_eq (functor_eq_of_iso θ θ' (fun i => (eq_of_heq (hh i)).symm) H)

/-- The left unitors of equal 1-cells, composed with equal 2-cells. -/
theorem symm_trans_leftUnitor_heq {a b : B} {q q' r : a ⟶ b} (hq : q = q') {α : 𝟙 a ≫ q ≅ r}
    {α' : 𝟙 a ≫ q' ≅ r} (h : α ≍ α') : α.symm ≪≫ λ_ q ≍ α'.symm ≪≫ λ_ q' := by
  subst hq h
  rfl

/-- The value of a diagram of chains on the second short edge of a triangle is determined by the
other two and by the diagrams at all places, if the value on the first short edge is an identity. -/
theorem hcomp_cancel {x y z x' y' z' : Chains B l} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} {h' : x' ⟶ z'}
    (hf : f ≍ f') (hh : h ≍ h') {θ : f ≫ g ≅ h} {θ' : f' ≫ g' ≅ h'}
    (hg : ∀ i : Fin (l.len + 1), g.obj i ≍ g'.obj i)
    (H : ∀ i : Fin (l.len + 1), θ.app i ≍ θ'.app i) (hxy : x' = y') (hid : 𝟙 x' ≍ f') : g ≍ g' := by
  subst hx hy hz hf hh hxy hid
  exact heq_of_eq (functor_eq_of_iso (θ.symm ≪≫ λ_ g) (θ'.symm ≪≫ λ_ g')
    (fun i => (eq_of_heq (hg i)).symm) fun i => symm_trans_leftUnitor_heq (eq_of_heq (hg i)) (H i))

/-- Invertible 2-cells of chains are equal if they are equal at all places. -/
theorem comp_heq_of_app {x y z x' y' z' : Chains B l} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} {h' : x' ⟶ z'}
    (hf : f ≍ f') (hg : g ≍ g') (hh : h ≍ h') {θ : f ≫ g ≅ h} {θ' : f' ≫ g' ≅ h'}
    (H : ∀ i : Fin (l.len + 1), θ.app i ≍ θ'.app i) : θ ≍ θ' := by
  subst hx hy hz hf hg hh
  exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun i => congrArg Iso.hom (eq_of_heq (H i)))))

variable {H H' : Diagram K (Chains B l)} (h : ∀ i, eval i H = eval i H')

include h

/-- Diagrams of chains with the same diagrams at all places have the same objects. -/
theorem obj_eq (x : K _⦋0⦌) : H.obj x = H'.obj x :=
  congrArg (fun Z : Diagram K B => Z.obj x) (h 0)

/-- Diagrams of chains with the same diagrams at all places and the same chains on the edges are
equal. -/
theorem ext_of_eval (hm : ∀ {x y : K _⦋0⦌} (e : Edge x y), H.map e ≍ H'.map e) : H = H' :=
  Diagram.ext_heq (obj_eq h) hm fun t =>
    comp_heq_of_app (obj_eq h _) (obj_eq h _) (obj_eq h _) (hm _) (hm _) (hm _)
      fun i => congr_arg_heq (fun Z : Diagram K B => Z.comp t) (h i)

variable {x y z : K _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z} (t : Edge.CompStruct e f g)

include t

/-- Diagrams of chains with the same diagrams at all places have the same chain on the long edge of
a triangle if they have the same chains on the short edges. -/
theorem map_heq_of_compStruct (he : H.map e ≍ H'.map e) (hf : H.map f ≍ H'.map f) :
    H.map g ≍ H'.map g :=
  hcomp_ext (obj_eq h x) (obj_eq h y) (obj_eq h z) he hf (θ := H.comp t) (θ' := H'.comp t)
    (fun i => congr_arg_heq (fun Z : Diagram K B => Z.map g) (h i))
    fun i => congr_arg_heq (fun Z : Diagram K B => Z.comp t) (h i)

/-- Diagrams of chains with the same diagrams at all places have the same chain on the second short
edge of a triangle if they have the same chains on the other edges and an identity on the first. -/
theorem map_heq_of_compStruct' (he : H.map e ≍ H'.map e) (hg : H.map g ≍ H'.map g)
    (hxy : H'.obj x = H'.obj y) (hid : 𝟙 (H'.obj x) ≍ H'.map e) : H.map f ≍ H'.map f :=
  hcomp_cancel (obj_eq h x) (obj_eq h y) (obj_eq h z) he hg (θ := H.comp t) (θ' := H'.comp t)
    (fun i => congr_arg_heq (fun Z : Diagram K B => Z.map f) (h i))
    (fun i => congr_arg_heq (fun Z : Diagram K B => Z.comp t) (h i)) hxy hid

end Chains

namespace Chains

/-! ### Chains of modifications -/

variable (l) in
/-- The diagram of constant chains. -/
@[simps]
def constDiagram (X : Diagram K B) : Diagram K (Chains B l) where
  obj x := X.obj x
  map e := (Functor.const _).obj (X.map e)
  comp {_ _ _ e f _} t := NatIso.ofComponents (fun _ => X.comp t) fun _ =>
    show (𝟙 (X.map e) ▷ X.map f ≫ X.map e ◁ 𝟙 (X.map f)) ≫ (X.comp t).hom =
      (X.comp t).hom ≫ 𝟙 _ by simp
  map_id x := congrArg (Functor.const _).obj (X.map_id x)
  comp_idComp e := NatTrans.ext (funext fun i => by
    rw [NatTrans.comp_app, eqToHom_app]
    exact X.comp_idComp e)
  comp_compId e := NatTrans.ext (funext fun i => by
    rw [NatTrans.comp_app, eqToHom_app]
    exact X.comp_compId e)
  comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃ := NatTrans.ext (funext fun _ =>
    X.comp_assoc t₀ t₁ t₂ t₃ s h₀ h₁ h₂ h₃)

/-- The functor that sends a transformation to its 1-cell at a vertex. -/
@[simps]
def appFunctor (X Y : Diagrams K B) (x : K _⦋0⦌) : (X ⟶ Y) ⥤ (X.as.obj x ⟶ Y.as.obj x) where
  obj σ := σ.app x
  map α := α.app x

variable (l) in
/-- The diagram of constant chains, as an object. -/
abbrev constObj (X : Diagrams K B) : Diagrams K (Chains B l) where
  as := constDiagram l X.as

/-- The transformation of diagrams of chains that a chain of modifications is. -/
abbrev ofChain {X Y : Diagrams K B} (F : Fin (l.len + 1) ⥤ (X ⟶ Y)) :
    constObj l X ⟶ constObj l Y :=
  Diagrams.Trans.mk (fun x => F ⋙ appFunctor X Y x)
    (fun {x y} e => NatIso.ofComponents (fun i => (F.obj i).naturality e) fun {i j} u =>
      show (𝟙 (X.as.map e) ▷ (F.obj i).app y ≫ X.as.map e ◁ (F.map u).app y) ≫
          ((F.obj j).naturality e).hom = ((F.obj i).naturality e).hom ≫
            (F.map u).app x ▷ Y.as.map e ≫ (F.obj j).app x ◁ 𝟙 (Y.as.map e) by
        simpa using (F.map u).naturality e)
    fun t => NatTrans.ext (funext fun i => (F.obj i).naturality_comp t)

end Chains

variable (B) in
/-- The Duskin nerve of a bicategory as its first row. -/
def firstRow : duskinNerve B ⟶ duskinNerve (Chains B ⦋0⦌) where
  app _ := ↾Chains.constDiagram ⦋0⦌

end ComparisonTheorems.TCPresentation
