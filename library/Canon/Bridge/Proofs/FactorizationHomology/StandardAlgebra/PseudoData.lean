import Canon.Lemmas.PrOperad.CellMap.Cells
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Maps from nerves of categories to `PrOp k`

Families on the objects of a category `C`, morphisms of families on its morphisms, isomorphisms
for composites satisfying the equation of three composable morphisms and coherent units give a map
from the nerve of `C`, after the identities have been put on the identities.

* `FactorizationHomology.Bridge.PseudoData k C`: these data;
* `PseudoData.transport`: the values may be replaced by adjoint equivalent families;
* `PseudoData.mate`, `PseudoData.choiceCell_eq_of_mates`: morphisms of families compatible with
  the equivalences of values give choices, with computable isomorphisms of composites;
* `PseudoData.toCellMap`: the data of a map, for a choice of isomorphic morphisms of families;
* `PseudoData.toHom_app_mk₂`: its value at a pair of composable morphisms.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- Families, morphisms of families and coherent isomorphisms on a category. -/
structure PseudoData (k : Type w) [CommRing k] (C : Type (w + 2)) [Category.{w} C] where
  /-- The family of an object. -/
  obj : C → PrOp.Fam.{w} k
  /-- The morphism of families of a morphism. -/
  map : ∀ {a b : C}, (a ⟶ b) → (obj a ⟶ obj b)
  /-- The isomorphism of a composite. -/
  cell : ∀ {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}, f ≫ g = h →
    (map h ⟶ map f ≫ map g)
  /-- The isomorphism of an identity. -/
  unit : ∀ a, map (𝟙 a) ⟶ 𝟙 (obj a)
  cell_unit : ∀ a (x : (obj a).total), cellApp (cell (Category.id_comp (𝟙 a))) x ≫
    (Hom.functor (map (𝟙 a))).map (cellApp (unit a) x) = 𝟙 ((Hom.functor (map (𝟙 a))).obj x)
  cocycle : ∀ {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {fg : a ⟶ c} {gh : b ⟶ d}
    {fgh : a ⟶ d} (h₃ : f ≫ g = fg) (h₀ : g ≫ h = gh) (h₁ : fg ≫ h = fgh) (h₂ : f ≫ gh = fgh)
    (x : (obj a).total),
      cellApp (cell h₁) x ≫ (Hom.functor (map h)).map (cellApp (cell h₃) x) =
        cellApp (cell h₂) x ≫ cellApp (cell h₀) ((Hom.functor (map f)).obj x)

namespace PseudoData

variable {k : Type w} [CommRing k] {C : Type (w + 2)} [Category.{w} C] (P : PseudoData k C)

/-! ### Changing the values -/

theorem comp_map_eq {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {p : B} {q r s : A}
    {i : p ⟶ F.obj s} {c : p ⟶ F.obj q} {e : q ⟶ r} {t : r ⟶ s} {u : q ⟶ s}
    (h : e ≫ t = u) (h' : c ≫ F.map u = i) : (c ≫ F.map e) ≫ F.map t = i := by
  rw [Category.assoc, ← F.map_comp, h, h']

theorem comp_map_comp_eq {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {q r : B}
    {s t : A} {e : q ⟶ F.obj s} {e' : r ⟶ F.obj t} {u : q ⟶ r} {g : s ⟶ t} {v : A}
    {d : t ⟶ v} (hv : r = F.obj v) (hn : u ≫ e' = e ≫ F.map g)
    (ht : e' ≫ F.map d = eqToHom hv) : e ≫ F.map (g ≫ d) = u ≫ eqToHom hv := by
  rw [F.map_comp, ← Category.assoc, ← hn, Category.assoc, ht]

theorem cancel_left {A : Type*} [Category A] {p q r : A} {i : q ⟶ p} {c : p ⟶ q}
    {u v : q ⟶ r} (hi : i ≫ c = 𝟙 q) (h : c ≫ u = c ≫ v) : u = v := by
  rw [← Category.id_comp u, ← hi, Category.assoc, h, reassoc_of% hi]

theorem cocycle_paste {A B D : Type*} [Category A] [Category B] [Category D] (Mg : A ⥤ B)
    (Mh : B ⥤ D) {a a' : A} {p r r' : B} {o m m' : D} {eb : a ⟶ a'} {c₁ : o ⟶ Mh.obj p}
    {c₃ : p ⟶ Mg.obj a} {c₂ : o ⟶ m} {q : m ⟶ m'} {c₀ : m ⟶ Mh.obj (Mg.obj a)}
    {c₀' : m' ⟶ Mh.obj (Mg.obj a')} {e : p ⟶ r} {e' : Mg.obj a' ⟶ r'} {t : r ⟶ r'}
    (n : (c₃ ≫ Mg.map eb) ≫ e' = e ≫ t) (n' : q ≫ c₀' = c₀ ≫ Mh.map (Mg.map eb))
    (hc : c₁ ≫ Mh.map c₃ = c₂ ≫ c₀) :
    (c₁ ≫ Mh.map e) ≫ Mh.map t = (c₂ ≫ q) ≫ c₀' ≫ Mh.map e' := by
  rw [Category.assoc, ← Mh.map_comp, ← n, Category.assoc, Category.assoc, reassoc_of% n',
    Mh.map_comp, Mh.map_comp, reassoc_of% hc]

section Transport

variable (obj' : C → PrOp.Fam.{w} k) (φ : ∀ a, obj' a ⟶ P.obj a) (ψ : ∀ a, P.obj a ⟶ obj' a)
  (ε : ∀ a, 𝟙 (P.obj a) ⟶ ψ a ≫ φ a) (δ : ∀ a, φ a ≫ ψ a ⟶ 𝟙 (obj' a))

/-- The isomorphism of a composite between adjoint equivalent values. -/
def transportCell {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (H : f ≫ g = h) :
    φ a ≫ P.map h ≫ ψ c ⟶ (φ a ≫ P.map f ≫ ψ b) ≫ φ b ≫ P.map g ≫ ψ c :=
  whiskerLeft (φ a) (whiskerRight
    (P.cell H ≫ whiskerLeft (P.map f) (whiskerRight (ε b) (P.map g))) (ψ c))

theorem cellApp_transportCell {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (H : f ≫ g = h)
    (x : (obj' a).total) :
    cellApp (P.transportCell obj' φ ψ ε H) x = (Hom.functor (ψ c)).map
      (cellApp (P.cell H) ((Hom.functor (φ a)).obj x) ≫ (Hom.functor (P.map g)).map
        (cellApp (ε b) ((Hom.functor (P.map f)).obj ((Hom.functor (φ a)).obj x)))) := by
  refine (cellApp_whiskerLeft _ _ x).trans ((cellApp_whiskerRight _ _ _).trans ?_)
  refine congrArg (Hom.functor (ψ c)).map ((cellApp_comp _ _ _).trans ?_)
  exact congrArg _ ((cellApp_whiskerLeft _ _ _).trans (cellApp_whiskerRight _ _ _))

variable (htri : ∀ a (x : (obj' a).total), cellApp (ε a) ((Hom.functor (φ a)).obj x) ≫
  (Hom.functor (φ a)).map (cellApp (δ a) x) = 𝟙 ((Hom.functor (φ a)).obj x))

/-- The data with the values replaced by adjoint equivalent families. -/
def transport : PseudoData k C where
  obj := obj'
  map {a b} f := φ a ≫ P.map f ≫ ψ b
  cell H := P.transportCell obj' φ ψ ε H
  unit a := whiskerLeft (φ a) (whiskerRight (P.unit a) (ψ a)) ≫ δ a
  cell_unit a x := by
    let F := Hom.functor (φ a)
    let M := Hom.functor (P.map (𝟙 a))
    let G := Hom.functor (ψ a)
    let y := F.obj x
    have hu : cellApp (whiskerLeft (φ a) (whiskerRight (P.unit a) (ψ a)) ≫ δ a) x =
        G.map (cellApp (P.unit a) y) ≫ cellApp (δ a) x :=
      (cellApp_comp _ _ x).trans (congrArg (· ≫ _)
        ((cellApp_whiskerLeft _ _ x).trans (cellApp_whiskerRight _ _ _)))
    rw [cellApp_transportCell]
    refine (congrArg (fun u => G.map (cellApp (P.cell _) y ≫ M.map (cellApp (ε a) (M.obj y))) ≫
      G.map (M.map (F.map u))) hu).trans ?_
    refine (G.map_comp _ _).symm.trans ((congrArg G.map ?_).trans (G.map_id _))
    exact comp_map_eq M ((comp_map_comp_eq F (rfl : y = F.obj x)
      (cellApp_naturality (ε a) (cellApp (P.unit a) y)) (htri a x)).trans (Category.comp_id _))
      (P.cell_unit a y)
  cocycle {a b c d f g h fg gh fgh} h₃ h₀ h₁ h₂ x := by
    let y := (Hom.functor (φ a)).obj x
    let F (b : C) := Hom.functor (φ b)
    let G (b : C) := Hom.functor (ψ b)
    let Mf := Hom.functor (P.map f)
    let Mg := Hom.functor (P.map g)
    let Mh := Hom.functor (P.map h)
    let Mgh := Hom.functor (P.map gh)
    simp only [cellApp_transportCell]
    let z := (F b).obj ((G b).obj (Mf.obj y))
    change (G d).map (cellApp (P.cell h₁) y ≫ Mh.map (cellApp (ε c) _)) ≫
        (G d).map (Mh.map ((F c).map ((G c).map
          (cellApp (P.cell h₃) y ≫ Mg.map (cellApp (ε b) (Mf.obj y)))))) =
      (G d).map (cellApp (P.cell h₂) y ≫ Mgh.map (cellApp (ε b) (Mf.obj y))) ≫
        (G d).map (cellApp (P.cell h₀) z ≫ Mh.map (cellApp (ε c) (Mg.obj z)))
    rw [← (G d).map_comp, ← (G d).map_comp]
    exact congrArg (G d).map (cocycle_paste Mg Mh
      (cellApp_naturality (ε c) (cellApp (P.cell h₃) y ≫ Mg.map (cellApp (ε b) (Mf.obj y))))
      (cellApp_naturality (P.cell h₀) (cellApp (ε b) (Mf.obj y)))
      (P.cocycle h₃ h₀ h₁ h₂ y))

end Transport

/-! ### Identities on the identities -/

/-- Morphisms of families isomorphic to the given ones. -/
abbrev Choice := ∀ {a b : C} (f : a ⟶ b), Σ g : P.obj a ⟶ P.obj b, (g ⟶ P.map f)

/-- The unit as an isomorphism to the morphism of an identification. -/
def unitTo {a b : C} (e : a = b) : eqToHom (congrArg P.obj e) ⟶ P.map (eqToHom e) := by
  subst e
  exact Groupoid.inv (P.unit a)

open scoped Classical in
/-- The choice with the identities on the identities. -/
def strictChoice (Q : P.Choice) : P.Choice := fun {a b} f =>
  if h : ∃ e : a = b, f = eqToHom e then
    ⟨eqToHom (congrArg P.obj h.choose),
      P.unitTo h.choose ≫ eqToHom (congrArg P.map h.choose_spec.symm)⟩
  else Q f

theorem strictChoice_id (Q : P.Choice) (a : C) :
    P.strictChoice Q (𝟙 a) = ⟨𝟙 (P.obj a), Groupoid.inv (P.unit a)⟩ := by
  rw [strictChoice, dif_pos ⟨rfl, rfl⟩]
  exact Sigma.ext rfl (heq_of_eq (Category.comp_id _))

theorem strictChoice_of_not (Q : P.Choice) {a b : C} (f : a ⟶ b)
    (h : ¬ ∃ e : a = b, f = eqToHom e) : P.strictChoice Q f = Q f :=
  dif_neg h

/-- The isomorphism of a composite between chosen morphisms. -/
def choiceCell (S : P.Choice) {a b c : C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (H : f ≫ g = h) :
    (S h).1 ⟶ (S f).1 ≫ (S g).1 :=
  (S h).2 ≫ P.cell H ≫ hcomp (Groupoid.inv (S f).2) (Groupoid.inv (S g).2)

theorem choiceCell_id_id (S : P.Choice) {a : C}
    (hS : S (𝟙 a) = ⟨𝟙 (P.obj a), Groupoid.inv (P.unit a)⟩) (x : (P.obj a).total) :
    cellApp (P.choiceCell S (Category.id_comp (𝟙 a))) x =
      eqToHom (by rw [hS]; rfl) := by
  have key : ∀ p : Σ g : P.obj a ⟶ P.obj a, (g ⟶ P.map (𝟙 a)),
      p = ⟨𝟙 (P.obj a), Groupoid.inv (P.unit a)⟩ → ∀ (e : (Hom.functor p.1).obj x =
        (Hom.functor (p.1 ≫ p.1)).obj x),
      cellApp (p.2 ≫ P.cell (Category.id_comp (𝟙 a)) ≫
        hcomp (Groupoid.inv p.2) (Groupoid.inv p.2)) x = eqToHom e := by
    rintro _ rfl e
    have hinv : Groupoid.inv (Groupoid.inv (P.unit a)) = P.unit a := hom₂_ext rfl
    rw [eqToHom_refl, hinv, cellApp_comp, cellApp_comp, cellApp_hcomp']
    refine (congrArg (fun u => cellApp (Groupoid.inv (P.unit a)) x ≫ u)
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun u => u ≫ cellApp (P.unit a) x)
        (P.cell_unit a x)).trans (Category.id_comp _)))).trans ?_
    exact CellMap.inv_hom_comp_cellApp (P.unit a) x
  exact key _ hS _

theorem choiceCell_cocycle (S : P.Choice) {a b c d : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {fg : a ⟶ c} {gh : b ⟶ d} {fgh : a ⟶ d} (h₃ : f ≫ g = fg) (h₀ : g ≫ h = gh)
    (h₁ : fg ≫ h = fgh) (h₂ : f ≫ gh = fgh) (x : (P.obj a).total) :
    cellApp (P.choiceCell S h₁) x ≫
        (Hom.functor (S h).1).map (cellApp (P.choiceCell S h₃) x) =
      cellApp (P.choiceCell S h₂) x ≫
        cellApp (P.choiceCell S h₀) ((Hom.functor (S f).1).obj x) :=
  CellMap.replace_cocycle (S f).2 (S g).2 (S h).2 (S fg).2 (S gh).2 (S fgh).2 (P.cell h₃)
    (P.cell h₀) (P.cell h₁) (P.cell h₂) x (P.cocycle h₃ h₀ h₁ h₂ x)

theorem eq_eqToHom_of_left {A B : PrOp.Fam.{w} k} {i : A ⟶ A} (hi : i = 𝟙 A) {f : A ⟶ B}
    (c : f ⟶ i ≫ f) (e : f = i ≫ f) (cii : i ⟶ i ≫ i)
    (hcii : ∀ x, cellApp cii x = eqToHom (by rw [hi]; rfl))
    (eq : ∀ x, cellApp c x ≫ (Hom.functor f).map (cellApp cii x) =
      cellApp c x ≫ cellApp c ((Hom.functor i).obj x)) : c = eqToHom e := by
  subst hi
  refine cell_ext fun x => ?_
  have h : 𝟙 _ = cellApp c x :=
    ((Hom.functor f).map_id x).symm.trans ((congrArg (Hom.functor f).map (hcii x).symm).trans
      ((cancel_left (CellMap.inv_hom_comp_cellApp c x) (eq x))))
  exact h.symm.trans (cellApp_eqToHom e x).symm

theorem eq_eqToHom_of_right {A B : PrOp.Fam.{w} k} {i : B ⟶ B} (hi : i = 𝟙 B) {f : A ⟶ B}
    (c : f ⟶ f ≫ i) (e : f = f ≫ i) (cii : i ⟶ i ≫ i)
    (hcii : ∀ x, cellApp cii x = eqToHom (by rw [hi]; rfl))
    (eq : ∀ x, cellApp c x ≫ (Hom.functor i).map (cellApp c x) =
      cellApp c x ≫ cellApp cii ((Hom.functor f).obj x)) : c = eqToHom e := by
  subst hi
  refine cell_ext fun x => ?_
  have h : cellApp c x = 𝟙 _ :=
    (cancel_left (CellMap.inv_hom_comp_cellApp c x) (eq x)).trans (hcii _)
  exact h.trans (cellApp_eqToHom e x).symm

theorem choiceCell_left (S : P.Choice) {a b : C}
    (hS : S (𝟙 a) = ⟨𝟙 (P.obj a), Groupoid.inv (P.unit a)⟩) {i : a ⟶ a} (hi : i = 𝟙 a)
    {g : a ⟶ b} (H : i ≫ g = g) (e : (S g).1 = (S i).1 ≫ (S g).1) :
    P.choiceCell S H = eqToHom e := by
  subst hi
  exact eq_eqToHom_of_left (congrArg Sigma.fst hS) _ e _ (P.choiceCell_id_id S hS)
    (P.choiceCell_cocycle S (Category.id_comp _) H H H)

theorem choiceCell_right (S : P.Choice) {a b : C}
    (hS : S (𝟙 b) = ⟨𝟙 (P.obj b), Groupoid.inv (P.unit b)⟩) {i : b ⟶ b} (hi : i = 𝟙 b)
    {g : a ⟶ b} (H : g ≫ i = g) (e : (S g).1 = (S g).1 ≫ (S i).1) :
    P.choiceCell S H = eqToHom e := by
  subst hi
  exact eq_eqToHom_of_right (congrArg Sigma.fst hS) _ e _ (P.choiceCell_id_id S hS)
    (P.choiceCell_cocycle S H (Category.id_comp _) H H)

/-- The data of a map from the nerve, with the chosen morphisms of families on the edges that are
not identities. -/
def toCellMap (Q : P.Choice) : CellMap k (nerve C) where
  obj a := P.obj (nerveEquiv a)
  map e := (P.strictChoice Q (nerve.homEquiv e)).1
  cell h := P.choiceCell (P.strictChoice Q) (nerve.homEquiv_comp h)
  map_id a := (congrArg (fun f => (P.strictChoice Q f).1) (nerve.homEquiv_id a)).trans
    (congrArg Sigma.fst (P.strictChoice_id Q _))
  cell_idComp _ := P.choiceCell_left _ (P.strictChoice_id Q _) (nerve.homEquiv_id _) _ _
  cell_compId _ := P.choiceCell_right _ (P.strictChoice_id Q _) (nerve.homEquiv_id _) _ _
  cocycle h₃ h₀ h₁ h₂ _ _ _ _ _ x :=
    P.choiceCell_cocycle _ (nerve.homEquiv_comp h₃) (nerve.homEquiv_comp h₀)
      (nerve.homEquiv_comp h₁) (nerve.homEquiv_comp h₂) x

/-- The value at a morphism is the edge of the chosen morphism of families. -/
theorem toHom_app_mk₁ (Q : P.Choice) {a b : C} (f : a ⟶ b) :
    (P.toCellMap Q).toHom.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      PrOp.edge (P.strictChoice Q f).1 := by
  refine ((P.toCellMap Q).toHom_app_edge (nerve.edgeMk f)).trans (congrArg PrOp.edge ?_)
  exact congrArg (fun g : a ⟶ b => (P.strictChoice Q g).1) (nerve.homEquiv_edgeMk f)

theorem triangle_congr (S : P.Choice) {a b c : C} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : a ⟶ c}
    (H : f ≫ g = h) (H' : f' ≫ g' = h') (hf : f = f') (hg : g = g') (hh : h = h') :
    PrOp.triangle (S f).1 (S g).1 (P.choiceCell S H) =
      PrOp.triangle (S f').1 (S g').1 (P.choiceCell S H') := by
  subst hf hg hh
  rfl

/-- The value at two composable morphisms is the triangle of their isomorphism. -/
theorem toHom_app_mk₂ (Q : P.Choice) {a b c : C} (f : a ⟶ b) (g : b ⟶ c) {h : a ⟶ c}
    (H : f ≫ g = h) :
    (P.toCellMap Q).toHom.app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      PrOp.triangle (P.strictChoice Q f).1 (P.strictChoice Q g).1
        (P.choiceCell (P.strictChoice Q) H) := by
  subst H
  let t : SSet.Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk (f ≫ g)) :=
    SSet.Edge.CompStruct.mk (ComposableArrows.mk₂ f g) (nerve.δ₂_mk₂_eq f g)
      (nerve.δ₀_mk₂_eq f g) (nerve.δ₁_mk₂_eq f g)
  exact ((P.toCellMap Q).toHom_app_triangle t).trans (P.triangle_congr _ _ _
    (nerve.homEquiv_edgeMk f) (nerve.homEquiv_edgeMk g) (nerve.homEquiv_edgeMk (f ≫ g)))

/-! ### Choices from compatible morphisms -/

theorem conj_square {A B D : Type*} [Category A] [Category B] [Category D] (F : D ⥤ B)
    (M : A ⥤ B) {o : B} {p p' : A} {q q' : D} {c : o ⟶ M.obj p} {u : p ⟶ p'}
    {v : p' ⟶ p} {s : M.obj p' ⟶ F.obj q'} {t : F.obj q' ⟶ M.obj p'} {r : o ⟶ F.obj q}
    {r' : F.obj q ⟶ o} {α : q ⟶ q'} (hu : u ≫ v = 𝟙 p) (hs : s ≫ t = 𝟙 _)
    (hr : r' ≫ r = 𝟙 _) (h : c ≫ M.map u ≫ s = r ≫ F.map α) :
    r' ≫ c = (F.map α ≫ t) ≫ M.map v := by
  have h' : c ≫ M.map u = r ≫ F.map α ≫ t := by
    rw [← Category.assoc r, ← h]
    simp only [Category.assoc, hs, Category.comp_id]
  rw [← Category.comp_id c, ← M.map_id, ← hu, M.map_comp, reassoc_of% h',
    reassoc_of% hr, Category.assoc]

theorem eq_map_of_comp_eq_id {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {p q : A}
    {d : q ⟶ p} {di : p ⟶ q} {e : F.obj p ⟶ F.obj q} (hd : d ≫ di = 𝟙 q)
    (h : e ≫ F.map d = 𝟙 _) : e = F.map di := by
  rw [← Category.comp_id e, ← F.map_id, ← hd, F.map_comp, reassoc_of% h]

theorem eq_of_comp_eq_id {A : Type*} [Category A] {p q : A} {t v : p ⟶ q} {u : q ⟶ p}
    (h : t ≫ u = 𝟙 p) (h' : u ≫ v = 𝟙 q) : t = v := by
  rw [← Category.comp_id t, ← h', reassoc_of% h]

theorem conj_cancel {A B : Type*} [Category A] [Category B] (F : A ⥤ B) {p q : A} {z : B}
    {i : p ⟶ q} {s : q ⟶ p} {d : z ⟶ F.obj p} {d' : F.obj p ⟶ z} (h : i ≫ s = 𝟙 p)
    (hd : d ≫ d' = 𝟙 z) : (d ≫ F.map i) ≫ F.map s ≫ d' = 𝟙 z := by
  rw [Category.assoc, ← F.map_comp_assoc, h, F.map_id, Category.id_comp, hd]

theorem mate_square {A B D E : Type*} [Category A] [Category B] [Category D] [Category E]
    (F : D ⥤ B) (F' : E ⥤ A) (G : B ⥤ D) (G' : A ⥤ E) (M : A ⥤ B) {q q' : D} {e : E}
    {p : A} {o : B} {α : q ⟶ q'} {t : F.obj q' ⟶ M.obj (F'.obj e)}
    {θ : F'.obj e ⟶ p} {r' : F.obj q ⟶ o} {c : o ⟶ M.obj p} {ι : q ⟶ G.obj (F.obj q)}
    {ι' : q' ⟶ G.obj (F.obj q')} {ε : p ⟶ F'.obj (G'.obj p)}
    {d : e ⟶ G'.obj (F'.obj e)} (hι : α ≫ ι' = ι ≫ G.map (F.map α))
    (hε : θ ≫ ε = F'.map d ≫ F'.map (G'.map θ))
    (h : r' ≫ c = (F.map α ≫ t) ≫ M.map θ) :
    (ι ≫ G.map r') ≫ G.map (c ≫ M.map ε) =
      α ≫ (ι' ≫ G.map t) ≫ G.map (M.map (F'.map (d ≫ G'.map θ))) := by
  simp only [Category.assoc, ← G.map_comp, reassoc_of% hι]
  refine congrArg (fun u => ι ≫ G.map u) ?_
  rw [← Category.assoc r' c, h, F'.map_comp]
  simp only [Category.assoc, ← M.map_comp]
  rw [hε]

theorem square_eq {B : Type*} [Category B] {p q q' r : B} {θ : p ⟶ q} {ε : q ⟶ r}
    {e : p ⟶ q'} {g : q' ⟶ r} {d : p ⟶ q'} (h : θ ≫ ε = e ≫ g) (he : e = d) :
    θ ≫ ε = d ≫ g := by
  rw [h, he]

section Mates

variable (obj' : C → PrOp.Fam.{w} k) (φ : ∀ a, obj' a ⟶ P.obj a) (ψ : ∀ a, P.obj a ⟶ obj' a)
  (ε : ∀ a, 𝟙 (P.obj a) ⟶ ψ a ≫ φ a) (δ : ∀ a, φ a ≫ ψ a ⟶ 𝟙 (obj' a))

/-- The choice at `f` of a morphism `g` that corresponds to `P.map f`. -/
def mate {a b : C} {f : a ⟶ b} {g : obj' a ⟶ obj' b} (ξ : φ a ≫ P.map f ⟶ g ≫ φ b) :
    g ⟶ φ a ≫ P.map f ≫ ψ b :=
  whiskerLeft g (Groupoid.inv (δ b)) ≫ whiskerRight (Groupoid.inv ξ) (ψ b)

theorem cellApp_mate {a b : C} {f : a ⟶ b} {g : obj' a ⟶ obj' b}
    (ξ : φ a ≫ P.map f ⟶ g ≫ φ b) (x : (obj' a).total) :
    cellApp (P.mate obj' φ ψ δ ξ) x = cellApp (Groupoid.inv (δ b)) ((Hom.functor g).obj x) ≫
      (Hom.functor (ψ b)).map (cellApp (Groupoid.inv ξ) x) :=
  (cellApp_comp _ _ x).trans
    (congrArg₂ (· ≫ ·) (cellApp_whiskerLeft _ _ x) (cellApp_whiskerRight _ _ x))

variable (htri : ∀ a (x : (obj' a).total), cellApp (ε a) ((Hom.functor (φ a)).obj x) ≫
  (Hom.functor (φ a)).map (cellApp (δ a) x) = 𝟙 ((Hom.functor (φ a)).obj x))

/-- The mate of the unit is the inverse of the unit of the changed data. -/
theorem mate_unit (a : C) :
    P.mate obj' φ ψ δ (g := 𝟙 (obj' a)) (whiskerLeft (φ a) (P.unit a)) =
      Groupoid.inv ((P.transport obj' φ ψ ε δ htri).unit a) := by
  refine cell_ext fun x => (P.cellApp_mate obj' φ ψ δ _ x).trans ?_
  have hw : cellApp (Groupoid.inv (whiskerLeft (φ a) (P.unit a))) x =
      cellApp (Groupoid.inv (P.unit a)) ((Hom.functor (φ a)).obj x) :=
    eq_of_comp_eq_id (CellMap.inv_hom_comp_cellApp _ x)
      ((congrArg (· ≫ _) (cellApp_whiskerLeft (φ a) (P.unit a) x)).trans
        (CellMap.hom_inv_comp_cellApp _ _))
  refine (congrArg (fun u => _ ≫ (Hom.functor (ψ a)).map u) hw).trans ?_
  refine eq_of_comp_eq_id (u := cellApp ((P.transport obj' φ ψ ε δ htri).unit a) x) ?_
    (CellMap.hom_inv_comp_cellApp _ x)
  change (cellApp (Groupoid.inv (δ a)) x ≫ (Hom.functor (ψ a)).map
      (cellApp (Groupoid.inv (P.unit a)) ((Hom.functor (φ a)).obj x))) ≫
    cellApp (whiskerLeft (φ a) (whiskerRight (P.unit a) (ψ a)) ≫ δ a) x = 𝟙 x
  rw [cellApp_comp, cellApp_whiskerLeft, cellApp_whiskerRight]
  exact conj_cancel (Hom.functor (ψ a)) (CellMap.inv_hom_comp_cellApp (P.unit a) _)
    (CellMap.inv_hom_comp_cellApp (δ a) x)

include htri in
/-- The isomorphism of a composite between the mates. -/
theorem choiceCell_eq_of_mates (S : (P.transport obj' φ ψ ε δ htri).Choice) {a b c : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (H : f ≫ g = h) {f' : obj' a ⟶ obj' b}
    {g' : obj' b ⟶ obj' c} {h' : obj' a ⟶ obj' c} {ξf : φ a ≫ P.map f ⟶ f' ≫ φ b}
    {ξg : φ b ≫ P.map g ⟶ g' ≫ φ c} {ξh : φ a ≫ P.map h ⟶ h' ≫ φ c}
    (Sf : S f = ⟨f', P.mate obj' φ ψ δ ξf⟩) (Sg : S g = ⟨g', P.mate obj' φ ψ δ ξg⟩)
    (Sh : S h = ⟨h', P.mate obj' φ ψ δ ξh⟩) (α : h' ⟶ f' ≫ g')
    (hα : ∀ x, cellApp (P.cell H) ((Hom.functor (φ a)).obj x) ≫
        (Hom.functor (P.map g)).map (cellApp ξf x) ≫
          cellApp ξg ((Hom.functor f').obj x) =
      cellApp ξh x ≫ (Hom.functor (φ c)).map (cellApp α x)) :
    PrOp.triangle (S f).1 (S g).1 ((P.transport obj' φ ψ ε δ htri).choiceCell S H) =
      PrOp.triangle f' g' α := by
  have key : ∀ (p : Σ m : obj' a ⟶ obj' b, (m ⟶ φ a ≫ P.map f ≫ ψ b))
      (q : Σ m : obj' b ⟶ obj' c, (m ⟶ φ b ≫ P.map g ≫ ψ c))
      (r : Σ m : obj' a ⟶ obj' c, (m ⟶ φ a ≫ P.map h ≫ ψ c)),
      p = ⟨f', P.mate obj' φ ψ δ ξf⟩ → q = ⟨g', P.mate obj' φ ψ δ ξg⟩ →
      r = ⟨h', P.mate obj' φ ψ δ ξh⟩ →
      PrOp.triangle p.1 q.1 (r.2 ≫ P.transportCell obj' φ ψ ε H ≫
        hcomp (Groupoid.inv p.2) (Groupoid.inv q.2)) = PrOp.triangle f' g' α := by
    rintro _ _ _ rfl rfl rfl
    refine congrArg (PrOp.triangle f' g') ?_
    have main : P.mate obj' φ ψ δ ξh ≫ P.transportCell obj' φ ψ ε H =
        α ≫ hcomp (P.mate obj' φ ψ δ ξf) (P.mate obj' φ ψ δ ξg) := by
      refine cell_ext fun x => ?_
      rw [cellApp_comp, cellApp_comp, cellApp_hcomp, cellApp_mate, cellApp_mate, cellApp_mate,
        cellApp_transportCell]
      have hε' : cellApp (ε b) ((Hom.functor (φ b)).obj ((Hom.functor f').obj x)) =
          (Hom.functor (φ b)).map (cellApp (Groupoid.inv (δ b)) ((Hom.functor f').obj x)) := by
        refine eq_map_of_comp_eq_id (Hom.functor (φ b)) (CellMap.hom_inv_comp_cellApp (δ b) _) ?_
        exact htri b _
      exact mate_square (Hom.functor (φ c)) (Hom.functor (φ b)) (Hom.functor (ψ c))
        (Hom.functor (ψ b)) (Hom.functor (P.map g))
        (cellApp_naturality (Groupoid.inv (δ c)) (cellApp α x))
        (square_eq (cellApp_naturality (ε b) (cellApp (Groupoid.inv ξf) x)) hε')
        (conj_square (Hom.functor (φ c)) (Hom.functor (P.map g))
          (CellMap.hom_inv_comp_cellApp ξf x) (CellMap.hom_inv_comp_cellApp ξg _)
          (CellMap.inv_hom_comp_cellApp ξh x) (hα x))
    rw [reassoc_of% main, ← hcomp_comp, Groupoid.comp_inv, Groupoid.comp_inv, hcomp_id]
    exact Category.comp_id α
  exact key _ _ _ Sf Sg Sh

end Mates

end PseudoData

end FactorizationHomology.Bridge

end
