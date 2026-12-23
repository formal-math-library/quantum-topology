/-
Normal forms of 2-cells into composites with cylinders of diffeomorphisms.
-/
import Canon.Lemmas.Bordism.Oriented.BordismData

/-!
# Normal forms of cells with a companion in front

A 2-cell from `f` to `companion φ ≫ g` is, after the companion is absorbed into the incoming
collar, a 2-cell from `f` to `g` read through `φ`.  This file computes this normal form for
composites of such cells, for disjoint unions of them, and for the cell of a square of
diffeomorphisms next to a whiskered cell.  So an equation between composites of mapping
cylinders with companions becomes an equation between mapping cylinders.

## Main definitions

* `BordismPresentation.Model.normalIn x`: the normal form of `x`.

## Main results

* `normalIn_comp`, `normalIn_sum`, `normalIn_cell_whiskerRight`, `normalIn_eqToHom`.
-/

open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation

namespace Model

variable {m : ℕ} {X X' X'' Y Y' Z : CobBicat m}

/-- The normal form of a 2-cell into a companion followed by a bordism. -/
def normalIn {φ : Tight X' X} {f : X' ⟶ Y} {g : X ⟶ Y} (x : f ⟶ companion φ ≫ g) :
    f ⟶ (relIn φ).obj g :=
  x ≫ (inUnit φ g).hom

/-- Two cells with the same normal form are equal. -/
theorem normalIn_injective {φ : Tight X' X} {f : X' ⟶ Y} {g : X ⟶ Y} :
    Function.Injective (normalIn (φ := φ) (f := f) (g := g)) :=
  fun _ _ h => (cancel_mono (inUnit φ g).hom).1 h

/-- The normal form of a mapping cylinder followed by the expansion of the companion. -/
theorem normalIn_comp_inv {φ : Tight X' X} {f : X' ⟶ Y} {g : X ⟶ Y}
    (x : f ⟶ (relIn φ).obj g) : normalIn (x ≫ (inUnit φ g).inv) = x :=
  (Category.assoc _ _ _).trans ((congrArg (fun t => x ≫ t) (inUnit φ g).inv_hom_id).trans
    (Category.comp_id x))

/-- A bicategorical pasting: the normal form of two cells one behind the other. -/
theorem paste_comp {B : Type*} [Bicategory B] {a a' a'' c : B} {cφ : a'' ⟶ a'} {cψ : a' ⟶ a}
    {cc : a'' ⟶ a} {f : a'' ⟶ c} {g : a' ⟶ c} {h : a ⟶ c} {ih : a' ⟶ c} {ig iih : a'' ⟶ c}
    (x : f ⟶ cφ ≫ g) (y : g ⟶ cψ ≫ h) (Ig : cφ ≫ g ⟶ ig) (Ih : cψ ≫ h ⟶ ih)
    (Iih : cφ ≫ ih ⟶ iih) (C : cφ ≫ cψ ⟶ cc) (K : cc ≫ h ⟶ iih) (r : ig ⟶ iih)
    (hnat : cφ ◁ (y ≫ Ih) ≫ Iih = Ig ≫ r)
    (hC : C ▷ h ≫ K = (α_ cφ cψ h).hom ≫ cφ ◁ Ih ≫ Iih) :
    (x ≫ cφ ◁ y ≫ (α_ cφ cψ h).inv ≫ C ▷ h) ≫ K = (x ≫ Ig) ≫ r := by
  simp only [Category.assoc]
  rw [hC, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, hnat]

/-- The normal form of two cells one behind the other is the composite of the normal forms. -/
theorem normalIn_comp {φ : Tight X'' X'} {ψ : Tight X' X} {f : X'' ⟶ Y} {g : X' ⟶ Y}
    {h : X ⟶ Y} (x : f ⟶ companion φ ≫ g) (y : g ⟶ companion ψ ≫ h) :
    normalIn (x ≫ companion φ ◁ y ≫ (α_ _ _ _).inv ≫ (companionComp φ ψ).hom ▷ h) =
      normalIn x ≫ (relIn φ).map (normalIn y) :=
  paste_comp x y (inUnit φ g).hom (inUnit ψ h).hom _ _ (inUnit (φ.trans ψ) h).hom _
    (inUnit_natural φ (normalIn y)) (companionComp_inUnit φ ψ h)

/-- A bicategorical pasting: the normal form of a disjoint union. -/
theorem paste_normalIn_sum {D : Type*} [Category D] {u v w z r r' : D} {xx : u ⟶ v} {T : v ⟶ w}
    {C : w ⟶ z} {I : z ⟶ r'} {II : v ⟶ r} {R : r ⟶ r'} {N : u ⟶ r}
    (hs : T ≫ C ≫ I = II ≫ R) (hv : xx ≫ II = N) : (xx ≫ T ≫ C) ≫ I = N ≫ R := by
  simp only [Category.assoc]
  rw [hs, ← hv, Category.assoc]

/-- The normal form of the disjoint union of two cells is the disjoint union of the normal
forms. -/
theorem normalIn_sum {W W' : CobBicat m} {φ : Tight W X} {φ' : Tight W' X'} {f : W ⟶ Y}
    {f' : W' ⟶ Y'} {g : X ⟶ Y} {g' : X' ⟶ Y'} (x : f ⟶ companion φ ≫ g)
    (x' : f' ⟶ companion φ' ≫ g') :
    normalIn (φ := φ.sum φ') (f := homSum f f') (g := homSum g g')
        (Class.sum x x' ≫ (tensorMapComp (companion φ) g (companion φ') g').hom ≫
          (companionSum φ φ').hom ▷ homSum g g') =
      Class.sum (normalIn x) (normalIn x') ≫
        (mapCyl (X := W.sum W') (Y := Y.sum Y') (sumRelabelIn g g' φ φ')).hom :=
  paste_normalIn_sum (sum_inUnit φ φ' g g') (Class.sum_vcomp _ _ _ _).symm

/-- A bicategorical pasting: a cell conjugated by two absorptions and whiskered. -/
theorem paste_whiskerRight {B : Type*} [Bicategory B] {a b b' c : B} {f : a ⟶ b} {cψ : b ⟶ b'}
    {k : b' ⟶ c} {ik : b ⟶ c} {a' : B} {cφ : a ⟶ a'} {g : a' ⟶ b'} {fo gi : a ⟶ b'} {gk : a ⟶ c}
    (Ik : cψ ≫ k ≅ ik) (O : f ≫ cψ ≅ fo) (P : fo ⟶ gi) (J : cφ ≫ g ≅ gi)
    (sl : fo ≫ k ≅ f ≫ ik) (K : cφ ≫ g ≫ k ≅ gk) (e : gi ≫ k = gk)
    (hI : f ◁ Ik.hom = (α_ f cψ k).inv ≫ O.hom ▷ k ≫ sl.hom)
    (hK : K.hom = (α_ cφ g k).inv ≫ J.hom ▷ k ≫ eqToHom e) :
    (f ◁ Ik.inv ≫ (α_ f cψ k).inv ≫ (O.hom ≫ P ≫ J.inv) ▷ k ≫ (α_ cφ g k).hom) ≫ K.hom =
      sl.inv ≫ P ▷ k ≫ eqToHom e := by
  have h2 : f ◁ Ik.inv ≫ (α_ f cψ k).inv ≫ O.hom ▷ k = sl.inv := by
    rw [← cancel_mono sl.hom, Iso.inv_hom_id]
    simp only [Category.assoc]
    rw [← hI, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id]
  simp only [comp_whiskerRight, Category.assoc, hK, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc J.inv J.hom, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    reassoc_of% h2]

/-- Whiskering a companion which is then moved through a square: the slide backwards and the
square. -/
theorem normalIn_cell_whiskerRight {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (p : CollarDiffeo (BordismB.readOut f ψ) (BordismB.readIn g φ)) (k : Y' ⟶ Z) :
    normalIn (f ◁ (inUnit ψ k).inv ≫ (α_ f (companion ψ) k).inv ≫ (cell φ ψ p).hom ▷ k ≫
        (α_ (companion φ) g k).hom) =
      (slide ψ f k).inv ≫ (mapCyl (X := X) (Y := Y') p).hom ▷ k :=
  (paste_whiskerRight (inUnit ψ k) (outUnit ψ f) (mapCyl (X := X) (Y := Y') p).hom (inUnit φ g)
    (slide ψ f k) (inUnit φ (g ≫ k)) rfl (whiskerLeft_inUnit ψ f k)
    ((inUnit_comp φ g k).trans (congrArg (fun t => _ ≫ t) (Category.comp_id _).symm))).trans
    (congrArg (fun t => _ ≫ t) (Category.comp_id _))

/-- The normal form of a change of companions along an equality of diffeomorphisms. -/
theorem normalIn_eqToHom {φ φ' : Tight X' X} (h : φ = φ') {f : X' ⟶ Y} {g : X ⟶ Y}
    (x : f ⟶ companion φ ≫ g) :
    normalIn (x ≫ eqToHom (congrArg companion h) ▷ g) =
      normalIn x ≫ eqToHom (congrArg (fun e => (relIn e).obj g) h) := by
  subst h
  simp

/-- A cast between two readings of the incoming end along equal diffeomorphisms. -/
def readInCast {φ φ' : Tight X' X} (h : φ = φ') (g : X ⟶ Y) :
    CollarDiffeo (BordismB.readIn g φ) (BordismB.readIn g φ') :=
  h ▸ CollarDiffeo.refl (BordismB.readIn g φ)

/-- The cast fixes every point. -/
theorem readInCast_apply {φ φ' : Tight X' X} (h : φ = φ') (g : X ⟶ Y)
    (x : BordismB.carrier g) : readInCast h g x = x := by
  subst h
  rfl

/-- The cast is the mapping cylinder of the identity. -/
theorem eqToHom_readIn {φ φ' : Tight X' X} (h : φ = φ') (g : X ⟶ Y) :
    eqToHom (congrArg (fun e => (relIn e).obj g) h) =
      (mapCyl (X := X') (Y := Y) (readInCast h g)).hom := by
  subst h
  exact (Class.ofDiffeo_refl (BordismB.readIn g φ)).symm

end Model

end BordismPresentation
