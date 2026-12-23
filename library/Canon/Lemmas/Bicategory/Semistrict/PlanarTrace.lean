import Canon.CategoryTheory.Bicategory.Semistrict.PlanarPivotal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The right planar trace of a planar pivotal 2-category: whiskering and tensor products

Two properties of the right planar trace of a 2-endomorphism in a planar pivotal 2-category:
the trace of `δ ▷ e` over a composite `p ≫ e` is the trace over `e` of the trace of `δ` over
`p`, and, in a planar pivotal structure on a semistrict monoidal 2-category, tensoring with an
object commutes with the trace.  Together they show that the right planar trace of
`(α ⊠ D) ▷ e` and of `(D ⊠ α) ▷ e` does not change when `α` is replaced by its right planar
trace.

## Main results

* `PlanarPivotal.rightTrace_whiskerRight`: the right planar trace of a 2-endomorphism
  whiskered with a 1-morphism.
* `SemistrictMonoidal.PlanarPivotal.rightTrace_tensorRight`, `rightTrace_tensorLeft`: the
  right planar trace commutes with the tensor product by an object.
* `SemistrictMonoidal.PlanarPivotal.rightTrace_tensorRight_whiskerRight`,
  `rightTrace_tensorLeft_whiskerRight`: the right planar trace of `(α ⊠ D) ▷ e` and of
  `(D ⊠ α) ▷ e` is that of the same 2-morphism built from the right planar trace of `α`.
-/

namespace CategoryTheory.Bicategory

open Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The loop of a 2-endomorphism `α` of `f` around a 2-morphism `η` from the identity to
`g ≫ f` and a 2-morphism `ε` from `g ≫ f` to the identity: the 2-endomorphism
`η ≫ g ◁ α ≫ ε` of the identity. -/
def loopTrace {a b : B} {f : a ⟶ b} {g : b ⟶ a} (η : 𝟙 b ⟶ g ≫ f) (ε : g ≫ f ⟶ 𝟙 b)
    (α : f ⟶ f) : 𝟙 b ⟶ 𝟙 b :=
  η ≫ g ◁ α ≫ ε

/-- The loop of `δ ▷ e` around the composite of two loops is the loop of the loop of `δ`,
whiskered with `e`. -/
theorem loopTrace_whiskerRight {a b c : B} {p : a ⟶ b} {p' : b ⟶ a} {e : b ⟶ c} {e' : c ⟶ b}
    (ηp : 𝟙 b ⟶ p' ≫ p) (εp : p' ≫ p ⟶ 𝟙 b) (ηe : 𝟙 c ⟶ e' ≫ e) (εe : e' ≫ e ⟶ 𝟙 c)
    (δ : p ⟶ p) :
    loopTrace (ηe ⊗≫ e' ◁ ηp ▷ e ⊗≫ 𝟙 ((e' ≫ p') ≫ p ≫ e))
        (𝟙 ((e' ≫ p') ≫ p ≫ e) ⊗≫ e' ◁ εp ▷ e ⊗≫ εe) (δ ▷ e) =
      loopTrace ηe εe ((λ_ e).inv ≫ loopTrace ηp εp δ ▷ e ≫ (λ_ e).hom) := by
  dsimp only [loopTrace]
  bicategory

/-- The loop does not change when the 1-morphism `g` is replaced by an equal one. -/
theorem loopTrace_eqToHom {a b : B} {f : a ⟶ b} {g g' : b ⟶ a} (h : g' = g)
    (η : 𝟙 b ⟶ g ≫ f) (ε : g ≫ f ⟶ 𝟙 b) (α : f ⟶ f) :
    loopTrace (η ≫ eqToHom (congrArg (· ≫ f) h.symm)) (eqToHom (congrArg (· ≫ f) h) ≫ ε) α =
      loopTrace η ε α := by
  subst h
  simp [loopTrace]

/-- The loop does not change when the 1-morphism `f` is replaced by an equal one. -/
theorem loopTrace_conj {a b : B} {f f' : a ⟶ b} {g : b ⟶ a} (h : f' = f)
    (η : 𝟙 b ⟶ g ≫ f) (ε : g ≫ f ⟶ 𝟙 b) (α : f ⟶ f) :
    loopTrace (η ≫ eqToHom (congrArg (g ≫ ·) h.symm)) (eqToHom (congrArg (g ≫ ·) h) ≫ ε)
        (eqToHom h ≫ α ≫ eqToHom h.symm) =
      loopTrace η ε α := by
  subst h
  simp [loopTrace]

/-- Whiskering on the left with an equal 1-morphism. -/
theorem whiskerLeft_congr {a b c : B} {g g' : a ⟶ b} (hg : g' = g) {F F' : b ⟶ c} (β : F ⟶ F') :
    g' ◁ β = eqToHom (congrArg (· ≫ F) hg) ≫ g ◁ β ≫ eqToHom (congrArg (· ≫ F') hg.symm) := by
  subst hg
  simp

namespace PlanarPivotal

variable (P : PlanarPivotal B)

/-- The unit of the adjunction `dual f ⊣ f`. -/
def unitL {a b : B} (f : a ⟶ b) : 𝟙 b ⟶ P.dual f ≫ f :=
  (P.adj (P.dual f)).unit ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f))

/-- The right planar trace is the loop of the unit of `dual f ⊣ f` and the counit of
`f ⊣ dual f`. -/
theorem rightTrace_eq_loopTrace {a b : B} {f : a ⟶ b} (α : f ⟶ f) :
    P.rightTrace α = loopTrace (P.unitL f) (P.adj f).counit α := by
  simp only [rightTrace, loopTrace, unitL, Category.assoc]

/-- The chosen units of equal 1-morphisms. -/
theorem adj_unit_congr {a b : B} {q q' : a ⟶ b} (h : q = q') :
    (P.adj q).unit = (P.adj q').unit ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The chosen counits of equal 1-morphisms. -/
theorem adj_counit_congr {a b : B} {q q' : a ⟶ b} (h : q = q') :
    (P.adj q).counit = eqToHom (by rw [h]) ≫ (P.adj q').counit := by
  subst h
  simp

/-- The units of `dual f ⊣ f` of equal 1-morphisms. -/
theorem unitL_congr {a b : B} {q q' : a ⟶ b} (h : q = q') :
    P.unitL q = P.unitL q' ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- The chosen counit of a composite 1-morphism. -/
theorem counit_comp' {a b c : B} (p : a ⟶ b) (e : b ⟶ c) :
    (P.adj (p ≫ e)).counit = eqToHom (congrArg (· ≫ (p ≫ e)) (P.dual_comp p e)) ≫
      (𝟙 ((P.dual e ≫ P.dual p) ≫ p ≫ e) ⊗≫ P.dual e ◁ (P.adj p).counit ▷ e ⊗≫
        (P.adj e).counit) := by
  have h := P.counit_comp p e
  rw [← cancel_epi (eqToHom (congrArg (· ≫ (p ≫ e)) (P.dual_comp p e)).symm), h]
  simp [Adjunction.comp]

/-- The unit of a composite adjunction, with the right adjoints replaced by equal
1-morphisms. -/
theorem compUnit_eqToHom {a b c : B} {e' : c ⟶ b} {p' : b ⟶ a} {e₂ e : b ⟶ c} {p₂ p : a ⟶ b}
    (he : e₂ = e) (hp : p₂ = p) (u : 𝟙 c ⟶ e' ≫ e₂) (v : 𝟙 b ⟶ p' ≫ p₂) :
    (u ⊗≫ e' ◁ v ▷ e₂ ⊗≫ 𝟙 ((e' ≫ p') ≫ p₂ ≫ e₂)) =
      ((u ≫ eqToHom (congrArg (e' ≫ ·) he)) ⊗≫
        e' ◁ (v ≫ eqToHom (congrArg (p' ≫ ·) hp)) ▷ e ⊗≫ 𝟙 ((e' ≫ p') ≫ p ≫ e)) ≫
        eqToHom (by rw [he, hp]) := by
  subst he hp
  simp

/-- The unit of `dual (p ≫ e) ⊣ p ≫ e`. -/
theorem unitL_comp {a b c : B} (p : a ⟶ b) (e : b ⟶ c) :
    P.unitL (p ≫ e) =
      (P.unitL e ⊗≫ P.dual e ◁ P.unitL p ▷ e ⊗≫ 𝟙 ((P.dual e ≫ P.dual p) ≫ p ≫ e)) ≫
        eqToHom (congrArg (· ≫ (p ≫ e)) (P.dual_comp p e).symm) := by
  have h1 := P.unit_comp (P.dual e) (P.dual p)
  have h2 : (P.adj (P.dual e ≫ P.dual p)).unit =
      ((P.adj (P.dual e)).comp (P.adj (P.dual p))).unit ≫
        eqToHom
          (congrArg ((P.dual e ≫ P.dual p) ≫ ·) (P.dual_comp (P.dual e) (P.dual p))).symm := by
    rw [← h1]
    simp
  rw [unitL, P.adj_unit_congr (P.dual_comp p e), h2]
  have h3 : ((P.adj (P.dual e)).comp (P.adj (P.dual p))).unit =
      ((P.adj (P.dual e)).unit ⊗≫ P.dual e ◁ (P.adj (P.dual p)).unit ▷ P.dual (P.dual e) ⊗≫
        𝟙 ((P.dual e ≫ P.dual p) ≫ P.dual (P.dual p) ≫ P.dual (P.dual e))) := rfl
  rw [h3, compUnit_eqToHom (P.dual_dual e) (P.dual_dual p)]
  simp only [unitL, Category.assoc, eqToHom_trans]

/-- The right planar trace of a 2-endomorphism `δ` of `p`, whiskered with `e`, over the
composite `p ≫ e` is the trace over `e` of the right planar trace of `δ`, whiskered with `e`. -/
theorem rightTrace_whiskerRight {a b c : B} {p : a ⟶ b} (e : b ⟶ c) (δ : p ⟶ p) :
    P.rightTrace (δ ▷ e) = P.rightTrace ((λ_ e).inv ≫ P.rightTrace δ ▷ e ≫ (λ_ e).hom) := by
  rw [rightTrace_eq_loopTrace, unitL_comp, counit_comp', loopTrace_eqToHom (P.dual_comp p e),
    loopTrace_whiskerRight, ← rightTrace_eq_loopTrace, ← rightTrace_eq_loopTrace]

/-- The right planar trace does not change when the 1-morphism is replaced by an equal
one. -/
theorem rightTrace_conj {a b : B} {f f' : a ⟶ b} (h : f' = f) (α : f ⟶ f) :
    P.rightTrace (eqToHom h ≫ α ≫ eqToHom h.symm) = P.rightTrace α := by
  subst h
  simp

end PlanarPivotal

namespace SemistrictMonoidal.PlanarPivotal

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} (P : M.PlanarPivotal)

/-- The unit of `dual (f ⊠ A) ⊣ f ⊠ A` is the unit of `dual f ⊣ f` tensored with `A`. -/
theorem unitL_tensorRight (A : B) {X Y : B} (f : X ⟶ Y) :
    P.unitL ((M.tensorRight A).obj f) =
      eqToHom (M.tensorRight_id A Y).symm ≫ (M.tensorRight A).map (P.unitL f) ≫
        eqToHom ((M.tensorRight_comp A (P.dual f) f).trans
          (congrArg (· ≫ (M.tensorRight A).obj f) (P.dual_tensorRight A f).symm)) := by
  have h1 := P.unit_tensorRight A (P.dual f)
  have h2 : (P.adj (P.dual f)).unit =
      P.unitL f ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f)).symm := by
    simp [Bicategory.PlanarPivotal.unitL]
  have h3 : (P.adj ((M.tensorRight A).obj (P.dual f))).unit =
      (eqToHom (M.tensorRight_id A Y).symm ≫ (M.tensorRight A).map (P.adj (P.dual f)).unit ≫
        eqToHom (M.tensorRight_comp A (P.dual f) (P.dual (P.dual f)))) ≫
        eqToHom (congrArg (_ ≫ ·) (P.dual_tensorRight A (P.dual f))).symm := by
    rw [← h1]
    simp
  rw [Bicategory.PlanarPivotal.unitL, P.adj_unit_congr (P.dual_tensorRight A f), h3, h2,
    Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

/-- The chosen counit of `f ⊠ A` is the chosen counit of `f` tensored with `A`. -/
theorem counit_tensorRight' (A : B) {X Y : B} (f : X ⟶ Y) :
    (P.adj ((M.tensorRight A).obj f)).counit =
      eqToHom ((M.tensorRight_comp A (P.dual f) f).trans
          (congrArg (· ≫ (M.tensorRight A).obj f) (P.dual_tensorRight A f).symm)).symm ≫
        (M.tensorRight A).map (P.adj f).counit ≫ eqToHom (M.tensorRight_id A Y) := by
  have h1 := P.counit_tensorRight A f
  rw [← cancel_epi (eqToHom (congrArg (· ≫ (M.tensorRight A).obj f)
    (P.dual_tensorRight A f)).symm), h1]
  simp

/-- The right planar trace of `α ⊠ A` is the right planar trace of `α`, tensored with `A`. -/
theorem rightTrace_tensorRight (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.rightTrace ((M.tensorRight A).map α) =
      eqToHom (M.tensorRight_id A Y).symm ≫ (M.tensorRight A).map (P.rightTrace α) ≫
        eqToHom (M.tensorRight_id A Y) := by
  rw [Bicategory.PlanarPivotal.rightTrace_eq_loopTrace, unitL_tensorRight, counit_tensorRight',
    Bicategory.PlanarPivotal.rightTrace_eq_loopTrace, loopTrace, loopTrace,
    whiskerLeft_congr (P.dual_tensorRight A f), Functor.map_comp, Functor.map_comp,
    M.tensorRight_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- The unit of `dual (A ⊠ f) ⊣ A ⊠ f` is the unit of `dual f ⊣ f` tensored with `A`. -/
theorem unitL_tensorLeft (A : B) {X Y : B} (f : X ⟶ Y) :
    P.unitL ((M.tensorLeft A).obj f) =
      eqToHom (M.tensorLeft_id A Y).symm ≫ (M.tensorLeft A).map (P.unitL f) ≫
        eqToHom ((M.tensorLeft_comp A (P.dual f) f).trans
          (congrArg (· ≫ (M.tensorLeft A).obj f) (P.dual_tensorLeft A f).symm)) := by
  have h1 := P.unit_tensorLeft A (P.dual f)
  have h2 : (P.adj (P.dual f)).unit =
      P.unitL f ≫ eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual f)).symm := by
    simp [Bicategory.PlanarPivotal.unitL]
  have h3 : (P.adj ((M.tensorLeft A).obj (P.dual f))).unit =
      (eqToHom (M.tensorLeft_id A Y).symm ≫ (M.tensorLeft A).map (P.adj (P.dual f)).unit ≫
        eqToHom (M.tensorLeft_comp A (P.dual f) (P.dual (P.dual f)))) ≫
        eqToHom (congrArg (_ ≫ ·) (P.dual_tensorLeft A (P.dual f))).symm := by
    rw [← h1]
    simp
  rw [Bicategory.PlanarPivotal.unitL, P.adj_unit_congr (P.dual_tensorLeft A f), h3, h2,
    Functor.map_comp, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

/-- The chosen counit of `A ⊠ f` is the chosen counit of `f` tensored with `A`. -/
theorem counit_tensorLeft' (A : B) {X Y : B} (f : X ⟶ Y) :
    (P.adj ((M.tensorLeft A).obj f)).counit =
      eqToHom ((M.tensorLeft_comp A (P.dual f) f).trans
          (congrArg (· ≫ (M.tensorLeft A).obj f) (P.dual_tensorLeft A f).symm)).symm ≫
        (M.tensorLeft A).map (P.adj f).counit ≫ eqToHom (M.tensorLeft_id A Y) := by
  have h1 := P.counit_tensorLeft A f
  rw [← cancel_epi (eqToHom (congrArg (· ≫ (M.tensorLeft A).obj f)
    (P.dual_tensorLeft A f)).symm), h1]
  simp

/-- The right planar trace of `A ⊠ α` is the right planar trace of `α`, tensored with `A`. -/
theorem rightTrace_tensorLeft (A : B) {X Y : B} {f : X ⟶ Y} (α : f ⟶ f) :
    P.rightTrace ((M.tensorLeft A).map α) =
      eqToHom (M.tensorLeft_id A Y).symm ≫ (M.tensorLeft A).map (P.rightTrace α) ≫
        eqToHom (M.tensorLeft_id A Y) := by
  rw [Bicategory.PlanarPivotal.rightTrace_eq_loopTrace, unitL_tensorLeft, counit_tensorLeft',
    Bicategory.PlanarPivotal.rightTrace_eq_loopTrace, loopTrace, loopTrace,
    whiskerLeft_congr (P.dual_tensorLeft A f), Functor.map_comp, Functor.map_comp,
    M.tensorLeft_whiskerLeft]
  simp only [Category.assoc, eqToHom_trans_assoc]

/-- For an object `D` and a 1-morphism `e` out of `X ⊠ D`, the right planar trace of
`(α ⊠ D) ▷ e` does not change when the 2-endomorphism `α` of a 1-morphism with target `X` is
replaced by its right planar trace, a 2-endomorphism of the identity of `X`. -/
theorem rightTrace_tensorRight_whiskerRight (D : B) {A X Y : B} {f : A ⟶ X} (α : f ⟶ f)
    (e : M.tensorObj X D ⟶ Y) :
    P.rightTrace ((M.tensorRight D).map (P.rightTrace α) ▷ e) =
      P.rightTrace ((M.tensorRight D).map α ▷ e) := by
  rw [Bicategory.PlanarPivotal.rightTrace_whiskerRight P.toPlanarPivotal e
      ((M.tensorRight D).map α),
    rightTrace_tensorRight]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact (Bicategory.PlanarPivotal.rightTrace_conj P.toPlanarPivotal _ _).symm

/-- For an object `D` and a 1-morphism `e` out of `D ⊠ X`, the right planar trace of
`(D ⊠ α) ▷ e` does not change when the 2-endomorphism `α` of a 1-morphism with target `X` is
replaced by its right planar trace, a 2-endomorphism of the identity of `X`. -/
theorem rightTrace_tensorLeft_whiskerRight (D : B) {A X Y : B} {f : A ⟶ X} (α : f ⟶ f)
    (e : M.tensorObj D X ⟶ Y) :
    P.rightTrace ((M.tensorLeft D).map (P.rightTrace α) ▷ e) =
      P.rightTrace ((M.tensorLeft D).map α ▷ e) := by
  rw [Bicategory.PlanarPivotal.rightTrace_whiskerRight P.toPlanarPivotal e
      ((M.tensorLeft D).map α),
    rightTrace_tensorLeft]
  simp only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, comp_whiskerRight,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  exact (Bicategory.PlanarPivotal.rightTrace_conj P.toPlanarPivotal _ _).symm

end SemistrictMonoidal.PlanarPivotal

end CategoryTheory.Bicategory
