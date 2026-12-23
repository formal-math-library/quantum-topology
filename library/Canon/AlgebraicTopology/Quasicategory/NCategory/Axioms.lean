import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.CategoryTheory.StrictNCategory.Gaunt
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Shapes.Multiequalizer

/-!
# The axioms of Barwick and Schommer-Pries for a theory of `(∞, n)`-categories

A theory of `(∞, n)`-categories is a presentable quasi-category `C` into which the category
`Υ_n` of cells is fully faithfully embedded, subject to four axioms.

## Main definitions

* `SSet.StronglyGenerates`: density of a map, the first axiom.
* `SSet.HasInternalHomsOverCells`: internal homs in the slices over the cells, the second axiom,
  by means of `SSet.ProductPreservesColimits`.
* `SSet.ColimitEquation`, `SSet.IsFundamentalEquation`: the fundamental colimit equations that
  the third axiom imposes.
* `SSet.SatisfiesBSPAxiomsA1A3`, `SSet.SatisfiesBSPAxioms`: the first three axioms, and all four
  of them, the last being universality.
-/

universe u

namespace SSet

section

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial


def StronglyGenerates {D' D : SSet.{u}} (f : D' ⟶ D) : Prop :=
  ∀ d : D _⦋0⦌,
    ∃ c : (coconeSpace ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f)) _⦋0⦌,
      coconeApex c = d ∧
        coconeLegs c = yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))) ∧
        IsColimitCocone c

section InternalHoms

universe w v

/-- The diagram made of the two objects `x` and `y`. -/
noncomputable def pairDiagram {S : SSet.{v}} (x y : S _⦋0⦌) : (Δ[0] ⨿ Δ[0] : SSet.{v}) ⟶ S :=
  coprod.desc (yonedaEquiv.symm x) (yonedaEquiv.symm y)

/-- Forming the product with the object `x` of `S` is a functor that preserves small colimits:
some endofunctor `obj` of `S` comes with two natural families of arrows, from `obj y` to `x` and
from `obj y` to `y`, which form a limit cone on the pair `x`, `y` for each object `y`, and
`obj` sends small colimit cocones to colimit cocones. Applied to a slice over an object, where
the product is the fibre product over that object, this is the colimit form of the existence of
internal homs.

See more: schommer-pries-dualizability-low-dimensional p.60
See more: schommer-pries-dualizability-low-dimensional p.62
See more: schommer-pries-dualizability-low-dimensional p.60
Convention: `S` is any simplicial set, the source's being the slices of a presentable quasi-category; the product is only asked to exist as some functor, since any two such functors are equivalent, and small means small in the universe `w`. -/
def ProductPreservesColimits (S : SSet.{v}) (x : S _⦋0⦌) : Prop :=
  ∃ (obj : S ⟶ S) (pr₁ pr₂ : S ⟶ sHom Δ[1] S),
    pr₁ ≫ S.evVertex 0 = obj ≫ S.toEHomStdSimplexZero ∧
    pr₁ ≫ S.evVertex 1 = const x ≫ S.toEHomStdSimplexZero ∧
    pr₂ ≫ S.evVertex 0 = obj ≫ S.toEHomStdSimplexZero ∧
    pr₂ ≫ S.evVertex 1 = S.toEHomStdSimplexZero ∧
    (∀ y : S _⦋0⦌, ∃ c : (coneSpace (pairDiagram x y)) _⦋0⦌, coneApex c = obj.app _ y ∧
      (pullback.fst _ _ : coneSpace (pairDiagram x y) ⟶ _).app _ c = diagramVertex
        (coprod.desc (yonedaEquiv.symm (pr₁.app _ y)) (yonedaEquiv.symm (pr₂.app _ y))) ∧
      IsLimitCone c) ∧
    PreservesSmallColimits.{w} obj

end InternalHoms

/-- A colimit equation between cells: a diagram of objects of `Υ_n` with a cocone under it in
`Υ_n`, whose apex is the object to which the colimit of the diagram is to be compared. A map
out of the nerve of `Υ_n` satisfies the equation when it takes the cocone to a colimit cocone.

See more: schommer-pries-dualizability-low-dimensional p.62
See more: schommer-pries-dualizability-low-dimensional p.62
Convention: the shape of the diagram is any simplicial set of the universe `u + 1`, in which the nerve of `Υ_n` lives; the equations of the third axiom all have finite shapes. -/
structure ColimitEquation (n : ℕ) where
  K : SSet.{u + 1}
  diagram : K ⟶ nerve (CellCategory.{u} n)
  cocone : (coconeSpace diagram) _⦋0⦌

end

end SSet

namespace CategoryTheory.CellCategory

open Limits

variable {n : ℕ}

/-- The cell `C_k` as an object of `Υ_n`. -/
def cell (k : Fin (n + 1)) : CellCategory.{u} n := ⟨globe n k, .cell k⟩

/-- The top cell of `C_k`. -/
def top (k : Fin (n + 1)) : (cell.{u} k).obj.obj.carrier := ⟨⟨2 * k.val, by omega⟩⟩

/-- The inclusion `C_i ⟶ C_k`, for `i < k`, at the source (`e = 0`) or at the target (`e = 1`)
of dimension `i` of the top cell. -/
def face {i k : Fin (n + 1)} (h : i < k) (e : Fin 2) : cell.{u} i ⟶ cell k :=
  ObjectProperty.homMk <| ObjectProperty.homMk
    { toFun := fun m => ⟨⟨if m.down.val < 2 * i.val then m.down.val else 2 * i.val + e.val, by
        have := m.down.2; have := e.2; have : i.val < k.val := h; split_ifs <;> omega⟩⟩
      map_src := by
        rintro j ⟨⟨a, ha⟩⟩
        have := e.2
        have : i.val < k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff] at *
        (try split_ifs at *) <;> omega
      map_tgt := by
        rintro j ⟨⟨a, ha⟩⟩
        have := e.2
        have : i.val < k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff] at *
        (try split_ifs at *) <;> omega
      map_comp := by
        rintro j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ hab
        have := e.2
        have : i.val < k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff, apply_ite ULift.down, apply_ite Fin.val] at *
        (try split_ifs at *) <;> omega }

/-- The map `C_k ⟶ C_i`, for `i ≤ k`, sending the cells of dimension `i` or more to the top
cell. -/
def collapse {i k : Fin (n + 1)} (h : i ≤ k) : cell.{u} k ⟶ cell i :=
  ObjectProperty.homMk <| ObjectProperty.homMk
    { toFun := fun m => ⟨⟨if m.down.val < 2 * i.val then m.down.val else 2 * i.val, by
        have := m.down.2; split_ifs <;> omega⟩⟩
      map_src := by
        rintro j ⟨⟨a, ha⟩⟩
        have : i.val ≤ k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff] at *
        (try split_ifs at *) <;> omega
      map_tgt := by
        rintro j ⟨⟨a, ha⟩⟩
        have : i.val ≤ k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff] at *
        (try split_ifs at *) <;> omega
      map_comp := by
        rintro j ⟨⟨a, ha⟩⟩ ⟨⟨b, hb⟩⟩ hab
        have : i.val ≤ k.val := h
        dsimp only [cell, globe, globeStr] at *
        simp only [ULift.ext_iff, Fin.ext_iff, apply_ite ULift.down, apply_ite Fin.val] at *
        (try split_ifs at *) <;> omega }

/-- The shape of a completeness equation: two sources, each mapped to a point of its own and
both to one common object. -/
def completenessShape : MultispanShape.{0, 0} where
  L := Fin 2
  R := Option (Fin 2)
  fst := some
  snd := fun _ => none

/-- The diagram of a completeness equation, given two maps `e i` from `C_{k+1}` to `T`: both
copies of `C_{k+1}` map to `T` and each to a copy of `C_k`. -/
def completenessIndex {k : Fin n} {T : CellCategory.{u} n}
    (e : Fin 2 → (cell k.succ ⟶ T)) : MultispanIndex completenessShape (CellCategory.{u} n) where
  left _ := cell k.succ
  right r := r.elim T fun _ => cell k.castSucc
  fst _ := collapse k.castSucc_lt_succ.le
  snd i := e i

/-- The cocone of a completeness equation, with apex `C_k`. -/
def completenessCocone {k : Fin n} {T : CellCategory.{u} n} (e : Fin 2 → (cell k.succ ⟶ T))
    (r : T ⟶ cell k.castSucc) (h : ∀ i, e i ≫ r = collapse k.castSucc_lt_succ.le) :
    Multicofork (completenessIndex e) :=
  Multicofork.ofπ _ (cell k.castSucc) (fun
    | none => r
    | some _ => 𝟙 _) fun i => (Category.comp_id _).trans (h i).symm

end CategoryTheory.CellCategory

namespace SSet

open CategoryTheory.CellCategory

noncomputable section

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- The map of nerves of a functor between categories whose morphisms lie in different
universes. -/
def shapeMap (F : AsSmall.{u + 1} J ⥤ CellCategory.{u} n) :
    nerve (AsSmall.{u + 1} J) ⟶ nerve (CellCategory.{u} n) where
  app _ := ↾fun σ => σ ⋙ F

/-- The transformation of a cocone, as a map `Δ[1] ⊗ (K ⊗ Δ[0]) ⟶ N Υ_n`. -/
def shapeLegs {F : AsSmall.{u + 1} J ⥤ CellCategory.{u} n} (c : Cocone F) :
    (Δ[1] : SSet.{u + 1}) ⊗ (nerve (AsSmall.{u + 1} J) ⊗ Δ[0]) ⟶ nerve (CellCategory.{u} n) where
  app _ := ↾fun x => Functor.prod'
    (SimplexCategory.toCat.map (stdSimplex.objEquiv x.1)).toFunctor x.2.1 ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ c.ι)

/-- The legs of a cocone start at the diagram. -/
theorem shapeLegs_zero {F : AsSmall.{u + 1} J ⥤ CellCategory.{u} n} (c : Cocone F) :
    (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ _ ≫ shapeLegs c =
      snd _ _ ≫ fst _ _ ≫ shapeMap F := by
  have key : ∀ (g : (0 : Fin 2) ⟶ 0) {a b : AsSmall.{u + 1} J} (h : a ⟶ b),
      (Functor.uncurry.obj (ComposableArrows.mk₁ c.ι)).map (X := (0, a)) (Y := (0, b)) (g, h) =
        F.map h := by
    intro g a b h
    rw [Subsingleton.elim g (𝟙 _), Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  ext m ⟨v, σ, t⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  exact key _ _

/-- The legs of a cocone end at its apex. -/
theorem shapeLegs_one {F : AsSmall.{u + 1} J ⥤ CellCategory.{u} n} (c : Cocone F) :
    (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ▷ _ ≫ shapeLegs c =
      snd _ _ ≫ snd _ _ ≫ const (nerveEquiv.symm c.pt) := by
  have key : ∀ (g : (1 : Fin 2) ⟶ 1) {a b : AsSmall.{u + 1} J} (h : a ⟶ b),
      (Functor.uncurry.obj (ComposableArrows.mk₁ c.ι)).map (X := (1, a)) (Y := (1, b)) (g, h) =
        𝟙 c.pt := by
    intro g a b h
    rw [Subsingleton.elim g (𝟙 _), Functor.uncurry_obj_map]
    erw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  ext m ⟨v, σ, t⟩
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j f => ?_)
  erw [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id]
  exact key _ _

/-- The colimit equation of a cocone `c` under a diagram `F` in `Υ_n` of shape `J`. -/
def equationOf (F : J ⥤ CellCategory.{u} n) (c : Cocone F) : ColimitEquation.{u} n where
  K := nerve (AsSmall.{u + 1} J)
  diagram := shapeMap (AsSmall.down ⋙ F)
  cocone := yonedaEquiv (pullback.lift
    (curry (curry (shapeLegs (c.whisker AsSmall.down)))) (const (nerveEquiv.symm c.pt))
    ((coconeSpace_condition_iff _ _ _).2
      ⟨shapeLegs_zero (c.whisker AsSmall.down), shapeLegs_one (c.whisker AsSmall.down)⟩))

end

section

open CategoryTheory CategoryTheory.CellCategory Limits

/-- The fundamental colimit equations of Barwick and Schommer-Pries for `n`, in four families.
`empty` and `boundary` build each boundary `∂C_k`, `k < n`, the fibre product of the two faces
`C_k ⟶ C_{k+1}`: the first from nothing for `k = 0`, the second from two copies of `C_k`
meeting in `∂C_k` for `k + 1`. `gluing` builds the composite of `C_j` and `C_l` along `C_i`
from these three cells. `fibreProduct` builds `C_j ×_{C_i} C_l` from the two composites in it,
`a` then `b` and `b` then `a`, meeting in their intersection. `completeness` collapses, in a
composable triple `T` of `(k+1)`-cells, the composite of the first two and that of the last
two, the result being `C_k`. For `n = 1` these are the four equations that the source prints.
Pushouts and fibre products are taken in `Υ_n`, where they exist and agree with those of gaunt
`n`-categories. -/
inductive IsFundamentalEquation (n : ℕ) : ColimitEquation.{u} n → Prop
  | empty {i j : Fin (n + 1)} (hi : i.val = 0) (hij : i < j) (hj : j.val = 1)
      {Z : CellCategory.{u} n} {p q : Z ⟶ cell i}
      (hZ : IsPullback p q (face hij 0) (face hij 1)) :
      IsFundamentalEquation n (equationOf (Functor.empty _) (asEmptyCocone Z))
  | boundary {i j l : Fin (n + 1)} (hij : i < j) (hj : j.val = i.val + 1) (hjl : j < l)
      (hl : l.val = j.val + 1) {Z W : CellCategory.{u} n} {p q : Z ⟶ cell i}
      (hZ : IsPullback p q (face hij 0) (face hij 1)) {p' q' : W ⟶ cell j}
      (hW : IsPullback p' q' (face hjl 0) (face hjl 1)) {a b : cell i ⟶ W}
      (ha₁ : a ≫ p' = face hij 0) (ha₂ : a ≫ q' = face hij 0)
      (hb₁ : b ≫ p' = face hij 1) (hb₂ : b ≫ q' = face hij 1) (w : p ≫ a = p ≫ b) :
      IsFundamentalEquation n (equationOf (span p p) (PushoutCocone.mk a b w))
  | gluing {i j l : Fin (n + 1)} (hij : i < j) (hil : i < l) {T : CellCategory.{u} n}
      {a : cell j ⟶ T} {b : cell l ⟶ T} (hT : IsPushout (face hij 1) (face hil 0) a b) :
      IsFundamentalEquation n
        (equationOf (span (face hij 1) (face hil 0)) (PushoutCocone.mk a b hT.w))
  | fibreProduct {i j l : Fin (n + 1)} (hij : i < j) (hil : i < l) {P A B M : CellCategory.{u} n}
      {p : P ⟶ cell j} {q : P ⟶ cell l} (hP : IsPullback p q (collapse hij.le) (collapse hil.le))
      {a : cell j ⟶ A} {b : cell l ⟶ A} (hA : IsPushout (face hij 1) (face hil 0) a b)
      {b' : cell l ⟶ B} {a' : cell j ⟶ B} (hB : IsPushout (face hil 1) (face hij 0) b' a')
      {s : A ⟶ P} {t : B ⟶ P}
      (has₁ : (a ≫ s) ≫ p = 𝟙 _) (has₂ : (a ≫ s) ≫ q = collapse hij.le ≫ face hil 0)
      (hbs₁ : (b ≫ s) ≫ p = collapse hil.le ≫ face hij 1) (hbs₂ : (b ≫ s) ≫ q = 𝟙 _)
      (hbt₁ : (b' ≫ t) ≫ p = collapse hil.le ≫ face hij 0) (hbt₂ : (b' ≫ t) ≫ q = 𝟙 _)
      (hat₁ : (a' ≫ t) ≫ p = 𝟙 _) (hat₂ : (a' ≫ t) ≫ q = collapse hij.le ≫ face hil 1)
      {m₁ : M ⟶ A} {m₂ : M ⟶ B} (hM : IsPullback m₁ m₂ s t) :
      IsFundamentalEquation n (equationOf (span m₁ m₂) (PushoutCocone.mk s t hM.w))
  | completeness (k : Fin n) {T₂ T : CellCategory.{u} n} {a b m : cell k.succ ⟶ T₂}
      (hT₂ : IsPushout (face k.castSucc_lt_succ 1) (face k.castSucc_lt_succ 0) a b)
      {c : T₂ ⟶ T} {d : cell k.succ ⟶ T}
      (hT : IsPushout (face k.castSucc_lt_succ 1 ≫ b) (face k.castSucc_lt_succ 0) c d)
      (hm : m.hom.hom.toFun (top k.succ) = T₂.obj.obj.str.comp k.val
        (a.hom.hom.toFun (top k.succ)) (b.hom.hom.toFun (top k.succ)))
      {e : Fin 2 → (cell k.succ ⟶ T)} (he₀ : e 0 = m ≫ c)
      (he₁ : (e 1).hom.hom.toFun (top k.succ) = T.obj.obj.str.comp k.val
        ((b ≫ c).hom.hom.toFun (top k.succ)) (d.hom.hom.toFun (top k.succ)))
      {r : T ⟶ cell k.castSucc} (hr : ∀ x : cell k.succ ⟶ T, x = a ≫ c ∨ x = b ≫ c ∨ x = d →
        x ≫ r = collapse k.castSucc_lt_succ.le)
      (h : ∀ i, e i ≫ r = collapse k.castSucc_lt_succ.le) :
      IsFundamentalEquation n
        (equationOf (completenessIndex e).multispan (completenessCocone e r h))

end

section

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

/-- The axiom of internal homs over the cells, called both (P3) and (A2), for a functor `f` from
the category of cells `Υ_n` to `X`, through which the cells `C_k`, `0 ≤ k ≤ n`, are objects of
`X`: for each cell and each object `x` of the slice of `X` over it, the product with `x` in that
slice preserves small colimits. The slice is the comma object of the identity of `X` and the point
`f C_k`, its objects being the arrows with target `f C_k`.

See more: schommer-pries-dualizability-low-dimensional p.60
See more: schommer-pries-dualizability-low-dimensional p.62
See more: schommer-pries-dualizability-low-dimensional p.60
See more: schommer-pries-dualizability-low-dimensional p.62
Convention: the standing assumptions that `X` is a presentable quasi-category and `f` fully faithful are not repeated in the property, which is stated for every such `f`; presentability makes it equivalent to closedness of the slices. -/
def HasInternalHomsOverCells {n : ℕ} (X : SSet.{u + 1})
    (f : nerve (CellCategory.{u} n) ⟶ X) : Prop :=
  ∀ (k : Fin (n + 1))
    (x : (comma (𝟙 X)
      (yonedaEquiv.symm (f.app _ (ComposableArrows.mk₀ (CellCategory.cell k))))) _⦋0⦌),
    ProductPreservesColimits.{u} _ x

/-- The axioms (A1)–(A3) for a map `f` from the category of cells `Υ_n` to `C`: `C` is a
presentable quasi-category, `f` is fully faithful, strongly generates `C`, the slices of `C`
over the images of the cells have internal homs, and `f` takes each fundamental colimit
equation (`IsFundamentalEquation`: four families, for `n = 1` four equations) to a colimit.

See more: schommer-pries-dualizability-low-dimensional p.62
See more: schommer-pries-dualizability-low-dimensional p.62
Convention: small means small in the universe `u` of the gaunt `n`-categories, and `C` is a simplicial set of the universe `u + 1`. -/
structure SatisfiesBSPAxiomsA1A3 (n : ℕ) (C : SSet.{u + 1})
    (f : nerve (CellCategory.{u} n) ⟶ C) : Prop where
  presentable : IsPresentable.{u} C
  fullyFaithful : have := presentable.1; Quasicategory.IsFullyFaithful f
  stronglyGenerates : StronglyGenerates f
  internalHoms : HasInternalHomsOverCells C f
  colimitEquations (e : ColimitEquation.{u} n) :
    IsFundamentalEquation n e → MapsToColimit f e.cocone

/-- The four axioms of Barwick and Schommer-Pries: `f` satisfies (A1)–(A3), and (A4) for every
`g` into a `D` satisfying them there is an adjunction `L ⊣ R` between `C` and `D` with `R` fully
faithful (the counit is invertible) and with `L` carrying `f` to `g` up to equivalence; any two
such left adjoints, and with them the adjunctions, are equivalent.

See more: schommer-pries-dualizability-low-dimensional p.62
See more: schommer-pries-dualizability-low-dimensional p.62
Convention: adjunctions and equivalences of functors are those of the homotopy 2-category of quasi-categories, and preserving the embeddings means `f` followed by `L` is equivalent to `g`; `D` ranges over the same universe as `C`. -/
structure SatisfiesBSPAxioms (n : ℕ) (C : SSet.{u + 1})
    (f : nerve (CellCategory.{u} n) ⟶ C) : Prop
    extends SatisfiesBSPAxiomsA1A3 n C f where
  universal (D : SSet.{u + 1}) (g : nerve (CellCategory.{u} n) ⟶ D) :
    SatisfiesBSPAxiomsA1A3 n D g →
      ∃ (hD : Quasicategory D) (L : (⟨C, presentable.1⟩ : QCat) ⟶ ⟨D, hD⟩),
        ((∃ (R : (⟨D, hD⟩ : QCat) ⟶ ⟨C, presentable.1⟩) (adj : Bicategory.Adjunction L R),
            @IsIso _ (Bicategory.homCategory (B := QCat.{u + 1}) _ _) _ _ adj.counit) ∧
          Nonempty (@Iso (_ ⟶ (⟨D, hD⟩ : QCat)) (Bicategory.homCategory (B := QCat.{u + 1}) _ _)
            ((ObjectProperty.homMk f : (⟨nerve (CellCategory.{u} n), inferInstance⟩ : QCat) ⟶
              ⟨C, presentable.1⟩) ≫ L) (ObjectProperty.homMk g))) ∧
        ∀ L' : (⟨C, presentable.1⟩ : QCat) ⟶ ⟨D, hD⟩,
          (∃ (R' : (⟨D, hD⟩ : QCat) ⟶ ⟨C, presentable.1⟩) (adj : Bicategory.Adjunction L' R'),
            @IsIso _ (Bicategory.homCategory (B := QCat.{u + 1}) _ _) _ _ adj.counit) →
          Nonempty (@Iso (_ ⟶ (⟨D, hD⟩ : QCat)) (Bicategory.homCategory (B := QCat.{u + 1}) _ _)
            ((ObjectProperty.homMk f : (⟨nerve (CellCategory.{u} n), inferInstance⟩ : QCat) ⟶
              ⟨C, presentable.1⟩) ≫ L') (ObjectProperty.homMk g)) →
          Nonempty (@Iso _ (Bicategory.homCategory (B := QCat.{u + 1}) _ _) L L')

end

end SSet
