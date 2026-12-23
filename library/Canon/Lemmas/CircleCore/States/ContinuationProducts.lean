/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Surfaces
import Canon.Lemmas.CircleCore.States.IsotopicValues
import Canon.Lemmas.CircleCore.States.PairProducts
import Canon.Lemmas.CircleCore.States.RaisedSurfaces

/-!
# Products of states on the bounding circle

Two states on the bounding circle that come from two colours have a product if the states in the two
colours have one. This product is natural, does not change when the surfaces move or when lower
parts of them are counted with the states, and is associative if the products in the colours are.

## Main definitions and results

* `AdditionalLemmas.CircleCore.PairValues.ofPair`: the product.
* `AdditionalLemmas.CircleCore.PairValues.ofPair_natural`,
  `AdditionalLemmas.CircleCore.PairValues.ofPair_isotopy`,
  `AdditionalLemmas.CircleCore.PairValues.ofPair_raise`,
  `AdditionalLemmas.CircleCore.PairValues.ofPair_assoc`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion
open AdditionalLemmas.Discs (Bord Chain Continuation Filled IsIsotopic IsPair SurfaceFamily circle)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {k : ℕ}

/-- A chart of a surface in one colour. -/
def Stack.IsColour.chart {b : ℕ} {S : Stack b} {K : (Bord 1 b).Obj} (hK : S.IsColour K 0)
    (hS : S.IsInside plate) : Chart K where
  stack := S
  colouring := S.colouring hS isCompact_plate subset_rfl
  bordism_eq := by
    refine Subtype.ext (Prod.ext hK.cuts.symm (funext fun β => ?_))
    obtain rfl := Fin.fin_one_eq_zero β
    refine (Discs.toTuple_eq_framedGraph _ 0).trans (Eq.trans ?_ hK.graph.symm)
    exact congrArg (fun I : ∀ i, IntSimplex (steps 1 b i) 0 => Discs.framedGraph I fun _ => S.M)
      hK.cuts.symm
  ground := Colouring.wholePlate _

section Ascents

/-- **A state continued along a surface**, with a sheet over the surface. -/
def ascent {r : Chain (Fill f circle) k} (c : Continuation f r) {w : Filled f 1 0 k}
    (hw : c.chain.face 1 = w) : Ascent ⟨circle, r⟩ w where
  chain := c.chain
  top := filled_eq_of_cell c.surface.face_zero c.2.2
  low := hw
  sheet := ⟨⟨_, c.surface.colouring 0, c.surface.bordism_colouring, Colouring.wholePlate _⟩,
    (Chart.nonempty_sheets _).some⟩

variable {r : Chain (Fill f circle) 0} {c c' : Continuation f r}

theorem isRaised_ascent {u : Filled f 1 1 0} (hc : Discs.IsRaised u c c') {w w' : Filled f 1 0 0}
    (hw : c.chain.face 1 = w) (hw' : c'.chain.face 1 = w') :
    (ascent c hw).IsRaised u (ascent c' hw') := by
  obtain ⟨K, h₂, h₁, h₀⟩ := hc
  obtain ⟨S, hM, hc, hS⟩ := exists_stack_of_raised (objMap_bordism h₁) (objMap_bordism h₀)
  have hS' : S.IsInside plate := fun q hq => by
    rw [hM, hc] at hq
    exact isInside_stack c.surface q hq
  exact ⟨K, ⟨hS.chart hS', (hS.chart hS').nonempty_sheets.some⟩, h₂, h₁, h₀⟩

/-- Values along isotopic surfaces. -/
theorem value_ascent_of_isIsotopic (h : IsAdapted f x) {B : Type*} [Category* B]
    (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B) (hc : IsIsotopic c c') {w : Filled f 1 0 0}
    (hw : c.chain.face 1 = w) (hw' : c'.chain.face 1 = w) (d : SheetOver circle)
    (e : SheetOver w.bordism) :
    (ascent c hw).value h F d e = (ascent c' hw').value h F d e := by
  obtain ⟨P, t, hP, hP', ht, ht'⟩ := hc
  exact Ascent.value_eq_of_isMovingState h F ![ascent c hw, ascent c' hw'] (P := P)
    (Fin.forall_fin_two.2 ⟨SurfaceFamily.bordism_colouring_of_eq hP.2.1 hP.2.2,
      SurfaceFamily.bordism_colouring_of_eq hP'.2.1 hP'.2.2⟩) (t := t.edge)
    ⟨Fin.forall_fin_two.2 ⟨t.src_eq, t.tgt_eq⟩, ht, ht'⟩ d e

end Ascents

namespace PairValues

variable {h : IsAdapted f x} {B : Type*} [Category* B] [MonoidalCategory B]
  {F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B} {A : ∀ {b}, (Bord 2 b).Obj → Prop} (P : PairValues h F A)
  (D : SheetOver circle)

section Product

variable {v : Filled f 2 0 0} {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ : Continuation f r₁}
  {c₂ : Continuation f r₂} {c : Continuation f r} (hp : IsPair v c₁ c₂ c) (hv : A v.bordism)

/-- **The product of two states on the bounding circle** that come from two colours. -/
def ofPair : (D.value h F).obj (hoCat.mk r₁) ⊗ (D.value h F).obj (hoCat.mk r₂) ≅
    (D.value h F).obj (hoCat.mk r) :=
  P.product hv rfl rfl rfl (ascent c₁ hp.first) (ascent c₂ hp.second) (ascent c hp.union) D D D

theorem ofPair_eq {w₁ w₂ w : Filled f 1 0 0} (h₁ : v.fold ![1, 0] = w₁) (h₂ : v.fold ![0, 1] = w₂)
    (h₃ : v.fold ![1, 1] = w) (g₁ : c₁.chain.face 1 = w₁) (g₂ : c₂.chain.face 1 = w₂)
    (g₃ : c.chain.face 1 = w) :
    P.product hv h₁ h₂ h₃ (ascent c₁ g₁) (ascent c₂ g₂) (ascent c g₃) D D D = P.ofPair D hp hv := by
  subst h₁ h₂ h₃
  rfl

end Product

/-- **The product is natural.** -/
theorem ofPair_natural {v : Filled f 2 0 1} {r₁ r₂ r : Chain (Fill f circle) 1}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c : Continuation f r} (hp : IsPair v c₁ c₂ c)
    (hv : A v.bordism) :
    ((D.value h F).map r₁.hom ⊗ₘ (D.value h F).map r₂.hom) ≫ (P.ofPair D (hp.vertex 1) hv).hom =
      (P.ofPair D (hp.vertex 0) hv).hom ≫ (D.value h F).map r.hom := by
  have key (i : Fin 2) := P.ofPair_eq D (hp.vertex i) hv (vertex_fold_eq rfl i)
    (vertex_fold_eq rfl i) (vertex_fold_eq rfl i) ((hp.vertex i).first.trans (vertex_fold_eq rfl i))
      ((hp.vertex i).second.trans (vertex_fold_eq rfl i))
        ((hp.vertex i).union.trans (vertex_fold_eq rfl i))
  rw [← key 0, ← key 1]
  exact P.product_natural hv rfl rfl rfl (ascent c₁ hp.first) (ascent c₂ hp.second)
    (ascent c hp.union) D D D

section Surfaces

variable {r₁ r₂ r : Chain (Fill f circle) 0} {c₁ c₁' : Continuation f r₁}
  {c₂ c₂' : Continuation f r₂} {c c' : Continuation f r}

/-- **The surfaces may move.** -/
theorem ofPair_isotopy {v : Filled f 2 0 0} (hp : IsPair v c₁ c₂ c) (hp' : IsPair v c₁' c₂' c')
    (hv : A v.bordism) (h₁ : IsIsotopic c₁ c₁') (h₂ : IsIsotopic c₂ c₂') (h₃ : IsIsotopic c c') :
    P.ofPair D hp hv = P.ofPair D hp' hv :=
  P.product_congr hv rfl rfl rfl (ascent c₁ hp.first) (ascent c₂ hp.second) (ascent c hp.union) D D
    D (p₁' := ascent c₁' hp'.first) (p₂' := ascent c₂' hp'.second) (p' := ascent c' hp'.union)
    (value_ascent_of_isIsotopic h F h₁ _ _ D) (value_ascent_of_isIsotopic h F h₂ _ _ D)
    (value_ascent_of_isIsotopic h F h₃ _ _ D)

/-- **Lower parts of the surfaces may be counted with the states.** -/
theorem ofPair_raise {U : Filled f 2 1 0} (hp : IsPair (U.face 1) c₁ c₂ c)
    (hp' : IsPair (U.face 0) c₁' c₂' c') (hU : A U.bordism) (hU₁ : A (U.face 1).bordism)
    (hU₀ : A (U.face 0).bordism) (h₁ : Discs.IsRaised (U.fold ![1, 0]) c₁ c₁')
    (h₂ : Discs.IsRaised (U.fold ![0, 1]) c₂ c₂') (h₃ : Discs.IsRaised (U.fold ![1, 1]) c c') :
    P.ofPair D hp hU₁ = P.ofPair D hp' hU₀ := by
  have g₁ := isRaised_ascent h₁ hp.first hp'.first
  have g₂ := isRaised_ascent h₂ hp.second hp'.second
  have g₃ := isRaised_ascent h₃ hp.union hp'.union
  exact P.product_raise hU hU₀ hU₁ rfl rfl rfl rfl rfl rfl g₁ g₂ g₃ D D D

end Surfaces

/-- The product of the states `v` in three colours is associative. -/
def IsAssocAt (v : Filled f 3 0 0) : Prop :=
  ∀ (a₁₂ : A (v.fold ![1, 2, 0]).bordism) (a₂₃ : A (v.fold ![0, 1, 2]).bordism)
    (a : A (v.fold ![1, 1, 2]).bordism) (a' : A (v.fold ![1, 2, 2]).bordism)
    {w₁ w₂ w₃ w₁₂ w₂₃ w : Filled f 1 0 0} (h₁ : (v.fold ![1, 2, 0]).fold ![1, 0] = w₁)
    (h₂ : (v.fold ![1, 2, 0]).fold ![0, 1] = w₂) (h₁₂ : (v.fold ![1, 2, 0]).fold ![1, 1] = w₁₂)
    (h₂' : (v.fold ![0, 1, 2]).fold ![1, 0] = w₂) (h₃ : (v.fold ![0, 1, 2]).fold ![0, 1] = w₃)
    (h₂₃ : (v.fold ![0, 1, 2]).fold ![1, 1] = w₂₃) (h₁₂' : (v.fold ![1, 1, 2]).fold ![1, 0] = w₁₂)
    (h₃' : (v.fold ![1, 1, 2]).fold ![0, 1] = w₃) (g : (v.fold ![1, 1, 2]).fold ![1, 1] = w)
    (h₁' : (v.fold ![1, 2, 2]).fold ![1, 0] = w₁) (h₂₃' : (v.fold ![1, 2, 2]).fold ![0, 1] = w₂₃)
    (g' : (v.fold ![1, 2, 2]).fold ![1, 1] = w),
    ∃ (e₁ : SheetOver w₁.bordism) (e₂ : SheetOver w₂.bordism) (e₃ : SheetOver w₃.bordism)
      (e₁₂ : SheetOver w₁₂.bordism) (e₂₃ : SheetOver w₂₃.bordism) (e : SheetOver w.bordism),
      (P.iso a₁₂ h₁ h₂ h₁₂ e₁ e₂ e₁₂).hom ▷ _ ≫ (P.iso a h₁₂' h₃' g e₁₂ e₃ e).hom =
        (α_ _ _ _).hom ≫ _ ◁ (P.iso a₂₃ h₂' h₃ h₂₃ e₂ e₃ e₂₃).hom ≫
          (P.iso a' h₁' h₂₃' g' e₁ e₂₃ e).hom

/-- **The product is associative** on the bounding circle if it is so in the colours. -/
theorem ofPair_assoc {v : Filled f 3 0 0} {r₁ r₂ r₃ r₁₂ r₂₃ r : Chain (Fill f circle) 0}
    {c₁ : Continuation f r₁} {c₂ : Continuation f r₂} {c₃ : Continuation f r₃}
    {c₁₂ : Continuation f r₁₂} {c₂₃ : Continuation f r₂₃} {c : Continuation f r}
    (h₁₂ : IsPair (v.fold ![1, 2, 0]) c₁ c₂ c₁₂) (h₂₃ : IsPair (v.fold ![0, 1, 2]) c₂ c₃ c₂₃)
    (h₁₃ : IsPair (v.fold ![1, 1, 2]) c₁₂ c₃ c) (h₁₃' : IsPair (v.fold ![1, 2, 2]) c₁ c₂₃ c)
    (a₁₂ : A (v.fold ![1, 2, 0]).bordism) (a₂₃ : A (v.fold ![0, 1, 2]).bordism)
    (a : A (v.fold ![1, 1, 2]).bordism) (a' : A (v.fold ![1, 2, 2]).bordism) (H : P.IsAssocAt v) :
    (P.ofPair D h₁₂ a₁₂).hom ▷ _ ≫ (P.ofPair D h₁₃ a).hom =
      (α_ _ _ _).hom ≫ _ ◁ (P.ofPair D h₂₃ a₂₃).hom ≫ (P.ofPair D h₁₃' a').hom := by
  obtain ⟨e₁, e₂, e₃, e₁₂, e₂₃, e, H⟩ := H a₁₂ a₂₃ a a' h₁₂.first.symm h₁₂.second.symm
    h₁₂.union.symm h₂₃.first.symm h₂₃.second.symm h₂₃.union.symm h₁₃.first.symm h₁₃.second.symm
    h₁₃.union.symm h₁₃'.first.symm h₁₃'.second.symm h₁₃'.union.symm
  have key := P.product_assoc a₁₂ a₂₃ a a' H (ascent c₁ rfl) (ascent c₂ rfl) (ascent c₃ rfl)
    (ascent c₁₂ rfl) (ascent c₂₃ rfl) (ascent c rfl) D D D D D D
  rwa [P.ofPair_eq D h₁₂ a₁₂, P.ofPair_eq D h₂₃ a₂₃, P.ofPair_eq D h₁₃ a, P.ofPair_eq D h₁₃' a']
    at key

end PairValues

end AdditionalLemmas.CircleCore

end
