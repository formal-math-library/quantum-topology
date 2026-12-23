/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Arrows
import Canon.Lemmas.CircleCore.States.SurfaceValues

/-!
# Values of states along surfaces

A planar surface with a state below it has a state at each of its ends. Both have the same value.

## Main definitions

* `AdditionalLemmas.CircleCore.Ascent r w`: a surface from the state `w` up to the state `r`.
* `AdditionalLemmas.CircleCore.Ascent.value`: the value of `r` is that of `w`.
* `AdditionalLemmas.CircleCore.Ascent.value_natural`, `AdditionalLemmas.CircleCore.Ascent.value_comp`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion
open AdditionalLemmas.Discs (Bord Filled)

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {f : PBordFrGamma 3 3 ⟶ R}
  {x : (R.obj (1 : ℕ)).Obj} {a b k m : ℕ}

section Filled

variable {u : Filled f m (a + 1) k} {w : Filled f m a k} {i : Fin (a + 2)} (h : u.face i = w)

include h

theorem objMap_bordism :
    objMap (gridsMap (𝟙 _) (𝟙 _) (SimplexCategory.δ i)) u.bordism = w.bordism :=
  congrArg (·.bordism) h

theorem map_cell : u.cell.map (Fill.face f i (objMap_bordism h)) = w.cell := by
  subst h
  rfl

end Filled

theorem vertex_fold_eq {u : Filled f m a k} {m' : ℕ} {γ : Fin m → Fin (m' + 1)}
    {w : Filled f m' a k} (h : u.fold γ = w) (i : Fin (k + 1)) : (u.vertex i).fold γ = w.vertex i :=
  (u.vertex_fold γ i).symm.trans (congrArg (·.vertex i) h)

/-- States with equal bordisms and equal cells. -/
theorem filled_eq_of_cell {u u' : Filled f m a k} (h : u.bordism = u'.bordism)
    (h' : u.cell.1 = u'.cell.1) : u = u' := by
  obtain ⟨s, T⟩ := u
  obtain ⟨s', T'⟩ := u'
  obtain rfl : s = s' := h
  obtain rfl : T = T' := Subtype.ext h'
  rfl

theorem gridsMap_comm {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {m m' : SegalGamma}
    (γ : m ⟶ m') {b c : ℕ} (g : ⦋b⦌ ⟶ ⦋c⦌) :
    gridsMap (R := A) γ (𝟙 ⦋1⦌) (𝟙 _) ≫ gridsMap (𝟙 _) (𝟙 _) g =
      gridsMap (𝟙 _) (𝟙 _) g ≫ gridsMap γ (𝟙 _) (𝟙 _) := by
  refine ((grids A).map_comp _ _).symm.trans (Eq.trans (congrArg (grids A).map ?_)
    ((grids A).map_comp _ _))
  exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (Prod.ext rfl
    ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Levels may be forgotten before or after a change of colours. -/
theorem face_fold_eq (u : Filled f m (a + 1) k) {m' : ℕ} (γ : Fin m → Fin (m' + 1))
    (i : Fin (a + 2)) : (u.fold γ).face i = (u.face i).fold γ := by
  refine filled_eq_of_cell (congrArg (fun t => objMap t u.bordism)
    (gridsMap_comm (SegalGamma.ofFun γ) (SimplexCategory.δ i))) ?_
  exact congrArg (fun t => (t.app (op fun _ => ⦋k⦌)).app (op ⦋0⦌) u.cell.1)
    (gridsMap_comm (SegalGamma.ofFun γ) (SimplexCategory.δ i.succ))

/-- **A surface with a state below it**, from the state `w` up to the state `r`. -/
structure Ascent (r w : Filled f 1 0 k) where
  /-- The surface, with a state below it. -/
  chain : Filled f 1 1 k
  /-- The state at the upper end. -/
  top : chain.face 0 = r
  /-- The state at the lower end. -/
  low : chain.face 1 = w
  /-- A sheet over the surface. -/
  sheet : SheetOver chain.bordism

variable (h : IsAdapted f x) {B : Type*} [Category* B] (F : hoCat (strictGrids x ⦋1⦌ ⦋1⦌) ⥤ B)

/-- The value of a state in a sheet. -/
abbrev valueAt (w : Filled f 1 b 0) (e : SheetOver w.bordism) : B :=
  (e.value h F).obj (hoCat.mk w.cell)

/-- The values of a state in two sheets. -/
abbrev changeAt (w : Filled f 1 b 0) (e e' : SheetOver w.bordism) :
    valueAt h F w e ≅ valueAt h F w e' :=
  (e.change h F e').app (hoCat.mk w.cell)

/-- The value of a state does not change if a level is forgotten. -/
def ofFace {u : Filled f 1 (b + 1) 0} {w : Filled f 1 b 0} {i : Fin (b + 2)} (hu : u.face i = w)
    (e' : SheetOver w.bordism) (e : SheetOver u.bordism) : valueAt h F w e' ≅ valueAt h F u e :=
  e.faceAt h F (objMap_bordism hu) e' u.cell (map_cell hu)

namespace Ascent

/-- **The value of a state along a surface.** -/
def value {r w : Filled f 1 0 0} (p : Ascent r w) (d : SheetOver r.bordism)
    (e : SheetOver w.bordism) : valueAt h F r d ≅ valueAt h F w e :=
  ofFace h F p.top d p.sheet ≪≫ (ofFace h F p.low e p.sheet).symm

/-- A sheet over the lower end. -/
def lowSheet {r w : Filled f 1 0 k} (p : Ascent r w) : SheetOver w.bordism :=
  p.sheet.face (objMap_bordism p.low)

section Laws

variable {r w : Filled f 1 0 0} (p : Ascent r w) (d : SheetOver r.bordism) (e : SheetOver w.bordism)

theorem value_comp_change (e' : SheetOver w.bordism) :
    p.value h F d e ≪≫ changeAt h F w e e' = p.value h F d e' :=
  p.sheet.levelAt_comp_change h F _ _ d e e' _ _

/-- **Two surfaces on top of each other.** -/
theorem value_comp {w' : Filled f 1 0 0} (p' : Ascent r w') (q : Ascent w' w) {K : Filled f 1 2 0}
    (E : SheetOver K.bordism) (h₂ : K.face 2 = q.chain) (h₁ : K.face 1 = p.chain)
    (h₀ : K.face 0 = p'.chain) (e' : SheetOver w'.bordism) :
    p'.value h F d e' ≪≫ q.value h F e' e = p.value h F d e :=
  SheetOver.levelAt_comp h F (objMap_bordism h₀) (objMap_bordism h₁) (objMap_bordism h₂) _ _ _ _ _ _
    E p'.sheet p.sheet q.sheet e e' d (map_cell h₀) (map_cell h₁) (map_cell h₂) _ _ _ _ _ _

/-- The surface of `p` consists of that of `u` and, above it, that of `p'`, and the state of `p'` is
that of `p` together with `u`. -/
def IsRaised (u : Filled f 1 1 0) {w' : Filled f 1 0 0} (p : Ascent r w) (p' : Ascent r w') :
    Prop :=
  ∃ K : Filled f 1 2 0, Nonempty (SheetOver K.bordism) ∧ K.face 2 = u ∧ K.face 1 = p.chain ∧
    K.face 0 = p'.chain

/-- The value along the lower part of a surface. -/
theorem IsRaised.exists_ascent {u : Filled f 1 1 0} {w' : Filled f 1 0 0} {p : Ascent r w}
    {p' : Ascent r w'} (hp : IsRaised u p p') (h₀ : u.face 0 = w') (h₁ : u.face 1 = w) :
    ∃ q : Ascent w' w, q.chain = u ∧ ∀ (d : SheetOver r.bordism) (e' e),
      p'.value h F d e' ≪≫ q.value h F e' e = p.value h F d e := by
  obtain ⟨K, ⟨E⟩, hK, hK', hK''⟩ := hp
  exact ⟨⟨u, h₀, h₁, E.face (objMap_bordism hK)⟩, rfl, fun d e' e =>
    p.value_comp h F d e p' _ E hK hK' hK'' e'⟩

end Laws

/-- The vertices of a 3-morphism. -/
def vertex {r w : Filled f 1 0 k} (p : Ascent r w) (i : Fin (k + 1)) :
    Ascent (r.vertex i) (w.vertex i) where
  chain := p.chain.vertex i
  top := (p.chain.vertex_face 0 i).symm.trans (congrArg (·.vertex i) p.top)
  low := (p.chain.vertex_face 1 i).symm.trans (congrArg (·.vertex i) p.low)
  sheet := p.sheet

/-- The value along a surface is natural in the states. -/
theorem value_natural {r w : Filled f 1 0 1} (p : Ascent r w) (d : SheetOver r.bordism)
    (e : SheetOver w.bordism) :
    (d.value h F).map r.cell.hom ≫ ((p.vertex 1).value h F d e).hom =
      ((p.vertex 0).value h F d e).hom ≫ (e.value h F).map w.cell.hom := by
  obtain ⟨c, rfl, rfl, s⟩ := p
  have h₀ := chain_hom_map (Fill.face f (0 : Fin 2) rfl) c.cell
  have h₁ := chain_hom_map (Fill.face f (1 : Fin 2) rfl) c.cell
  refine (congrArg (fun t => (d.value h F).map t ≫ _) h₀).trans
    (Eq.trans ?_ (congrArg (fun t => _ ≫ (e.value h F).map t) h₁).symm)
  exact s.levelAt_natural_of_eq h F rfl rfl d e _ _ _ _ c.cell.hom

end Ascent

end AdditionalLemmas.CircleCore

end
