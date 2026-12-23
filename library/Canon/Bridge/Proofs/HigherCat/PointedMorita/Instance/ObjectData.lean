import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.UnitComposite

/-!
# The data of folded duals of an object

For a point `B` of a calculus of squares: a vertical dual with evaluation and coevaluation whose
yankings are identities, their horizontal companions with the binding squares, and a composite of
the companions joined to the identity of `B` by a path with identity sides.  A morphism adds
squares over the evaluations and coevaluations at its two ends.

## Main definitions

* `HigherCat.PointedMorita.ObjectCompanions`: the data without the yankings.
* `HigherCat.PointedMorita.ObjectDuals`: the data at an object.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- A partner of the point `B` with vertical evaluation and coevaluation, their companions,
binding squares and a path unit composite. -/
structure ObjectCompanions {C : SquareCalculus.{u}} (P : PathClass C) (B : C.Ob 0) : Type u where
  /-- The dual of `B`. -/
  σB : C.Ob 0
  /-- The vertical evaluation. -/
  e : C.Mor 0
  /-- The vertical coevaluation. -/
  c : C.Mor 0
  src_e : C.src e = C.ten B σB
  tgt_e : C.tgt e = C.unit 0
  src_c : C.src c = C.unit 0
  tgt_c : C.tgt c = C.ten σB B
  /-- The horizontal companion of `e`. -/
  e₁ : C.Ob 1
  /-- The horizontal companion of `c`. -/
  c₁ : C.Ob 1
  /-- The binding square of `e`. -/
  b : C.Mor 1
  /-- The reversed binding square of `e`. -/
  b' : C.Mor 1
  /-- The binding square of `c`. -/
  bc : C.Mor 1
  /-- The reversed binding square of `c`. -/
  bc' : C.Mor 1
  src_b : C.src b = e₁
  tgt_b : C.tgt b = C.unit 1
  b₀ : C.resM (vtx ![0]) b = e
  b₁ : C.resM (vtx ![1]) b = C.one (C.unit 0)
  src_b' : C.src b' = C.deg 1 (C.ten B σB)
  tgt_b' : C.tgt b' = e₁
  b'₀ : C.resM (vtx ![0]) b' = C.one (C.ten B σB)
  b'₁ : C.resM (vtx ![1]) b' = e
  src_bc : C.src bc = c₁
  tgt_bc : C.tgt bc = C.deg 1 (C.ten σB B)
  bc₀ : C.resM (vtx ![0]) bc = c
  bc₁ : C.resM (vtx ![1]) bc = C.one (C.ten σB B)
  src_bc' : C.src bc' = C.unit 1
  tgt_bc' : C.tgt bc' = c₁
  bc'₀ : C.resM (vtx ![0]) bc' = C.one (C.unit 0)
  bc'₁ : C.resM (vtx ![1]) bc' = c
  pasting_b : ∀ h, ∃ (j : C.Mor 1) (k : C.tgt (C.degM 1 e) = C.src j),
    C.IsIso j ∧ C.comp b' b h = C.comp (C.degM 1 e) j k
  pasting_bc : ∀ h, ∃ (i : C.Mor 1) (k : C.tgt i = C.src (C.degM 1 c)),
    C.IsIso i ∧ C.comp bc' bc h = C.comp i (C.degM 1 c) k
  hasUnitPath : P.HasUnitPath B (C.ten (C.deg 1 B) c₁) (C.ten e₁ (C.deg 1 B))

/-- A dual of the point `B`, yankings identities, with companions, binding squares and a path unit
composite. -/
structure ObjectDuals {C : SquareCalculus.{u}} (P : PathClass C) (B : C.Ob 0) : Type u
    extends ObjectCompanions P B where
  yanking : ∀ h, C.comp (C.tenM (C.one B) c) (C.tenM e (C.one B)) h = C.one B
  yanking' : ∀ h, C.comp (C.tenM c (C.one σB)) (C.tenM (C.one σB) e) h = C.one σB

end HigherCat.PointedMorita
