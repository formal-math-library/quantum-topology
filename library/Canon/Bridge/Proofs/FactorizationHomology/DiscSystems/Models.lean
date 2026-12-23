/-
Round models of the disjoint unions of planes and of the maps from them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor

/-!
# Round models

In a category with spaces of morphisms, a model of the planes gives an object for every number of
planes and a morphism, continuously, for every configuration of round discs. A round model of an
object `M` is a system of families of discs which are maps of planes to `M`, compatibly with the
configurations. Maps of planes are straightened along paths of a chosen kind, the tame ones.

## Main definitions

* `FactorizationHomology.Bridge.PlaneModel`: the models of the planes.
* `FactorizationHomology.Bridge.RoundModel`: the round models; `RoundModel.self`: the
  configurations inside `n` planes.
* `FactorizationHomology.Bridge.RoundModel.Straightening`: what is asked of the tame paths.
-/

open CategoryTheory Canon

noncomputable section

namespace FactorizationHomology.Bridge

universe vC uC uY

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]

/-- Objects for the numbers of planes and morphisms for the configurations of round discs. -/
structure PlaneModel (P : C → Prop) where
  /-- The planes, `n` of them. -/
  obj : ℕ → {D : C // P D}
  /-- The morphism of a configuration. -/
  hom : ∀ {s r : ℕ}, C(DiscConfiguration s r, (obj s).1 ⟶ (obj r).1)
  hom_comp : ∀ {q s r : ℕ} (c : DiscConfiguration q s) (d : DiscConfiguration s r),
    hom c ≫ hom d = hom (compConfig c d)
  hom_one : ∀ r, hom (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r))) = 𝟙 (obj r).1

/-- A system of families of discs in `M`, given as maps of planes to `M`. -/
structure RoundModel {P : C → Prop} (D : PlaneModel P) (M : C) where
  /-- The families. -/
  system : DiscSystem.{uY}
  /-- The map of planes of a family. -/
  map : ∀ r, C(system.Y r, (D.obj r).1 ⟶ M)
  map_pre : ∀ {s r : ℕ} (c : DiscConfiguration s r) (y : system.Y r),
    map s (system.pre c y) = D.hom c ≫ map r y

namespace RoundModel

variable {P : C → Prop} {D : PlaneModel P} {M : C}

variable (D) in
/-- The configurations inside `n` planes. -/
@[reducible]
def self (n : ℕ) : RoundModel D (D.obj n).1 where
  system := DiscSystem.conf n
  map _ := D.hom
  map_pre c d := (D.hom_comp c d).symm

/-- The kinds of paths of maps of planes: closed under the groupoid operations and under
composition with morphisms, enough to join every map to a round one, and liftable to round
families between round maps. -/
structure Straightening (hC : ContinuousComp C) (R : RoundModel.{vC, uC, uY} D M)
    (tame : ∀ r (f g : (D.obj r).1 ⟶ M), Path f g → Prop)
    (tamePlanes : ∀ s r (a b : (D.obj s).1 ⟶ (D.obj r).1), Path a b → Prop) : Prop where
  refl : ∀ {r} (f : (D.obj r).1 ⟶ M), tame r f f (Path.refl f)
  symm : ∀ {r} {f g : (D.obj r).1 ⟶ M} {γ : Path f g}, tame r f g γ → tame r g f γ.symm
  trans : ∀ {r} {f g h : (D.obj r).1 ⟶ M} {γ : Path f g} {δ : Path g h},
    tame r f g γ → tame r g h δ → tame r f h (γ.trans δ)
  precomp : ∀ {s r} (a : (D.obj s).1 ⟶ (D.obj r).1) {f g : (D.obj r).1 ⟶ M} {γ : Path f g}
    {h h' : (D.obj s).1 ⟶ M} (w : a ≫ f = h) (w' : a ≫ g = h'),
    tame r f g γ → tame s h h' (pathPrecomp hC a γ w w')
  postcomp : ∀ {s r} {a b : (D.obj s).1 ⟶ (D.obj r).1} {α : Path a b} (f : (D.obj r).1 ⟶ M)
    {h h' : (D.obj s).1 ⟶ M} (w : a ≫ f = h) (w' : b ≫ f = h'),
    tamePlanes s r a b α → tame s h h' (pathPostcomp hC α f w w')
  exists_tame : ∀ {r} (f : (D.obj r).1 ⟶ M),
    ∃ (y : R.system.Y r) (γ : Path f (R.map r y)), tame r f (R.map r y) γ
  exists_tamePlanes : ∀ {s r} (a : (D.obj s).1 ⟶ (D.obj r).1),
    ∃ (c : DiscConfiguration s r) (α : Path a (D.hom c)), tamePlanes s r a (D.hom c) α
  exists_lift : ∀ {r} {y y' : R.system.Y r} (γ : Path (R.map r y) (R.map r y')),
    tame r _ _ γ → ∃ δ : Path y y', γ.Homotopic (δ.map (R.map r).continuous)

end RoundModel

end FactorizationHomology.Bridge

end
