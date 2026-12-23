import Canon.Lemmas.ComplementaryLemmas.WSpace.Represented

/-!
# The free W-space on a locally compact based space

For a finite based CW-space `A` and a locally compact Hausdorff based space `K`, the free W-space on
`K` at `A` has at `B` the value `W(A, B) ∧ K`, with the compact-open topology on the space `W(A, B)`
of based maps and the quotient topology on the smash product.

## Main statements

* `ComplementaryLemmas.WSpaceRepresented.freeSmash`: the functor `B ↦ W(A, B) ∧ K` is free on `K` at `A`.
* `ComplementaryLemmas.WSpaceRepresented.freeIso`: a free W-space on `K` at `A` is isomorphic to it.
* `ComplementaryLemmas.WSpaceRepresented.freeHomeomorph`: the values of a free W-space on `K` at `A`.
-/

open CategoryTheory PointedTop Topology

noncomputable section

namespace ComplementaryLemmas.WSpaceRepresented

variable {A : FiniteCW.{0}} {K : PointedTop.{0}} [LocallyCompactSpace K] [T2Space K]

/-- For a W-space `Y` and a based map `g : K → Y(A)`, the point `Y(f)(g(x))` of `Y(B)` depends
continuously on the map `f : A → B` and the point `x` of `K`. -/
theorem continuous_map_apply {Y : WT} (g : K ⟶ Y.obj A) (B : FiniteCW.{0}) :
    Continuous fun p : (A.obj ⟶ B.obj) × K =>
      (Y.map (ObjectProperty.homMk p.1 : A ⟶ B)).1 (g.1 p.2) := by
  have := uCompactlyGeneratedSpace_prod (A.obj ⟶ B.obj) K
  refine continuous_from_uCompactlyGeneratedSpace _ fun S s => ?_
  have h : Continuous fun p : S × A.obj => (s p.1).1.1 p.2 :=
    ContinuousEval.continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp
      (s.continuous.comp continuous_fst))).prodMk continuous_snd)
  exact (Y.continuous_map A B (fun t : S => (s t).1) h).comp
    (continuous_id.prodMk (g.1.continuous.comp (continuous_snd.comp s.continuous)))

/-- The map `W(A, B) ∧ K → Y(B)`, `f ∧ x ↦ Y(f)(g(x))`, given by a based map `g : K → Y(A)`. -/
def freeSmashLiftApp {Y : WT} (g : K ⟶ Y.obj A) (B : FiniteCW.{0}) :
    ((representedW A).obj B).smashProduct K ⟶ Y.obj B :=
  ⟨⟨Quot.lift (fun p : (A.obj ⟶ B.obj) × K =>
        (Y.map (ObjectProperty.homMk p.1 : A ⟶ B)).1 (g.1 p.2)) (by
        have key : ∀ p : (A.obj ⟶ B.obj) × K, p.1 = const A.obj B.obj ∨ p.2 = K.base →
            (Y.map (ObjectProperty.homMk p.1 : A ⟶ B)).1 (g.1 p.2) = (Y.obj B).base := by
          rintro ⟨f, x⟩ (rfl | rfl)
          · exact congrArg (fun h : Y.obj A ⟶ Y.obj B => h.1 (g.1 x)) (Y.map_const A B)
          · exact (congrArg (Y.map (ObjectProperty.homMk f : A ⟶ B)).1 g.2).trans
              (Y.map (ObjectProperty.homMk f : A ⟶ B)).2
        exact fun p q h => (key p h.1).trans (key q h.2).symm),
    continuous_quot_lift _ (continuous_map_apply g B)⟩,
    congrArg (fun h : Y.obj A ⟶ Y.obj B => h.1 (g.1 K.base)) (Y.map_const A B)⟩

variable (A K) in
/-- The functor `B ↦ W(A, B) ∧ K` is the free W-space on `K` at `A`. -/
def freeSmash : WSpace.FreeOn A K where
  obj := smashBasedW (representedW A) K
  unit := ⟨⟨fun x => SmashProduct.mk _ _ (𝟙 A.obj) x,
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩,
    Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩⟩
  lift {Y} g := ⟨{
    app := freeSmashLiftApp g
    naturality B B' h := Subtype.ext (ContinuousMap.ext (Quot.ind fun p =>
      congrArg (fun k : Y.obj A ⟶ Y.obj B' => k.1 (g.1 p.2))
        (Y.map_comp (ObjectProperty.homMk p.1 : A ⟶ B) h))) }⟩
  lift_unit {Y} g := Subtype.ext (ContinuousMap.ext fun x =>
    congrArg (fun k : Y.obj A ⟶ Y.obj A => k.1 (g.1 x)) (Y.map_id A))
  lift_unique {Y} g φ h := wHom_ext fun B => Quot.ind fun p => by
    have h1 := congrArg (fun k => k.1 (SmashProduct.mk _ _ (𝟙 A.obj) p.2))
      (φ.hom.naturality (ObjectProperty.homMk p.1 : A ⟶ B))
    exact h1.trans (congrArg (Y.map (ObjectProperty.homMk p.1 : A ⟶ B)).1
      (congrArg (fun k : K ⟶ Y.obj A => k.1 p.2) h))

omit [LocallyCompactSpace K] [T2Space K] in
/-- Two free W-spaces on `K` at `A` are isomorphic, by the map which is compatible with the units.
-/
def freeIso (P Q : WSpace.FreeOn A K) : P.obj ≅ Q.obj where
  hom := P.lift Q.unit
  inv := Q.lift P.unit
  hom_inv_id := by
    refine (P.lift_unique P.unit _ ?_).trans (P.lift_unique P.unit _ (Category.comp_id _)).symm
    rw [InducedCategory.comp_hom, NatTrans.comp_app, ← Category.assoc, P.lift_unit, Q.lift_unit]
  inv_hom_id := by
    refine (Q.lift_unique Q.unit _ ?_).trans (Q.lift_unique Q.unit _ (Category.comp_id _)).symm
    rw [InducedCategory.comp_hom, NatTrans.comp_app, ← Category.assoc, Q.lift_unit, P.lift_unit]

/-- The value at `B` of a free W-space on `K` at `A` is the smash product `W(A, B) ∧ K`. -/
def freeHomeomorph (P : WSpace.FreeOn A K) (B : FiniteCW.{0}) :
    P.obj.obj B ≃ₜ SmashProduct (const A.obj B.obj) K.base where
  toFun := ((freeIso P (freeSmash A K)).hom.hom.app B).1
  invFun := ((freeIso P (freeSmash A K)).inv.hom.app B).1
  left_inv x := congrArg (fun f : P.obj ⟶ P.obj => (f.hom.app B).1 x)
    (freeIso P (freeSmash A K)).hom_inv_id
  right_inv x := congrArg (fun f : (freeSmash A K).obj ⟶ (freeSmash A K).obj => (f.hom.app B).1 x)
    (freeIso P (freeSmash A K)).inv_hom_id
  continuous_toFun := ((freeIso P (freeSmash A K)).hom.hom.app B).1.continuous
  continuous_invFun := ((freeIso P (freeSmash A K)).inv.hom.app B).1.continuous

/-- The homeomorphism sends the image of `x` under `f : A → B` to `f ∧ x`. -/
theorem freeHomeomorph_apply (P : WSpace.FreeOn A K) {B : FiniteCW.{0}} (f : A ⟶ B) (x : K) :
    freeHomeomorph P B ((P.obj.map f).1 (P.unit.1 x)) = SmashProduct.mk _ _ f.hom x := by
  have h1 := congrArg (fun k => k.1 (P.unit.1 x)) ((freeIso P (freeSmash A K)).hom.hom.naturality f)
  have h2 := congrArg (fun k : K ⟶ (freeSmash A K).obj.obj A =>
    ((freeSmash A K).obj.map f).1 (k.1 x)) (P.lift_unit (freeSmash A K).unit)
  exact h1.trans h2

end ComplementaryLemmas.WSpaceRepresented
