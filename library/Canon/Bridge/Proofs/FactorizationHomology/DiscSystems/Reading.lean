/-
Cocones on disks read on round models.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Models
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Transfer
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice

/-!
# Cocones on disks read on round models

For a functor on disks with a product of copies of `A` at the planes, whose morphisms of
renumbered, paired and dropped discs are renumbering, tensor product and unit, a cocone on disks
over `M` gives values with operations on every round model of `M`.

## Main definitions

* `DiskFunctor.PathCocone.legs`: the legs as a functor of the maps and their paths.
* `FactorizationHomology.Bridge.PlaneProducts`: the functors and isomorphisms at the planes.
* `PlaneProducts.value`, `PlaneProducts.ops`: the values and operations of a cocone.
* `PlaneProducts.orbitComparison`: the values inside one family are those inside the planes,
  followed by the leg at the family.

## Main results

* `PlaneProducts.laws_ops`: the laws inside planes give the laws on every round model.
-/

open CategoryTheory MonoidalCategory Canon
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe uA vA uE vE v u vC uC uY

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M : C}
  {E : Type uE} [Category.{vE} E]

namespace DiskFunctor.PathCocone

/-- The legs of a cocone as a functor of the maps to `M` and the classes of their paths. -/
def legs (G : F.PathCocone M E) (X : {D : C // P D}) :
    FundamentalGroupoid (X.1 ⟶ M) ⥤ (F.obj X ⥤ E) where
  obj f := G.cocone.leg X f.as
  map := Quotient.lift (G.action.move X) fun _ _ h => G.action.move_congr X h
  map_id f := G.action.move_refl X f.as
  map_comp := by
    rintro _ _ _ ⟨γ⟩ ⟨δ⟩
    exact G.action.move_trans X γ δ

/-- The comparisons of a composite factorisation, with a map in the value of its first part. -/
theorem cell_comp_map (G : F.PathCocone M E) {X X' X'' : {D : C // P D}} (a : X.1 ⟶ X'.1)
    (b : X'.1 ⟶ X''.1) (c : X.1 ⟶ X''.1) {f'' : X''.1 ⟶ M} {f' : X'.1 ⟶ M} {f f₁ : X.1 ⟶ M}
    (hc : a ≫ b = c) (h' : b ≫ f'' = f') (h : a ≫ f' = f) (h₁ : c ≫ f'' = f₁) (e : f₁ = f)
    (x : F.obj X) {z : F.obj X'} (g : ((F.map X X').obj ⟨a⟩).obj x ⟶ z) :
    (G.cocone.leg X'' f'').map
        ((F.mapComp a b c hc).hom.app x ≫ ((F.map X' X'').obj ⟨b⟩).map g) ≫
        (G.cocone.cell b f'' f' h').inv.app z =
      (G.cocone.cell c f'' f₁ h₁).inv.app x ≫
        eqToHom (congrArg (fun u => (G.cocone.leg X u).obj x) e) ≫
          (G.cocone.cell a f' f h).hom.app x ≫ (G.cocone.leg X' f').map g := by
  subst e
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) ((G.cocone.cell b f'' f' h').inv.naturality g)).trans ?_
  rw [← Category.assoc, eqToHom_refl, Category.id_comp, ← Category.assoc _ _ ((G.cocone.leg X' f').map g)]
  refine congrArg (· ≫ _) ?_
  rw [← cancel_epi ((G.cocone.cell c f'' f₁ h₁).hom.app x), Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← G.cocone.cell_comp a b c f'' f' f₁ hc h' h h₁ x, Category.assoc,
    Iso.hom_inv_id_app]
  exact Category.comp_id _

end DiskFunctor.PathCocone

namespace RoundModel

variable {D : PlaneModel P} (R : RoundModel.{vC, uC, uY} D M) (G : F.PathCocone M E)

/-- The legs at the maps of the families of a round model. -/
def legs (r : ℕ) : FundamentalGroupoid (R.system.Y r) ⥤ (F.obj (D.obj r) ⥤ E) :=
  FundamentalGroupoid.map (R.map r) ⋙ G.legs (D.obj r)

theorem map_pre_path {s r : ℕ} (c : DiscConfiguration s r) {y y' : R.system.Y r} (p : Path y y') :
    (p.map (R.system.pre c).continuous).map (R.map s).continuous =
      pathPrecomp hC (D.hom c) (p.map (R.map r).continuous) (R.map_pre c y).symm
        (R.map_pre c y').symm :=
  Path.ext (funext fun t => R.map_pre c (p t))

/-- The legs at smaller discs inside families are the legs at the families after the morphism of
the configuration. -/
def cellIso {s r : ℕ} (c : DiscConfiguration s r) :
    R.system.preFunctor c ⋙ R.legs G s ≅
      R.legs G r ⋙ (Functor.whiskeringLeft _ _ E).obj
        ((F.map (D.obj s) (D.obj r)).obj ⟨D.hom c⟩) :=
  NatIso.ofComponents
    (fun y => G.cocone.cell (D.hom c) (R.map r y.as) (R.map s (R.system.pre c y.as))
      (R.map_pre c y.as).symm) <| by
    intro y y' q
    obtain ⟨p⟩ := q
    change G.action.move (D.obj s) ((p.map (R.system.pre c).continuous).map
        (R.map s).continuous) ≫ _ =
      _ ≫ Functor.whiskerLeft _ (G.action.move (D.obj r) (p.map (R.map r).continuous))
    rw [R.map_pre_path (hC := hC) c p, G.action.move_precomp, DiskFunctor.SliceCocone.push]
    simp only [Category.assoc, Iso.inv_hom_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _)

end RoundModel

variable (F) in
/-- Functors of as many variables as planes into the values at the planes, with renumbering,
tensor product and unit as the functors of the renumbered, paired and dropped discs. -/
structure PlaneProducts (D : PlaneModel P) (A : Type uA) [Category.{vA} A] [MonoidalCategory A]
    where
  /-- The functor of `n` variables into the value at `n` planes. -/
  mult : ∀ n, (Fin n → A) ⥤ F.obj (D.obj n)
  /-- Renumbering. -/
  relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), DiscTuple.relabel A τ ⋙ mult r ⋙
    (F.map (D.obj r) (D.obj r)).obj ⟨D.hom (DiscConfiguration.relabel τ)⟩ ≅ mult r
  /-- Two discs in the first one take the tensor product. -/
  fuse : ∀ r, mult (r + 2) ⋙
    (F.map (D.obj (r + 2)) (D.obj (r + 1))).obj ⟨D.hom (DiscConfiguration.pair r)⟩ ≅
      DiscTuple.merge A r ⋙ mult (r + 1)
  /-- An empty first disc takes the unit. -/
  unit : ∀ r, mult r ⋙
    (F.map (D.obj r) (D.obj (r + 1))).obj ⟨D.hom (DiscConfiguration.drop r)⟩ ≅
      DiscTuple.addUnit A r ⋙ mult (r + 1)

namespace PlaneProducts

variable {D : PlaneModel P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  (Q : PlaneProducts F D A) (R : RoundModel.{vC, uC, uY} D M) (G : F.PathCocone M E)

/-- The values of a cocone on a round model. -/
abbrev value : R.system.Value A E :=
  fun r => R.legs G r ⋙ (Functor.whiskeringLeft _ _ E).obj (Q.mult r)

/-- The operations of a cocone on a round model. -/
def ops : DiscSystem.Ops (Q.value R G) where
  relabel {r} τ :=
    Functor.isoWhiskerRight (R.cellIso G (DiscConfiguration.relabel τ))
        ((Functor.whiskeringLeft _ _ E).obj (Q.mult r) ⋙
          (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ)) ≪≫
      Functor.isoWhiskerLeft (R.legs G r)
        ((Functor.whiskeringLeft _ _ E).mapIso (Q.relabel τ))
  fuse r :=
    Functor.isoWhiskerRight (R.cellIso G (DiscConfiguration.pair r))
        ((Functor.whiskeringLeft _ _ E).obj (Q.mult (r + 2))) ≪≫
      Functor.isoWhiskerLeft (R.legs G (r + 1))
        ((Functor.whiskeringLeft _ _ E).mapIso (Q.fuse r))
  unit r :=
    Functor.isoWhiskerRight (R.cellIso G (DiscConfiguration.drop r))
        ((Functor.whiskeringLeft _ _ E).obj (Q.mult r)) ≪≫
      Functor.isoWhiskerLeft (R.legs G (r + 1))
        ((Functor.whiskeringLeft _ _ E).mapIso (Q.unit r))

/-- The values inside `n` planes. -/
abbrev selfValue (n : ℕ) : (DiscSystem.conf n).Value A (F.obj (D.obj n)) :=
  Q.value (RoundModel.self D n) (F.tautCocone (D.obj n))

/-- The operations inside `n` planes. -/
abbrev selfOps (n : ℕ) : DiscSystem.Ops (Q.selfValue n) :=
  Q.ops (RoundModel.self D n) (F.tautCocone (D.obj n))

/-- The laws of a cocone, for the values inside every number of planes. -/
def Laws [BraidedCategory A] [BalancedBraided A] : Prop :=
  ∀ n, (Q.selfOps n).Laws

/-- The values inside one family, as those inside the planes followed by its leg. -/
def orbitIso {n : ℕ} (y : R.system.Y n) (r : ℕ) :
    Q.selfValue n r ⋙ (Functor.whiskeringRight _ _ _).obj (G.cocone.leg (D.obj n) (R.map n y)) ≅
      FundamentalGroupoid.map ((R.system.orbitMap y).toMap r) ⋙ Q.value R G r :=
  NatIso.ofComponents
    (fun c => ((Functor.whiskeringLeft _ _ E).obj (Q.mult r)).mapIso
      (G.cocone.cell (D.hom c.as) (R.map n y) (R.map r (R.system.pre c.as y))
        (R.map_pre c.as y).symm).symm) <| by
    intro c c' q
    obtain ⟨p⟩ := q
    refine NatTrans.ext (funext fun X => ?_)
    change (G.cocone.leg _ _).map (((F.map _ _).map
        (Path.Homotopic.Quotient.mk (p.map D.hom.continuous))).app _) ≫
        (G.cocone.cell _ _ _ _).inv.app _ =
      (G.cocone.cell _ _ _ _).inv.app _ ≫ (G.action.move (D.obj r)
        ((p.map ((R.system.orbitMap y).toMap r).continuous).map (R.map r).continuous)).app _
    rw [show (p.map ((R.system.orbitMap y).toMap r).continuous).map (R.map r).continuous =
      pathPostcomp hC (p.map D.hom.continuous) (R.map n y) (R.map_pre c.as y).symm
        (R.map_pre c'.as y).symm from Path.ext (funext fun t => R.map_pre (p t) y)]
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (NatTrans.congr_app (G.action.move_postcomp (p.map D.hom.continuous) (R.map n y)
        (R.map_pre c.as y).symm (R.map_pre c'.as y).symm) _).symm)
    exact (((G.cocone.cell (D.hom c.as) (R.map n y) (R.map r (R.system.pre c.as y))
      (R.map_pre c.as y).symm).app ((Q.mult r).obj X)).inv_hom_id_assoc _).symm

/-- The values inside one family compare with those inside the planes. -/
def orbitComparison {n : ℕ} (y : R.system.Y n) :
    DiscSystem.Comparison (Q.selfOps n) (Q.ops R G) (R.system.orbitMap y)
      (G.cocone.leg (D.obj n) (R.map n y)) where
  app := Q.orbitIso R G y
  relabel_comm {r} τ c X := by
    have h := G.cell_comp_map (D.hom (DiscConfiguration.relabel τ)) (D.hom c)
      (D.hom (compConfig (DiscConfiguration.relabel τ) c)) (D.hom_comp _ c) (R.map_pre c y).symm
      (R.map_pre _ _).symm (R.map_pre (compConfig (DiscConfiguration.relabel τ) c) y).symm
      (congrArg (R.map r) (R.system.pre_pre _ c y).symm) _ ((Q.relabel τ).hom.app X)
    exact h
  fuse_comm {r} c X := by
    have h := G.cell_comp_map (D.hom (DiscConfiguration.pair r)) (D.hom c)
      (D.hom (compConfig (DiscConfiguration.pair r) c)) (D.hom_comp _ c) (R.map_pre c y).symm
      (R.map_pre _ _).symm (R.map_pre (compConfig (DiscConfiguration.pair r) c) y).symm
      (congrArg (R.map (r + 2)) (R.system.pre_pre _ c y).symm) _ ((Q.fuse r).hom.app X)
    exact h
  unit_comm {r} c X := by
    have h := G.cell_comp_map (D.hom (DiscConfiguration.drop r)) (D.hom c)
      (D.hom (compConfig (DiscConfiguration.drop r) c)) (D.hom_comp _ c) (R.map_pre c y).symm
      (R.map_pre _ _).symm (R.map_pre (compConfig (DiscConfiguration.drop r) c) y).symm
      (congrArg (R.map r) (R.system.pre_pre _ c y).symm) _ ((Q.unit r).hom.app X)
    exact h

/-- The laws inside planes give the laws on every round model. -/
theorem laws_ops [BraidedCategory A] [BalancedBraided A] (hQ : Q.Laws) : (Q.ops R G).Laws :=
  DiscSystem.Ops.laws_of_forall_exists fun n y =>
    ⟨fun r => (R.system.orbitMap y).toMap r '' Set.univ,
      ⟨DiscConfiguration.relabel 1, trivial, R.system.pre_one y⟩,
      (Q.orbitComparison R G y).lawsOn_image (hQ n)⟩

end PlaneProducts

end FactorizationHomology.Bridge

end
