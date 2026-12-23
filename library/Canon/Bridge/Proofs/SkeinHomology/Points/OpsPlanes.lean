/-
Renumbering, splitting and forgetting discs, in copies of the plane.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.PrecompPlanes
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Fork

/-!
# The three operations in copies of the plane

For the configurations which renumber the discs, split the first disc or leave it empty, the points
of the configuration in copies of the plane are naturally isomorphic to points at the centres:
a whole disc keeps its point, two halves fuse, and an empty disc holds the unit colour.

## Main definitions

* `RibbonGraphB.relabelPlanes`: the discs renumbered.
* `RibbonGraphB.fusePlanes`: two discs in the first one.
* `RibbonGraphB.unitPlanes`: an empty first disc.

## Main statements

* `RibbonGraphB.arrow_mk_relabelPlanes_hom_app`, `arrow_mk_fusePlanes_hom_app_zero`,
  `arrow_mk_fusePlanes_hom_app_succ`, `arrow_mk_unitPlanes_hom_app_zero`,
  `arrow_mk_unitPlanes_hom_app_succ`: their components.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

section Arrows

variable {D : Type*} [Category D] {A B Z : D}

/-- An equality of objects is an identity as an arrow. -/
theorem arrow_mk_eqToHom_id (h : A = B) : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 B) := by
  subst h
  rfl

/-- An equality of objects in front does not change an arrow. -/
theorem arrow_mk_eqToHom_left (h : A = B) (f : B ⟶ Z) :
    Arrow.mk (eqToHom h ≫ f) = Arrow.mk f := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

end Arrows

/-- The empty family of planes. -/
theorem pairwiseDisjoint_noPlane :
    PlaneEmbedding.PairwiseDisjoint (Fin.elim0 : Fin 0 → PlaneEmbedding (ℝ × ℝ)) :=
  fun i => i.elim0

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {s r : ℕ}

/-- A copy that holds one whole disc has its point at the centre. -/
theorem configPointsIn_comp_eval_eq (c : Canon.DiscConfiguration s r) {j : Fin r} {i : Fin s}
    (hfib : ∀ i', c.target i' = j ↔ i' = i) (ha : c.centre i = 0) (hw : c.scale i = 1) :
    configPointsIn c k θ hθ ⋙ Pi.eval _ j = Pi.eval _ i ⋙ SkeinCat.pointCoupon k θ hθ :=
  congrArg (Functor.pi (fun _ : Fin s => SkeinCat.pointCoupon k θ hθ) ⋙ ·)
    (configPlanesIn_comp_eval_eq k θ c hfib ha hw)

/-! ### Renumbering -/

/-- Renumbered whole discs have renumbered points. -/
theorem configPointsIn_relabel (τ : Equiv.Perm (Fin r)) :
    configPointsIn (Canon.DiscConfiguration.relabel τ) k θ hθ =
      Canon.DiscTuple.relabel C τ⁻¹ ⋙ Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ :=
  Functor.pi_ext _ _ fun j =>
    (configPointsIn_comp_eval_eq k θ hθ (Canon.DiscConfiguration.relabel τ) (j := j) (i := τ⁻¹ j)
      (fun _ => (Equiv.eq_symm_apply τ).symm) rfl rfl :)

/-- **The points of renumbered discs.** -/
def relabelPlanes (τ : Equiv.Perm (Fin r)) :
    configPointsIn (Canon.DiscConfiguration.relabel τ) k θ hθ ≅
      Canon.DiscTuple.relabel C τ⁻¹ ⋙ Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ :=
  eqToIso (configPointsIn_relabel k θ hθ τ)

/-- Renumbering moves no point. -/
theorem arrow_mk_relabelPlanes_hom_app (τ : Equiv.Perm (Fin r)) (X : Fin r → C) :
    Arrow.mk ((relabelPlanes k θ hθ τ).hom.app X) =
      Arrow.mk (𝟙 ((Functor.pi fun _ : Fin r => SkeinCat.pointCoupon k θ hθ).obj
        ((Canon.DiscTuple.relabel C τ⁻¹).obj X))) := by
  rw [relabelPlanes, eqToIso.hom, eqToHom_app]
  exact arrow_mk_eqToHom_id _

/-! ### Two discs in the first one -/

/-- The two discs in the first one are the planes of a pair. -/
theorem configPointsIn_pair_comp_eval (r : ℕ) :
    configPointsIn (Canon.DiscConfiguration.pair r) k θ hθ ⋙ Pi.eval _ 0 =
      Pi.comap (fun _ => C) ![0, 1] ⋙
        SkeinCat.pointsOf k θ hθ pairwiseDisjoint_pairPlane fun _ => le_top :=
  congrArg (Functor.pi (fun _ : Fin (r + 2) => SkeinCat.pointCoupon k θ hθ) ⋙ ·)
    (configPlanesIn_pair_comp_eval k θ r)

/-- The other discs are whole. -/
theorem configPointsIn_pair_comp_eval_succ (r : ℕ) (q : Fin r) :
    configPointsIn (Canon.DiscConfiguration.pair r) k θ hθ ⋙ Pi.eval _ q.succ =
      (Canon.DiscTuple.merge C r ⋙ Functor.pi fun _ => SkeinCat.pointCoupon k θ hθ) ⋙
        Pi.eval _ q.succ :=
  configPointsIn_comp_eval_eq k θ hθ (Canon.DiscConfiguration.pair r) (i := q.succ.succ)
    (fun i => by
      induction i using Fin.cases with
      | zero => simp [Canon.DiscConfiguration.pair, (Fin.succ_ne_zero _).symm]
      | succ i => simp [Canon.DiscConfiguration.pair])
    (by simp [Canon.DiscConfiguration.pair]) (by simp [Canon.DiscConfiguration.pair])

/-- Fusing, copy by copy. -/
def fusePlanesEval (r : ℕ) : ∀ j : Fin (r + 1),
    configPointsIn (Canon.DiscConfiguration.pair r) k θ hθ ⋙ Pi.eval _ j ≅
      (Canon.DiscTuple.merge C r ⋙ Functor.pi fun _ => SkeinCat.pointCoupon k θ hθ) ⋙
        Pi.eval _ j :=
  Fin.cases (eqToIso (configPointsIn_pair_comp_eval k θ hθ r) ≪≫
      Functor.isoWhiskerLeft (Pi.comap (fun _ => C) ![0, 1]) (SkeinCat.forkPlane k θ hθ))
    fun q => eqToIso (configPointsIn_pair_comp_eval_succ k θ hθ r q)

/-- **The points of two discs in the first one fuse.** -/
def fusePlanes (r : ℕ) : configPointsIn (Canon.DiscConfiguration.pair r) k θ hθ ≅
    Canon.DiscTuple.merge C r ⋙ Functor.pi fun _ : Fin (r + 1) => SkeinCat.pointCoupon k θ hθ :=
  NatIso.pi' (fusePlanesEval k θ hθ r)

/-- The first two points fuse. -/
theorem arrow_mk_fusePlanes_hom_app_zero (r : ℕ) (X : Fin (r + 2) → C) :
    Arrow.mk ((fusePlanes k θ hθ r).hom.app X 0) =
      Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app (X ∘ ![0, 1])) := by
  show Arrow.mk ((eqToIso (configPointsIn_pair_comp_eval k θ hθ r)).hom.app X ≫
    (SkeinCat.forkPlane k θ hθ).hom.app (X ∘ ![0, 1])) = _
  rw [eqToIso.hom, eqToHom_app]
  exact arrow_mk_eqToHom_left _ _

/-- The other points stay. -/
theorem arrow_mk_fusePlanes_hom_app_succ (r : ℕ) (X : Fin (r + 2) → C) (q : Fin r) :
    Arrow.mk ((fusePlanes k θ hθ r).hom.app X q.succ) =
      Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (X q.succ.succ))) := by
  show Arrow.mk ((eqToIso (configPointsIn_pair_comp_eval_succ k θ hθ r q)).hom.app X) = _
  rw [eqToIso.hom, eqToHom_app]
  exact arrow_mk_eqToHom_id _

/-! ### An empty first disc -/

/-- No planes give the points of the empty family. -/
theorem comap_comp_pointsOf_empty {n : ℕ} (hn : n = 0) {ψ : Fin n → PlaneEmbedding (ℝ × ℝ)}
    (hψ : PlaneEmbedding.PairwiseDisjoint ψ) (f : Fin n → Fin s) :
    Pi.comap (fun _ => C) f ⋙ SkeinCat.pointsOf k θ hθ hψ (U := ⊤) (fun _ => le_top) =
      Pi.comap (fun _ => C) Fin.elim0 ⋙
        SkeinCat.pointsOf k θ hθ pairwiseDisjoint_noPlane (U := ⊤) fun _ => le_top := by
  subst hn
  obtain rfl : ψ = Fin.elim0 := funext fun i => i.elim0
  obtain rfl : f = Fin.elim0 := funext fun i => i.elim0
  rfl

/-- The first copy is empty. -/
theorem configPointsIn_drop_comp_eval (r : ℕ) :
    configPointsIn (Canon.DiscConfiguration.drop r) k θ hθ ⋙ Pi.eval _ 0 =
      Pi.comap (fun _ => C) Fin.elim0 ⋙
        SkeinCat.pointsOf k θ hθ pairwiseDisjoint_noPlane (U := ⊤) fun _ => le_top :=
  comap_comp_pointsOf_empty k θ hθ
    (Fintype.card_eq_zero_iff.2 ⟨fun i => Fin.succ_ne_zero _ i.2⟩)
    (SkeinCat.pairwiseDisjoint_fibre _ (disjoint_configPlane _) 0) _

/-- The other discs are whole. -/
theorem configPointsIn_drop_comp_eval_succ (r : ℕ) (q : Fin r) :
    configPointsIn (Canon.DiscConfiguration.drop r) k θ hθ ⋙ Pi.eval _ q.succ =
      (Canon.DiscTuple.addUnit C r ⋙ Functor.pi fun _ => SkeinCat.pointCoupon k θ hθ) ⋙
        Pi.eval _ q.succ :=
  configPointsIn_comp_eval_eq k θ hθ (Canon.DiscConfiguration.drop r) (i := q)
    (fun _ => Fin.succ_inj) rfl rfl

/-- The point of the unit colour. -/
theorem comap_comp_const_unit (r : ℕ) :
    Pi.comap (fun _ => C) (Fin.elim0 : Fin 0 → Fin r) ⋙
        (Functor.const (Fin 0 → C)).obj ((SkeinCat.pointCoupon k θ hθ).obj (𝟙_ C)) =
      (Canon.DiscTuple.addUnit C r ⋙ Functor.pi fun _ => SkeinCat.pointCoupon k θ hθ) ⋙
        Pi.eval _ 0 :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((SkeinCat.pointCoupon k θ hθ).map_id (𝟙_ C)).symm

/-- Adding the unit, copy by copy. -/
def unitPlanesEval (r : ℕ) : ∀ j : Fin (r + 1),
    configPointsIn (Canon.DiscConfiguration.drop r) k θ hθ ⋙ Pi.eval _ j ≅
      (Canon.DiscTuple.addUnit C r ⋙ Functor.pi fun _ => SkeinCat.pointCoupon k θ hθ) ⋙
        Pi.eval _ j :=
  Fin.cases (eqToIso (configPointsIn_drop_comp_eval k θ hθ r) ≪≫
      Functor.isoWhiskerLeft (Pi.comap (fun _ => C) Fin.elim0)
        (SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane) ≪≫
      eqToIso (comap_comp_const_unit k θ hθ r))
    fun q => eqToIso (configPointsIn_drop_comp_eval_succ k θ hθ r q)

/-- **An empty first disc holds the unit colour.** -/
def unitPlanes (r : ℕ) : configPointsIn (Canon.DiscConfiguration.drop r) k θ hθ ≅
    Canon.DiscTuple.addUnit C r ⋙ Functor.pi fun _ : Fin (r + 1) => SkeinCat.pointCoupon k θ hθ :=
  NatIso.pi' (unitPlanesEval k θ hθ r)

/-- The first copy gets the point of the unit colour. -/
theorem arrow_mk_unitPlanes_hom_app_zero (r : ℕ) (X : Fin r → C) :
    Arrow.mk ((unitPlanes k θ hθ r).hom.app X 0) =
      Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app (X ∘ Fin.elim0)) := by
  show Arrow.mk ((eqToIso (configPointsIn_drop_comp_eval k θ hθ r)).hom.app X ≫
    (SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app (X ∘ Fin.elim0) ≫
      (eqToIso (comap_comp_const_unit k θ hθ r)).hom.app X) = _
  rw [eqToIso.hom, eqToHom_app, eqToIso.hom, eqToHom_app]
  exact arrow_mk_eqToHom_comp _ _ _

/-- The other points stay. -/
theorem arrow_mk_unitPlanes_hom_app_succ (r : ℕ) (X : Fin r → C) (q : Fin r) :
    Arrow.mk ((unitPlanes k θ hθ r).hom.app X q.succ) =
      Arrow.mk (𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (X q))) := by
  show Arrow.mk ((eqToIso (configPointsIn_drop_comp_eval_succ k θ hθ r q)).hom.app X) = _
  rw [eqToIso.hom, eqToHom_app]
  exact arrow_mk_eqToHom_id _

end RibbonGraphB

end
