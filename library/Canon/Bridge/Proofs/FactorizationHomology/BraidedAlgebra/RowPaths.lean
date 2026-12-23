/-
Paths of planes in a row, and moves along them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elements
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Motions

/-!
# Row paths

A row path is a path of morphisms of planes that is given by a tame family of embeddings in a row.
Row paths are closed under the operations of paths and under composition, and two of them with
the same ends are homotopic, so a morphism moved along either is the same.

## Main definitions

* `FactorizationHomology.Bridge.IsRowPath`: the row paths.

## Main results

* `IsRowPath.pathClass_eq`; `DiskFunctor.Elements.move_congr_class`, `move_comp_move`,
  `lift_cancel`.
-/

universe v u vC uC u₀

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

variable {l m n : ℕ}

/-- An embedding of planes is determined by its morphism. -/
theorem planesEmbedding_eq_of_toHom_eq {f g : PlanesEmbedding m n}
    (h : f.toHom.{u₀} = g.toHom) : f = g := by
  have h1 : ∀ i, f.index i = g.index i ∧ f.map i = g.map i := by
    intro i
    obtain ⟨hi, hφ⟩ := Sigma.mk.inj (Sum.inr.inj (congrArg (fun φ => φ.1 i) h))
    refine ⟨hi, funext fun p => ?_⟩
    exact congrArg (fun φ : Surface.plane.{u₀} false ⟶ Surface.plane.{u₀} false =>
      ModelDisk.toPlane ((Surface.forget false).map φ (ModelDisk.ofPlane p))) (eq_of_heq hφ)
  exact PlanesEmbedding.ext' (funext fun i => (h1 i).1) (funext fun i => (h1 i).2)

/-- A path given by a tame family of embeddings in a row. -/
def IsRowPath {a b : planes.{u₀} m ⟶ planes.{u₀} n} (p : Path a b) : Prop :=
  ∃ H : I → PlanesEmbedding m n, IsTame H ∧ (∀ t, IsAxial (H t)) ∧ ∀ t, p t = (H t).toHom

namespace IsRowPath

variable {a b c : planes.{u₀} m ⟶ planes.{u₀} n} {p : Path a b}

theorem refl {f : PlanesEmbedding m n} (hf : IsAxial f) (h : a = f.toHom) :
    IsRowPath (Path.refl a) :=
  ⟨fun _ => f, isTame_const f, fun _ => hf, fun _ => h⟩

theorem symm (hp : IsRowPath p) : IsRowPath p.symm :=
  let ⟨H, hH, hA, h⟩ := hp
  ⟨fun t => H (σ t), hH.comp_right unitInterval.continuous_symm, fun _ => hA _, fun t => h (σ t)⟩

theorem trans (hp : IsRowPath p) {q : Path b c} (hq : IsRowPath q) : IsRowPath (p.trans q) := by
  obtain ⟨H, hH, hA, h⟩ := hp
  obtain ⟨G, hG, hB, g⟩ := hq
  have e : H 1 = G 0 :=
    planesEmbedding_eq_of_toHom_eq (((h 1).symm.trans p.target).trans (q.source.symm.trans (g 0)))
  refine ⟨transFamily H G, hH.trans hG e, transFamily_prop hA hB, fun t => ?_⟩
  rw [Path.trans_apply]
  unfold transFamily
  split_ifs with ht
  · rw [h, Set.projIcc_of_mem]
  · rw [g, Set.projIcc_of_mem]

/-- The pointwise composite of row paths is one. -/
theorem comp {a' b' : planes.{u₀} l ⟶ planes.{u₀} m} {q : Path a' b'} (hq : IsRowPath q)
    (hp : IsRowPath p) {d e : planes.{u₀} l ⟶ planes.{u₀} n} (r : Path d e)
    (hr : ∀ t, r t = q t ≫ p t) : IsRowPath r :=
  let ⟨H, hH, hA, h⟩ := hp
  let ⟨G, hG, hB, g⟩ := hq
  ⟨fun t => (G t).comp (H t), hG.comp hH, fun t => (hB t).comp (hA t), fun t => by
    rw [hr, g, h]
    exact (PlanesEmbedding.toHom_comp _ _).symm⟩

/-- A row path after an embedding in a row. -/
theorem precomp (hp : IsRowPath p) {f : PlanesEmbedding l m} (hf : IsAxial f)
    {d e : planes.{u₀} l ⟶ planes.{u₀} n} (r : Path d e) (hr : ∀ t, r t = f.toHom ≫ p t) :
    IsRowPath r :=
  (refl hf rfl).comp hp r hr

/-- Row paths into one plane with the same ends are homotopic. -/
theorem pathClass_eq {a b : planes.{u₀} m ⟶ planes.{u₀} 1} {p q : Path a b} (hp : IsRowPath p)
    (hq : IsRowPath q) : pathClass p = pathClass q :=
  let ⟨_, hH, hA, h⟩ := hp
  let ⟨_, hG, hB, g⟩ := hq
  pathClass_eq_of_axial p q hH hG hA hB h g
    (planesEmbedding_eq_of_toHom_eq ((h 0).symm.trans (p.source.trans (q.source.symm.trans (g 0)))))
    (planesEmbedding_eq_of_toHom_eq ((h 1).symm.trans (p.target.trans (q.target.symm.trans (g 1)))))

end IsRowPath

namespace DiskFunctor.Elements

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{v, u} hC P}
  {X Y Z : F.Elements}

/-- Homotopic paths move alike. -/
theorem move_congr_class (m : X ⟶ Y) {g : X.base.1 ⟶ Y.base.1} {γ γ' : Path (Hom.base m) g}
    (h : pathClass γ = pathClass γ') : move m γ = move m γ' :=
  move_congr m ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).1 h)

/-- Moved morphisms compose to the composite moved along the products of the stages. -/
theorem move_comp_move (m : X ⟶ Y) {g : X.base.1 ⟶ Y.base.1} (γ : Path (Hom.base m) g)
    (n : Y ⟶ Z) {k : Y.base.1 ⟶ Z.base.1} (δ : Path (Hom.base n) k)
    {h : X.base.1 ⟶ Z.base.1} (ε : Path (Hom.base (m ≫ n)) h) (hε : ∀ t, ε t = γ t ≫ δ t) :
    move m γ ≫ move n δ = move (m ≫ n) ε := by
  obtain rfl : h = g ≫ k := by
    rw [← ε.target, hε, γ.target, δ.target]
  refine (comp_move _ n δ).trans ((move_ext (move_comp m n γ) _
    (pathPrecomp hC g δ rfl rfl)
      fun _ => rfl).trans ?_)
  refine (move_trans _ _ _).trans (move_congr _ ?_)
  let F₀ : C((X.base.1 ⟶ Y.base.1) × (Y.base.1 ⟶ Z.base.1), X.base.1 ⟶ Z.base.1) :=
    ⟨fun p => p.1 ≫ p.2, hC _ _ _⟩
  have e₁ : (pathPostcomp hC γ (Hom.base n) rfl rfl).trans
      (pathPrecomp hC g δ rfl rfl) =
      (((γ.trans (Path.refl g)).prod ((Path.refl _).trans δ)).map F₀.continuous) := by
    rw [← Path.trans_prod_eq_prod_trans, Path.map_trans]
    rfl
  have e₂ : ε = (γ.prod δ).map F₀.continuous := Path.ext (funext hε)
  refine Eq.mpr (congrArg₂ Path.Homotopic e₁ e₂) ?_
  exact Path.Homotopic.map ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl γ)
    (Path.Homotopy.reflTrans δ)⟩ F₀

instance isIso_fibre_move (m : X ⟶ Y) [IsIso (Hom.fibre m)] {g : X.base.1 ⟶ Y.base.1}
    (γ : Path (Hom.base m) g) : IsIso (Hom.fibre (move m γ)) :=
  IsIso.comp_isIso' (asIso (((F.map X.base Y.base).map (X := ⟨g⟩) (Y := ⟨Hom.base m⟩)
    (Path.Homotopic.Quotient.mk γ.symm)).app X.fibre)).isIso_hom inferInstance

/-- Maps after a morphism with an invertible fibre are determined by it. -/
theorem lift_cancel {D : {D : C // P D}} {u v : F.obj D} (m : X ⟶ ⟨D, u⟩) [IsIso (Hom.fibre m)]
    {a b : u ⟶ v} (h : m ≫ lift a = m ≫ lift b) : a = b := by
  rw [comp_lift, comp_lift] at h
  exact (cancel_epi (Hom.fibre m)).1 (eq_of_heq (Hom.mk.inj h).2)

end DiskFunctor.Elements

end FactorizationHomology.Bridge

end
