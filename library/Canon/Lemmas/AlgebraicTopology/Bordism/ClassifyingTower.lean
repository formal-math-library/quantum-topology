import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.Lemmas.AlgebraicTopology.Bordism.PlaneUnion

/-!
# The tower of bundles of a map to `BO`

A map `V : X → BO` gives a tower of bundles over its homotopy pullbacks along the half-dimensional
planes.  The negative of this tower is the tower of the composite of `V` with the additive inverse.

## Main definitions

* `VirtualBundleTower.ofMap`: the tower of a map to `BO`.

## Main results

* `VirtualBundleTower.exists_homeomorph_neg_ofMap`: the negative of the tower of `V` is the tower of
  the composite of `V` with the additive inverse.
* `VirtualBundleTower.exists_homotopyEquiv_ofMap_id`: the tower of the identity of `BO` is, up to
  homotopy, the tower of all half-dimensional planes.
-/

open Topology unitInterval

universe u

noncomputable section

namespace VirtualBundleTower

open HalfGrassmannian

variable (B : StableBO) {X : Type u} [TopologicalSpace X]

/-- The tower of a map `V : X → BO`: the homotopy pullbacks of `V` along the half-dimensional
planes, with the pullbacks of the tautological bundles. -/
def ofMap (V : C(X, B.space)) : VirtualBundleTower.{u} 0 where
  X m := V.HomotopyPullback (toBO B m)
  V m := ⟨fun y => y.1.2.2.1, by fun_prop⟩
  mem m y := by rw [add_zero]; exact y.1.2.2.2
  f m := ⟨fun y => ⟨(y.1.1, y.1.2.1, stab m y.1.2.2), y.2.1, y.2.2.trans (toBO_stab B _).symm⟩,
    by fun_prop⟩
  compat m y v s t := stabMatrix_mulVec _ v s t

/-- The negative of the tower of `V` is the tower of the composite of `V` with the additive inverse,
over `X` and with the same bundles and maps. -/
theorem exists_homeomorph_neg_ofMap (V : C(X, B.space)) {ν : C(B.space, B.space)}
    (hν : ∀ m P, ν (toBO B m P) = toBO B m (compl m P)) :
    ∃ e : ∀ m, (ofMap B V).neg.X m ≃ₜ (ofMap B (ν.comp V)).X m,
      (∀ m y, (ofMap B (ν.comp V)).V m (e m y) = (ofMap B V).neg.V m y) ∧
      (∀ m y, e (m + 1) ((ofMap B V).neg.f m y) = (ofMap B (ν.comp V)).f m (e m y)) ∧
      ∀ m y, (e m y).1.2.1 = y.1.2.1 := by
  have h₂ (y : B.space) : ν (ν y) = y := by
    obtain ⟨m, P, rfl⟩ := (isSeqUnion_toBO B).exists_eq y
    rw [hν, hν, compl_compl]
  let e (m : ℕ) : V.HomotopyPullback (toBO B m) ≃ₜ (ν.comp V).HomotopyPullback (toBO B m) :=
    { toFun y := ⟨(ν.comp y.1.1, y.1.2.1, compl m y.1.2.2), congrArg ν y.2.1,
        (congrArg ν y.2.2).trans (hν m _)⟩
      invFun z := ⟨(ν.comp z.1.1, z.1.2.1, compl m z.1.2.2), (congrArg ν z.2.1).trans (h₂ _),
        (congrArg ν z.2.2).trans (hν m _)⟩
      left_inv y := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => h₂ _)
        (Prod.ext rfl (compl_compl _)))
      right_inv z := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => h₂ _)
        (Prod.ext rfl (compl_compl _)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e, fun m y => rfl, fun m y => Subtype.ext (Prod.ext rfl (Prod.ext rfl (compl_stab _))),
    fun m y => rfl⟩

/-- The homotopy pullback of an identity along `q` is the source of `q`, up to homotopy. -/
def homotopyEquivPullbackId {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] (q : C(Z, A)) :
    ContinuousMap.HomotopyEquiv Z ((ContinuousMap.id A).HomotopyPullback q) where
  toFun := ⟨fun z => ⟨(ContinuousMap.const _ (q z), q z, z), rfl, rfl⟩, by fun_prop⟩
  invFun := ⟨fun y => y.1.2.2, by fun_prop⟩
  left_inv := .refl _
  right_inv := by
    let g : C(I × (ContinuousMap.id A).HomotopyPullback q, C(I, A)) :=
      ContinuousMap.curry ⟨fun p => p.1.2.1.1 (p.2 ⊔ p.1.1), by fun_prop⟩
    refine ⟨.symm ⟨⟨fun p => ⟨(g p, p.2.1.1 p.1, p.2.1.2.2), ?_, ?_⟩, by fun_prop⟩, fun y => ?_,
      fun y => ?_⟩⟩
    · exact congrArg p.2.1.1 (sup_of_le_right p.1.2.1)
    · exact (congrArg p.2.1.1 (sup_of_le_left p.1.2.2)).trans p.2.2.2
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => congrArg y.1.1 (sup_of_le_left s.2.1))
        (Prod.ext y.2.1 rfl))
    · exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s =>
        (congrArg y.1.1 (sup_of_le_right s.2.2)).trans y.2.2) (Prod.ext y.2.2 rfl))

/-- The tower of the identity of `BO` is, up to homotopy, the tower of all half-dimensional planes
with their tautological bundles. -/
theorem exists_homotopyEquiv_ofMap_id :
    ∃ e : ∀ m, ContinuousMap.HomotopyEquiv (tower.X m) ((ofMap B (.id B.space)).X m),
      (∀ m P, (ofMap B (.id _)).V m (e m P) = tower.V m P) ∧
      ∀ m P, e (m + 1) (tower.f m P) = (ofMap B (.id _)).f m (e m P) :=
  ⟨fun m => homotopyEquivPullbackId (toBO B m), fun _ _ => rfl, fun _ P =>
    Subtype.ext (Prod.ext (congrArg (ContinuousMap.const I) (toBO_stab B P))
      (Prod.ext (toBO_stab B P) rfl))⟩

end VirtualBundleTower
