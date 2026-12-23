import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIota
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PairingUnion
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Vertices

/-!
# `ι_n` with one component kept, on split diagrams

On a diagram whose part at the replaced sites is disjoint from its part at the kept site, the map
is the part at the kept site times the coefficient of the empty graph in `ι_n` of the rest: a
component without legs at the kept site gives zero.

## Main definitions

* `SkeinStructure.NullType.emptyCoefficient`: the coefficient of the empty graph.

## Main results

* `SkeinStructure.NullType.relativeIota_classOn_union`: the map on a split placed class.
-/

noncomputable section

open Jacobi Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace SkeinStructure.NullType

variable {R : Type} [CommRing R]

variable (R) in
/-- The coefficient of the empty graph in a class of graphs without legs. -/
def emptyCoefficient : LeggedSpace R Empty →ₗ[R] R :=
  liftSpace R (fun n _ => if n = 0 then 1 else 0)
    (fun _ _ _ σ => by rw [Fin.equiv_iff_eq.1 ⟨σ⟩])
    (fun n _ v _ => by simp [show n ≠ 0 from (Fin.pos v).ne'])
    (fun n _ v _ _ _ => by simp [show n ≠ 0 from (Fin.pos v).ne'])

/-- The coefficient of the empty graph on a graph. -/
theorem emptyCoefficient_cls {V : Type} [Fintype V] (G : LeggedGraph V Empty) :
    emptyCoefficient R (LeggedGraph.cls R G) = if Fintype.card V = 0 then 1 else 0 := by
  rw [emptyCoefficient, liftSpace_cls _ _ _ _ G (Fintype.equivFin V)]

/-- A graph without legs beside a placed class counts by the coefficient of the empty graph. -/
theorem classOn_unionCls_eq_smul {S B : Type} [Fintype B] [DecidableEq B] {κ : S → SiteKind}
    (q : Placing S B) (P : LeggedSpace R Empty) (u : LeggedSpace R B) :
    q.classOn R κ ((Space.legged R B).symm
        (mapLegsCls R (Equiv.emptySum Empty B) (unionCls R P u))) =
      emptyCoefficient R P • q.classOn R κ ((Space.legged R B).symm u) := by
  classical
  refine LinearMap.congr_fun (f := q.classOn R κ ∘ₗ (Space.legged R B).symm.toLinearMap ∘ₗ
      mapLegsCls R (Equiv.emptySum Empty B) ∘ₗ (unionCls R).flip u)
    (g := (emptyCoefficient R).smulRight (q.classOn R κ ((Space.legged R B).symm u)))
    (LeggedGraph.hom_ext fun k G => ?_) P
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smulRight_apply,
    LinearEquiv.coe_coe, emptyCoefficient_cls, Fintype.card_fin]
  rcases k with _ | k
  · rw [cls_eq_cls_emptyLegged, if_pos rfl, one_smul, unionCls_comm u, mapLegsCls_trans]
    refine congrArg _ (congrArg _ (Eq.trans ?_ (unionCls_empty u)))
    exact congrArg (fun e => mapLegsCls R e _) (Equiv.ext (by
      rintro (b | l)
      · rfl
      · exact l.elim))
  · rw [if_neg k.succ_ne_zero, zero_smul]
    refine LinearMap.congr_fun (f := q.classOn R κ ∘ₗ (Space.legged R B).symm.toLinearMap ∘ₗ
      mapLegsCls R (Equiv.emptySum Empty B) ∘ₗ unionCls R (LeggedGraph.cls R G)) (g := 0)
      (LeggedGraph.hom_ext fun j Q => ?_) u
    simp only [LinearMap.comp_apply, unionCls_cls, mapLegsCls_cls, LinearMap.zero_apply,
      LinearEquiv.coe_coe]
    refine Placing.classOn_legged_symm_eq_zero _ ⟨fun y => ∃ z, y = Sum.inl z, ⟨_, 0, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩ i
    rcases hG : G.mate (.inl (z, i)) with ⟨w, l⟩ | l
    · refine ⟨_, l, ⟨w, rfl⟩, (map_mate _ _ _).trans
        ((congrArg _ (union_mate_inl G Q (.inl (z, i)))).trans ?_)⟩
      rw [hG]
      rfl
    · exact l.elim

variable [Algebra ℚ R] {m : ℕ} {κ : Fin (m + 1) → SiteKind} (x : Fin (m + 1)) (δ : R) (n : ℕ)
  (hκ : ∀ i, κ i = SiteKind.interval ∨ κ i = SiteKind.circle)

/-- **The map on a split placed class**: the replaced sites see only `u`, the kept site only
`v`. -/
theorem relativeIota_classOn_union {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (p : Placing (Fin (m + 1)) (A ⊕ B)) {a : Fin m → ℕ}
    (w : (Σ i, Fin (a i)) ≃ A) (q : Placing Unit B)
    (hw : ∀ i, (List.ofFn fun l => Sum.inl (w ⟨i, l⟩)) ~r p.legs (x.succAbove i))
    (hq : (κ x).SameLegs ((q.legs ()).map Sum.inr) (p.legs x)) (u : LeggedSpace R A)
    (v : LeggedSpace R B) :
    relativeIota R κ x δ n hκ (p.classOn R κ ((Space.legged R _).symm (unionCls R u v))) =
      emptyCoefficient R (pairCls δ
          (mapLegsCls R w (Canon.FiniteType.LMO.circleForests R n a)) u) •
        q.classOn R (fun _ : Unit => κ x) ((Space.legged R B).symm v) := by
  rw [relativeIota_classOn x δ n hκ p (Equiv.refl _) w q hw hq, mapLegsCls_refl]
  simp only [glueKeep, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [partialPairCls_unionCls, classOn_unionCls_eq_smul]

end SkeinStructure.NullType

end
