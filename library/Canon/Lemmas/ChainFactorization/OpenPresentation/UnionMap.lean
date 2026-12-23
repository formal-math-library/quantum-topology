/-
The comparison maps of an extended category at disjoint unions of boundary objects.
-/
import Canon.Lemmas.ChainFactorization.CellularUnion.Identifications
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration
import Canon.Lemmas.ChainFactorization.OpenPresentation.ChainValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.RelabellingValue
import Canon.Lemmas.ChainFactorization.OpenPresentation.UnionValue

/-!
# Comparison maps at unions

The intervals of a disjoint union are those of the parts, one after the other, so the comparison
maps of an extended category pair the values at the parts into the value at the union, naturally
in the chains of cells, associatively and symmetrically.

## Main definitions

* `ChainFactorization.unionMap`: the comparison map at a union.

## Main results

* `unionMap_assoc`, `unionMap_swap`, `d_unionMap`, `unionMap_valueChains`.
-/

universe w u v

open scoped TensorProduct

noncomputable section

namespace ChainFactorization

/-- There is one interval for every open boundary. -/
theorem length_openIntervals {L : Type u} (α : OpenClosedBoundary L) :
    (openIntervals α).length = α.numOpen := by
  simp [openIntervals]

/-- A union has the intervals of both parts. -/
theorem numOpen_union {L : Type u} (α β : OpenClosedBoundary L) :
    (α.union β).numOpen = α.numOpen + β.numOpen :=
  rfl

/-- Rebracketing keeps every position. -/
theorem val_assoc_intervalPerm {L : Type u} (α β γ : OpenClosedBoundary L)
    (i : Fin (openIntervals ((α.union β).union γ)).length) :
    ((BoundaryIso.assoc α β γ).intervalPerm.equiv i : ℕ) = i :=
  rfl

/-- The exchange puts the intervals of the second part first. -/
theorem val_swap_intervalPerm {L : Type u} (α β : OpenClosedBoundary L)
    (i : Fin (openIntervals (α.union β)).length) :
    ((BoundaryIso.swap α β).intervalPerm.equiv i : ℕ) =
      if (i : ℕ) < α.numOpen then β.numOpen + i else i - α.numOpen :=
  (BoundaryIso.val_intervalPerm _ i).trans (BoundaryIso.swap_intervals_val _)

variable {K : Type w} [CommRing K] {L : Type u} {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K L dim) {α β γ α' β' : OpenClosedBoundary L}

variable (α β) in
/-- The comparison map at a union of boundary objects. -/
def unionMap : Φ.obj (openIntervals α) ⊗[K] Φ.obj (openIntervals β) →ₗ[K]
    Φ.obj (openIntervals (α.union β)) :=
  Φ.perm (IntervalPerm.ofEq (openIntervals_union α β).symm) ∘ₗ
    Φ.comparison (openIntervals α) (openIntervals β)

/-- The comparison map at a union on a product. -/
theorem unionMap_tmul (x : Φ.obj (openIntervals α)) (y : Φ.obj (openIntervals β)) :
    unionMap Φ α β (x ⊗ₜ y) = Φ.perm (IntervalPerm.ofEq (openIntervals_union α β).symm)
      (Φ.comparison (openIntervals α) (openIntervals β) (x ⊗ₜ y)) :=
  rfl

/-- Degrees add. -/
theorem unionMap_mem {p q : ℤ} {x : Φ.obj (openIntervals α)} {y : Φ.obj (openIntervals β)}
    (hx : x ∈ Φ.deg _ p) (hy : y ∈ Φ.deg _ q) :
    unionMap Φ α β (x ⊗ₜ y) ∈ Φ.deg _ (p + q) :=
  Φ.perm_mem _ (Φ.comparison_mem hx hy)

/-- The Leibniz rule. -/
theorem d_unionMap {p : ℤ} {x : Φ.obj (openIntervals α)} (y : Φ.obj (openIntervals β))
    (hx : x ∈ Φ.deg _ p) :
    Φ.d _ (unionMap Φ α β (x ⊗ₜ y)) = unionMap Φ α β (Φ.d _ x ⊗ₜ y) +
      p.negOnePow • unionMap Φ α β (x ⊗ₜ Φ.d _ y) := by
  simp only [unionMap_tmul, Φ.d_perm, Φ.d_comparison y hx, map_add, LinearMap.map_smul_of_tower]

/-- A permutation along an equality is a quasi-isomorphism. -/
theorem isHomologyIso_perm_ofEq {a b : List (L × L)} (h : a = b) :
    IsHomologyIso (Φ.d a) (Φ.d b) (Φ.perm (IntervalPerm.ofEq h)) := by
  subst h
  exact IsHomologyIso.of_bijective (LinearMap.ext fun x => (Φ.d_perm _ x).symm)
    ⟨fun x y e => by simpa only [Φ.perm_ofEq_self] using e,
      fun x => ⟨x, Φ.perm_ofEq_self _ x⟩⟩

/-- The comparison map at a union is a quasi-isomorphism. -/
theorem isHomologyIso_unionMap :
    IsHomologyIso (tensorD Φ.toComplexFamily Φ.toComplexFamily (openIntervals α) (openIntervals β))
      (Φ.d _) (unionMap Φ α β) :=
  (Φ.isHomologyIso_comparison _ _).comp (isHomologyIso_perm_ofEq Φ _)

/-- Both bracketings agree after rebracketing the union. -/
theorem unionMap_assoc (x : Φ.obj (openIntervals α)) (y : Φ.obj (openIntervals β))
    (z : Φ.obj (openIntervals γ)) :
    Φ.perm (BoundaryIso.assoc α β γ).intervalPerm
        (unionMap Φ (α.union β) γ (unionMap Φ α β (x ⊗ₜ y) ⊗ₜ z)) =
      unionMap Φ α (β.union γ) (x ⊗ₜ unionMap Φ β γ (y ⊗ₜ z)) := by
  simp only [unionMap_tmul]
  conv_lhs => arg 2; arg 2; arg 2; arg 3; rw [← Φ.perm_refl _ z]
  conv_rhs => arg 2; arg 2; arg 2; rw [← Φ.perm_refl _ x]
  rw [Φ.comparison_perm, Φ.comparison_perm, ← Φ.comparison_assoc, ← Φ.perm_trans, ← Φ.perm_trans,
    ← Φ.perm_trans, ← Φ.perm_trans]
  refine congrFun (congrArg DFunLike.coe (congrArg Φ.perm (IntervalPerm.ext_val fun i => ?_))) _
  have hi := i.isLt
  simp only [IntervalPerm.val_trans, IntervalPerm.val_append, IntervalPerm.val_ofEq,
    IntervalPerm.val_refl, val_assoc_intervalPerm, List.length_append, length_openIntervals,
      numOpen_union] at hi ⊢
  (repeat' split_ifs) <;> omega

/-- Exchanging the parts costs the Koszul sign. -/
theorem unionMap_swap {p q : ℤ} {x : Φ.obj (openIntervals α)} {y : Φ.obj (openIntervals β)}
    (hx : x ∈ Φ.deg _ p) (hy : y ∈ Φ.deg _ q) :
    Φ.perm (BoundaryIso.swap α β).intervalPerm (unionMap Φ α β (x ⊗ₜ y)) =
      (p * q).negOnePow • unionMap Φ β α (y ⊗ₜ x) := by
  simp only [unionMap_tmul]
  refine Eq.trans ?_ ((congrArg (Φ.perm _) (Φ.comparison_symm hx hy)).trans
    (LinearMap.map_smul_of_tower _ _ _))
  rw [← Φ.perm_trans, ← Φ.perm_trans]
  refine congrFun (congrArg DFunLike.coe (congrArg Φ.perm (IntervalPerm.ext_val fun i => ?_))) _
  have hi := i.isLt
  simp only [IntervalPerm.val_trans, IntervalPerm.val_ofEq, IntervalPerm.val_swap,
    val_swap_intervalPerm, List.length_append, length_openIntervals] at hi ⊢
  by_cases h : (i : ℕ) < α.numOpen <;> simp only [h, if_true, if_false]

/-- The comparison maps are natural in the chains. -/
theorem unionMap_valueChains (hα : α.numClosed = 0) (hβ : β.numClosed = 0) (hα' : α'.numClosed = 0)
    (hβ' : β'.numClosed = 0) (hu : (α.union α').numClosed = 0) (hu' : (β.union β').numClosed = 0)
    {p q : ℤ} (c : SurfaceChains K dim α β) {c' : SurfaceChains K dim α' β'}
    (hc' : c' ∈ chainsOfDegree K dim α' β' q) {x : Φ.obj (openIntervals α)}
    (hx : x ∈ Φ.deg _ p) (y : Φ.obj (openIntervals α')) :
    unionMap Φ β β' (valueChains Φ hα hβ c x ⊗ₜ valueChains Φ hα' hβ' c' y) =
      (p * q).negOnePow • valueChains Φ hu hu'
        (CellList.unionChains K dim α β α' β' c c') (unionMap Φ α α' (x ⊗ₜ y)) := by
  have key : ∀ l : CellList α β, l.IsNodal → ∀ r : CellList α' β', r.IsNodal →
      r.degree dim = q → ∀ z : Φ.obj (openIntervals α'),
      unionMap Φ β β' (l.value (discValues Φ) x ⊗ₜ r.value (discValues Φ) z) =
        (p * q).negOnePow • (l.disjointUnion r).value (discValues Φ)
          (unionMap Φ α α' (x ⊗ₜ z)) := by
    intro l hl r hr er z
    let := Φ.decomposition (openIntervals α')
    refine DirectSum.Decomposition.inductionOn (Φ.deg _) ?_ (@fun s m => ?_) (fun u v e e' => ?_) z
    · simp
    · simp only [unionMap_tmul]
      rw [CellList.IsNodal.value_disjointUnion Φ hl hr hα hβ hα' hβ' hx m.2, er, smul_smul,
        Int.units_mul_self, one_smul]
    · simp only [map_add, TensorProduct.tmul_add, smul_add, e, e']
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
  refine sub_eq_zero.1 ((Submodule.mem_bot K).1 (mem_of_mem_chainsOfDegree
    (unionMap Φ β β' ∘ₗ TensorProduct.mk K _ _ (valueChains Φ hα hβ c x) ∘ₗ
        (valueChains Φ hα' hβ').flip y -
      (((p * q).negOnePow : ℤ) : K) • ((valueChains Φ hu hu').flip (unionMap Φ α α' (x ⊗ₜ y)) ∘ₗ
        CellList.unionChains K dim α β α' β' c))
    ⊥ (fun r hr er => (Submodule.mem_bot K).2 (sub_eq_zero.2 ?_)) hc'))
  refine DFunLike.congr_fun
    (f := unionMap Φ β β' ∘ₗ (TensorProduct.mk K _ _).flip
      (valueChains Φ hα' hβ' (chainClass K dim r) y) ∘ₗ (valueChains Φ hα hβ).flip x)
    (g := (((p * q).negOnePow : ℤ) : K) • ((valueChains Φ hu hu').flip
      (unionMap Φ α α' (x ⊗ₜ y)) ∘ₗ
        (CellList.unionChains K dim α β α' β').flip (chainClass K dim r)))
    (surfaceChains_ext fun l hl => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    TensorProduct.mk_apply]
  rw [CellList.unionChains_chainClass, valueChains_chainClass Φ hα hβ hl,
    valueChains_chainClass Φ hα' hβ' hr, valueChains_chainClass Φ hu hu' (hl.disjointUnion hr),
    key l hl r hr er y, Units.smul_def, Int.cast_smul_eq_zsmul]

end ChainFactorization

end
