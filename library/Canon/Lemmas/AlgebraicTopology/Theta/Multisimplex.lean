import Canon.AlgebraicTopology.SimplicialSpace.RezkTheta
import Canon.AlgebraicTopology.Theta.Morphism
import Canon.Lemmas.HigherCat.StrictlyGlobular

/-!
# Multisimplices and cells in `Θ_n`

The functor from multisimplices to Joyal's category `Θ_n` does not see the directions after one in
which a multisimplex is constant.  So a presheaf of spaces on `Θ_n` restricts to a strictly globular
n-uple simplicial space.  The functor sends the `k`-cube to the `k`-cell, and its two sides in the
last direction to the source and the target of the cell.

## Main results

* `CategoryTheory.Theta.fromMultisimplex_map_eq`
* `CategoryTheory.Theta.cellIso`: the cube and the cell.
-/

universe u

open CategoryTheory Opposite Simplicial HigherCat

namespace CategoryTheory.Theta

/-- A constant operator kills every edge of a simplex. -/
theorem intervalModBoundaryMap_const {l m : SimplexCategory} (c : Fin (m.len + 1))
    (x : Option {g : m ⟶ ⦋1⦌ // Function.Surjective g.toOrderHom}) :
    SimplexCategory.intervalModBoundaryMap (l.const m c) x = none := by
  rcases x with _ | ⟨g, hg⟩
  · rfl
  · refine (Option.bind_some _ _).trans (dif_neg fun h => ?_)
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    have : (0 : Fin 2) = 1 := ha.symm.trans hb
    exact absurd this (by decide)

/-- The image of a morphism of multi-indices in `Θ_n` does not depend on the directions after one in
which the morphism is constant. -/
theorem fromMultisimplex_map_eq : ∀ (N : ℕ) {l k : Fin N → SimplexCategory} {f g : l ⟶ k},
    NUpleSimplicialSpace.CellRel f g → (fromMultisimplex N).map f = (fromMultisimplex N).map g := by
  intro N
  induction N with
  | zero => intro l k f g ⟨i, _⟩; exact i.elim0
  | succ N ih =>
    rintro l k f g ⟨i, hi, c, hc⟩
    refine Quiver.Hom.unop_inj (Wreath.Hom.ext' (congrArg Quiver.Hom.op (hi 0 (Fin.zero_le i)))
      fun a b h h' => ?_)
    induction i using Fin.cases with
    | zero =>
      refine absurd (Eq.symm ?_) b.2
      refine Eq.trans ?_ h
      exact (intervalModBoundaryMap_const c a.1).symm.trans
        (congrArg (fun t => SimplexCategory.intervalModBoundaryMap t a.1) hc.symm)
    | succ i =>
      exact congrArg Quiver.Hom.unop (ih (f := fun j => f j.succ) (g := fun j => g j.succ)
        ⟨i, fun j hj => hi j.succ (Fin.succ_le_succ_iff.2 hj), c, hc⟩)

/-- The point `[0]` has no edges. -/
theorem isEmpty_edges_zero :
    IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase :=
  ⟨fun ⟨x, hx⟩ => by
    rcases x with _ | ⟨g, hg⟩
    exacts [hx rfl, absurd (Fintype.card_le_of_surjective _ hg) (by
      simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
        Nat.not_ofNat_le_one, not_false_eq_true])]⟩

/-- Two maps in `Θ_{n+1}` out of an object over `[0]` are equal when their bases are. -/
theorem hom_ext_of_base {n : ℕ} {X : Wreath SimplexCategory.intervalModBoundary (thetaOp n)}
    (hX : X.base = op ⦋0⦌) {Y : Theta (n + 1)} {f g : op X ⟶ Y}
    (h : (toWreathHom f).base = (toWreathHom g).base) : f = g := by
  obtain ⟨b, l⟩ := X
  obtain rfl : b = op ⦋0⦌ := hX
  exact Quiver.Hom.unop_inj (Wreath.Hom.ext' h fun _ j => (isEmpty_edges_zero.false j).elim)

/-- The multi-index of the `(k + 1)`-cube has `⦋1⦌` in front of that of the `k`-cube. -/
theorem cellIndex_succ (N k : ℕ) :
    cellIndex (N + 1) (k + 1) = (consFunctor N).obj (⦋1⦌, cellIndex N k) := by
  funext j
  induction j using Fin.cases with
  | zero => exact if_pos (Nat.succ_pos k)
  | succ j => exact if_congr Nat.succ_lt_succ_iff rfl rfl

/-- The image of the `k`-cube in `Θ_N` is the `k`-cell. -/
def cellIso (N k : ℕ) (h : k ≤ N) : (fromMultisimplex N).obj (cellIndex N k) ≅ cell N k h :=
  match N, k, h with
  | 0, _, _ => Iso.refl _
  | _ + 1, 0, _ =>
    { hom := Quiver.Hom.op ⟨𝟙 (op ⦋0⦌), fun i => (isEmpty_edges_zero.false i).elim⟩
      inv := Quiver.Hom.op ⟨𝟙 (op ⦋0⦌), fun i => (isEmpty_edges_zero.false i).elim⟩
      hom_inv_id := hom_ext_of_base rfl (Category.comp_id _)
      inv_hom_id := hom_ext_of_base rfl (Category.comp_id _) }
  | N + 1, k + 1, h => (fromMultisimplex (N + 1)).mapIso (eqToIso (cellIndex_succ N k)) ≪≫
      (suspend N).mapIso (cellIso N k (Nat.le_of_succ_le_succ h))

/-- A component of the morphism given by an equality of multi-indices keeps the vertices. -/
theorem eqToHom_apply_val {n : ℕ} {a b : Fin n → SimplexCategory} (h : a = b) (j : Fin n)
    (t : Fin ((a j).len + 1)) : (((eqToHom h : a ⟶ b) j).toOrderHom t : ℕ) = t := by
  subst h
  rfl

/-- The side of a cube in a direction after the first is a side of the smaller cube. -/
theorem sideIndex_succ (N k : ℕ) (ε : Fin 2) :
    CubeBoundary.sideIndex (k + 1) ε ≫ eqToHom (cellIndex_succ N (k + 1)) =
      eqToHom (cellIndex_succ N k) ≫
        (consFunctor N).map ((𝟙 ⦋1⦌, CubeBoundary.sideIndex k ε) : (_, _) ⟶ (⦋1⦌, _)) := by
  funext j
  ext t
  refine (eqToHom_apply_val _ j _).trans ?_
  induction j using Fin.cases with
  | zero =>
    refine (if_neg (t := (ε : ℕ)) (Nat.succ_ne_zero k).symm).trans ?_
    exact (eqToHom_apply_val (cellIndex_succ N k) 0 t).symm
  | succ j =>
    have e := eqToHom_apply_val (cellIndex_succ N k) j.succ t
    change (if (j.succ : ℕ) = k + 1 then (ε : ℕ) else (t : ℕ)) = if (j : ℕ) = k then (ε : ℕ) else _
    refine if_congr ?_ rfl e.symm
    simp

/-- The sides of the cube in the last direction are the source (`b = false`) and the target
(`b = true`) of the cell. -/
theorem map_sideIndex_cellIso (b : Bool) : ∀ (N k : ℕ) (h : k + 1 ≤ N),
    (fromMultisimplex N).map (CubeBoundary.sideIndex k (cond b 1 0)) ≫ (cellIso N (k + 1) h).hom =
      (cellIso N k (Nat.le_of_succ_le h)).hom ≫ cellFace N k h b := by
  intro N
  induction N with
  | zero => intro k h; exact absurd h (Nat.not_succ_le_zero k)
  | succ N ih =>
    intro k h
    cases k with
    | zero =>
      refine hom_ext_of_base rfl (Quiver.Hom.unop_inj ?_)
      ext t
      refine (eqToHom_apply_val (cellIndex_succ N 0) 0 _).trans ?_
      cases b <;> rfl
    | succ k =>
      let u := (suspend N).map (cellIso N (k + 1) (Nat.le_of_succ_le_succ h)).hom
      let v := (fromMultisimplex (N + 1)).map (eqToHom (cellIndex_succ N k))
      refine (Category.assoc _ _ u).symm.trans ?_
      refine (congrArg (· ≫ u) (((fromMultisimplex (N + 1)).map_comp _ _).symm.trans
        ((congrArg (fromMultisimplex (N + 1)).map (sideIndex_succ N k _)).trans
          ((fromMultisimplex (N + 1)).map_comp _ _)))).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (v ≫ ·) (((suspend N).map_comp _ _).symm.trans
        ((congrArg (suspend N).map (ih k (Nat.le_of_succ_le_succ h))).trans
          ((suspend N).map_comp _ _)))

end CategoryTheory.Theta
