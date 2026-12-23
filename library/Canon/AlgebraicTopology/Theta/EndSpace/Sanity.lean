import Canon.AlgebraicTopology.Theta.EndSpace
import Canon.Models.NatDeloopingTheta

/-!
# Tests for the space of endomorphisms of an object

The space of `0`-endomorphisms is the space of objects, and the `k`-fold identity is a
`k`-endomorphism. For a presheaf of discrete spaces the `(k+1)`-endomorphisms of `x` are the
`(k+1)`-morphisms from the `k`-fold identity of `x` to itself; for a space, as a constant
presheaf, the `1`-endomorphisms of a point are the pairs of paths to it from a common point.
Values: `ℕ` for the nerve of the monoid of natural numbers, a point for the category with one
morphism between any two objects and for a set, more than a point for the unit interval.
-/

namespace CategoryTheory.Theta.EndSpaceSanity

universe u

open CategoryTheory Opposite Simplicial unitInterval
open Canon.Models.NatDeloopingTheta

variable {n : ℕ}

/-- Two morphisms of `Θ_{m+1}` into the `0`-cell are equal. -/
theorem hom_cell_zero_ext {m : ℕ} {T : Theta (m + 1)}
    (f g : T ⟶ cell (m + 1) 0 (Nat.zero_le (m + 1))) : f = g :=
  have hE : IsEmpty (SimplexCategory.intervalModBoundary.obj (op ⦋0⦌)).obj.Nonbase :=
    ⟨fun ⟨x, hx⟩ => by
      rcases x with _ | ⟨g, hg⟩
      exacts [hx rfl, absurd (Fintype.card_le_of_surjective _ hg) (by
        simp only [Nat.reduceAdd, Fintype.card_fin, zero_add, Fintype.card_unique,
          Nat.not_ofNat_le_one, not_false_eq_true])]⟩
  Quiver.Hom.unop_inj (Wreath.Hom.ext'
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    fun i _ _ _ => (hE.false i).elim)

/-- Each face `c_k → c_{k+1}` is a section of the degeneracy `c_{k+1} → c_k`. -/
theorem cellFace_comp_cellDegeneracy (n k : ℕ) (h : k + 1 ≤ n) (b : Bool) :
    cellFace n k h b ≫ cellDegeneracy n k h = 𝟙 (cell n k (Nat.le_of_succ_le h)) := by
  induction n generalizing k with
  | zero => exact absurd h (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases k with
    | zero => exact hom_cell_zero_ext _ _
    | succ k =>
      change (suspend n).map (cellFace n k (Nat.le_of_succ_le_succ h) b) ≫
        (suspend n).map (cellDegeneracy n k (Nat.le_of_succ_le_succ h)) = _
      rw [← Functor.map_comp, ih k (Nat.le_of_succ_le_succ h), Functor.map_id]
      rfl

/-- Both ends of the `(k+1)`-fold identity of an object `x` are the `k`-fold identity of `x`. -/
theorem map_cellFace_identities (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k + 1 ≤ n)
    (x : objects C) (b : Bool) :
    C.map (cellFace n k h b).op (identities C 0 (k + 1) (Nat.zero_le (k + 1)) h x) =
      identities C 0 k (Nat.zero_le k) (Nat.le_of_succ_le h) x := by
  change (C.map (cellDegeneracies n 0 (k + 1) h (Nat.zero_le (k + 1))).op ≫
    C.map (cellFace n k h b).op) x = _
  rw [cellDegeneracies, dif_neg (Nat.succ_ne_zero k).symm, ← C.map_comp, ← op_comp,
    ← Category.assoc, cellFace_comp_cellDegeneracy, Category.id_comp]
  rfl

/-- The `0`-fold identity of an object `x` is `x`. -/
theorem identities_zero (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    identities C 0 0 (Nat.zero_le 0) (Nat.zero_le n) x = x := by
  change C.map (𝟙 (cell n 0 (Nat.zero_le n))).op x = x
  rw [op_id, C.map_id]
  rfl

/-! ### General properties -/

/-- At level `0` the boundary of the cell is empty, and the space of `0`-endomorphisms of any
object is the space of all objects. -/
theorem endSpace_zero (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (x : objects C) :
    Nonempty (endSpace C 0 (Nat.zero_le n) x ≅ objects C) :=
  ⟨TopCat.isoOfHomeo
    { toFun := fun p => p.1.2.1
      invFun := fun c => ⟨(ContinuousMap.const I PUnit.unit, c, PUnit.unit), rfl, rfl⟩
      left_inv := fun _ => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := Continuous.subtype_mk
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)) _ }⟩

/-- The `k`-fold identity of `x`, with the constant path, is a `k`-endomorphism of `x`. -/
theorem nonempty_endSpace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (k : ℕ) (h : k ≤ n) (x : objects C) :
    Nonempty (endSpace C k h x) :=
  ⟨⟨(ContinuousMap.const I (sourceTarget C k h (identities C 0 k (Nat.zero_le k) h x)),
    identities C 0 k (Nat.zero_le k) h x, PUnit.unit), rfl, rfl⟩⟩

/-- The first of the two objects of a point of the space of boundaries of `1`-cells. -/
def boundaryFst (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (h : 1 ≤ n) :
    C((cellBoundarySpace n 1 h).obj.obj C, objects C) :=
  ⟨fun p => p.1.2.1, continuous_fst.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- The second of the two objects of a point of the space of boundaries of `1`-cells. -/
def boundarySnd (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (h : 1 ≤ n) :
    C((cellBoundarySpace n 1 h).obj.obj C, objects C) :=
  ⟨fun p => p.1.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- A point of the space of boundaries of `1`-cells is determined by its two objects. -/
theorem boundary_ext (C : (Theta n)ᵒᵖ ⥤ TopCat.{u}) (h : 1 ≤ n)
    {p q : (cellBoundarySpace n 1 h).obj.obj C} (h₁ : boundaryFst C h p = boundaryFst C h q)
    (h₂ : boundarySnd C h p = boundarySnd C h q) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => rfl) (Prod.ext h₁ h₂))

/-- The spaces of boundaries of cells of a presheaf of discrete spaces are discrete. -/
theorem discreteTopology_cellBoundarySpace (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (k : ℕ) (h : k ≤ n) :
    DiscreteTopology ((cellBoundarySpace n k h).obj.obj C) := by
  induction k with
  | zero => exact inferInstanceAs (DiscreteTopology PUnit)
  | succ k ih =>
    have h₁ := ih (Nat.le_of_succ_le h)
    have h₂ := discreteTopology_continuousMap
      (D := (cellBoundarySpace n k (Nat.le_of_succ_le h)).obj.obj C)
    have h₃ : DiscreteTopology (((evaluation (Theta n)ᵒᵖ TopCat.{u}).obj
        (op (cell n k (Nat.le_of_succ_le h)))).obj C) :=
      inferInstanceAs (DiscreteTopology (C.obj (op (cell n k (Nat.le_of_succ_le h)))))
    exact inferInstanceAs (DiscreteTopology (ContinuousMap.HomotopyPullback
      ((cellBoundarySpace n k (Nat.le_of_succ_le h)).restrict.app C).hom
      ((cellBoundarySpace n k (Nat.le_of_succ_le h)).restrict.app C).hom))

/-- For a presheaf of discrete spaces, as the nerve of a strict higher category, the
`(k+1)`-endomorphisms of `x` are the `(k+1)`-morphisms from the `k`-fold identity of `x` to
itself. -/
theorem endSpace_succ_of_discrete (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (k : ℕ) (h : k + 1 ≤ n) (x : objects C) :
    Nonempty (endSpace C (k + 1) h x ≅ TopCat.of
      {f : kMorphisms C (k + 1) h //
        source C k h f = identities C 0 k (Nat.zero_le k) (Nat.le_of_succ_le h) x ∧
          target C k h f = identities C 0 k (Nat.zero_le k) (Nat.le_of_succ_le h) x}) := by
  have := discreteTopology_cellBoundarySpace C (k + 1) h
  have key : ∀ (e : endSpace C (k + 1) h x) (t : I),
      e.1.1 t = sourceTarget C (k + 1) h e.1.2.1 := fun e t => (path_const e.1.1 t).trans e.2.1
  have ends : ∀ e : endSpace C (k + 1) h x, sourceTarget C (k + 1) h e.1.2.1 =
      sourceTarget C (k + 1) h (identities C 0 (k + 1) (Nat.zero_le (k + 1)) h x) := fun e =>
    (key e 1).symm.trans e.2.2
  have hs : ∀ f : kMorphisms C (k + 1) h,
      source C k h f = identities C 0 k (Nat.zero_le k) (Nat.le_of_succ_le h) x →
      target C k h f = identities C 0 k (Nat.zero_le k) (Nat.le_of_succ_le h) x →
      sourceTarget C (k + 1) h f =
        sourceTarget C (k + 1) h (identities C 0 (k + 1) (Nat.zero_le (k + 1)) h x) :=
    fun f h₁ h₂ => by
      have e₁ := h₁.trans (map_cellFace_identities C k h x false).symm
      have e₂ := h₂.trans (map_cellFace_identities C k h x true).symm
      exact Subtype.ext (Prod.ext (congrArg (fun y => ContinuousMap.const I
        ((cellBoundarySpace n k (Nat.le_of_succ_le h)).restrict.app C y)) e₁) (Prod.ext e₁ e₂))
  exact ⟨TopCat.isoOfHomeo
    { toFun := fun e => ⟨e.1.2.1,
        (congrArg (fun p : (cellBoundarySpace n (k + 1) h).obj.obj C => p.1.2.1) (ends e)).trans
          (map_cellFace_identities C k h x false),
        (congrArg (fun p : (cellBoundarySpace n (k + 1) h).obj.obj C => p.1.2.2) (ends e)).trans
          (map_cellFace_identities C k h x true)⟩
      invFun := fun f => ⟨(ContinuousMap.const I (sourceTarget C (k + 1) h f.1), f.1,
        PUnit.unit), rfl, hs f.1 f.2.1 f.2.2⟩
      left_inv := fun e => Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (key e t).symm) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        ((ContinuousMap.continuous_const'.comp ((sourceTarget C (k + 1) h).hom.continuous.comp
          continuous_subtype_val)).prodMk (continuous_subtype_val.prodMk continuous_const)) _ }⟩

/-- For a presheaf of discrete spaces, as the nerve of a category, the `1`-endomorphisms of `x`
are the `1`-morphisms with source and target `x`. -/
theorem endSpace_one_of_discrete (C : (Theta n)ᵒᵖ ⥤ TopCat.{u})
    [∀ T, DiscreteTopology (C.obj T)] (h : 1 ≤ n) (x : objects C) :
    Nonempty (endSpace C 1 h x ≅ TopCat.of
      {f : kMorphisms C 1 h // source C 0 h f = x ∧ target C 0 h f = x}) := by
  have e := endSpace_succ_of_discrete C 0 h x
  rwa [identities_zero] at e

/-- A space `X` as a constant presheaf: the `1`-endomorphisms of a point `x` are the pairs of
paths from a common point to `x`, the path-space model of the loop space of `X` at `x`. -/
theorem endSpace_one_const (X : TopCat.{u}) (h : 1 ≤ n) (x : X) :
    Nonempty (endSpace ((Functor.const (Theta n)ᵒᵖ).obj X) 1 h x ≅ TopCat.of
      {p : C(I, X) × C(I, X) // p.1 0 = p.2 0 ∧ p.1 1 = x ∧ p.2 1 = x}) := by
  set C : (Theta n)ᵒᵖ ⥤ TopCat.{u} := (Functor.const (Theta n)ᵒᵖ).obj X
  exact ⟨TopCat.isoOfHomeo
    { toFun := fun e => ⟨((boundaryFst C h).comp e.1.1, (boundarySnd C h).comp e.1.1),
        (congrArg (boundaryFst C h) e.2.1).trans (congrArg (boundarySnd C h) e.2.1).symm,
        congrArg (boundaryFst C h) e.2.2, congrArg (boundarySnd C h) e.2.2⟩
      invFun := fun p => ⟨(⟨fun t => ⟨(ContinuousMap.const I PUnit.unit, p.1.1 t, p.1.2 t),
            rfl, rfl⟩, Continuous.subtype_mk (continuous_const.prodMk
              (p.1.1.continuous.prodMk p.1.2.continuous)) _⟩, p.1.1 0, PUnit.unit),
        boundary_ext C h rfl p.2.1.symm, boundary_ext C h p.2.2.1 p.2.2.2⟩
      left_inv := fun e => Subtype.ext (Prod.ext (ContinuousMap.ext fun t =>
        boundary_ext C h rfl rfl) (Prod.ext (congrArg (boundaryFst C h) e.2.1) rfl))
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk
        (((ContinuousMap.continuous_postcomp (boundaryFst C h)).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk
        ((ContinuousMap.continuous_postcomp (boundarySnd C h)).comp
          (continuous_fst.comp continuous_subtype_val))) _
      continuous_invFun := Continuous.subtype_mk
        ((ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk
          (continuous_const.prodMk
            ((continuous_eval.comp (((continuous_fst.comp continuous_subtype_val).comp
              continuous_fst).prodMk continuous_snd)).prodMk
            (continuous_eval.comp (((continuous_snd.comp continuous_subtype_val).comp
              continuous_fst).prodMk continuous_snd)))) _)).prodMk
        (((continuous_eval_const (0 : I)).comp
          (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)) _ }⟩

/-! ### Examples and values -/

open scoped Canon.Models.NatDeloopingTheta in
/-- The nerve `Bℕ` of the monoid of natural numbers is a univalent Segal sheaf on `Θ₁`, and the
space of `1`-endomorphisms of its object is the discrete space `ℕ`, by the length of the
edge. -/
theorem endSpace_natNerve :
    IsUnivalentSegalSheaf natNerve ∧
      Nonempty (endSpace natNerve 1 le_rfl natBase ≅ TopCat.of ℕ) := by
  refine ⟨natNerve_isUnivalentSegalSheaf, ?_⟩
  obtain ⟨e⟩ := endSpace_one_of_discrete natNerve le_rfl natBase
  exact ⟨e ≪≫ TopCat.isoOfHomeo
    { toFun := fun f => ((show NatSimplex (Fin 2) from f.1).1 0 1).toNat
      invFun := fun m => ⟨natEdge m, objects_subsingleton.elim _ _, objects_subsingleton.elim _ _⟩
      left_inv := fun f => Subtype.ext (natNerve_ext fun i j => by
        change (((show NatSimplex (Fin 2) from f.1).1 0 1).toNat : ℤ) * ((j.val : ℤ) - i.val) =
          (show NatSimplex (Fin 2) from f.1).1 i j
        rw [Int.toNat_of_nonneg ((show NatSimplex (Fin 2) from f.1).2.2 0 1 (by decide))]
        exact (show NatSimplex (Fin 2) from f.1).fin_two i j)
      right_inv := fun m => by simp [natEdge]
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }⟩

/-- In the nerve of the category with objects `B` and exactly one morphism between any two
objects, the only `1`-endomorphism of an object is its identity. -/
theorem endSpace_colourNerve (B : Type) (a : B) :
    Nonempty (endSpace (colourNerve B) 1 le_rfl (fun _ => a) ≅ TopCat.of PUnit.{1}) := by
  have : ∀ T, DiscreteTopology ((colourNerve B).obj T) := fun _ =>
    inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _))
  obtain ⟨e⟩ := endSpace_one_of_discrete (colourNerve B) le_rfl (fun _ => a)
  exact ⟨e ≪≫ TopCat.isoOfHomeo
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨(fun _ => a : Fin 2 → B), rfl, rfl⟩
      left_inv := fun f => Subtype.ext (funext fun (i : Fin 2) => by
        fin_cases i
        · exact (congrFun f.2.1 (0 : Fin 1)).symm
        · exact (congrFun f.2.2 (0 : Fin 1)).symm)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_of_discreteTopology }⟩

/-- In a set viewed as a higher category with identity morphisms only (a constant presheaf at
a discrete space), the only `(k+1)`-endomorphism of a point is its identity. -/
theorem endSpace_succ_const_of_discrete (D : Type u) [TopologicalSpace D] [DiscreteTopology D]
    (k : ℕ) (h : k + 1 ≤ n) (x : D) :
    Nonempty (endSpace ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of D)) (k + 1) h x ≅
      TopCat.of PUnit.{u + 1}) := by
  have : ∀ T, DiscreteTopology (((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of D)).obj T) :=
    fun _ => inferInstanceAs (DiscreteTopology D)
  obtain ⟨e⟩ := endSpace_succ_of_discrete ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of D)) k h x
  exact ⟨e ≪≫ TopCat.isoOfHomeo
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨x, rfl, rfl⟩
      left_inv := fun f => Subtype.ext f.2.1.symm
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }⟩

/-- In the unit interval viewed as a constant presheaf, the point `0` has more than one
`1`-endomorphism: besides the identity, the point `1` with the straight paths to `0`. -/
theorem not_subsingleton_endSpace_interval :
    ¬ Subsingleton (endSpace ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of I)) 1 le_rfl (0 : I)) := by
  obtain ⟨e'⟩ := endSpace_one_const (n := 1) (TopCat.of I) le_rfl (0 : I)
  have e := TopCat.homeoOfIso e'
  intro hs
  have key := congrArg (fun p : {p : C(I, I) × C(I, I) // p.1 0 = p.2 0 ∧ p.1 1 = 0 ∧ p.2 1 = 0} =>
      p.1.1 0) (e.symm.injective (hs.elim
    (e.symm ⟨(ContinuousMap.const I 0, ContinuousMap.const I 0), rfl, rfl, rfl⟩)
    (e.symm ⟨(⟨σ, continuous_symm⟩, ⟨σ, continuous_symm⟩), rfl, symm_one, symm_one⟩)))
  exact zero_ne_one (key.trans symm_zero)

end CategoryTheory.Theta.EndSpaceSanity
