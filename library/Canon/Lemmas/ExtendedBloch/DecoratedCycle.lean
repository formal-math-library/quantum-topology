/-
The value of a cycle of decorated tetrahedra in a completed space.
-/
import Canon.Lemmas.ExtendedBloch.DecoratedValue

/-!
# Cycles of decorated tetrahedra

A decorated cell is a singular simplex of the completed space that meets ideal points in vertices
only, with a decorated simplex whose vectors at ideal vertices are the prescribed ones. The cells
form a model with a tautological decoration. So a finite family of decorated tetrahedra whose
faces cancel in pairs up to the action has as value one linear map of its projected relative
chain.

## Main definitions and results

* `CuspChains.BallSystem.IsCell`, `CuspChains.BallSystem.cellModel`.
* `CuspChains.BallSystem.exists_cycle_value`.
-/

noncomputable section

open Finsupp SingularSubdivision Set Topology EquivariantChain
open scoped MatrixGroups

namespace CuspChains.BallSystem

variable {G H P M : Type*} [Group G] [TopologicalSpace H] [MulAction G H] [MulAction G P]
  [ContinuousConstSMul G H] [TopologicalSpace M] (S : BallSystem G H P) (π : C(H, M))

/-- A singular simplex with a decorated simplex is a cell when it meets the ideal points in
vertices only and has the prescribed vectors there. -/
structure IsCell (v : P → DecoratedSimplex.SignedVec) {k : ℕ} (σ : C(Splx k, S.Hat))
    (D : DecoratedSimplex.Simplex (k + 1)) : Prop where
  /-- A point with two nonzero coordinates is not ideal. -/
  mem_range_incl : ∀ t : Splx k, (∃ a b, a ≠ b ∧ t a ≠ 0 ∧ t b ≠ 0) → σ t ∈ range S.incl
  /-- An ideal vertex carries its vector. -/
  vertex_eq : ∀ i p, σ (stdSimplex.vertex i) = S.ideal p → D.vertex i = v p

omit [ContinuousConstSMul G H] in
/-- Faces of cells are cells. -/
theorem IsCell.face {v : P → DecoratedSimplex.SignedVec} {k : ℕ} {σ : C(Splx (k + 1), S.Hat)}
    {D : DecoratedSimplex.Simplex (k + 2)} (h : S.IsCell v σ D) (i : Fin (k + 2)) :
    S.IsCell v (σ.comp (SingularSubdivision.face k i)) (D.face i) := by
  have key : ∀ (t : Splx k) (a : Fin (k + 1)),
      stdSimplex.map i.succAbove t (i.succAbove a) = t a := fun t a => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem a (by simp) fun c hc hne =>
        (hne (Fin.succAbove_right_injective (Finset.mem_filter.1 hc).2)).elim]
  refine ⟨fun t ⟨a, b, hab, ha, hb⟩ => h.mem_range_incl _
    ⟨i.succAbove a, i.succAbove b, fun e => hab (Fin.succAbove_right_injective e), ?_, ?_⟩,
    fun j p hp => h.vertex_eq (i.succAbove j) p ?_⟩
  iterate 2
    show stdSimplex.map i.succAbove t (i.succAbove _) ≠ 0
    rw [key]
    assumption
  rw [← hp]
  exact congrArg σ (stdSimplex.map_vertex i.succAbove j).symm

/-- Translates of cells are cells. -/
theorem IsCell.smul {ρ : ProjectiveLift G} {v : P → DecoratedSimplex.SignedVec}
    (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p) {k : ℕ} {σ : C(Splx k, S.Hat)}
    {D : DecoratedSimplex.Simplex (k + 1)} (h : S.IsCell v σ D) (g : G) :
    S.IsCell v (g • σ) (ρ.toFun g • D) := by
  refine ⟨fun t ht => (S.smul_mem_range_incl g (σ t)).2 (h.mem_range_incl t ht), fun i p hp => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  have hq : σ (stdSimplex.vertex i) = S.ideal q := smul_left_cancel g hp
  rw [DecoratedSimplex.Simplex.smul_vertex, h.vertex_eq i q hq, hv]

/-- The decorated cells of dimension `k`. -/
abbrev Cells (v : P → DecoratedSimplex.SignedVec) (k : ℕ) : Type _ :=
  {x : C(Splx k, S.Hat) × DecoratedSimplex.Simplex (k + 1) // S.IsCell v x.1 x.2}

/-- The action on cells. -/
@[reducible]
def cellAction (ρ : ProjectiveLift G) (v : P → DecoratedSimplex.SignedVec)
    (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p) (k : ℕ) : MulAction G (S.Cells v k) where
  smul g x := ⟨(g • x.1.1, ρ.toFun g • x.1.2), x.2.smul S hv g⟩
  one_smul x := by
    let _ := ρ.compAction (X := DecoratedSimplex.Simplex (k + 1))
      DecoratedSimplex.Simplex.neg_one_smul_simplex
    exact Subtype.ext (Prod.ext (one_smul G x.1.1) (one_smul G x.1.2))
  mul_smul g g' x := by
    let _ := ρ.compAction (X := DecoratedSimplex.Simplex (k + 1))
      DecoratedSimplex.Simplex.neg_one_smul_simplex
    exact Subtype.ext (Prod.ext (mul_smul g g' x.1.1) (mul_smul g g' x.1.2))

/-- A face of a cell. -/
def cellFace {v : P → DecoratedSimplex.SignedVec} {k : ℕ} (x : S.Cells v (k + 1))
    (i : Fin (k + 2)) : S.Cells v k :=
  ⟨(x.1.1.comp (SingularSubdivision.face k i), x.1.2.face i), x.2.face S i⟩

omit [ContinuousConstSMul G H] in
/-- Faces of faces of a cell omitting the same pair of vertices are equal. -/
theorem cellFace_cellFace_eq {v : P → DecoratedSimplex.SignedVec} {k : ℕ} (x : S.Cells v (k + 2))
    {i i' : Fin (k + 3)} {j j' : Fin (k + 2)}
    (h : i.succAbove ∘ j.succAbove = i'.succAbove ∘ j'.succAbove) :
    S.cellFace (S.cellFace x i) j = S.cellFace (S.cellFace x i') j' := by
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    intro t
    show x.1.1 (stdSimplex.map i.succAbove (stdSimplex.map j.succAbove t)) =
      x.1.1 (stdSimplex.map i'.succAbove (stdSimplex.map j'.succAbove t))
    exact congrArg x.1.1 ((stdSimplex.map_comp_apply _ _ t).trans
      ((congrArg (fun e => stdSimplex.map e t) h).trans (stdSimplex.map_comp_apply _ _ t).symm))
  · refine DecoratedSimplex.Simplex.ext (funext fun l => ?_) fun l l' _ => ?_
    · show x.1.2.vertex ((i.succAbove ∘ j.succAbove) l) =
        x.1.2.vertex ((i'.succAbove ∘ j'.succAbove) l)
      rw [h]
    · show x.1.2.len ((i.succAbove ∘ j.succAbove) l) ((i.succAbove ∘ j.succAbove) l') =
        x.1.2.len ((i'.succAbove ∘ j'.succAbove) l) ((i'.succAbove ∘ j'.succAbove) l')
      rw [h]

omit [ContinuousConstSMul G H] in
/-- The face of a face of a cell depends only on the pair of vertices omitted. -/
theorem exists_cellFace_cellFace {v : P → DecoratedSimplex.SignedVec} {k : ℕ}
    (x : S.Cells v (k + 2)) : ∃ f : (Fin (k + 1) → Fin (k + 3)) → S.Cells v k,
      ∀ (i : Fin (k + 3)) (j : Fin (k + 2)),
        S.cellFace (S.cellFace x i) j = f (i.succAbove ∘ j.succAbove) := by
  classical
  refine ⟨fun e => if h : ∃ (i : Fin (k + 3)) (j : Fin (k + 2)),
      i.succAbove ∘ j.succAbove = e then
    S.cellFace (S.cellFace x h.choose) h.choose_spec.choose
    else S.cellFace (S.cellFace x 0) 0, fun i j => ?_⟩
  have h : ∃ (i' : Fin (k + 3)) (j' : Fin (k + 2)),
      i'.succAbove ∘ j'.succAbove = i.succAbove ∘ j.succAbove := ⟨i, j, rfl⟩
  beta_reduce
  rw [dif_pos h]
  exact S.cellFace_cellFace_eq x h.choose_spec.choose_spec.symm

/-- The barycentre of a cell of positive dimension has trivial stabiliser. -/
theorem eq_one_of_smul_cell (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    {v : P → DecoratedSimplex.SignedVec} {k : ℕ} (x : S.Cells v (k + 1)) (g : G)
    (hx : g • x.1.1 = x.1.1) : g = 1 := by
  have hb : ∀ i : Fin (k + 2), (stdSimplex.barycenter : Splx (k + 1)) i ≠ 0 := fun i => by
    show ((Fintype.card (Fin (k + 2)) : ℝ))⁻¹ ≠ 0
    simp only [Fintype.card_fin]
    positivity
  obtain ⟨y, hy⟩ : (x.1.1 stdSimplex.barycenter : S.Hat) ∈ range S.incl :=
    x.2.mem_range_incl _ ⟨0, Fin.last (k + 1), Fin.last_pos.ne, hb _, hb _⟩
  have h' : g • x.1.1 stdSimplex.barycenter = x.1.1 stdSimplex.barycenter :=
    DFunLike.congr_fun hx stdSimplex.barycenter
  exact hfree g y (Sum.inl_injective ((congrArg (g • ·) hy).trans (h'.trans hy.symm)))

/-- The model of decorated cells. -/
def cellModel (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) (ρ : ProjectiveLift G)
    (v : P → DecoratedSimplex.SignedVec) (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p) :
    letI := S.cellAction ρ v hv
    S.Model (S.Cells v) :=
  letI := S.cellAction ρ v hv
  { face := fun _ x i => S.cellFace x i
    face_face := fun _ x => S.exists_cellFace_cellFace x
    face_smul := fun _ _ _ _ => rfl
    free := fun _ g x hx => S.eq_one_of_smul_cell hfree x g (congrArg (·.1.1) hx)
    realise := fun _ x => x.1.1
    realise_smul := fun _ _ _ => rfl
    realise_face := fun _ _ _ => rfl }

/-- The tautological decoration of the model of cells. -/
def cellDecoration (hfree : ∀ (g : G) (x : H), g • x = x → g = 1) (ρ : ProjectiveLift G)
    (v : P → DecoratedSimplex.SignedVec) (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p) :
    letI := S.cellAction ρ v hv
    (S.cellModel hfree ρ v hv).Decoration ρ v :=
  letI := S.cellAction ρ v hv
  { deco := fun _ x => x.1.2
    deco_smul := fun _ _ _ => rfl
    deco_face := fun _ _ _ => rfl
    deco_ideal := fun x => by
      have hsub : ∀ t : Splx 0, t = stdSimplex.vertex 0 := fun t => by
        ext l
        obtain rfl : l = 0 := Fin.ext (by omega)
        rw [stdSimplex.vertex_coe, Pi.single_eq_same]
        exact (Fin.sum_univ_one _).symm.trans (stdSimplex.sum_eq_one t)
      rcases hx : (x.1.1 (stdSimplex.vertex 0) : S.Hat) with y | p
      · refine Or.inl fun g hg => hfree g y (Sum.inl_injective (β := P) ?_)
        have := congrArg (fun z : S.Cells v 0 => z.1.1 (stdSimplex.vertex 0)) hg
        exact (congrArg (g • ·) hx).symm.trans (this.trans hx)
      · exact Or.inr ⟨p, fun t => (congrArg x.1.1 (hsub t)).trans hx, x.2.vertex_eq 0 p hx⟩ }

/-- **The value of a cycle of decorated tetrahedra depends only on its relative class.** -/
theorem exists_cycle_value (hfree : ∀ (g : G) (x : H), g • x = x → g = 1)
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π)
    (hfib : ∀ x y, π x = π y ↔ ∃ g : G, g • x = y) (ρ : ProjectiveLift G)
    (v : P → DecoratedSimplex.SignedVec) (hv : ∀ (g : G) p, v (g • p) = ρ.toFun g • v p)
    {A : Type*} [AddCommGroup A] (Φ : ℂ → ℤ → ℤ → A)
    (hΦ : ∀ x p q, DecoratedSimplex.IsFiveTerm x p q →
      ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • Φ (x i) (p i) (q i) = 0) :
    ∃ W : SChain M 3 →ₗ[ℤ] A,
      (∀ e : SChain M 3, (∀ τ ∈ e.support, range τ ⊆ S.ends π) → W e = 0) ∧
      (∀ b : SChain M 4, W (sbdry M 3 b) = 0) ∧
      ∀ (ι : Type) [Fintype ι] (σ : ι → C(Splx 3, S.Hat)) (D : ι → DecoratedSimplex.Simplex 4)
        (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4), (∀ j, S.IsCell v (σ j) (D j)) →
        Function.Involutive pair →
        (∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ))) →
        (∀ f, ∃ g : G, g • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
            (σ (pair f).1).comp (SingularSubdivision.face 2 (pair f).2) ∧
          ρ.toFun g • (D f.1).face f.2 = (D (pair f).1).face (pair f).2) →
        (∑ j, ε j • Φ (D j).shape (D j).flatP (D j).flatQ) =
            W (S.project π 3 (S.toRelative 3 (∑ j, single (σ j) (ε j)))) ∧
          mapDomain (Quotient.mk'' : C(Splx 2, S.Hat) →
            MulAction.orbitRel.Quotient G C(Splx 2, S.Hat))
              (sbdry S.Hat 2 (∑ j, single (σ j) (ε j))) = 0 := by
  obtain ⟨W, hWe, hWb, hW⟩ := S.exists_decorated_value π hfree hπ hsurj hfib ρ v hv Φ hΦ
  refine ⟨W, hWe, hWb, fun ι _ σ D ε pair hcell hpair hsign hglue => ?_⟩
  classical
  let _ : ∀ k, MulAction G (S.Cells v k) := S.cellAction ρ v hv
  let Mo : S.Model (S.Cells v) := S.cellModel hfree ρ v hv
  let De : Mo.Decoration ρ v := S.cellDecoration hfree ρ v hv
  let cell : ι → S.Cells v 3 := fun j => ⟨(σ j, D j), hcell j⟩
  have hc : mapDomain (Quotient.mk'' : S.Cells v 2 →
      MulAction.orbitRel.Quotient G (S.Cells v 2))
        (linearCombination ℤ (Mo.boundary 2) (∑ j, single (cell j) (ε j))) = 0 := by
    simp only [map_sum, linearCombination_single, Model.boundary, Finset.smul_sum,
      mapDomain_finsetSum, smul_single, smul_eq_mul, mul_one, mapDomain_single]
    rw [← Fintype.sum_prod_type' (f := fun j (i : Fin 4) =>
      single (Quotient.mk'' (Mo.face 2 (cell j) i) : MulAction.orbitRel.Quotient G (S.Cells v 2))
        (ε j * (-1) ^ (i : ℕ)))]
    refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
      (fun _ _ => Finset.mem_univ _) (fun f _ => hpair f)
    · obtain ⟨g, hg, hg'⟩ := hglue f
      rw [hsign f]
      have : (Quotient.mk'' (Mo.face 2 (cell (pair f).1) (pair f).2) :
          MulAction.orbitRel.Quotient G (S.Cells v 2)) = Quotient.mk'' (Mo.face 2 (cell f.1) f.2) :=
        Quotient.sound' (MulAction.orbitRel_apply.2 ⟨g, Subtype.ext (Prod.ext hg hg')⟩)
      rw [this, ← single_add, add_neg_cancel, single_zero]
    · have := hsign f
      rw [he] at this
      rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, single_zero]
  have h := hW (S.Cells v) Mo De (∑ j, single (cell j) (ε j)) hc
  have h' := Mo.mapDomain_sbdry_realise _ hc
  simp only [mapDomain_finsetSum, mapDomain_single, map_sum, DecoratedSimplex.evalChain_single,
    linearCombination_single, smul_single_one] at h h'
  exact ⟨by simp only [map_sum]; exact h, by simp only [map_sum, mapDomain_finsetSum]; exact h'⟩

end CuspChains.BallSystem
