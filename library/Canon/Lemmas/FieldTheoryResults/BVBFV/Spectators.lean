/-
Residual fields are spectators of a change of data, and states move with the boundary operator.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Formal
import Canon.Lemmas.FieldTheoryResults.BVBFV.NoVertices
import Canon.FieldTheoryResults.BVBFV.Conjugation

/-!
# Residual fields are spectators

The operators that generate changes of data act on the boundary fields alone: residual variables at
the end of a list stay where they are.  So those of degree zero commute with the BV Laplacian, and
states that solve the modified quantum master equation still do so after a change of data.

## Main results

* `FieldTheoryResults.BVBFV.simpleOperator_append`: simple operators leave residual variables alone.
* `FieldTheoryResults.BVBFV.IsGenerator.apply_append`: so do all operators that generate changes of data.
* `FieldTheoryResults.BVBFV.IsGenerator.apply_laplacianOperator`: **those of degree zero commute with the
  Laplacian.**
* `FieldTheoryResults.BVBFV.IsConjugation.closed`: **both equations of a change of data keep closed states
  closed.**
* `FieldTheoryResults.BVBFV.areEquivalentStates_of_isConjugation`: the master equation need only hold at the
  start.
* `FieldTheoryResults.BVBFV.areEquivalentStates_sub`: where boundary operators are conjugate by `1 - τ`,
  states move by `1 - τ`.
-/

open scoped Manifold ContDiff Classical

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

section Splits

variable {W : GradedSpace.{0}} {R : Type} [CommRing R]

/-- The divisions of a list with one more entry. -/
theorem sum_splits_cons (g : List W.Point → List W.Point → R) (x : W.Point) (l : List W.Point) :
    ((splits R (x :: l)).map fun s => s.2.2 * g s.1 s.2.1).sum =
      ((splits R l).map fun s => s.2.2 * (g (x :: s.1) s.2.1 +
        koszulSign R (W.degree x.1) (W.listDegree s.1) * g s.1 (x :: s.2.1))).sum := by
  rw [splits, List.map_flatMap]
  induction splits R l with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    ring

/-- Entries that never stand in the first part stay at the end of the second. -/
theorem sum_splits_append {p : W.Point → Prop} {w : List W.Point} (hw : ∀ x ∈ w, p x)
    (g : List W.Point → List W.Point → R) (hg : ∀ S r, (∃ x ∈ S, p x) → g S r = 0)
    (l : List W.Point) :
    ((splits R (l ++ w)).map fun s => s.2.2 * g s.1 s.2.1).sum =
      ((splits R l).map fun s => s.2.2 * g s.1 (s.2.1 ++ w)).sum := by
  induction l generalizing g with
  | nil =>
    have h : ((splits R w).map fun s => s.2.2 * g s.1 s.2.1).sum = g [] w := by
      induction w generalizing g with
      | nil => simp [splits]
      | cons x w ih =>
        have hx := hw x List.mem_cons_self
        simp only [sum_splits_cons, hg _ _ ⟨x, List.mem_cons_self, hx⟩, zero_add]
        rw [ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
          (fun S r => koszulSign R (W.degree x.1) (W.listDegree S) * g S (x :: r))
          fun S r hS => by rw [hg _ _ hS, mul_zero]]
        simp [GradedSpace.listDegree, koszulSign]
    simp [splits, h]
  | cons x l ih =>
    rw [List.cons_append, sum_splits_cons, sum_splits_cons fun S r => g S (r ++ w)]
    exact ih (fun S r => g (x :: S) r +
        koszulSign R (W.degree x.1) (W.listDegree S) * g S (x :: r)) fun S r ⟨y, hy, h⟩ => by
      rw [hg _ _ ⟨y, List.mem_cons_of_mem _ hy, h⟩, hg _ _ ⟨y, hy, h⟩, mul_zero, add_zero]

end Splits

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

section Operators

variable [T2Space N] [CompactSpace N] (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool)
  {F : List (compositeSpace n N ι ρ aPart deg).Point → LaurentSeries ℂ}
  {w : List (compositeSpace n N ι ρ aPart deg).Point}

/-- A field put in front of a list leaves residual variables at its end alone. -/
theorem valueAtField_append (hw : ∀ x ∈ w, ∃ r, x.1 = Sum.inl r) (J : List ι)
    (σ : LaurentSeries ℂ × SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    valueAtField oN inA J σ F (l ++ w) = valueAtField oN inA J σ (fun k => F (k ++ w)) l := by
  have h : ∀ (hn : n = 0) (y : N), w.map (awayFrom hn y) = w := fun hn y =>
    (List.map_congr_left fun x hx => by
      obtain ⟨i, v⟩ := x
      obtain ⟨r, rfl⟩ := hw _ hx
      rfl).trans (List.map_id w)
  simp only [valueAtField, List.map_append, h, List.cons_append]

/-- **Simple operators leave residual variables alone.** -/
theorem simpleOperator_append (hw : ∀ x ∈ w, ∃ r, x.1 = Sum.inl r) (J : List ι)
    (L : List (List ι) → SideForm n N (bif inA then aPart else aPartᶜ))
    (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    simpleOperator oN inA J L F (l ++ w) = simpleOperator oN inA J L (fun k => F (k ++ w)) l := by
  let g := fun S r : List (compositeSpace n N ι ρ aPart deg).Point =>
    if ∀ x ∈ S, ∃ c, x.1 = Sum.inr c ∧ c.1 = inA then multipliedValue oN inA J L F S r else 0
  have hg : ∀ S r, (∃ x ∈ S, ∃ r, x.1 = Sum.inl r) → g S r = 0 := fun S r ⟨x, hx, y, hy⟩ =>
    if_neg fun h => by
      obtain ⟨c, hc, -⟩ := h x hx
      exact Sum.inl_ne_inr (hy.symm.trans hc)
  refine (sum_splits_append hw g hg l).trans
    (congrArg List.sum (List.map_congr_left fun s _ => congrArg (s.2.2 * ·) ?_))
  refine if_congr Iff.rfl ?_ rfl
  simp only [multipliedValue, valueAtField_append oN inA hw]

end Operators

section Generators

variable {P : PolarisedManifold n} {T : StateOperator P ι deg}
  {w : List (compositeSpace n P.N ι ρ P.aPart deg).Point}

/-- The de Rham differential of the fields leaves residual variables alone. -/
theorem derivation_append (hw : ∀ x ∈ w, ∃ r, x.1 = Sum.inl r)
    (F : List (compositeSpace n P.N ι ρ P.aPart deg).Point → LaurentSeries ℂ)
    (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    (deRhamField P ι ρ deg).derivation F (l ++ w) =
      (deRhamField P ι ρ deg).derivation (fun k => F (k ++ w)) l := by
  induction l generalizing F with
  | nil =>
    rw [List.nil_append]
    induction w generalizing F with
    | nil => rfl
    | cons x w ih =>
      obtain ⟨i, v⟩ := x
      obtain ⟨r, rfl⟩ := hw _ List.mem_cons_self
      have h := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) fun k => F (⟨Sum.inl r, v⟩ :: k)
      exact (congrArg₂ (fun a b => a + koszulSign (LaurentSeries ℂ) _ _ * b)
        DFinsupp.sum_zero_index h).trans ((zero_add _).trans (mul_zero _))
  | cons x l ih =>
    rw [List.cons_append, GradedLinearMap.derivation, ih]
    rfl

/-- **Operators that generate changes of data leave residual variables alone.** -/
theorem IsGenerator.apply_append (hT : IsGenerator T) (hw : ∀ x ∈ w, ∃ r, x.1 = Sum.inl r)
    {F G : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (h : ∀ l, G.1 l = F.1 (l ++ w)) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    (T G).1 l = (T F).1 (l ++ w) := by
  induction hT using NonUnitalAlgebra.adjoin_induction generalizing F G l with
  | mem S hS =>
    have h' : G.1 = fun k => F.1 (k ++ w) := funext h
    rcases hS with hS | ⟨α, z, inA, J, L, hS⟩
    · rw [hS G, hS F, h', Pi.smul_apply, Pi.smul_apply, derivation_append hw]
    · ext e
      rw [(hS G l e).2, (hS F (l ++ w) e).2]
      simp only [h', simpleOperator_append _ _ hw]
  | add S S' _ _ ih ih' => exact congrArg₂ (· + ·) (ih h l) (ih' h l)
  | zero => rfl
  | mul S S' _ _ ih ih' => exact ih (fun l => ih' h l) l
  | smul z S _ ih => exact congrArg (z * ·) (ih h l)

/-- The operator that puts a pair of conjugate residual variables in front. -/
def pairOperator (i : ι) (r : ρ) : StateOperator P ι deg where
  toFun F := ⟨fun l => F.1 (⟨Sum.inl (false, i, r), (1 : ℝ)⟩ :: ⟨Sum.inl (true, i, r), (1 : ℝ)⟩ ::
      l), by
    obtain ⟨F, ⟨h, hlet, hreg⟩, c, hc⟩ := F
    refine ⟨⟨insertion_mem (insertion_mem h _) _, fun pre post inA u v a b q α =>
      hlet (_ :: _ :: pre) post inA u v a b q α, fun s k w =>
        hreg (((false, i, r), 1) :: ((true, i, r), 1) :: s) k w⟩, c - 2, fun l e he => hc _ e ?_⟩
    simp only [listWeight, List.map_cons, List.sum_cons, Sum.elim_inl] at he ⊢
    linarith⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For a homogeneous state the pair may as well stand at the end, up to a sign that depends on the
degree alone. -/
theorem apply_append_pair {m : ℤ}
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) (hF : HasDegree m F.1)
    (i : ι) (r : ρ) (l : List (compositeSpace n P.N ι ρ P.aPart deg).Point) :
    F.1 (l ++ [⟨Sum.inl (false, i, r), (1 : ℝ)⟩, ⟨Sum.inl (true, i, r), (1 : ℝ)⟩]) =
      koszulSign (LaurentSeries ℂ) (m + 1) (-1) * (pairOperator i r F).1 l := by
  have h := F.2.1.1
  have hd : (compositeSpace n P.N ι ρ P.aPart deg).degree (Sum.inl (false, i, r)) +
      (compositeSpace n P.N ι ρ P.aPart deg).degree (Sum.inl (true, i, r)) = -1 := by
    show ((deg r : ℤ) - 2) + (1 - (deg r : ℤ)) = -1
    ring
  refine (formalFunctionals_perm_cons h l [_] _).trans ((congrArg (_ * ·)
    (formalFunctionals_perm_cons (insertion_mem h _) l [] _)).trans ?_)
  rw [← mul_assoc, ← koszulSign_add_right, hd, List.append_nil]
  by_cases hl : (compositeSpace n P.N ι ρ P.aPart deg).listDegree l = m + 1
  · rw [hl]
    rfl
  · have h0 : (pairOperator i r F).1 l = 0 := hF _ fun h' => hl ?_
    · exact (congrArg (koszulSign (LaurentSeries ℂ) _ (-1) * ·) h0).trans
        ((mul_zero _).trans ((congrArg _ h0).trans (mul_zero _)).symm)
    · rw [listDegree_cons, listDegree_cons, ← add_assoc] at h'
      linarith [hd.symm.trans (rfl : _ = _)]

variable [Fintype ι] [Fintype ρ]

/-- The operator `ħ² Δ` on states, with the BV Laplacian of the residual fields. -/
def laplacianOperator : StateOperator P ι deg :=
  (HahnSeries.single (2 : ℤ) (1 : ℂ) : LaurentSeries ℂ) • ∑ i : ι, ∑ r : ρ,
    koszulSign (LaurentSeries ℂ) 1 (1 + n * (1 - deg r)) • pairOperator i r

/-- Its values are multiples of the Laplacians of the functionals. -/
theorem coe_laplacianOperator
    (F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation) :
    (laplacianOperator F).1 = HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian F.1 := by
  funext l
  simp only [laplacianOperator, coordinateLaplacian, LinearMap.smul_apply, LinearMap.sum_apply,
    SetLike.val_smul, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

/-- It raises the order: it takes away two variables and comes with `ħ²`. -/
theorem raisesOrder_laplacianOperator :
    RaisesOrder (laplacianOperator : StateOperator P ι deg) := by
  intro c F hF l e he
  rw [coe_laplacianOperator]
  refine HahnSeries.coeff_single_mul.trans ?_
  simp only [coordinateLaplacian, koszulSign, ← zsmul_eq_mul, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_)
  rw [hF _ _ ?_, smul_zero]
  simp only [listWeight, List.map_cons, List.sum_cons, Sum.elim_inl] at he ⊢
  linarith

/-- **Operators of degree zero that generate changes of data commute with the BV Laplacian** on
homogeneous states. -/
theorem IsGenerator.apply_laplacianOperator (hT : IsGenerator T) {m : ℤ}
    {F : boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation} (hF : HasDegree m F.1)
    (hTF : HasDegree m (T F).1) :
    T (laplacianOperator F) = laplacianOperator (T F) := by
  have hp : ∀ i r, T (pairOperator i r F) = pairOperator i r (T F) := fun i r => by
    set z := koszulSign (LaurentSeries ℂ) (m + 1) (-1) with hz
    have h := hT.apply_append (w := [⟨Sum.inl (false, i, r), (1 : ℝ)⟩,
      ⟨Sum.inl (true, i, r), (1 : ℝ)⟩]) (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨_, rfl⟩
        · exact ⟨_, congrArg Sigma.fst (List.mem_singleton.1 hx)⟩) (F := F)
        (G := z • pairOperator i r F) fun l => (apply_append_pair F hF i r l).symm
    refine Subtype.ext (funext fun l => ?_)
    have h' := (h l).trans (apply_append_pair (T F) hTF i r l)
    rw [map_smul] at h'
    have h'' : z * (z * (T (pairOperator i r F)).1 l) = z * (z * (pairOperator i r (T F)).1 l) :=
      congrArg (z * ·) h'
    rwa [← mul_assoc, ← mul_assoc, hz, koszulSign_mul_self, one_mul, one_mul] at h''
  simp only [laplacianOperator, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hp]

/-- **Closed states stay closed**: let operators `Ω` move by conjugation with `τ` and homogeneous
states `ψ = ∑ a φ` by `dψ/dt = -τ ψ`.  If they solve the modified quantum master equation at the
start then they always do. -/
theorem IsConjugation.closed {Ω τ : ℝ → StateOperator P ι deg} (h : IsConjugation Ω τ) {m : ℤ}
    {κ : Type} [Fintype κ] {φ : κ → boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (hφ : ∀ k, HasDegree m (φ k).1) {a : κ → ℝ → ℂ}
    (ha : ∀ k, DifferentiableOn ℝ (a k) (Set.Icc 0 1))
    {ψ : ℝ → boundedOrderStates ι ρ P.aPart deg P.boundaryOrientation}
    (hψ : ∀ t, ψ t = ∑ k, (HahnSeries.C (a k t) : LaurentSeries ℂ) • φ k)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFunctionalDerivAt (fun s => (ψ s).1) (-τ t (ψ t)).1 t)
    (h0 : laplacianOperator (ψ 0) + Ω 0 (ψ 0) = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    laplacianOperator (ψ t) + Ω t (ψ t) = 0 := by
  let D : ℝ → StateOperator P ι deg := fun t => laplacianOperator + Ω t
  have hsum : ∀ (T : StateOperator P ι deg) (b : κ → ℂ) l e,
      ((T (∑ k, (HahnSeries.C (b k) : LaurentSeries ℂ) • φ k)).1 l).coeff e =
        ∑ k, b k * ((T (φ k)).1 l).coeff e := fun T b l e => by
    simp
  have hm : ∀ t, HasDegree m (ψ t).1 := fun t l hl => by
    rw [hψ]
    simp [hφ _ l hl]
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l e, HasDerivWithinAt
      (fun s => ((D s (ψ s)).1 l).coeff e) (-((τ t (D t (ψ t))).1 l).coeff e) (Set.Icc 0 1) t :=
    fun t ht l e => by
    obtain ⟨hτ, hdeg, -, -, hΩ⟩ := h t ht
    have ha' := fun k => (ha k t ht).hasDerivWithinAt
    have hs : ∑ k, (HahnSeries.C (derivWithin (a k) (Set.Icc 0 1) t) : LaurentSeries ℂ) • φ k =
        -τ t (ψ t) := Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => by
      refine (uniqueDiffOn_Icc one_pos t ht).eq_deriv _ ?_ (hd t ht l e)
      have h1 := HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
        (ha' k).mul_const (((φ k).1 l).coeff e)
      have h2 : ∀ s, ((ψ s).1 l).coeff e = ∑ k, a k s * ((φ k).1 l).coeff e := fun s => by
        rw [hψ]
        exact hsum 1 _ l e
      exact (h1.congr_deriv (hsum 1 _ l e).symm).congr (fun s _ => h2 s) (h2 t)))
    have h1 := HasDerivWithinAt.fun_sum fun k (_ : k ∈ Finset.univ) =>
      (ha' k).mul ((hΩ (φ k) l e).const_add (((laplacianOperator (φ k)).1 l).coeff e))
    have h2 : ∀ s, ((D s (ψ s)).1 l).coeff e = ∑ k, a k s *
        (((laplacianOperator (φ k)).1 l).coeff e + ((Ω s (φ k)).1 l).coeff e) := fun s => by
      rw [hψ]
      exact hsum _ _ l e
    refine (h1.congr_deriv ?_).congr (fun s _ => h2 s) (h2 t)
    rw [Finset.sum_add_distrib, ← hsum (Ω t * τ t - τ t * Ω t) _ l e, ← hψ]
    refine (congrArg (· + _) (hsum (D t) _ l e).symm).trans ?_
    rw [hs]
    have h3 := hτ.apply_laplacianOperator (hm t) (hdeg m _ (hm t))
    have h4 : D t (-τ t (ψ t)) + (Ω t * τ t - τ t * Ω t) (ψ t) = -τ t (D t (ψ t)) := by
      simp only [D, LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply, map_neg,
        map_add, h3]
      abel
    exact congrArg (fun F => (F.1 l).coeff e) h4
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ k l e, 2 * e + listWeight l < c → ((φ k).1 l).coeff e = 0 := by
    choose b hb using fun k => (φ k).2.2
    obtain ⟨c, hc⟩ := (Set.finite_range b).bddBelow
    exact ⟨c, fun k l e he => hb k l e (he.trans_le (hc ⟨k, rfl⟩))⟩
  have low : ∀ j : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ l e, 2 * e + listWeight l < c + j →
      ((D t (ψ t)).1 l).coeff e = 0 := fun j => by
    induction j with
    | zero =>
      intro t ht l e he
      rw [hψ, hsum]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
      have h1 := raisesOrder_laplacianOperator c _ (hc k) l e (by simpa using he.le)
      have h2 := (h t ht).2.2.1 c _ (hc k) l e (by simpa using he.le)
      exact (congrArg₂ (· + ·) h1 h2).trans (zero_add 0)
    | succ j ih =>
      intro t ht l e he
      have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt
          (fun s => ((D s (ψ s)).1 l).coeff e) 0 (Set.Icc 0 1) s := fun s hs =>
        (key s hs l e).congr_deriv (by
          rw [(h s hs).2.2.2.1 (c + j) _ (ih s hs) l e (by push_cast at he; linarith), neg_zero])
      refine (constant_of_derivWithin_zero (fun s hs => (h1 s hs).differentiableWithinAt)
        (fun s hs => (h1 s (Set.Ico_subset_Icc_self hs)).derivWithin
          (uniqueDiffOn_Icc one_pos s (Set.Ico_subset_Icc_self hs))) t ht).trans ?_
      exact congrArg (fun F => (F.1 l).coeff e) h0
  refine Subtype.ext (funext fun l => HahnSeries.ext (funext fun e => low
    (2 * e + listWeight l - c + 1).toNat t ht l e ?_))
  have := Int.self_le_toNat (2 * e + listWeight l - c + 1)
  linarith

end Generators

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A T : Module.End R M) (z : R)
  (x : M)

/-- The values of `(1 - z T) A (1 + z T)`. -/
theorem conjugate_apply : ((1 - z • T) * A * (1 + z • T)) x =
    A x + z • (A (T x) - T (A x)) - (z * z) • T (A (T x)) := by
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    Module.End.one_apply, LinearMap.smul_apply, map_add, map_smul]
  module

/-- The commutator of `(1 - z T) A (1 + z T)` with `T` for `T ^ 2 = 0`. -/
theorem conjugate_commutator (hT : ∀ x, T (T x) = 0) :
    ((1 - z • T) * A * (1 + z • T) * T - T * ((1 - z • T) * A * (1 + z • T))) x =
      A (T x) - T (A x) - (2 * z) • T (A (T x)) := by
  rw [LinearMap.sub_apply, Module.End.mul_apply _ T, Module.End.mul_apply T, conjugate_apply,
    conjugate_apply]
  simp only [hT, map_add, map_sub, map_smul, map_zero]
  module

end Modules

/-- The derivative of a polynomial of degree two in a real variable. -/
theorem hasDerivWithinAt_quadratic (a b c : ℂ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun r : ℝ => a + r * b - r * (r * c)) (b - 2 * (t * c)) s t := by
  have h : HasDerivWithinAt (fun r : ℝ => (r : ℂ)) 1 s t := Complex.ofRealCLM.hasDerivWithinAt
  refine (((h.mul_const b).const_add a).sub (h.mul (h.mul_const c))).congr_deriv ?_
  ring

section Conjugation

variable {P : PolarisedManifold n}

/-- The operators `(1 - t τ) Ω (1 + t τ)` move by conjugation with `τ` if `τ ^ 2 = 0`. -/
theorem isConjugation_conjugate {ρ : Type} {deg : ρ → ℕ} {Ω τ : StateOperator P ι deg}
    (hτ : IsGenerator τ) (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1)
    (hord : RaisesOrder τ) (hsq : τ * τ = 0) (hΩ : RaisesOrder Ω) :
    IsConjugation (fun t => (1 - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ) * Ω *
      (1 + (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ)) fun _ => τ := by
  let z : ℝ → LaurentSeries ℂ := fun t => HahnSeries.C (t : ℂ)
  have hzc : ∀ t f e, (z t * f).coeff e = t * f.coeff e := fun t f e => by
    simp [z]
  have h : ∀ (s : ℝ) F l e, (((((1 - z s • τ) * Ω * (1 + z s • τ)) F).1 l).coeff e) =
      ((Ω F).1 l).coeff e + s * ((Ω (τ F)).1 l - (τ (Ω F)).1 l).coeff e -
        s * (s * ((τ (Ω (τ F))).1 l).coeff e) := fun s F l e => by
    rw [conjugate_apply]
    show ((Ω F).1 l + z s * ((Ω (τ F)).1 l - (τ (Ω F)).1 l) -
      z s * z s * (τ (Ω (τ F))).1 l).coeff e = _
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, hzc, mul_assoc, hzc, hzc]
  refine fun t _ => ⟨hτ, hdeg, fun c F hF l e he => ?_, hord, fun F l e => ?_⟩
  · have h2 := hΩ c F hF
    have h3 := hord c F hF
    have h4 := hΩ c (τ F) fun l e h => h3 l e h.le
    refine (h t F l e).trans ?_
    rw [HahnSeries.coeff_sub, h2 l e he, h4 l e he, hord c (Ω F) (fun l e h => h2 l e h.le) l e he,
      hord c (Ω (τ F)) (fun l e h => h4 l e h.le) l e he]
    simp
  · refine ((hasDerivWithinAt_quadratic _ _ _ _ t).congr_deriv ?_).congr (fun s _ => h s F l e)
      (h t F l e)
    rw [conjugate_commutator _ _ _ _ fun F => LinearMap.congr_fun hsq F]
    show _ = ((Ω (τ F)).1 l - (τ (Ω F)).1 l - 2 * z t * (τ (Ω (τ F))).1 l).coeff e
    simp only [two_mul, add_mul, HahnSeries.coeff_sub, HahnSeries.coeff_add, hzc]

variable [Fintype ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)} {W₀ W : ResidualSpace P}

/-- **The master equation need only hold at the start**: a change of data without exact terms, on
which the states stay in the span of finitely many homogeneous ones, joins equivalent states if the
first of them is closed. -/
theorem areEquivalentStates_of_isConjugation {Ω τ : ℝ → StateOperator P ι W.deg}
    (h : IsConjugation Ω τ) (h₀ : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω 0 F).1)
    (h₁ : ∀ F, IsFormalImage (W.boundaryOperator V) F.1 (Ω 1 F).1) {m : ℤ} {κ : Type} [Fintype κ]
    {φ : κ → boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hφ : ∀ k, HasDegree m (φ k).1) {a : κ → ℝ → ℂ}
    (ha : ∀ k, DifferentiableOn ℝ (a k) (Set.Icc 0 1))
    {ψ : ℝ → boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation}
    (hψ : ∀ t, ψ t = ∑ k, (HahnSeries.C (a k t) : LaurentSeries ℂ) • φ k)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFunctionalDerivAt (fun s => (ψ s).1) (-τ t (ψ t)).1 t)
    (hc : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian (ψ 0).1 + (Ω 0 (ψ 0)).1 = 0) :
    AreEquivalentStates V W₀ W (ψ 0).1 (ψ 1).1 := by
  refine ⟨Ω, τ, ψ, fun _ => 0, h₀, h₁, h, rfl, rfl, fun t ht => ⟨?_, fun _ _ => rfl,
    fun l e => ?_⟩⟩
  · have h2 := h.closed hφ ha hψ hd (Subtype.ext ((congrArg (· + (Ω 0 (ψ 0)).1)
      (coe_laplacianOperator _)).trans hc)) ht
    exact (congrArg (· + (Ω t (ψ t)).1) (coe_laplacianOperator _).symm).trans
      (congrArg Subtype.val h2)
  · refine (hd t ht l e).congr_deriv ?_
    show _ = ((HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian (0 : List
      (compositeSpace n P.N ι W.Res P.aPart W.deg).Point → LaurentSeries ℂ) + (Ω t 0).1 -
        (τ t (ψ t)).1) l).coeff e
    rw [coordinateLaplacian_zero, smul_zero, map_zero, zero_add]
    exact congrArg (HahnSeries.coeff · e) (zero_sub ((τ t (ψ t)).1 l)).symm

/-- **Conjugation moves states by `1 - τ`**: let `τ` generate changes of data, have degree zero and
square zero.  If the boundary operator of `W` is `(1 - τ) Ω (1 + τ)`, where `Ω` is that of `W₀`,
then every homogeneous closed state `φ` is equivalent to `φ - τ φ`. -/
theorem areEquivalentStates_sub {Ω τ : StateOperator P ι W.deg} (hτ : IsGenerator τ)
    (hdeg : ∀ m F, HasDegree m F.1 → HasDegree m (τ F).1) (hord : RaisesOrder τ)
    (hsq : τ * τ = 0) (hΩ : RaisesOrder Ω)
    (h₀ : ∀ F, IsFormalImage (W₀.boundaryOperator V) F.1 (Ω F).1)
    (h₁ : ∀ F, IsFormalImage (W.boundaryOperator V) F.1 (((1 - τ) * Ω * (1 + τ)) F).1) {m : ℤ}
    {φ : boundedOrderStates ι W.Res P.aPart W.deg P.boundaryOrientation} (hφ : HasDegree m φ.1)
    (hc : HahnSeries.single (2 : ℤ) (1 : ℂ) • coordinateLaplacian φ.1 + (Ω φ).1 = 0) :
    AreEquivalentStates V W₀ W φ.1 (φ - τ φ).1 := by
  have h := areEquivalentStates_of_isConjugation (V := V) (W₀ := W₀) (W := W)
    (isConjugation_conjugate hτ hdeg hord hsq hΩ) (by simpa using h₀) (by simpa using h₁)
    (φ := ![φ, τ φ]) (m := m) (by simp [Fin.forall_fin_two, hφ, hdeg m φ hφ])
    (a := ![fun _ => 1, fun t => -t]) (Fin.forall_fin_two.2 ⟨differentiableOn_const _,
      Complex.ofRealCLM.differentiable.neg.differentiableOn⟩)
    (ψ := fun t => φ - (HahnSeries.C (t : ℂ) : LaurentSeries ℂ) • τ φ)
    (fun t => by simp [sub_eq_add_neg]) (fun t _ l e => ?_) (by simpa using hc)
  · simpa using h
  · have h : ∀ s : ℝ, ((φ - (HahnSeries.C (s : ℂ) : LaurentSeries ℂ) • τ φ).1 l).coeff e =
        (φ.1 l).coeff e + s * (-((τ φ).1 l).coeff e) - s * (s * 0) := fun s => by
      simp [sub_eq_add_neg]
    refine ((hasDerivWithinAt_quadratic _ _ _ _ t).congr_deriv ?_).congr (fun s _ => h s) (h t)
    rw [map_sub, map_smul, show τ (τ φ) = 0 from LinearMap.congr_fun hsq φ]
    simp

end Conjugation

end FieldTheoryResults.BVBFV
