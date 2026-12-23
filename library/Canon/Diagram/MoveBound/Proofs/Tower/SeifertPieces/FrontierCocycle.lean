/-
Bounded cocycles of a piece of space with given values on its frontier.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.CircleCocycle
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassNormalise
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SpaceHomology
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Lemmas.LowDimensionalTopology.Tower.BoundedKernel

/-!
# Bounded cocycles with given values on the frontier

Let a listed complex be a compact connected manifold in space and let a cocycle on a sublist that
holds the frontier extend as a class.  With the potentials on the sublist and a factor of the values
as further unknowns, Cramer's rule gives a bounded cocycle that is there a non-zero multiple of the
values up to a coboundary.  The frontier carries the classes of a piece of space, so it is that
multiple of the class, and rounding gives a bounded cocycle with the values themselves.

## Main results

* `LowDimensionalTopology.Tower.exists_bounded_multiple_on_sublist`: Cramer with the factor as an unknown.
* `LowDimensionalTopology.Tower.exists_lift_of_frontier_lift`: circle maps that lift on the frontier lift.
* `LowDimensionalTopology.Tower.exists_bounded_cocycle_of_frontier`: the bounded cocycle.
* `LowDimensionalTopology.Tower.frontierCocycle_le`: its bound fits in eleven more storeys.

This file contains auxiliary lemmas only.
-/

open Set Diagram
open Manifold3 (tetrahedraSpace)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)}

/-- **Cramer with a factor**: where a cocycle is given values on a sublist up to a coboundary, a
bounded one is a non-zero multiple of them there, up to a coboundary. -/
theorem exists_bounded_multiple_on_sublist {L : List (List ℕ)} {z₀ b : ℕ → ℕ → ℤ} {g : ℕ → ℤ}
    {M : ℕ} (hz₀ : IsListCocycle c z₀)
    (hbM : ∀ u v, SameMember (c.1, L) u v → (b u v).natAbs ≤ M)
    (hg : ∀ u v, SameMember (c.1, L) u v → z₀ u v = b u v + g v - g u) :
    ∃ (z : ℕ → ℕ → ℤ) (f : ℕ → ℤ) (k : ℤ), k ≠ 0 ∧ IsListCocycle c z ∧
      (∀ u v, SameMember (c.1, L) u v → z u v = k * b u v + f v - f u) ∧
      ∀ u v, (z u v).natAbs ≤ cramerBound ((c.1 + 1) * (c.1 + 1) + (c.1 + 1) + 1) (M + 3) := by
  classical
  set n := c.1
  let ι := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Unit
  set N := (n + 1) * (n + 1) + (n + 1) + 1
  have hN : Fintype.card ι = N := by simp [ι, N, add_assoc]
  set q : Fin N ≃ ι := (Fintype.equivFinOfCardEq hN).symm
  let δ : ι → ι → ℤ := fun a i => if i = a then 1 else 0
  let row : (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) ⊕ (Fin (n + 1) × Fin (n + 1)) → ι → ℤ :=
    fun r i => match r with
    | .inl (x, y, w) => if ∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (y : ℕ) ∈ m ∧ (w : ℕ) ∈ m
        then δ (.inl (x, y)) i + δ (.inl (y, w)) i - δ (.inl (x, w)) i else 0
    | .inr (u, v) => if SameMember (n, L) u v
        then δ (.inl (u, v)) i - δ (.inr (.inl v)) i + δ (.inr (.inl u)) i -
          b u v * δ (.inr (.inr ())) i else 0
  have hA : ∀ r k, |row r (q k)| ≤ ((M + 3 : ℕ) : ℤ) := fun r k => by
    rcases r with ⟨x, y, w⟩ | ⟨u, v⟩
    · simp only [row, δ]
      split_ifs <;> norm_num <;> omega
    · by_cases h : SameMember (n, L) u v
      · have hbuv := hbM u v h
        simp only [row, δ, if_pos h]
        rw [abs_le]
        push_cast
        rcases q k with i | i | i <;> simp <;> split_ifs <;> omega
      · simp only [row, if_neg h]
        simp
        omega
  have hval : ∀ (y : Fin N → ℚ) (f : ι → ℤ),
      ∑ k, (f (q k) : ℚ) * y k = ∑ i, (f i : ℚ) * y (q.symm i) := fun y f => by
    rw [← q.sum_comp]
    simp
  have hl : ∀ (y : Fin N → ℚ) (x v w : Fin (n + 1)),
      (∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (v : ℕ) ∈ m ∧ (w : ℕ) ∈ m) →
      ∑ k, (row (.inl (x, v, w)) (q k) : ℚ) * y k = y (q.symm (.inl (x, v))) +
        y (q.symm (.inl (v, w))) - y (q.symm (.inl (x, w))) := fun y x v w hm => by
    rw [hval]
    simp only [row, if_pos hm, δ]
    push_cast
    simp [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      Finset.sum_ite_eq', ι]
  have hr : ∀ (y : Fin N → ℚ) (u v : Fin (n + 1)), SameMember (n, L) u v →
      ∑ k, (row (.inr (u, v)) (q k) : ℚ) * y k = y (q.symm (.inl (u, v))) -
        y (q.symm (.inr (.inl v))) + y (q.symm (.inr (.inl u))) -
        b u v * y (q.symm (.inr (.inr ()))) := fun y u v hm => by
    rw [hval]
    simp only [row, if_pos hm, δ]
    push_cast
    simp [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      Finset.sum_ite_eq', ι]
  let v₀ : Fin N → ℚ := fun k => match q k with
    | .inl (x, y) => (z₀ x y : ℚ)
    | .inr (.inl x) => (g x : ℚ)
    | .inr (.inr _) => 1
  obtain ⟨w, hw, hwU, hwb⟩ := exists_bounded_solution (fun r k => row r (q k)) hA
    (LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin N => ℚ) (q.symm (.inr (.inr ())))))
    ⟨v₀, fun r => by
      rcases r with ⟨x, y, e⟩ | ⟨u, v⟩
      · by_cases hm : ∃ m ∈ c.2, (x : ℕ) ∈ m ∧ (y : ℕ) ∈ m ∧ (e : ℕ) ∈ m
        · rw [hl _ _ _ _ hm]
          obtain ⟨m, hm, hx, hy, he⟩ := hm
          simp only [v₀, Equiv.apply_symm_apply, ← hz₀ m hm x hx y hy e he
            (Nat.lt_succ_iff.1 x.isLt) (Nat.lt_succ_iff.1 y.isLt) (Nat.lt_succ_iff.1 e.isLt)]
          push_cast
          ring
        · simp [row, hm]
      · by_cases hm : SameMember (n, L) u v
        · rw [hr _ _ _ hm]
          simp only [v₀, Equiv.apply_symm_apply, hg _ _ hm]
          push_cast
          ring
        · simp [row, hm],
      by simp [v₀]⟩
  let z : ℕ → ℕ → ℤ := fun u v =>
    if h : u < n + 1 ∧ v < n + 1 then w (q.symm (.inl (⟨u, h.1⟩, ⟨v, h.2⟩))) else 0
  let f : ℕ → ℤ := fun v => if h : v < n + 1 then w (q.symm (.inr (.inl ⟨v, h⟩))) else 0
  refine ⟨z, f, w (q.symm (.inr (.inr ()))), fun h0 => hwU ?_,
    fun m hm x hx y hy e he h1 h2 h3 => ?_, fun u v huv => ?_, fun u v => ?_⟩
  · simp [h0]
  · have h0 := congrArg (Int.cast : ℤ → ℚ)
      (hw (.inl (⟨x, by omega⟩, ⟨y, by omega⟩, ⟨e, by omega⟩)))
    push_cast at h0
    rw [hl _ _ _ _ ⟨m, hm, hx, hy, he⟩] at h0
    simp only [z, dif_pos (show x < n + 1 ∧ y < n + 1 by omega),
      dif_pos (show y < n + 1 ∧ e < n + 1 by omega),
      dif_pos (show x < n + 1 ∧ e < n + 1 by omega)]
    have h0' := sub_eq_zero.1 h0
    exact_mod_cast h0'
  · have hlt : u < n + 1 ∧ v < n + 1 := ⟨Nat.lt_succ_of_le huv.1, Nat.lt_succ_of_le huv.2.1⟩
    have h0 := congrArg (Int.cast : ℤ → ℚ) (hw (.inr (⟨u, hlt.1⟩, ⟨v, hlt.2⟩)))
    push_cast at h0
    rw [hr _ _ _ huv] at h0
    simp only [z, f, dif_pos hlt, dif_pos hlt.1, dif_pos hlt.2]
    have : (w (q.symm (.inl (⟨u, hlt.1⟩, ⟨v, hlt.2⟩))) : ℚ) =
        ((w (q.symm (.inr (.inr ()))) * b u v + w (q.symm (.inr (.inl ⟨v, hlt.2⟩))) -
          w (q.symm (.inr (.inl ⟨u, hlt.1⟩))) : ℤ) : ℚ) := by
      push_cast at h0 ⊢
      linarith
    exact_mod_cast this
  · simp only [z]
    split_ifs
    · have := hwb (q.symm (.inl (⟨u, by omega⟩, ⟨v, by omega⟩)))
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    · simp

variable {X : Set (EuclideanSpace ℝ (Fin 3))}

/-- **Lifts from the frontier**: a map to the circle of a compact connected manifold in space that
lifts on the frontier lifts. -/
theorem exists_lift_of_frontier_lift (hX : IsCompact X) (hconn : IsConnected X)
    (hman : TopManifold.IsTopologicalManifold 3 X) (D : C(X, Circle))
    (θ : {x : X | (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X} → ℝ) (hθc : Continuous θ)
    (hθ : ∀ x, D x.1 = Circle.exp (θ x)) :
    ∃ Θ : C(X, ℝ), ∀ x, Circle.exp (Θ x) = D x := by
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have := hman.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x₀⟩ : Nonempty X := hconn.nonempty.to_subtype
  set φ : FundamentalGroup X x₀ →* Multiplicative ℤ :=
    (Circle.fundamentalGroupEquiv (D x₀)).toMonoidHom.comp (FundamentalGroup.map D x₀)
  have hφ : φ = 1 := eq_one_of_frontier_loops hX hconn hman φ fun y q hq γ => by
    have hone : Circle.fundamentalGroupEquiv (D y)
        (FundamentalGroup.map D y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) =
        1 := by
      refine ((Circle.fundamentalGroupEquiv_apply_eq_iff (q.map D.continuous)
        ⟨fun t => θ ⟨q t, hq t⟩, hθc.comp (q.continuous.subtype_mk _)⟩
        (fun t => (hθ ⟨q t, hq t⟩).symm) 0).2 ?_)
      simp
    show Circle.fundamentalGroupEquiv (D x₀) (FundamentalGroup.map D x₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.trans q).trans γ.symm)))) = 1
    have hconj : FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((γ.trans q).trans γ.symm)) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
      exact congrArg FundamentalGroup.fromPath
        (Quotient.sound ⟨(Path.Homotopy.transAssoc γ q γ.symm).symm⟩)
    rw [← hconj, FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact (Circle.fundamentalGroupEquiv_mulEquivOfPath _ _).trans hone
  exact Circle.exists_lift_of_forall_map_eq_one D x₀ fun α =>
    (Circle.fundamentalGroupEquiv (D x₀)).injective
      ((DFunLike.congr_fun hφ α).trans (map_one _).symm)

/-- **A bounded cocycle with given values on the frontier.** -/
theorem exists_bounded_cocycle_of_frontier {L : List (List ℕ)}
    (hsub : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M) (hX : IsCompact X) (hconn : IsConnected X)
    (hman : TopManifold.IsTopologicalManifold 3 X) (e : tetrahedraSpace c ≃ₜ X)
    (hL : ∀ x, (e x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → x.1 ∈ tetrahedraSpace (c.1, L))
    {b : ℕ → ℕ → ℤ} {M : ℕ} (hb : IsListCocycle (c.1, L) b)
    (hbM : ∀ u v, SameMember (c.1, L) u v → (b u v).natAbs ≤ M)
    {Gb : C(tetrahedraSpace (c.1, L), Circle)} (hGb : IsCocycleMap (c.1, L) b Gb)
    (F : C(tetrahedraSpace c, Circle)) (θ : C(tetrahedraSpace (c.1, L), ℝ))
    (hF : ∀ x, F ⟨x.1, tetrahedraSpace_subset (c := c) (L := L) hsub x.2⟩ =
      Gb x * Circle.exp (θ x)) :
    ∃ z, IsListCocycle c z ∧ (∀ u v, SameMember (c.1, L) u v → z u v = b u v) ∧
      ∀ u v, (z u v).natAbs ≤ 5 * (c.1 + 2) *
        (cramerBound ((c.1 + 1) * (c.1 + 1) + (c.1 + 1) + 1) (M + 3) + M + 1) := by
  obtain ⟨z₀, hz₀, hzF⟩ := exists_cocycle_of_circleMap F
  obtain ⟨G₀, hG₀⟩ := exists_affine_circleMap hz₀
  obtain ⟨θ₀, hθ₀⟩ := hzF G₀ hG₀
  let incl : C(tetrahedraSpace (c.1, L), tetrahedraSpace c) :=
    ⟨fun x => ⟨x.1, tetrahedraSpace_subset (c := c) (L := L) hsub x.2⟩, by fun_prop⟩
  have hres : ∀ {z : ℕ → ℕ → ℤ}, IsListCocycle c z → IsListCocycle (c.1, L) z :=
    fun hz m hm x hx y hy w hw h1 h2 h3 =>
      let ⟨m', hm', hs⟩ := hsub m hm
      hz m' hm' x (hs hx) y (hs hy) w (hs hw) h1 h2 h3
  have hresG : ∀ {z : ℕ → ℕ → ℤ} {G : C(tetrahedraSpace c, Circle)}, IsCocycleMap c z G →
      IsCocycleMap (c.1, L) z (G.comp incl) := fun hG m hm o ho x hx => by
    obtain ⟨m', hm', hs⟩ := hsub m hm
    exact hG m' hm' o (hs ho) (incl x) fun i hi => hx i fun h => hi (hs h)
  -- the class on the sublist is that of the values
  have hzb : ∀ u l, isWalk (c.1, L) u u l → cocycleWalkSum z₀ l = cocycleWalkSum b l :=
    fun u l hl => cocycleWalkSum_eq_of_exp (hres hz₀) hb (hresG hG₀) hGb
      (θ - θ₀.comp incl) (fun x => by
        have h := (hθ₀ (incl x)).symm.trans (hF x)
        show G₀ (incl x) = Gb x * Circle.exp (θ x - θ₀ (incl x))
        rw [Circle.exp_sub, ← mul_div_assoc, ← h, mul_div_assoc, div_self', mul_one]) hl
  obtain ⟨g, hg⟩ := exists_potential (c := (c.1, L)) (L := L)
    (fun m hm => ⟨m, hm, List.Subset.refl m⟩)
    (z := fun x y => 1 * z₀ x y + -1 * b x y)
    (fun m hm x hx y hy w hw h1 h2 h3 => by
      linear_combination hres hz₀ m hm x hx y hy w hw h1 h2 h3 - hb m hm x hx y hy w hw h1 h2 h3)
    fun u l hl => by
      rw [walkSum_linear, hzb u l hl]
      ring
  obtain ⟨z, f, k, hk, hz, hzL, hzM⟩ := exists_bounded_multiple_on_sublist hz₀ hbM
    (g := g) fun u v huv => by
      have := hg u v huv
      linarith
  -- the multiple of the class, as the frontier carries the classes
  let d : ℕ → ℕ → ℤ := fun x y => 1 * z x y + -k * z₀ x y
  have hd : IsListCocycle c d := fun m hm x hx y hy w hw h1 h2 h3 => by
    linear_combination hz m hm x hx y hy w hw h1 h2 h3 -
      k * hz₀ m hm x hx y hy w hw h1 h2 h3
  obtain ⟨Gd, hGd⟩ := exists_affine_circleMap hd
  let p : ℕ → ℤ := fun v => f v - k * g v
  have hdL : ∀ u v, SameMember (c.1, L) u v → d u v = p v - p u := fun u v huv => by
    have h1 := hzL u v huv
    have h2 := hg u v huv
    simp only [d, p]
    linear_combination h1 - k * h2
  let ψ : tetrahedraSpace c → ℝ := fun x =>
    2 * Real.pi * ∑ v : Fin (c.1 + 1), x.1 v * p v
  have hψ : ∀ x : tetrahedraSpace c, x.1 ∈ tetrahedraSpace (c.1, L) →
      Gd x = Circle.exp (ψ x) := fun x hx => by
    obtain ⟨m, hm, hxs, hx0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 hx
    obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
      by_contra! h
      simpa [fun i => hx0 i (h i)] using hxs.2
    refine (hresG hGd m hm o ho ⟨x.1, hx⟩ hx0).trans (Circle.exp_eq_exp.2 ⟨-p o, ?_⟩)
    have hsum : ∑ v : Fin (c.1 + 1), x.1 v * (d o v : ℝ) =
        ∑ v : Fin (c.1 + 1), x.1 v * (p v : ℝ) - p o := by
      conv_rhs => rw [show (p o : ℝ) = ∑ v : Fin (c.1 + 1), x.1 v * p o by
        rw [← Finset.sum_mul, hxs.2, one_mul], ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : (v : ℕ) ∈ m
      · rw [hdL o v ⟨Nat.lt_succ_iff.1 o.isLt, Nat.lt_succ_iff.1 v.isLt, m, hm, ho, hv⟩]
        push_cast
        ring
      · simp [hx0 v hv]
    simp only [ψ, hsum]
    push_cast
    ring
  obtain ⟨Θ, hΘ⟩ := exists_lift_of_frontier_lift hX hconn hman
    (Gd.comp ⟨e.symm, e.symm.continuous⟩) (fun x => ψ (e.symm x.1))
    ((continuous_const.mul (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val))).mul continuous_const)))
    fun x => hψ (e.symm x.1) (hL _ (by rw [e.apply_symm_apply]; exact x.2))
  have hclass : ∀ u l, isWalk c u u l → cocycleWalkSum z l = k * cocycleWalkSum z₀ l :=
    fun u l hl => by
      obtain ⟨G₁, hG₁⟩ := exists_affine_circleMap
        (show IsListCocycle c (fun _ _ => 0) from fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
      have h := cocycleWalkSum_eq_of_exp hd
        (fun _ _ _ _ _ _ _ _ _ _ _ => rfl) hGd hG₁ (Θ.comp ⟨e, e.continuous⟩) (fun x => by
          have h1 : G₁ x = 1 := by
            obtain ⟨m, hm, hxs, hx0⟩ := NormalSurfaces.Conjugacy.mem_tetrahedraSpace.1 x.2
            obtain ⟨o, ho⟩ : ∃ o : Fin (c.1 + 1), (o : ℕ) ∈ m := by
              by_contra! h
              simpa [fun i => hx0 i (h i)] using hxs.2
            rw [hG₁ m hm o ho x hx0]
            simp
          rw [h1, one_mul]
          show Gd x = Circle.exp (Θ (e x))
          rw [hΘ]
          simp) hl
      have h0 : ∀ l : List ℕ, cocycleWalkSum (fun _ _ => (0 : ℤ)) l = 0 := fun l => by
        induction l with
        | nil => rfl
        | cons x t ih =>
          cases t with
          | nil => rfl
          | cons y r => rw [cocycleWalkSum, ih]; rfl
      rw [h0, walkSum_linear] at h
      linarith
  obtain ⟨z₁, hz₁, hz₁L, -, hz₁M⟩ := exists_bounded_cocycle_extending hsub hk hz hz₀ hb
    (M := cramerBound ((c.1 + 1) * (c.1 + 1) + (c.1 + 1) + 1) (M + 3) + M)
    (fun u v => (hzM u v).trans (Nat.le_add_right _ _))
    (fun u v huv => (hbM u v huv).trans (Nat.le_add_left _ _)) hclass
    fun u l hl => (hzb u l hl).symm
  exact ⟨z₁, hz₁, hz₁L, hz₁M⟩

/-- The bound of `exists_bounded_cocycle_of_frontier` takes eleven storeys over its data. -/
theorem frontierCocycle_le {k x n M : ℕ} (hx : 10 ≤ x) (hn : n ≤ iteratedExp k x)
    (hM : M ≤ iteratedExp k x) :
    5 * (n + 2) * (cramerBound ((n + 1) * (n + 1) + (n + 1) + 1) (M + 3) + M + 1) ≤
      iteratedExp (k + 11) x := by
  have hx0 : 0 < x := by omega
  have hb : iteratedExp k x + 5 ≤ iteratedExp (k + 1) x := by
    have := two_mul_iteratedExp_le k hx0
    have := self_le_iteratedExp k x
    omega
  have hsq : (n + 1) * (n + 1) + (n + 1) + 1 ≤ iteratedExp (k + 3) x := calc
    _ ≤ (n + 2) * (n + 2) := by linarith [sq_nonneg (n : ℤ)]
    _ ≤ iteratedExp (k + 1 + 2) x := iteratedExp_mul_le hx0 (by omega) (by omega)
  set N := (n + 1) * (n + 1) + (n + 1) + 1
  have hmono : ∀ {j}, j ≤ k + 11 → iteratedExp j x ≤ iteratedExp (k + 11) x := fun h =>
    iteratedExp_le_iteratedExp h le_rfl
  have hM4 : M + 3 + 1 ≤ iteratedExp (k + 3) x :=
    (show M + 3 + 1 ≤ iteratedExp (k + 1) x by omega).trans
      (iteratedExp_le_iteratedExp (by omega) le_rfl)
  have hfac : N.factorial ≤ iteratedExp (k + 3 + 3) x :=
    (Nat.factorial_le_pow N).trans (iteratedExp_pow_le hx0 hsq hsq)
  have hcr : cramerBound N (M + 3) ≤ iteratedExp (k + 3 + 3 + 2) x :=
    iteratedExp_mul_le hx0 hfac (iteratedExp_pow_le hx0 hM4 hsq)
  have hsum : cramerBound N (M + 3) + M + 1 ≤ iteratedExp (k + 9) x := by
    have h1 := two_mul_iteratedExp_le (k + 8) hx0
    have h2 := iteratedExp_le_iteratedExp (show k + 1 ≤ k + 8 by omega) (le_refl x)
    rw [show k + 3 + 3 + 2 = k + 8 by rfl] at hcr
    rw [show k + 8 + 1 = k + 9 by rfl] at h1
    omega
  have h5 : 5 * (n + 2) ≤ iteratedExp (k + 9) x :=
    (iteratedExp_mul_le hx0 (show 5 ≤ iteratedExp (k + 1) x by omega)
      (show n + 2 ≤ iteratedExp (k + 1) x by omega)).trans
      (iteratedExp_le_iteratedExp (by omega) le_rfl)
  exact iteratedExp_mul_le hx0 h5 hsum

end LowDimensionalTopology.Tower
