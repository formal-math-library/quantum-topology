/-
Singular chains of the cylinder over a closed oriented manifold, and the values of a cocycle on
their images under homotopies.
-/
import Canon.Bordism.FundamentalCycle
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.FiniteGauge.IntegrationLine
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Mathlib.Topology.Homotopy.Basic

/-!
# Chains of the cylinder over a closed oriented manifold

Let `Y` be a closed oriented manifold of dimension `d`.  The cylinder `[0, 1] × Y` has the two
ends `y ↦ (0, y)` and `y ↦ (1, y)`.

## Main results

* `AlgebraicTopology.prismOperator_comp`, `AlgebraicTopology.prismOperator_singularChainPush`:
  the prism operator is natural in the homotopy.
* `BordismB.exists_boundary_eq_of_interval_prod`: a cycle of degree `d + 1` of the cylinder is a
  boundary.
* `BordismB.nonempty_chainBetween_cylinder`: between fundamental cycles on the two ends there is
  a chain of the cylinder.
* `BordismB.boundary_half_add_half`: two such chains, one after the other, give one on the
  cylinder of double length, reparametrised.
* `FiniteGauge.chainPhase_eq_of_boundary_eq_cylinder`: a cocycle of degree `d + 1` on the
  cylinder takes the same value on two chains with the same boundary.
* `FiniteGauge.chainPhase_homotopySlice_eq`: for a family of maps from the cylinder to a space,
  constant on the two ends, the value of a cocycle of the space on the image of a chain between
  cycles on the ends does not depend on the parameter.
* `AlgebraicTopology.exists_concat`: two homotopies, the second starting where the first ends,
  are the two halves of one.
-/

open AlgebraicTopology
open scoped Manifold

noncomputable section

namespace AlgebraicTopology

section Prism

variable {X X' Z Z' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Z]
  [TopologicalSpace Z']

/-- The prism operator of a composition `g ∘ H` is the prism operator of `H` followed by the
map of chains induced by `g`. -/
theorem prismOperator_comp (g : C(Z, Z')) (H : C(unitInterval × X,
    Z)) (n : ℕ) (c : singularChain X n) :
    prismOperator (g.comp H) n c = singularChainPush (n + 1) g (prismOperator H n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single s a =>
    rw [prismOperator_single, prismOperator_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, singularChainPush_single]
    congr 2

/-- The prism operator of `H` on the image of a chain under a map `k` is the prism operator of
`(t, x) ↦ H (t, k x)` on the chain. -/
theorem prismOperator_singularChainPush (H : C(unitInterval × X', Z)) (k : C(X, X')) (n : ℕ)
    (c : singularChain X n) :
    prismOperator H n (singularChainPush n k c) =
      prismOperator (H.comp ((ContinuousMap.id unitInterval).prodMap k)) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => simp only [map_add, hc, hc']
  | single s a =>
    rw [singularChainPush_single, prismOperator_single, prismOperator_single]
    congr 1

/-- The identity map does not change a singular chain. -/
theorem singularChainPush_id' (n : ℕ) (c : singularChain X n) :
    singularChainPush n (ContinuousMap.id X) c = c := by
  have h : singularSimplexMap n (ContinuousMap.id X) = id :=
    funext fun s => SingularSimplex.ext_toMap fun _ => rfl
  rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]

/-- The prism over a cycle along the projection of the cylinder `[0, 1] × X` to `X` is a
cycle. -/
theorem singularChainBoundary_prismOperator_snd {n : ℕ} {y : singularChain X n}
    (hy : singularChainBoundary X n y = 0) :
    singularChainBoundary X (n + 1)
      (prismOperator (ContinuousMap.snd : C(unitInterval × X, X)) n y) = 0 := by
  have h1 : ∀ t : unitInterval, homotopySlice (ContinuousMap.snd : C(unitInterval × X, X)) t =
      ContinuousMap.id X :=
    fun t => rfl
  cases n with
  | zero =>
    rw [singularChainBoundary_prismOperator_zero, h1, h1, sub_self]
  | succ m =>
    rw [singularChainBoundary_prismOperator_succ, h1, h1, sub_self, hy, map_zero, sub_zero]

end Prism

section Concat

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- The first half of the unit interval: `t ↦ t / 2`. -/
def halfFst : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

/-- The second half of the unit interval: `t ↦ (t + 1) / 2`. -/
def halfSnd : C(unitInterval, unitInterval) :=
  ⟨fun t => ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by fun_prop⟩

/-- Every time is in the first or in the second half. -/
theorem exists_halfFst_or_halfSnd (u : unitInterval) : (∃ t, halfFst t = u) ∨ ∃ t, halfSnd t = u :=
    by
  by_cases h : (u : ℝ) ≤ 1 / 2
  · exact Or.inl ⟨⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1]⟩,
      Subtype.ext (by change 2 * (u : ℝ) / 2 = u; ring)⟩
  · exact Or.inr ⟨⟨2 * (u : ℝ) - 1, by constructor <;> linarith [u.2.2]⟩,
      Subtype.ext (by change (2 * (u : ℝ) - 1 + 1) / 2 = u; ring)⟩

/-- **Concatenation.**  Two homotopies `K₁`, `K₂`, the second starting where the first ends, are
the first and the second half of one homotopy. -/
theorem exists_concat (K₁ K₂ : C(unitInterval × X, Z)) (h : ∀ x, K₁ (1, x) = K₂ (0, x)) :
    ∃ K : C(unitInterval × X, Z), (∀ t x, K (halfFst t, x) = K₁ (t, x)) ∧
      ∀ t x, K (halfSnd t, x) = K₂ (t, x) := by
  let ι : unitInterval → C(X, unitInterval × X) := fun t => (ContinuousMap.const X t).prodMk
      (ContinuousMap.id X)
  let F : ContinuousMap.Homotopy (K₁.comp (ι 0)) (K₁.comp (ι 1)) :=
    { toContinuousMap := K₁
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  let G : ContinuousMap.Homotopy (K₁.comp (ι 1)) (K₂.comp (ι 1)) :=
    { toContinuousMap := K₂
      map_zero_left := fun x => (h x).symm
      map_one_left := fun _ => rfl }
  refine ⟨(F.trans G).toContinuousMap, fun t x => ?_, fun t x => ?_⟩
  · have h1 : ((halfFst t : unitInterval) : ℝ) ≤ 1 / 2 := by
      change (t : ℝ) / 2 ≤ 1 / 2
      linarith [t.2.2]
    change (F.trans G) (halfFst t, x) = K₁ (t, x)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h2
    · refine congrArg (fun u : unitInterval => K₁ (u, x)) (Subtype.ext ?_)
      change 2 * ((t : ℝ) / 2) = t
      ring
    · exact absurd h1 h2
  · change (F.trans G) (halfSnd t, x) = K₂ (t, x)
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs with h1
    · have ht : (t : ℝ) = 0 := by
        have h2 : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := h1
        linarith [t.2.1]
      obtain rfl : t = 0 := Subtype.ext ht
      refine (congrArg (fun u : unitInterval => K₁ (u, x)) (Subtype.ext ?_)).trans (h x)
      change 2 * ((((0 : unitInterval) : ℝ) + 1) / 2) = ((1 : unitInterval) : ℝ)
      norm_num
    · refine congrArg (fun u : unitInterval => K₂ (u, x)) (Subtype.ext ?_)
      change 2 * (((t : ℝ) + 1) / 2) - 1 = t
      ring

end Concat

end AlgebraicTopology

namespace BordismB

variable {d : ℕ} (Y : ClosedOrientedManifold d)

/-- **The cylinder over a closed manifold of dimension `d` has no cycles of degree `d + 1` up
to boundaries**: the cylinder retracts onto the manifold, which has no homology above its
dimension. -/
theorem exists_boundary_eq_of_interval_prod {c : singularChain (unitInterval × Y.carrier) (d + 1)}
    (hc : singularChainBoundary (unitInterval × Y.carrier) (d + 1) c = 0) :
    ∃ b : singularChain (unitInterval × Y.carrier) (d + 2),
      singularChainBoundary (unitInterval × Y.carrier) (d + 2) b = c := by
  set ι : C(Y.carrier, unitInterval × Y.carrier) :=
    (ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk (ContinuousMap.id Y.carrier)
  let H : C(unitInterval × (unitInterval × Y.carrier), unitInterval × Y.carrier) :=
    ⟨fun p => (p.1 * p.2.1, p.2.2), by fun_prop⟩
  have h1 : homotopySlice H 1 = ContinuousMap.id _ := by
    ext1 p
    exact Prod.ext (one_mul _) rfl
  have h0 : homotopySlice H 0 = ι.comp ContinuousMap.snd := by
    ext1 p
    exact Prod.ext (zero_mul _) rfl
  have hP := singularChainBoundary_prismOperator_succ H d c
  rw [hc, map_zero, sub_zero, h1, singularChainPush_id', h0, singularChainPush_comp] at hP
  have hcyc : singularChainBoundary Y.carrier (d + 1)
      (singularChainPush (d + 1) ContinuousMap.snd c) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc, map_zero]
  obtain ⟨b₀, hb₀⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 d) (M := Y.carrier)
    (i := d + 1) (by simp) hcyc
  refine ⟨prismOperator H (d + 1) c + singularChainPush (d + 2) ι b₀, ?_⟩
  have hpush := singularChainBoundary_singularChainPush (d + 2) ι b₀
  rw [map_add, hP, hpush]
  change c - singularChainPush (d + 1) ι (singularChainPush (d + 1) ContinuousMap.snd c) +
    singularChainPush (d + 1) ι (singularChainBoundary Y.carrier (d + 2) b₀) = c
  rw [hb₀]
  abel

/-- **Between fundamental cycles on the two ends of the cylinder there is a chain**: the prism
over the first cycle, plus a chain between the two cycles carried to the end `1`. -/
theorem nonempty_chainBetween_cylinder (y₀ y₁ : FundamentalCycle Y) :
    Nonempty (ChainBetween
      (y₀.push ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))
      (y₁.push ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
        (ContinuousMap.id Y.carrier)))) := by
  obtain ⟨a, ha⟩ := Manifold.IsFundamentalCycle.exists_boundary_eq_sub y₀.isFundamentalCycle
    y₁.isFundamentalCycle
  set ι : unitInterval → C(Y.carrier, unitInterval × Y.carrier) := fun t =>
    (ContinuousMap.const Y.carrier t).prodMk (ContinuousMap.id Y.carrier) with hι
  have hs : ∀ t : unitInterval, homotopySlice (ContinuousMap.id (unitInterval × Y.carrier)) t =
      ι t := fun t => rfl
  have hP : singularChainBoundary (unitInterval × Y.carrier) (d + 1)
      (prismOperator (ContinuousMap.id (unitInterval × Y.carrier)) d y₀.chain) =
      singularChainPush d (ι 1) y₀.chain - singularChainPush d (ι 0) y₀.chain := by
    have hy₀ := y₀.isFundamentalCycle.boundary_eq_zero
    cases d with
    | zero => rw [singularChainBoundary_prismOperator_zero, hs, hs]
    | succ m => rw [singularChainBoundary_prismOperator_succ, hs, hs, hy₀, map_zero, sub_zero]
  refine ⟨⟨prismOperator (ContinuousMap.id (unitInterval × Y.carrier)) d y₀.chain +
    singularChainPush (d + 1) (ι 1) a, ?_⟩⟩
  have hpush := singularChainBoundary_singularChainPush (d + 1) (ι 1) a
  rw [map_add, hP, hpush]
  change singularChainPush d (ι 1) y₀.chain - singularChainPush d (ι 0) y₀.chain +
    singularChainPush d (ι 1) (singularChainBoundary Y.carrier (d + 1) a) =
    singularChainPush d (ι 1) y₁.chain - singularChainPush d (ι 0) y₀.chain
  rw [ha, map_sub]
  abel

/-- **Two chains of the cylinder, one after the other.**  The image of a chain from `y₀` on the
end `0` to `y₁` on the end `1` under `(t, y) ↦ (t / 2, y)`, plus the image of a chain from `y₁`
on the end `0` to `y₂` on the end `1` under `(t, y) ↦ ((t + 1) / 2, y)`, is a chain from `y₀`
on the end `0` to `y₂` on the end `1`. -/
theorem boundary_half_add_half {X : Type} [TopologicalSpace X] {y₀ y₁ y₂ : singularChain X d}
    {x₁ x₂ : singularChain (unitInterval × X) (d + 1)}
    (h₁ : singularChainBoundary (unitInterval × X) (d + 1) x₁ =
      singularChainPush d ((ContinuousMap.const X (1 : unitInterval)).prodMk
          (ContinuousMap.id X)) y₁ -
        singularChainPush d ((ContinuousMap.const X (0 : unitInterval)).prodMk
            (ContinuousMap.id X)) y₀)
    (h₂ : singularChainBoundary (unitInterval × X) (d + 1) x₂ =
      singularChainPush d ((ContinuousMap.const X (1 : unitInterval)).prodMk
          (ContinuousMap.id X)) y₂ -
        singularChainPush d ((ContinuousMap.const X (0 : unitInterval)).prodMk
            (ContinuousMap.id X)) y₁) :
    singularChainBoundary (unitInterval × X) (d + 1)
        (singularChainPush (d + 1) (halfFst.prodMap (ContinuousMap.id X)) x₁ +
          singularChainPush (d + 1) (halfSnd.prodMap (ContinuousMap.id X)) x₂) =
      singularChainPush d ((ContinuousMap.const X (1 : unitInterval)).prodMk
          (ContinuousMap.id X)) y₂ -
        singularChainPush d ((ContinuousMap.const X (0 : unitInterval)).prodMk
            (ContinuousMap.id X)) y₀ := by
  set ι : unitInterval → C(X, unitInterval × X) := fun t => (ContinuousMap.const X t).prodMk
      (ContinuousMap.id X)
  have e1 : (halfFst.prodMap (ContinuousMap.id X)).comp (ι 0) = ι 0 := by
    ext1 x
    exact Prod.ext (Subtype.ext (by
      change ((0 : unitInterval) : ℝ) / 2 = ((0 : unitInterval) : ℝ)
      norm_num)) rfl
  have e2 : (halfFst.prodMap (ContinuousMap.id X)).comp (ι 1) =
      (halfSnd.prodMap (ContinuousMap.id X)).comp (ι 0) := by
    ext1 x
    exact Prod.ext (Subtype.ext (by
      change ((1 : unitInterval) : ℝ) / 2 = (((0 : unitInterval) : ℝ) + 1) / 2
      norm_num)) rfl
  have e3 : (halfSnd.prodMap (ContinuousMap.id X)).comp (ι 1) = ι 1 := by
    ext1 x
    exact Prod.ext (Subtype.ext (by
      change (((1 : unitInterval) : ℝ) + 1) / 2 = ((1 : unitInterval) : ℝ)
      norm_num)) rfl
  have hp₁ := singularChainBoundary_singularChainPush (d + 1)
    (halfFst.prodMap (ContinuousMap.id X)) x₁
  have hp₂ := singularChainBoundary_singularChainPush (d + 1)
    (halfSnd.prodMap (ContinuousMap.id X)) x₂
  rw [map_add, hp₁, hp₂]
  change singularChainPush d (halfFst.prodMap (ContinuousMap.id X))
      (singularChainBoundary (unitInterval × X) (d + 1) x₁) +
    singularChainPush d (halfSnd.prodMap (ContinuousMap.id X))
      (singularChainBoundary (unitInterval × X) (d + 1) x₂) = _
  rw [h₁, h₂, map_sub, map_sub, ← singularChainPush_comp, ← singularChainPush_comp,
    ← singularChainPush_comp, ← singularChainPush_comp, e1, e2, e3]
  abel

end BordismB

namespace FiniteGauge

open BordismB

variable {d : ℕ} (Y : ClosedOrientedManifold d)

/-- A cocycle of degree `d + 1` on the cylinder over a closed manifold of dimension `d` takes
the same value on two chains with the same boundary. -/
theorem chainPhase_eq_of_boundary_eq_cylinder
    {φ : singularCochain (unitInterval × Y.carrier) (Additive Circle) (d + 1)}
    (hφ : singularCoboundary ℤ (unitInterval × Y.carrier) (Additive Circle) (d + 1) φ = 0)
    {x x' : singularChain (unitInterval × Y.carrier) (d + 1)}
    (h : singularChainBoundary (unitInterval × Y.carrier) (d + 1) x =
      singularChainBoundary (unitInterval × Y.carrier) (d + 1) x') :
    chainPhase φ x = chainPhase φ x' := by
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_interval_prod Y (c := x - x')
    (by rw [map_sub, h, sub_self])
  have h1 : chainPhase φ (x - x') = 1 := by
    rw [← hb]
    exact chainPhase_boundary_eq_one hφ b
  rw [chainPhase_sub_right, div_eq_one] at h1
  exact h1

variable {B : Type} [TopologicalSpace B] {α : singularCochain B (Additive Circle) (d + 1)}

/-- For a family `K (s, ·)` of maps from the cylinder over a closed manifold `Y` of dimension
`d` to a space that does not depend on `s` on the end at the time `t`, a cocycle of degree
`d + 1` takes the value `1` on the prism over a cycle of `Y` on that end. -/
theorem chainPhase_prismOperator_end
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    (K : C(unitInterval × (unitInterval × Y.carrier), B)) (t : unitInterval) (f : C(Y.carrier, B))
    (hK : ∀ (s : unitInterval) y, K (s, (t, y)) = f y) {y : singularChain Y.carrier d}
    (hy : singularChainBoundary Y.carrier d y = 0) :
    chainPhase α (prismOperator K d (singularChainPush d
      ((ContinuousMap.const Y.carrier t).prodMk (ContinuousMap.id Y.carrier)) y)) = 1 := by
  have e : K.comp ((ContinuousMap.id unitInterval).prodMap
      ((ContinuousMap.const Y.carrier t).prodMk (ContinuousMap.id Y.carrier))) =
      f.comp (ContinuousMap.snd : C(unitInterval × Y.carrier, Y.carrier)) := by
    ext1 p
    exact hK p.1 p.2
  rw [prismOperator_singularChainPush, e, prismOperator_comp]
  obtain ⟨b, hb⟩ := Manifold.exists_boundary_eq_of_finrank_lt (I := 𝓡 d) (M := Y.carrier)
    (i := d + 1) (by simp) (singularChainBoundary_prismOperator_snd hy)
  rw [← hb]
  have hpush := singularChainBoundary_singularChainPush (d + 2) f b
  have h2 : singularChainPush (d + 1) f (singularChainBoundary Y.carrier (d + 2) b) =
      singularChainBoundary B (d + 2) (singularChainPush (d + 2) f b) := hpush.symm
  rw [h2]
  exact chainPhase_boundary_eq_one hα _

/-- **The value of a cocycle on a chain of the cylinder does not change along a family of maps
that is constant on the two ends.**  Let `K (s, ·)` be a continuous family of maps from the
cylinder `[0, 1] × Y` over a closed manifold of dimension `d` to a space `B` with
`K (s, (0, y)) = f y` and `K (s, (1, y)) = f' y` for all `s`, and let `x` be a chain of the
cylinder whose boundary is a cycle `y₁` on the end `1` minus a cycle `y₀` on the end `0`.  Then a
cocycle of degree `d + 1` of `B` has the same value on the images of `x` under `K (1, ·)` and
`K (0, ·)`. -/
theorem chainPhase_homotopySlice_eq
    (hα : singularCoboundary ℤ B (Additive Circle) (d + 1) α = 0)
    (K : C(unitInterval × (unitInterval × Y.carrier), B)) (f f' : C(Y.carrier, B))
    (hK0 : ∀ (s : unitInterval) y, K (s, (0, y)) = f y) (hK1 : ∀ (s : unitInterval) y, K (s, (1,
      y)) = f' y)
    {y₀ y₁ : singularChain Y.carrier d} (hy₀ : singularChainBoundary Y.carrier d y₀ = 0)
    (hy₁ : singularChainBoundary Y.carrier d y₁ = 0)
    {x : singularChain (unitInterval × Y.carrier) (d + 1)}
    (hx : singularChainBoundary (unitInterval × Y.carrier) (d + 1) x =
      singularChainPush d
          ((ContinuousMap.const Y.carrier (1 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)) y₁ -
        singularChainPush d
          ((ContinuousMap.const Y.carrier (0 : unitInterval)).prodMk
            (ContinuousMap.id Y.carrier)) y₀) :
    chainPhase α (singularChainPush (d + 1) (homotopySlice K 1) x) =
      chainPhase α (singularChainPush (d + 1) (homotopySlice K 0) x) := by
  have hP := singularChainBoundary_prismOperator_succ K d x
  set bd : singularChain B (d + 1) :=
    singularChainBoundary B (d + 2) (prismOperator K (d + 1) x) with hbd
  have hbd1 : chainPhase α bd = 1 := chainPhase_boundary_eq_one hα _
  have hsum : singularChainPush (d + 1) (homotopySlice K 1) x =
      singularChainPush (d + 1) (homotopySlice K 0) x + bd +
        prismOperator K d (singularChainBoundary (unitInterval × Y.carrier) (d + 1) x) := by
    rw [hP]
    abel
  rw [hsum, chainPhase_add_right, chainPhase_add_right, hbd1, hx,
    map_sub, chainPhase_sub_right, chainPhase_prismOperator_end Y hα K 1 f' hK1 hy₁,
    chainPhase_prismOperator_end Y hα K 0 f hK0 hy₀]
  simp

end FiniteGauge
