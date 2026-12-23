import Canon.Geometry.Manifold.Symplectic.StableDisc
import Canon.Geometry.Manifold.Symplectic.HolomorphicDisc.Sanity
import Canon.Geometry.Manifold.Symplectic.Tame.Sanity
import Canon.Geometry.Manifold.SmoothConvergence.Sanity
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.StableLimit
import Canon.Models.NodalDiscModel
import Canon.Models.SmoothConvergenceModel
import Canon.Models.SymplecticPlane
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Tests for nodal discs, their stability and Gromov convergence

Trees are connected along their discs and join them at boundary points, spheres at interior
points.  The numbers of nodes a ghost needs are `3` for spheres and, counting interior nodes
twice, for discs.  A constant sequence converges to its disc; the identical disc, seen from the
point `1` of the circle as well, converges to a ghost disc with the identical disc bubbling off,
and not to two ghosts, which would lose its energy.  Its stable limits are the identical disc
alone, up to automorphisms of the disc.
-/

noncomputable section

namespace JHolomorphic.NodalDiscSanity

open Set Metric Filter MeasureTheory Complex AlgebraicTopology
open Canon.Models.NodalDiscModel Canon.Models.SymplecticPlane
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_zero sphereInv_coe_of_ne
  sphereInv_sphereInv continuous_sphereInv)
open scoped Manifold ContDiff Topology

section Shape

/-- Neighbouring discs meet at boundary points, also seen from the other side. -/
theorem node_between_discs (M : Type) (T : NodalDisc M) (i j : Fin T.numDiscs)
    (h : T.tree.Adj (Sum.inl i) (Sum.inl j)) :
    (∀ z : ℂ, T.node (Sum.inl i) (Sum.inl j) = z → ‖z‖ = 1) ∧
      ∀ z : ℂ, T.node (Sum.inl j) (Sum.inl i) = z → ‖z‖ = 1 := by
  obtain ⟨z, hz, e⟩ := T.node_disc_disc i j h
  obtain ⟨w, hw, f⟩ := T.node_disc_disc j i h.symm
  exact ⟨fun z' h' => OnePoint.coe_injective (e.symm.trans h') ▸ hz,
    fun z' h' => OnePoint.coe_injective (f.symm.trans h') ▸ hw⟩

/-- A sphere meets a disc at an interior point of the disc. -/
theorem node_disc_sphere_interior (M : Type) (T : NodalDisc M) (i : Fin T.numDiscs)
    (j : Fin T.numSpheres) (h : T.tree.Adj (Sum.inl i) (Sum.inr j)) (z : ℂ)
    (hz : T.node (Sum.inl i) (Sum.inr j) = z) : ‖z‖ < 1 := by
  obtain ⟨w, hw, e⟩ := T.node_disc_sphere i j h
  exact OnePoint.coe_injective (e.symm.trans hz) ▸ hw

/-- A nodal disc with a single disc has no node on the unit circle. -/
theorem norm_lt_one_of_mem_nodes (M : Type) (T : NodalDisc M) (h1 : T.numDiscs = 1)
    (i : Fin T.numDiscs) (z : ℂ) (hz : (z : OnePoint ℂ) ∈ T.nodes (Sum.inl i)) : ‖z‖ < 1 := by
  obtain ⟨α, hα, e⟩ := hz
  rcases α with i' | j
  · obtain rfl : i = i' := Fin.ext (by omega)
    exact absurd hα (T.tree.irrefl (v := Sum.inl i))
  · exact node_disc_sphere_interior M T i j hα z e

/-- If every component is constant they all have one value, as neighbours agree and the tree is
connected. -/
theorem exists_common_value (M : Type) (T : NodalDisc M) (h : ∀ α, T.IsConstant α) :
    ∃ p, (∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, T.disc i z = p) ∧ ∀ j x, T.sphere j x = p := by
  let P : Fin T.numDiscs ⊕ Fin T.numSpheres → M → Prop := fun α p =>
    Sum.elim (fun i => ∀ z ∈ closedBall (0 : ℂ) 1, T.disc i z = p) (fun j => ∀ x, T.sphere j x = p) α
  have hval : ∀ α β, T.tree.Adj α β → ∀ p, P α p →
      Sum.elim (fun i x => T.disc i (x.elim 0 id)) T.sphere α (T.node α β) = p := by
    rintro (i | j) β hab p hp
    · have hn : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ T.node (Sum.inl i) β = z := by
        rcases β with i' | j'
        · obtain ⟨z, hz, e⟩ := T.node_disc_disc i i' hab
          exact ⟨z, hz.le, e⟩
        · obtain ⟨z, hz, e⟩ := T.node_disc_sphere i j' hab
          exact ⟨z, hz.le, e⟩
      obtain ⟨z, hz, e⟩ := hn
      rw [e]
      exact hp z (mem_closedBall_zero_iff.2 hz)
    · exact hp _
  have hex : ∀ α, ∃ p, P α p := by
    rintro (i | j)
    · exact h (Sum.inl i)
    · exact h (Sum.inr j)
  have hstep : ∀ α β, T.tree.Adj α β → ∀ p, P α p → P β p := fun α β hab p hp => by
    obtain ⟨q, hq⟩ := hex β
    have hpq : p = q := (hval α β hab p hp).symm.trans
      ((T.node_value α β hab).trans (hval β α hab.symm q hq))
    exact hpq ▸ hq
  obtain ⟨⟨_, i₀, _⟩⟩ := T.connected_discs.nonempty
  obtain ⟨p, hp⟩ := hex (Sum.inl i₀)
  have hwalk : ∀ α β, T.tree.Walk α β → P α p → P β p := fun α β w hα => by
    induction w with
    | nil => exact hα
    | cons hab _ ih => exact ih (hstep _ _ hab p hα)
  have hall : ∀ α, P α p := fun α => by
    obtain ⟨w⟩ := T.isTree.connected.preconnected (Sum.inl i₀) α
    exact hwalk _ α w hp
  exact ⟨p, fun i => hall (Sum.inl i), fun j => hall (Sum.inr j)⟩

/-- A constant sphere of a stable nodal disc carries three different nodes. -/
theorem three_le_ncard_nodes (M : Type) (T : NodalDisc M) (h : T.IsStable) (j : Fin T.numSpheres)
    (hj : T.IsConstant (Sum.inr j)) : 3 ≤ (T.nodes (Sum.inr j)).ncard := by
  rw [NodalDisc.nodes, (T.node_injOn _).ncard_image]
  exact (h.1 j).resolve_left (not_not_intro hj)

/-- Two discs of a nodal disc with just two discs are neighbours: no sphere separates them. -/
theorem adj_of_two_discs (M : Type) (T : NodalDisc M) (i j : Fin T.numDiscs) (hij : i ≠ j)
    (h2 : ∀ k, k = i ∨ k = j) : T.tree.Adj (Sum.inl i) (Sum.inl j) := by
  obtain ⟨p⟩ := T.connected_discs.preconnected ⟨Sum.inl i, i, rfl⟩ ⟨Sum.inl j, j, rfl⟩
  have hp : ¬ p.Nil := fun h => hij (Sum.inl_injective (congrArg Subtype.val h.eq))
  obtain ⟨k, hk⟩ := p.snd.2
  have hadj : T.tree.Adj (Sum.inl i) p.snd.1 := p.adj_snd hp
  rw [← hk] at hadj
  rcases h2 k with rfl | rfl
  · exact absurd hadj (T.tree.irrefl (v := Sum.inl k))
  · exact hadj

/-- There is a disc. -/
theorem numDiscs_pos (T : NodalDisc ℂ) : 0 < T.numDiscs := by
  obtain ⟨⟨_, i, _⟩⟩ := T.connected_discs.nonempty
  exact Fin.pos i

/-- The balls about nodes are Euclidean in the plane and are `|z| > 1 / ε` about `∞`. -/
theorem mem_nodeBall :
    (((1 / 4 : ℂ) : OnePoint ℂ) ∈ nodeBall ((0 : ℂ) : OnePoint ℂ) (1 / 2) ∧
      OnePoint.infty ∉ nodeBall ((0 : ℂ) : OnePoint ℂ) (1 / 2)) ∧
    OnePoint.infty ∈ nodeBall OnePoint.infty (1 / 2) ∧
      ((3 : ℂ) : OnePoint ℂ) ∈ nodeBall OnePoint.infty (1 / 2) ∧
      ((1 : ℂ) : OnePoint ℂ) ∉ nodeBall OnePoint.infty (1 / 2) := by
  simp [nodeBall, OnePoint.elim_some, OnePoint.elim_infty]
  norm_num

/-- `w ↦ (w + a) / (1 + a w)` preserves the disc; a doubling does not. -/
theorem isDiscAutomorphism_iff_examples :
    IsDiscAutomorphism 1 ∧
      IsDiscAutomorphism (shift (1 / 2) (by norm_num)) ∧
      ¬ IsDiscAutomorphism (scale 2 two_ne_zero) := by
  refine ⟨isDiscAutomorphism_one,
    isDiscAutomorphism_shift (by norm_num [abs_of_pos]) _, fun h => ?_⟩
  have h1 : scale 2 two_ne_zero • ((1 : ℂ) : OnePoint ℂ) ∈ closedDisc :=
    h.subset ⟨_, ⟨1, by simp, rfl⟩, rfl⟩
  rw [scale_smul_coe] at h1
  obtain ⟨z, hz, e⟩ := h1
  rw [OnePoint.coe_eq_coe] at e
  simp [e] at hz

/-- An automorphism maps the closed disc onto itself: halving is none. -/
theorem not_isDiscAutomorphism_of_halving (g : GL (Fin 2) ℂ)
    (hg : ∀ z : ℂ, g • (z : OnePoint ℂ) = ((z / 2 : ℂ) : OnePoint ℂ)) :
    ¬ IsDiscAutomorphism g := fun h => by
  obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := h.symm.subset
    (⟨1, by simp, rfl⟩ : ((1 : ℂ) : OnePoint ℂ) ∈ closedDisc)
  have e' : (w / 2 : ℂ) = 1 := OnePoint.coe_injective ((hg w).symm.trans e)
  rw [mem_closedBall_zero_iff] at hw
  have := congrArg norm e'
  simp at this
  linarith

/-- Composition with a Möbius transformation evaluates at the image point. -/
theorem reparametrise_shift {a : ℝ} (ha : |a| < 1) (h : a ^ 2 ≠ 1) (u : ℂ → ℂ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    reparametrise u (shift a h) (z : OnePoint ℂ) = u ((z + a) / (a * z + 1)) := by
  simp [reparametrise, shift_smul_coe h (shift_denom_ne ha hz), OnePoint.elim_some]

/-- However many non-constant spheres hang on a disc constant at `p`, and wherever they hang, the
nodal disc is collapsed at `p`. -/
theorem isCollapsed_of_nonconstant_spheres (M : Type) (T : NodalDisc M) (p : M)
    (h1 : T.numDiscs = 1) (hd : ∀ i, ∀ z ∈ closedBall (0 : ℂ) 1, T.disc i z = p)
    (hs : ∀ j, ¬ T.IsConstant (Sum.inr j)) : T.IsCollapsed p :=
  ⟨h1, hd, fun j => Or.inl (hs j)⟩

/-- A constant disc with a single node, at an interior point, is not stable. -/
theorem not_isStable_of_one_interior_node (M : Type) (T : NodalDisc M) (i : Fin T.numDiscs)
    (hi : T.IsConstant (Sum.inl i)) (hd : ∀ i', ¬ T.tree.Adj (Sum.inl i) (Sum.inl i'))
    (hs : ∀ j j', T.tree.Adj (Sum.inl i) (Sum.inr j) → T.tree.Adj (Sum.inl i) (Sum.inr j') →
      j = j') : ¬ T.IsStable := fun h => by
  rcases h.2 i with h' | h'
  · exact h' hi
  · have h0 : {i' | T.tree.Adj (Sum.inl i) (Sum.inl i')} = ∅ :=
      eq_empty_of_forall_notMem fun i' => hd i'
    have h1 : {j | T.tree.Adj (Sum.inl i) (Sum.inr j)}.ncard ≤ 1 :=
      (ncard_le_one (toFinite _)).2 fun a ha b hb => hs a b ha hb
    rw [h0, ncard_empty] at h'
    omega

/-- A ghost sphere of a collapsed nodal disc has three nodes at least. -/
theorem three_le_of_isCollapsed (M : Type) (T : NodalDisc M) (p : M) (h : T.IsCollapsed p)
    (j : Fin T.numSpheres) (hj : T.IsConstant (Sum.inr j)) :
    3 ≤ (T.tree.neighborSet (Sum.inr j)).ncard :=
  (h.2.2 j).resolve_left (not_not_intro hj)

/-- A disc with two non-constant spheres on it is stable, whether it is a ghost or not: an
interior node counts twice. -/
theorem isStable_of_two_spheres (M : Type) (T : NodalDisc M) (h1 : T.numDiscs = 1)
    (h2 : T.numSpheres = 2) (hs : ∀ j, ¬ T.IsConstant (Sum.inr j))
    (hadj : ∀ i j, T.tree.Adj (Sum.inl i) (Sum.inr j)) : T.IsStable := by
  refine ⟨fun j => Or.inl (hs j), fun i => Or.inr ?_⟩
  have e : {j | T.tree.Adj (Sum.inl i) (Sum.inr j)} = univ := eq_univ_of_forall fun j => hadj i j
  rw [e, ncard_univ, Nat.card_fin]
  omega

/-- A ghost disc takes one value on the whole closed disc, not only on the circle. -/
theorem eq_centre_of_isConstant (M : Type) (T : NodalDisc M) (i : Fin T.numDiscs)
    (h : T.IsConstant (Sum.inl i)) (z : ℂ) (hz : ‖z‖ ≤ 1) : T.disc i z = T.disc i 0 := by
  obtain ⟨p, hp⟩ := h
  rw [hp z (mem_closedBall_zero_iff.2 hz), hp 0 (by simp)]

end Shape

section Stability

/-- The point `0` of the sphere. -/
def origin : OnePoint ℂ := ((0 : ℂ) : OnePoint ℂ)

/-- A ghost disc at `0` with `d` discs and `s` identical spheres at the points `c`, `a`. -/
abbrev ghostDisc {d s : ℕ} (c : Fin d → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hcinj : Function.Injective c)
    (a : Fin s → ℂ) (ha : ∀ j, ‖a j‖ < 1) (hainj : Function.Injective a) :
    NodalDisc (OnePoint ℂ) :=
  starAtDisc (fun _ => origin) (fun _ z => if z = 1 then origin else OnePoint.infty) c hc hcinj
    (fun _ => 1) (fun _ => norm_one) (fun _ => by simp) (fun _ x => x) a ha hainj
    (fun _ => origin) (fun _ => rfl)

/-- The identical sphere is no ghost. -/
theorem not_const_id : ¬ ∃ p : OnePoint ℂ, ∀ x : OnePoint ℂ, x = p := fun ⟨_, h⟩ =>
  OnePoint.infty_ne_coe (0 : ℂ) ((h _).trans (h _).symm)

/-- A disc is a ghost if it is constant on the closed disc, whatever it is outside. -/
theorem isConstant_single_iff (u : ℂ → ℂ) :
    (single u).IsConstant (Sum.inl 0) ↔ ∃ p, ∀ z ∈ closedBall (0 : ℂ) 1, u z = p :=
  Iff.rfl

/-- A ghost disc is stable exactly when its boundary nodes and twice its interior nodes are at
least three. -/
theorem isStable_ghostDisc_iff {d s : ℕ} (c : Fin d → ℂ) (hc : ∀ i, ‖c i‖ = 1)
    (hcinj : Function.Injective c) (a : Fin s → ℂ) (ha : ∀ j, ‖a j‖ < 1)
    (hainj : Function.Injective a) :
    (ghostDisc c hc hcinj a ha hainj).IsStable ↔ 3 ≤ d + 2 * s := by
  have hd : {i' : Fin (d + 1) | (ghostDisc c hc hcinj a ha hainj).tree.Adj (Sum.inl 0)
      (Sum.inl i')}.ncard = d := by
    have e : {i' : Fin (d + 1) | (ghostDisc c hc hcinj a ha hainj).tree.Adj (Sum.inl 0)
        (Sum.inl i')} = Set.range Fin.succ := by
      ext i
      simp only [ghostDisc, starAtDisc, SimpleGraph.starGraph_adj, mem_ofPred_eq, Fin.range_succ,
        mem_compl_iff, mem_singleton_iff]
      simp [eq_comm]
    rw [e, ncard_range_of_injective (Fin.succ_injective _), Nat.card_fin]
  have hs : {j : Fin s | (ghostDisc c hc hcinj a ha hainj).tree.Adj (Sum.inl 0)
      (Sum.inr j)}.ncard = s := by
    have e : {j : Fin s | (ghostDisc c hc hcinj a ha hainj).tree.Adj (Sum.inl 0)
        (Sum.inr j)} = univ := by
      ext j
      simp [ghostDisc, starAtDisc, SimpleGraph.starGraph_adj]
    rw [e, ncard_univ, Nat.card_fin]
  constructor
  · intro h
    rcases h.2 (0 : Fin (d + 1)) with h0 | h0
    · exact absurd ⟨origin, fun _ _ => rfl⟩ h0
    · rwa [hd, hs] at h0
  · refine fun h => ⟨fun j => Or.inl not_const_id, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact Or.inr (by rwa [hd, hs])
    | succ k =>
      refine Or.inl fun hp => ?_
      obtain ⟨p, hp⟩ := hp
      have h1 := hp 1 (by simp)
      have h0 := hp 0 (by simp)
      simp [origin] at h1 h0
      exact OnePoint.infty_ne_coe (0 : ℂ) (h0.trans h1.symm)

/-- Two boundary nodes or one interior node are too few, three boundary nodes, two interior ones
or one of each are enough. -/
theorem isStable_ghostDisc_examples :
    ¬ (ghostDisc ![1, -1] (fun i => by fin_cases i <;> simp)
        (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num at h)
        ![] (fun j => j.elim0) (fun j => j.elim0)).IsStable ∧
      ¬ (ghostDisc ![] (fun i => i.elim0) (fun i => i.elim0) ![0] (fun j => by simp)
        (fun i j _ => Subsingleton.elim i j)).IsStable ∧
      (ghostDisc ![] (fun i => i.elim0) (fun i => i.elim0) ![0, 1 / 2]
        (fun j => by fin_cases j <;> norm_num)
        (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)).IsStable ∧
      (ghostDisc ![1] (fun i => by simp) (fun i j _ => Subsingleton.elim i j) ![0]
        (fun j => by simp) (fun i j _ => Subsingleton.elim i j)).IsStable := by
  refine ⟨fun h => absurd ((isStable_ghostDisc_iff _ _ _ _ _ _).1 h) (by norm_num),
    fun h => absurd ((isStable_ghostDisc_iff _ _ _ _ _ _).1 h) (by norm_num),
    (isStable_ghostDisc_iff _ _ _ _ _ _).2 (by norm_num),
    (isStable_ghostDisc_iff _ _ _ _ _ _).2 (by norm_num)⟩

/-- A disc at `0`, a ghost sphere at `0` on it and `s` identical spheres on the ghost sphere. -/
abbrev ghostSphere {s : ℕ} (a : Fin s → OnePoint ℂ) (ha : Function.Injective a)
    (hax : ∀ j, a j ≠ OnePoint.infty) : NodalDisc (OnePoint ℂ) :=
  starAtSphere (fun z : ℂ => (z : OnePoint ℂ)) (fun _ => origin) 0 (by simp) OnePoint.infty rfl
    (fun _ x => x) a ha hax (fun _ => origin) (fun _ => rfl)

/-- A ghost sphere is stable exactly when it has at least three nodes. -/
theorem isStable_ghostSphere_iff {s : ℕ} (a : Fin s → OnePoint ℂ) (ha : Function.Injective a)
    (hax : ∀ j, a j ≠ OnePoint.infty) : (ghostSphere a ha hax).IsStable ↔ 2 ≤ s := by
  have hn : ((ghostSphere a ha hax).tree.neighborSet (Sum.inr 0)).ncard = s + 1 := by
    have e : (ghostSphere a ha hax).tree.neighborSet (Sum.inr 0) =
        (Set.range (Sum.map id Fin.succ) : Set (Fin 1 ⊕ Fin (s + 1))) := by
      ext x
      rcases x with i | j
      · simp [Subsingleton.elim i 0, eq_comm]
      · induction j using Fin.cases with
        | zero => simp [Sum.map, Fin.succ_ne_zero]
        | succ k => simp [Sum.map, eq_comm, Fin.succ_ne_zero]
    rw [e, ncard_range_of_injective (Function.Injective.sumMap Function.injective_id
      (Fin.succ_injective _)), Nat.card_sum, Nat.card_fin, Nat.card_fin]
    omega
  constructor
  · intro h
    rcases h.1 (0 : Fin (s + 1)) with h0 | h0
    · exact absurd ⟨origin, fun _ => rfl⟩ h0
    · rw [hn] at h0; omega
  · refine fun h => ⟨fun j => ?_, fun i => Or.inl ?_⟩
    · induction j using Fin.cases with
      | zero => exact Or.inr (by rw [hn]; omega)
      | succ k => exact Or.inl not_const_id
    · rintro ⟨p, hp⟩
      have h1 : ((1 : ℂ) : OnePoint ℂ) = p := hp 1 (by simp)
      have h0 : ((0 : ℂ) : OnePoint ℂ) = p := hp 0 (by simp)
      exact one_ne_zero (OnePoint.coe_injective (h1.trans h0.symm))

/-- A single disc is stable exactly when it is not constant, and collapsed when it is. -/
theorem isStable_single_iff (u : ℂ → ℂ) (p : ℂ) :
    ((single u).IsStable ↔ ¬ ∃ q, ∀ z ∈ closedBall (0 : ℂ) 1, u z = q) ∧
      ((single u).IsCollapsed p ↔ ∀ z ∈ closedBall (0 : ℂ) 1, u z = p) := by
  have h0 : ∀ i : Fin 1, {i' : Fin 1 | (single u).tree.Adj (Sum.inl i) (Sum.inl i')} = ∅ :=
    fun i => by
    ext i'
    simp [single, discWithSpheres, SimpleGraph.starGraph_adj, Subsingleton.elim i i']
  refine ⟨⟨fun h => ?_, fun h => ⟨fun j => j.elim0, fun i => Or.inl h⟩⟩,
    ⟨fun h => h.2.1 (0 : Fin 1), fun h => ⟨rfl, fun _ => h, fun j => j.elim0⟩⟩⟩
  rcases h.2 (0 : Fin 1) with h' | h'
  · exact h'
  · rw [h0] at h'
    simp [single, discWithSpheres] at h'

/-- A constant disc at `0` with `s` spheres `v` attached at the points `a j`. -/
abbrev ghostWith {s : ℕ} (v : OnePoint ℂ → OnePoint ℂ) (hv : v origin = origin) (a : Fin s → ℂ)
    (ha : ∀ j, ‖a j‖ < 1) (hi : Function.Injective a) : NodalDisc (OnePoint ℂ) :=
  discWithSpheres (fun _ => origin) (fun _ => v) a ha hi (fun _ => origin) (fun _ => hv.symm)

/-- The identical map of the sphere fixes `0`. -/
theorem id_origin : (fun x : OnePoint ℂ => x) origin = origin := rfl

/-- A constant disc with one identical sphere is collapsed and unstable; with two of them it is
collapsed and stable.  It is not collapsed with a ghost sphere that has one node, and a
non-constant disc is not. -/
theorem isCollapsed_examples :
    ((ghostWith (fun x => x) id_origin ![0] (fun _ => by simp)
        (fun i j _ => Subsingleton.elim i j)).IsCollapsed origin ∧
      ¬ (ghostWith (fun x => x) id_origin ![0] (fun _ => by simp)
        (fun i j _ => Subsingleton.elim i j)).IsStable) ∧
    ((ghostWith (fun x => x) id_origin ![0, 1 / 2] (fun j => by fin_cases j <;> norm_num)
        (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)).IsCollapsed origin ∧
      (ghostWith (fun x => x) id_origin ![0, 1 / 2] (fun j => by fin_cases j <;> norm_num)
        (fun i j h => by fin_cases i <;> fin_cases j <;> simp at h ⊢)).IsStable) ∧
    ¬ (ghostWith (fun _ => origin) rfl ![0] (fun _ => by simp)
      (fun i j _ => Subsingleton.elim i j)).IsCollapsed origin ∧
    ¬ (single (fun z : ℂ => (z : OnePoint ℂ))).IsCollapsed origin := by
  refine ⟨⟨⟨rfl, fun _ _ _ => rfl, fun j => Or.inl not_const_id⟩, fun h => ?_⟩,
    ⟨⟨rfl, fun _ _ _ => rfl, fun j => Or.inl not_const_id⟩,
      isStable_of_two_spheres _ _ rfl rfl (fun _ => not_const_id) fun i j => ?_⟩,
    fun h => ?_, fun h => ?_⟩
  · rcases h.2 (0 : Fin 1) with h' | h'
    · exact h' ⟨origin, fun _ _ => rfl⟩
    · have e1 : {i' : Fin 1 | (ghostWith (fun x => x) id_origin ![0] (fun _ => by simp)
          (fun i j _ => Subsingleton.elim i j)).tree.Adj (Sum.inl 0) (Sum.inl i')} = ∅ := by
        ext i'
        simp [Subsingleton.elim i' 0]
      rw [e1, ncard_empty] at h'
      have e2 : ∀ S : Set (Fin 1), S.ncard ≤ 1 := fun S =>
        (ncard_le_ncard (subset_univ _)).trans (by simp)
      exact absurd (h'.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (e2 _)) 0)) (by norm_num)
  · simp [Subsingleton.elim i (0 : Fin 1)]
  · rcases h.2.2 (0 : Fin 1) with h' | h'
    · exact h' ⟨origin, fun _ => rfl⟩
    · have e : ∀ S : Set (Fin 1 ⊕ Fin 1), S.ncard ≤ 2 := fun S =>
        (ncard_le_ncard (subset_univ _)).trans (by simp)
      exact absurd (h'.trans (e _)) (by norm_num)
  · have := h.2.1 (0 : Fin 1) 1 (by simp)
    exact one_ne_zero (OnePoint.coe_injective this)

/-- Components of a holomorphic nodal disc are discs on `L` and spheres: the identical disc is
one, a conjugate disc and a sphere that is not smooth at `∞` are not allowed. -/
theorem isHolomorphic_examples :
    (single (fun z : ℂ => z)).IsHolomorphic (mulField I) (sphere (0 : ℂ) 1) ∧
      ¬ (single (fun z : ℂ => starRingEnd ℂ z)).IsHolomorphic (mulField I) (sphere (0 : ℂ) 1) ∧
      ¬ (discWithSpheres (fun _ : ℂ => (0 : ℂ)) (fun _ : Fin 1 => fun x : OnePoint ℂ => x.elim 0 id)
        (fun _ => 0) (fun _ => by simp) (fun i j _ => Subsingleton.elim i j)
        (fun _ => ((0 : ℂ) : OnePoint ℂ)) (fun _ => rfl)).IsHolomorphic (mulField I)
        (univ : Set ℂ) := by
  refine ⟨⟨fun _ => ?_, fun j => j.elim0⟩, fun h => ?_, fun h => ?_⟩
  · have := Sanity.isDisc_pow 1 (c := 1) norm_one
    simpa [single, discWithSpheres] using this
  · exact Sanity.not_isDisc_conj.1 (h.1 (0 : Fin 1))
  · exact Sanity.isSphere_const_and_not.2 (h.2 (0 : Fin 1))

/-- The boundary has to lie in `L`, and no more is asked of `L`: the identical disc is holomorphic
for the sets that contain the unit circle, so not for the empty set. -/
theorem isHolomorphic_id_iff (L : Set ℂ) :
    (single (fun z : ℂ => z)).IsHolomorphic (mulField I) L ↔ sphere (0 : ℂ) 1 ⊆ L :=
  ⟨fun h => (h.1 (0 : Fin 1)).2, fun h =>
    ⟨fun i => ⟨(isHolomorphic_examples.1.1 i).1, h⟩, fun j => j.elim0⟩⟩

open Canon.Models.RiemannSphereOnePoint in
/-- A sphere component that is not constant: the identity of the Riemann sphere, on a ghost disc at
`∞`.  The set `L` has to contain the point `∞` only. -/
theorem isHolomorphic_sphere_iff (L : Set (OnePoint ℂ)) :
    (discWithSpheres (fun _ : ℂ => (OnePoint.infty : OnePoint ℂ)) (fun (_ : Fin 1) x => x)
      (fun _ => 0) (fun _ => by simp) (fun i j _ => Subsingleton.elim i j)
      (fun _ => OnePoint.infty) (fun _ => rfl)).IsHolomorphic (I := 𝓘(ℝ, ℂ))
        (fun _ => (ContinuousLinearMap.mul ℝ ℂ I : ℂ →L[ℝ] ℂ)) L ↔ OnePoint.infty ∈ L := by
  refine ⟨fun h => (h.1 (0 : Fin 1)).2 (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp), fun h =>
    ⟨fun _ => ⟨⟨contMDiffOn_const, fun z hz w => ?_, Sanity.uniqueDiffOn_disc⟩, fun _ _ => h⟩,
      fun _ => Sanity.isSphere_id⟩⟩
  have h0 : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun _ : ℂ => (OnePoint.infty : OnePoint ℂ))
      (closedBall 0 1) z = 0 := mfderivWithin_const
  rw [h0]
  exact (mul_zero I).symm

/-- A holomorphic nodal disc consists of smooth discs with boundary on `L` and continuous spheres,
which satisfy the Cauchy–Riemann equation for `J`. -/
theorem components_of_isHolomorphic (T : NodalDisc ℂ)
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (L : Set ℂ)
    (h : T.IsHolomorphic J L) :
    (∀ i, ContDiffOn ℝ ∞ (T.disc i) (closedBall 0 1) ∧ (∀ z : ℂ, ‖z‖ = 1 → T.disc i z ∈ L) ∧
      ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ (T.disc i) z I = J (T.disc i z) (fderiv ℝ (T.disc i) z 1)) ∧
    ∀ j, ContDiff ℝ ∞ (fun z : ℂ => T.sphere j z) ∧
      ∀ z : ℂ, fderiv ℝ (fun z : ℂ => T.sphere j z) z I =
        J (T.sphere j z) (fderiv ℝ (fun z : ℂ => T.sphere j z) z 1) := by
  refine ⟨fun i => ⟨(h.1 i).1.1.contDiffOn, fun z hz => (h.1 i).2 (mem_sphere_zero_iff_norm.2 hz),
    fun z hz => ?_⟩, fun j => ⟨(contMDiffOn_univ.1 (h.2 j).1.1).contDiff, fun z => ?_⟩⟩
  · have h1 := (h.1 i).1.apply_one (ball_subset_closedBall hz)
    rwa [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)] at h1
  · have h1 := (h.2 j).1.apply_one (mem_univ z)
    rwa [mfderivWithin_eq_fderivWithin, fderivWithin_univ] at h1

/-- The spheres of a holomorphic nodal disc are continuous at infinity. -/
theorem continuousAt_infty_of_isHolomorphic (T : NodalDisc ℂ)
    (J : ∀ x : ℂ, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x) (L : Set ℂ)
    (h : T.IsHolomorphic J L) (j : Fin T.numSpheres) :
    ContinuousAt (fun z : ℂ => T.sphere j (sphereInv (z : OnePoint ℂ))) 0 :=
  (h.2 j).2.1.continuousOn.continuousAt univ_mem

end Stability

section Gromov

/-- The plane with its area form. -/
abbrev plane : SymplecticForm 𝓘(ℝ, ℂ) ℂ := form 1 one_ne_zero

/-- The area of the identical map is the measure. -/
theorem area_id_eq_measure (A : Set ℂ) : plane.area (fun z : ℂ => z) A = volume.real A := by
  have h : ∀ z : ℂ, plane.toFun z ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z) z Complex.I] = 1 := fun z => by
    simp only [mfderiv_eq_fderiv, fderiv_fun_id]
    change plane.toFun z ![(1 : ℂ), Complex.I] = 1
    simp [plane, form_apply]
  simp only [SymplecticForm.area, h, setIntegral_const, smul_eq_mul, mul_one]

/-- The area of the unit disc. -/
theorem measureReal_disc : volume.real (closedBall (0 : ℂ) 1) = Real.pi := by
  simp [measureReal_def, Complex.volume_closedBall]

/-- The only component of a single disc has no nodes. -/
theorem nodes_single (u : ℂ → ℂ) (i : Fin (single u).numDiscs) :
    (single u).nodes (Sum.inl i) = ∅ := by
  change Fin 1 at i
  simp only [NodalDisc.nodes, image_eq_empty]
  ext x
  rcases x with i' | j
  · simp [Subsingleton.elim i i']
  · exact j.elim0

/-- A constant sequence converges to its disc. -/
theorem isGromovLimit_single (u : ℂ → ℂ) (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u (closedBall 0 1)) :
    IsGromovLimit plane (fun _ => u) (single u) := by
  have hno : ∀ α β : Fin 1 ⊕ Fin 0, ¬ (single u).tree.Adj α β := by
    rintro (i | j) (i' | j')
    · simp [Subsingleton.elim i i']
    · exact j'.elim0
    all_goals exact j.elim0
  refine ⟨fun _ _ => 1, fun _ _ => isDiscAutomorphism_one, fun i => ?_, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun α β h => (hno α β h).elim,
    fun α β h => (hno α β h).elim⟩
  have hS : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉ (single u).nodes (Sum.inl i)} =
      closedBall 0 1 := by ext z; rw [mem_ofPred_eq, nodes_single]; simp
  rw [hS]
  refine Manifold.tendstoSmoothlyOn_congr_eventually
    (Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const hu atTop)
    (.of_forall fun n z _ => ?_) (fun z _ => rfl)
  simp [reparametrise]

/-- A constant sequence does not converge to another constant. -/
theorem not_isGromovLimit_const {p q : ℂ} (h : p ≠ q) :
    ¬ IsGromovLimit plane (fun _ _ => p) (single fun _ => q) := by
  rintro ⟨φ, -, hmap, -⟩
  exact h (tendsto_nhds_unique tendsto_const_nhds (Manifold.SmoothConvergenceSanity.tendsto_apply
    (hmap (0 : Fin 1)) (z := 0) ⟨by simp, by rw [nodes_single]; exact notMem_empty _⟩))

/-- Without nodes nothing concentrates: reparametrisations of the identical disc do not converge
to a constant disc. -/
theorem not_isGromovLimit_id_const :
    ¬ IsGromovLimit plane (fun _ z => z) (single fun _ => (1 : ℂ)) := by
  rintro ⟨φ, hauto, hmap, -⟩
  have hS : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
      (z : OnePoint ℂ) ∉ (single fun _ => (1 : ℂ)).nodes (Sum.inl (0 : Fin 1))} =
      closedBall 0 1 := by ext z; rw [mem_ofPred_eq, nodes_single]; simp
  have h := hmap (0 : Fin 1)
  rw [hS] at h
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1
    (Manifold.tendstoUniformlyOn_of_isCompact h (isCompact_closedBall 0 1) subset_rfl) 1
    one_pos).exists
  obtain ⟨_, ⟨z, hz, rfl⟩, (e : φ (Sum.inl (0 : Fin 1)) n • (z : OnePoint ℂ) =
    ((-1 : ℂ) : OnePoint ℂ))⟩ := (hauto (0 : Fin 1) n).symm.subset
    (⟨-1, by simp, rfl⟩ : ((-1 : ℂ) : OnePoint ℂ) ∈ closedDisc)
  have := hn z hz
  simp only [reparametrise] at this
  have e' : (φ (Sum.inl (0 : Fin 1)) n • (z : OnePoint ℂ)).elim 0 id = (-1 : ℂ) := by
    rw [e]; rfl
  rw [e'] at this
  norm_num [single, discWithSpheres, dist_eq_norm] at this

/-- The identical disc seen from `1`: a ghost disc at `1` with the identical disc attached to its
point `-1` at the point `1`. -/
abbrev bubble (B : ℂ → ℂ) (hB : (fun _ : ℂ => (1 : ℂ)) (-1) = B 1) : NodalDisc ℂ :=
  twoDiscs (fun _ => 1) B (-1) 1 (by simp) (by simp) hB

/-- The two components of `bubble` are neighbours, each the only one of the other. -/
theorem adj_bubble (B : ℂ → ℂ) (hB : (fun _ : ℂ => (1 : ℂ)) (-1) = B 1) (α β : Fin 2 ⊕ Fin 0) :
    (bubble B hB).tree.Adj α β ↔
      α = Sum.inl 0 ∧ β = Sum.inl 1 ∨ α = Sum.inl 1 ∧ β = Sum.inl 0 := by
  rcases α with i | j
  · rcases β with i' | j'
    · fin_cases i <;> fin_cases i' <;> simp
    · exact j'.elim0
  · exact j.elim0

/-- Removing its edge leaves each component of `bubble` alone. -/
theorem branchEnergy_bubble' (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ) (B : ℂ → ℂ)
    (hB : (fun _ : ℂ => (1 : ℂ)) (-1) = B 1) :
    (bubble B hB).branchEnergy σ (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) =
        σ.area B (closedBall 0 1) ∧
      (bubble B hB).branchEnergy σ (Sum.inl (1 : Fin 2)) (Sum.inl (0 : Fin 2)) =
        σ.area (fun _ => 1) (closedBall 0 1) := by
  have hbot : ∀ α β : Fin 2 ⊕ Fin 0, (bubble B hB).tree.Adj α β →
      (bubble B hB).tree.deleteEdges {s(α, β)} = ⊥ := by
    intro α β h
    ext γ δ
    simp only [SimpleGraph.deleteEdges_adj, SimpleGraph.bot_adj, iff_false, not_and, not_not,
      mem_singleton_iff, Sym2.eq_iff]
    intro h'
    rcases (adj_bubble B hB α β).1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases (adj_bubble B hB γ δ).1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have h01 := (adj_bubble B hB (Sum.inl 0) (Sum.inl 1)).2 (Or.inl ⟨rfl, rfl⟩)
  have key : ∀ α β : Fin 2 ⊕ Fin 0, (bubble B hB).tree.Adj α β →
      (bubble B hB).branchEnergy σ α β = (bubble B hB).componentEnergy σ β := by
    intro α β h
    classical
    rw [NodalDisc.branchEnergy, Finset.sum_eq_single β]
    · intro γ hγ hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbot α β h,
        SimpleGraph.reachable_bot] at hγ
      exact absurd hγ.symm hne
    · intro hn
      simp at hn
  refine ⟨key _ _ h01, ?_⟩
  rw [key _ _ h01.symm]
  rfl

/-- For the area form the ghost carries nothing. -/
theorem branchEnergy_bubble (B : ℂ → ℂ) (hB : (fun _ : ℂ => (1 : ℂ)) (-1) = B 1) :
    (bubble B hB).branchEnergy plane (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) =
        plane.area B (closedBall 0 1) ∧
      (bubble B hB).branchEnergy plane (Sum.inl (1 : Fin 2)) (Sum.inl (0 : Fin 2)) = 0 :=
  ⟨(branchEnergy_bubble' plane B hB).1, (branchEnergy_bubble' plane B hB).2.trans
    (SymplecticForm.TameSanity.area_const 1 one_ne_zero 1 _)⟩

/-- The nodes of `bubble`. -/
theorem nodes_bubble (B : ℂ → ℂ) (hB : (fun _ : ℂ => (1 : ℂ)) (-1) = B 1) :
    (bubble B hB).nodes (Sum.inl (0 : Fin 2)) = {((-1 : ℂ) : OnePoint ℂ)} ∧
      (bubble B hB).nodes (Sum.inl (1 : Fin 2)) = {((1 : ℂ) : OnePoint ℂ)} := by
  constructor <;>
  · ext x
    rw [NodalDisc.nodes, mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨β, hβ, rfl⟩
      rcases (adj_bubble B hB _ β).1 hβ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp at h ⊢
    · rintro rfl
      first
        | exact ⟨Sum.inl (1 : Fin 2), (adj_bubble B hB _ _).2 (Or.inl ⟨rfl, rfl⟩), rfl⟩
        | exact ⟨Sum.inl (0 : Fin 2), (adj_bubble B hB _ _).2 (Or.inr ⟨rfl, rfl⟩), rfl⟩

/-- The area of a part of the disc that a shift moves into a given ball about `-1`. -/
theorem tendsto_area_concentrated {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => plane.area (fun z : ℂ => z) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        (shift (nearOne n) (nearOne_mem n).2)⁻¹ • (z : OnePoint ℂ) ∈
          nodeBall ((-1 : ℂ) : OnePoint ℂ) ε}) atTop (𝓝 Real.pi) := by
  simp only [area_id_eq_measure]
  have hset : ∀ n : ℕ, {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
      (shift (nearOne n) (nearOne_mem n).2)⁻¹ • (z : OnePoint ℂ) ∈
        nodeBall ((-1 : ℂ) : OnePoint ℂ) ε} =
      closedBall (0 : ℂ) 1 ∩
        (fun z : ℂ => (z + (-nearOne n : ℝ)) / ((-nearOne n : ℝ) * z + 1)) ⁻¹' ball (-1) ε := by
    intro n
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    refine and_congr_right fun hz => ?_
    rw [shift_inv_smul, shift_smul_coe _ (shift_denom_ne (by rw [abs_neg]; exact (nearOne_mem n).1)
      (mem_closedBall_zero_iff.1 hz))]
    simp [nodeBall]
  simp only [hset]
  rw [← measureReal_disc]
  have hfin : volume (closedBall (0 : ℂ) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  refine (ENNReal.tendsto_toReal hfin).comp
    (tendsto_measure_of_ae_tendsto_indicator atTop measurableSet_closedBall
      (fun n => measurableSet_closedBall.inter (measurableSet_ball.preimage (by fun_prop)))
      measurableSet_closedBall hfin (.of_forall fun n => inter_subset_left) ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (1 : ℂ))] with z hz
  simp only [mem_inter_iff, mem_preimage]
  by_cases h1 : z ∈ closedBall (0 : ℂ) 1
  · simp only [h1, true_and, iff_true]
    have hz1 : (z : OnePoint ℂ) ≠ ((-((-1 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by
      simpa using hz
    have ht := tendsto_shift_smul (s := -1) (by norm_num)
      (fun n => by rw [neg_sq]; exact (nearOne_mem n).2) tendsto_nearOne.neg hz1
    have ht' := ht.comp (tendsto_id.prodMk (tendsto_const_nhds (f := atTop)))
    have hnb : OnePoint.some '' ball (-1 : ℂ) ε ∈ 𝓝 (((-1 : ℝ) : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.nhds_coe_eq]
      exact image_mem_map (by simpa using ball_mem_nhds (-1 : ℂ) hε)
    filter_upwards [ht'.eventually hnb] with n hn
    rw [Function.comp_apply, shift_smul_coe _ (shift_denom_ne
      (by rw [abs_neg]; exact (nearOne_mem n).1) (mem_closedBall_zero_iff.1 h1))] at hn
    obtain ⟨w, hw, e⟩ := hn
    exact OnePoint.coe_injective e ▸ hw
  · simp [h1]

/-- The identical disc also converges to a ghost at `1` with the identical disc bubbling off at
`-1`: all the energy passes into the bubble. -/
theorem isGromovLimit_bubble :
    IsGromovLimit plane (fun _ z => z) (bubble (fun z => z) rfl) := by
  refine ⟨fun α n => Sum.elim (fun i => ![shift (nearOne n) (nearOne_mem n).2, 1] i)
      (fun j => j.elim0) α, ?_, ?_, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_, ?_⟩
  · intro i n
    fin_cases i
    · exact isDiscAutomorphism_shift (nearOne_mem n).1 (nearOne_mem n).2
    · exact isDiscAutomorphism_one
  · intro i
    fin_cases i
    · have hS : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉
          (bubble (fun z => z) rfl).nodes (Sum.inl (0 : Fin 2))} =
          closedBall (0 : ℂ) 1 ∩ {-1}ᶜ := by
        ext z; rw [mem_ofPred_eq, (nodes_bubble _ _).1]; simp
      refine cast (congrArg (Manifold.TendstoSmoothlyOn _ _ _ _) hS.symm) ?_
      have hU : IsOpen {x : ℝ × ℂ | (x.1 : ℂ) * x.2 + 1 ≠ 0} :=
        isOpen_ne_fun (by fun_prop) continuous_const
      have hne : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ {-1}ᶜ, z + 1 ≠ 0 := fun z hz h =>
        hz.2 (eq_neg_of_add_eq_zero_left h)
      have hF : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (x.2 + x.1) / ((x.1 : ℂ) * x.2 + 1))
          {x : ℝ × ℂ | (x.1 : ℂ) * x.2 + 1 ≠ 0} := by
        have hc : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1 : ℂ) :=
          ofRealCLM.contDiff.comp contDiff_fst
        simp only [div_eq_mul_inv]
        exact ((contDiff_snd.add hc).contDiffOn).mul
          (((hc.mul contDiff_snd).add contDiff_const).contDiffOn.inv fun x hx => hx)
      have h := Manifold.tendstoSmoothlyOn_of_contDiffOn hU hF
        tendsto_nearOne
        (Sanity.uniqueDiffOn_disc.inter (t := {(-1 : ℂ)}ᶜ) isOpen_compl_singleton)
        (fun z hz => show ((1 : ℝ) : ℂ) * z + 1 ≠ 0 by simpa using hne z hz)
      refine Manifold.tendstoSmoothlyOn_congr_eventually h (.of_forall fun n z hz => ?_)
        (fun z hz => by simp [div_self (hne z hz)])
      exact reparametrise_shift (nearOne_mem n).1 (nearOne_mem n).2 (fun z => z)
        (mem_closedBall_zero_iff.1 hz.1)
    · have hS : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉
          (bubble (fun z => z) rfl).nodes (Sum.inl (1 : Fin 2))} =
          closedBall (0 : ℂ) 1 ∩ {1}ᶜ := by
        ext z; rw [mem_ofPred_eq, (nodes_bubble _ _).2]; simp
      refine cast (congrArg (Manifold.TendstoSmoothlyOn _ _ _ _) hS.symm) ?_
      refine Manifold.tendstoSmoothlyOn_congr_eventually
        (Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const contMDiffOn_id atTop)
        (.of_forall fun n z _ => ?_) (fun z _ => rfl)
      simp [reparametrise]
  · intro α β hadj x hx
    rcases (adj_bubble _ _ α β).1 hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx' : x ≠ ((-((-1 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by simpa using hx
      have ht := tendsto_shift_smul (l := atTop) (s := -1) (by norm_num)
        (fun n => by rw [neg_sq]; exact (nearOne_mem n).2) tendsto_nearOne.neg hx'
      simpa [shift_inv_smul] using ht
    · have hx' : x ≠ ((-((1 : ℝ) : ℂ) : ℂ) : OnePoint ℂ) := by simpa using hx
      have ht := tendsto_shift_smul (l := atTop) (s := 1) (by norm_num)
        (fun n => (nearOne_mem n).2) tendsto_nearOne hx'
      simpa using ht
  · intro α β hadj
    rcases (adj_bubble _ _ α β).1 hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨1, one_pos, fun _ => Real.pi, fun ε hε => ?_, ?_⟩
      · simpa using tendsto_area_concentrated hε.1
      · rw [(branchEnergy_bubble _ _).1, area_id_eq_measure, measureReal_disc]
        exact tendsto_const_nhds
    · refine ⟨1, one_pos, fun ε => volume.real (closedBall (0 : ℂ) 1 ∩ ball 1 ε),
        fun ε _ => ?_, ?_⟩
      · rw [tendsto_congr fun n => area_id_eq_measure _]
        refine tendsto_const_nhds.congr fun n => congrArg volume.real ?_
        ext z
        simp [nodeBall]
      · rw [(branchEnergy_bubble _ _).2]
        refine squeeze_zero (g := fun ε : ℝ => |ε| ^ 2 * Real.pi) (fun _ => measureReal_nonneg)
          (fun ε => ?_) ?_
        · refine (measureReal_mono inter_subset_right measure_ball_lt_top.ne).trans ?_
          rcases le_total ε 0 with h | h
          · simpa [ball_eq_empty.2 h] using mul_nonneg (sq_nonneg ε) Real.pi_pos.le
          · simp [measureReal_def, Complex.volume_ball, h, abs_of_nonneg]
        · have : Tendsto (fun ε : ℝ => |ε| ^ 2 * Real.pi) (𝓝 0) (𝓝 0) := by
            simpa using (((continuous_abs (G := ℝ)).pow 2).mul_const Real.pi).tendsto 0
          exact this.mono_left nhdsWithin_le_nhds

/-- It does not converge to the ghost with a second ghost in place of the bubble: that would
lose the energy `π`. -/
theorem not_isGromovLimit_ghosts :
    ¬ IsGromovLimit plane (fun _ z => z) (bubble (fun _ => 1) rfl) := by
  rintro ⟨φ, hauto, -, -, -, -, hresc, hen⟩
  have h01 := (adj_bubble (fun _ : ℂ => (1 : ℂ)) rfl (Sum.inl 0) (Sum.inl 1)).2
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ε₁, hε₁, m₁, hm₁, hlim₁⟩ := hen _ _ h01
  obtain ⟨ε₂, hε₂, m₂, hm₂, hlim₂⟩ := hen _ _ h01.symm
  rw [(branchEnergy_bubble _ _).1,
    show plane.area (fun _ : ℂ => (1 : ℂ)) (closedBall 0 1) = 0 from
      SymplecticForm.TameSanity.area_const 1 one_ne_zero 1 _] at hlim₁
  rw [(branchEnergy_bubble _ _).2] at hlim₂
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min ε₁ ε₂) ∧ m₁ ε + m₂ ε < Real.pi / 2 :=
    Filter.Eventually.and (Ioo_mem_nhdsGT (lt_min hε₁ hε₂))
      ((by simpa using hlim₁.add hlim₂ : Tendsto (fun ε => m₁ ε + m₂ ε) _ (𝓝 0)).eventually_lt_const
        (by positivity))
  obtain ⟨ε, ⟨hε0, hεlt⟩, hlt⟩ := hev.exists
  have hsum := (hm₁ ε ⟨hε0, hεlt.trans_le (min_le_left _ _)⟩).add
    (hm₂ ε ⟨hε0, hεlt.trans_le (min_le_right _ _)⟩)
  set C : Set (OnePoint ℂ) := OnePoint.some '' (closedBall (0 : ℂ) 1 \ ball 1 ε) with hC
  have hCc : IsCompact C :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image OnePoint.continuous_coe
  have hCev : ∀ᶠ n in atTop, ∀ y ∈ C, ((φ (Sum.inl (0 : Fin 2)) n)⁻¹ *
      φ (Sum.inl (1 : Fin 2)) n) • y ∈ nodeBall ((-1 : ℂ) : OnePoint ℂ) ε := by
    refine hCc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ y ∈ s,
      ((φ (Sum.inl (0 : Fin 2)) n)⁻¹ * φ (Sum.inl (1 : Fin 2)) n) • y ∈
        nodeBall ((-1 : ℂ) : OnePoint ℂ) ε)
      (.of_forall fun _ _ h => h.elim) (fun s t hst ht => ht.mono fun i hi z hz => hi z (hst hz))
      (fun s t hs ht => (hs.and ht).mono fun i hi z hz => hz.elim (hi.1 z) (hi.2 z))
      fun y hy => ?_
    obtain ⟨w, hw, rfl⟩ := hy
    have hne : (w : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) := fun h =>
      hw.2 (by rw [OnePoint.coe_injective h]; exact mem_ball_self hε0)
    have hnb : OnePoint.some '' ball (-1 : ℂ) ε ∈ 𝓝 ((-1 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.nhds_coe_eq]
      exact image_mem_map (ball_mem_nhds _ hε0)
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
      ((hresc _ _ h01 (w : OnePoint ℂ) (by simpa using hne)).eventually hnb)
    exact ⟨{y | Q y}, mem_nhdsWithin_of_mem_nhds hQ, hP.mono fun n hn y hy => hPQ hn hy⟩
  have hge : ∀ᶠ n in atTop, Real.pi ≤
      plane.area (fun z : ℂ => z) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        (φ (Sum.inl (0 : Fin 2)) n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall ((-1 : ℂ) : OnePoint ℂ) ε} +
      plane.area (fun z : ℂ => z) {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        (φ (Sum.inl (1 : Fin 2)) n)⁻¹ • (z : OnePoint ℂ) ∈ nodeBall ((1 : ℂ) : OnePoint ℂ) ε} := by
    filter_upwards [hCev] with n hn
    rw [area_id_eq_measure, area_id_eq_measure, ← measureReal_disc]
    refine (measureReal_mono (fun z hz => ?_)
      (measure_union_lt_top ?_ ?_).ne).trans (measureReal_union_le _ _)
    · by_cases hb : (φ (Sum.inl (1 : Fin 2)) n)⁻¹ • (z : OnePoint ℂ) ∈
          nodeBall ((1 : ℂ) : OnePoint ℂ) ε
      · exact Or.inr ⟨hz, hb⟩
      · obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := (hauto (1 : Fin 2) n).symm.subset
          (⟨z, hz, rfl⟩ : (z : OnePoint ℂ) ∈ closedDisc)
        have e' : (φ (Sum.inl (1 : Fin 2)) n)⁻¹ • (z : OnePoint ℂ) = (w : OnePoint ℂ) := by
          rw [inv_smul_eq_iff]; exact e.symm
        rw [e'] at hb
        have h2 := hn (w : OnePoint ℂ) ⟨w, ⟨hw, fun h => hb ⟨w, h, rfl⟩⟩, rfl⟩
        rw [mul_smul, show φ (Sum.inl (1 : Fin 2)) n • (w : OnePoint ℂ) = z from e] at h2
        exact Or.inl ⟨hz, h2⟩
    all_goals exact (measure_mono fun z hz => hz.1).trans_lt measure_closedBall_lt_top
  have := le_of_tendsto_of_tendsto tendsto_const_nhds hsum hge
  linarith [Real.pi_pos]

/-- The scalings by `1 / (n + 1)`. -/
def shrink (n : ℕ) : GL (Fin 2) ℂ := scale ((1 : ℝ) / (n + 1)) (by positivity)

/-- The value of a shrinking. -/
theorem shrink_smul_coe (n : ℕ) (z : ℂ) :
    shrink n • (z : OnePoint ℂ) = ((((1 : ℝ) / (n + 1) : ℝ) * z : ℂ) : OnePoint ℂ) :=
  scale_smul_coe _ z

/-- A disc and one sphere at its centre, met at the point `∞` of the sphere. -/
abbrev atCentre (g : ℂ → ℂ) (v : OnePoint ℂ → ℂ) (h : g 0 = v OnePoint.infty) : NodalDisc ℂ :=
  discWithSpheres g (fun (_ : Fin 1) => v) (fun _ => 0) (fun _ => by simp)
    (fun i j _ => Subsingleton.elim i j) (fun _ => OnePoint.infty) (fun _ => h)

/-- The nodes of `atCentre`. -/
theorem nodes_atCentre (g : ℂ → ℂ) (v : OnePoint ℂ → ℂ) (h : g 0 = v OnePoint.infty)
    (α : Fin 1 ⊕ Fin 1) : (atCentre g v h).nodes α =
      {Sum.elim (fun _ => ((0 : ℂ) : OnePoint ℂ)) (fun _ => OnePoint.infty) α} := by
  ext x
  rcases α with i | j
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    simp [NodalDisc.nodes, eq_comm, Subsingleton.elim _ (0 : Fin 1)]
  · simp [NodalDisc.nodes, eq_comm]

/-- Shrinkings tend to `0` on compact parts of the sphere less `∞`, their inverses to `∞` on
compact parts of the sphere less `0`. -/
theorem tendsto_shrink :
    (∀ x : OnePoint ℂ, x ≠ OnePoint.infty → Tendsto
      (fun q : ℕ × OnePoint ℂ => shrink q.1 • q.2) (atTop ×ˢ 𝓝 x) (𝓝 ((0 : ℂ) : OnePoint ℂ))) ∧
    ∀ x : OnePoint ℂ, x ≠ ((0 : ℂ) : OnePoint ℂ) → Tendsto
      (fun q : ℕ × OnePoint ℂ => (shrink q.1)⁻¹ • q.2) (atTop ×ˢ 𝓝 x) (𝓝 OnePoint.infty) := by
  have hsm : ∀ x : OnePoint ℂ, x ≠ OnePoint.infty → Tendsto
      (fun q : ℕ × OnePoint ℂ => shrink q.1 • q.2) (atTop ×ˢ 𝓝 x)
      (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd rfl hx
    | coe z =>
      rw [OnePoint.nhds_coe_eq, prod_map_right]
      refine tendsto_map'_iff.2 ?_
      have hr0 : Tendsto (fun n : ℕ => (((1 : ℝ) / (n + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have := (continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [Function.comp_def] using this
      have h : Tendsto (fun q : ℕ × ℂ => (((1 : ℝ) / (q.1 + 1) : ℝ) : ℂ) * q.2) (atTop ×ˢ 𝓝 z)
          (𝓝 0) := by
        simpa using (hr0.comp tendsto_fst).mul (tendsto_snd (f := atTop) (g := 𝓝 z))
      exact ((OnePoint.continuous_coe.tendsto _).comp h).congr fun q =>
        (shrink_smul_coe q.1 q.2).symm
  refine ⟨hsm, fun x hx => ?_⟩
  have h1 : sphereInv x ≠ OnePoint.infty := fun h => hx (by
    rw [← sphereInv_sphereInv x, h, Canon.Models.RiemannSphereOnePoint.sphereInv_infty])
  have h2 := (continuous_sphereInv.tendsto _).comp ((hsm _ h1).comp
    (tendsto_fst.prodMk ((continuous_sphereInv.tendsto x).comp tendsto_snd)))
  simpa [shrink, Function.comp_def, scale_inv_smul, sphereInv_zero] using h2

/-- The conditions on the reparametrisations in a bubbling at the centre: the sphere is carried
into the disc and the two satisfy the rescaling condition. -/
theorem shrink_conditions (g : ℂ → ℂ) (v : OnePoint ℂ → ℂ) (h : g 0 = v OnePoint.infty) :
    (∀ j : Fin 1, ∀ x ∉ (atCentre g v h).nodes (Sum.inr j),
      ∀ᶠ q : ℕ × OnePoint ℂ in atTop ×ˢ 𝓝 x, shrink q.1 • q.2 ∈ closedDisc) ∧
    ∀ α β, (atCentre g v h).tree.Adj α β → ∀ x, x ≠ (atCentre g v h).node β α →
      Tendsto (fun q : ℕ × OnePoint ℂ =>
        ((Sum.elim (fun _ => 1) (fun _ => shrink q.1) α : GL (Fin 2) ℂ)⁻¹ *
          Sum.elim (fun _ => 1) (fun _ => shrink q.1) β) • q.2) (atTop ×ˢ 𝓝 x)
        (𝓝 ((atCentre g v h).node α β)) := by
  refine ⟨fun j x hx => ?_, ?_⟩
  · have hxi : x ≠ OnePoint.infty := by
      intro h'
      rw [nodes_atCentre g v h] at hx
      exact hx h'
    have hnb : closedDisc ∈ 𝓝 ((0 : ℂ) : OnePoint ℂ) := by
      rw [OnePoint.nhds_coe_eq]
      exact image_mem_map (closedBall_mem_nhds _ one_pos)
    exact (tendsto_shrink.1 x hxi).eventually hnb
  · rintro (i | j) (i' | j') hadj x hx
    · simp [Subsingleton.elim i i'] at hadj
    · simpa using tendsto_shrink.1 x (by simpa using hx)
    · have hx' : x ≠ ((0 : ℂ) : OnePoint ℂ) := by
        simpa [Subsingleton.elim i' (0 : Fin 1)] using hx
      simpa using tendsto_shrink.2 x hx'
    · simp [Subsingleton.elim j j'] at hadj

/-- A map with real values has no area. -/
theorem area_ofReal (f : ℂ → ℝ) (A : Set ℂ) : plane.area (fun z => (f z : ℂ)) A = 0 := by
  have h : ∀ z v : ℂ, (fderiv ℝ (fun z => (f z : ℂ)) z v).im = 0 := fun z v => by
    by_cases hd : DifferentiableAt ℝ (fun z => (f z : ℂ)) z
    · have := (imCLM.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
      have h0 : fderiv ℝ (imCLM ∘ fun z => (f z : ℂ)) z = 0 := by
        rw [show imCLM ∘ (fun z => (f z : ℂ)) = fun _ => (0 : ℝ) by funext; simp]
        simp
      rw [h0] at this
      exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) this).symm
    · simp [fderiv_zero_of_not_differentiableAt hd]
  have key : ∀ z : ℂ, plane.toFun (f z : ℂ) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (f z : ℂ)) z (1 : ℂ),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => (f z : ℂ)) z Complex.I] = 0 := fun z => by
    simp only [mfderiv_eq_fderiv]
    change plane.toFun _ ![fderiv ℝ (fun z => (f z : ℂ)) z 1,
      fderiv ℝ (fun z => (f z : ℂ)) z Complex.I] = 0
    simp [plane, form_apply, h]
  simp only [SymplecticForm.area, key, integral_zero]

/-- The real function `1 / (1 + |z|²)` on the sphere, `0` at `∞`. -/
def bump (x : OnePoint ℂ) : ℂ := x.elim 0 fun z => ((1 / (1 + normSq z) : ℝ) : ℂ)

/-- The discs `r² / (r² + |z|²)` for `r = 1 / (n + 1)`, with real values and so without area,
converge to the disc `0` with the non-constant sphere `bump` bubbling off at its centre. -/
theorem isGromovLimit_sphereBubble :
    IsGromovLimit plane
      (fun (n : ℕ) z =>
        ((((1 : ℝ) / (n + 1)) ^ 2 / (((1 : ℝ) / (n + 1)) ^ 2 + normSq z) : ℝ) : ℂ))
      (atCentre (fun _ => 0) bump rfl) := by
  obtain ⟨hin, hresc⟩ := shrink_conditions (fun _ => 0) bump rfl
  refine ⟨fun α n => Sum.elim (fun _ => 1) (fun _ => shrink n) α, fun _ _ => isDiscAutomorphism_one,
    fun i => ?_, hin, fun j => ?_, fun j => ?_, hresc, fun α β _ => ?_⟩
  · have hS : {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ (z : OnePoint ℂ) ∉
        (atCentre (fun _ => 0) bump rfl).nodes (Sum.inl i)} = closedBall (0 : ℂ) 1 ∩ {0}ᶜ := by
      ext z; rw [mem_ofPred_eq, nodes_atCentre (fun _ => 0) bump rfl]; simp
    rw [hS]
    have hU : IsOpen {x : ℝ × ℂ | x.1 ^ 2 + normSq x.2 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hF : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => ((x.1 ^ 2 / (x.1 ^ 2 + normSq x.2) : ℝ) : ℂ))
        {x : ℝ × ℂ | x.1 ^ 2 + normSq x.2 ≠ 0} := by
      have hn : ContDiff ℝ ∞ fun x : ℝ × ℂ => normSq x.2 := by
        simp only [normSq_apply]
        exact ((reCLM.contDiff.comp contDiff_snd).mul (reCLM.contDiff.comp contDiff_snd)).add
          ((imCLM.contDiff.comp contDiff_snd).mul (imCLM.contDiff.comp contDiff_snd))
      exact ofRealCLM.contDiff.comp_contDiffOn ((contDiff_fst.pow 2).contDiffOn.div
        ((contDiff_fst.pow 2).add hn).contDiffOn fun x hx => hx)
    have h := Manifold.tendstoSmoothlyOn_of_contDiffOn hU hF
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Sanity.uniqueDiffOn_disc.inter (t := {(0 : ℂ)}ᶜ) isOpen_compl_singleton)
      (fun z hz => show (0 : ℝ) ^ 2 + normSq z ≠ 0 by simpa using hz.2)
    refine Manifold.tendstoSmoothlyOn_congr_eventually h (.of_forall fun n z _ => ?_)
      (fun z _ => by simp)
    simp [reparametrise]
  · have hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => bump z)
        {z : ℂ | (z : OnePoint ℂ) ∉ (atCentre (fun _ => 0) bump rfl).nodes (Sum.inr j)} := by
      rw [contMDiffOn_iff_contDiffOn]
      have hn : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
        simp only [normSq_apply]
        exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
      exact (ofRealCLM.contDiff.comp (contDiff_const.div (contDiff_const.add hn) fun z =>
        (by linarith [normSq_nonneg z] : (1 : ℝ) + normSq z ≠ 0))).contDiffOn
    refine Manifold.tendstoSmoothlyOn_congr_eventually
      (Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const hv atTop)
      (.of_forall fun n z _ => ?_) (fun z _ => rfl)
    have hp : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    change ((_ : ℝ) : ℂ) = _
    simp only [bump, Sum.elim_inr, shrink_smul_coe, OnePoint.elim_some, id, ofReal_inj,
      Complex.normSq_mul, normSq_ofReal]
    field_simp
  · have hS : {z : ℂ | sphereInv (z : OnePoint ℂ) ∉
        (atCentre (fun _ => 0) bump rfl).nodes (Sum.inr j)} = {0}ᶜ := by
      ext z
      rw [mem_ofPred_eq, nodes_atCentre (fun _ => 0) bump rfl]
      by_cases hz : z = 0
      · simp [hz, sphereInv_zero]
      · simp [hz, sphereInv_coe_of_ne hz]
    have hv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun z : ℂ => ((normSq z / (1 + normSq z) : ℝ) : ℂ)) {0}ᶜ := by
      rw [contMDiffOn_iff_contDiffOn]
      have hn : ContDiff ℝ ∞ fun z : ℂ => normSq z := by
        simp only [normSq_apply]
        exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)
      exact (ofRealCLM.contDiff.comp (hn.div (contDiff_const.add hn) fun z =>
        (by linarith [normSq_nonneg z] : (1 : ℝ) + normSq z ≠ 0))).contDiffOn
    rw [hS]
    refine Manifold.tendstoSmoothlyOn_congr_eventually
      (Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const hv atTop)
      (.of_forall fun n z hz => ?_) (fun z hz => ?_)
    · have hp : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
      have hz' : normSq z ≠ 0 := by simpa using hz
      change ((_ : ℝ) : ℂ) = _
      simp only [Sum.elim_inr, sphereInv_coe_of_ne hz, shrink_smul_coe, OnePoint.elim_some, id,
        ofReal_inj, Complex.normSq_mul, normSq_ofReal, normSq_inv]
      field_simp
      ring
    · have hz' : normSq z ≠ 0 := by simpa using hz
      change bump (sphereInv (z : OnePoint ℂ)) = _
      simp only [bump, sphereInv_coe_of_ne hz, OnePoint.elim_some, normSq_inv, ofReal_inj]
      field_simp
      ring
  · refine ⟨1, one_pos, fun _ => 0, fun ε _ => ?_, ?_⟩
    · simp only [area_ofReal]
      exact tendsto_const_nhds
    · have hb : (atCentre (fun _ => 0) bump rfl).branchEnergy plane α β = 0 := by
        refine Finset.sum_eq_zero fun γ _ => ?_
        rcases γ with i | j
        · exact SymplecticForm.TameSanity.area_const 1 one_ne_zero 0 _
        · exact area_ofReal (fun z => 1 / (1 + normSq z)) _
      rw [hb]
      exact tendsto_const_nhds

/-- A constant sequence also converges to the constant disc with a ghost sphere at its centre,
on which the discs `|z| ≤ 1 / (n + 1)` spread. -/
theorem isGromovLimit_ghostBubble (p : ℂ) :
    IsGromovLimit plane (fun _ _ => p) (atCentre (fun _ => p) (fun _ => p) rfl) := by
  obtain ⟨hin, hresc⟩ := shrink_conditions (fun _ => p) (fun _ => p) rfl
  have hconst : ∀ S : Set ℂ, ∀ g : ℕ → GL (Fin 2) ℂ, ∀ k : ℂ → OnePoint ℂ,
      Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun n z => reparametrise (fun _ : ℂ => p) (g n) (k z))
        (fun _ => p) atTop S := fun S g k =>
    Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const contMDiffOn_const atTop
  refine ⟨fun α n => Sum.elim (fun _ => 1) (fun _ => shrink n) α,
    fun _ _ => isDiscAutomorphism_one, fun _ => hconst _ _ _, hin,
    fun _ => hconst _ _ _, fun _ => hconst _ _ (fun z => sphereInv (z : OnePoint ℂ)), hresc,
    fun α β _ => ?_⟩
  have h0 : ∀ A : Set ℂ, plane.area (fun _ : ℂ => p) A = 0 := fun A =>
    SymplecticForm.TameSanity.area_const 1 one_ne_zero p A
  refine ⟨1, one_pos, fun _ => 0, fun ε _ => ?_, ?_⟩
  · simp only [h0]
    exact tendsto_const_nhds
  · have hb : (atCentre (fun _ => p) (fun _ => p) rfl).branchEnergy plane α β = 0 := by
      refine Finset.sum_eq_zero fun γ _ => ?_
      rcases γ with i | j <;> exact h0 _
    rw [hb]
    exact tendsto_const_nhds

/-- A subsequence converges to the same limit. -/
theorem isGromovLimit_comp {u : ℕ → ℂ → ℂ} {T : NodalDisc ℂ} (h : IsGromovLimit plane u T)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) : IsGromovLimit plane (u ∘ ψ) T := by
  obtain ⟨φ, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hsub : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℕ → V → ℂ}
      {g : V → ℂ} {S : Set V}, Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) f g atTop S →
        Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) (fun n => f (ψ n)) g atTop S := by
    intro V _ _ f g S hf
    refine ⟨hf.1, fun z hz => ?_⟩
    obtain ⟨K, hK, hKS, hg, hev, hu⟩ := hf.2 z hz
    exact ⟨K, hK, hKS, hg, hψ.eventually hev, fun k w hw => hψ.eventually (hu k w hw)⟩
  have hq : ∀ x : OnePoint ℂ, Tendsto (fun q : ℕ × OnePoint ℂ => (ψ q.1, q.2)) (atTop ×ˢ 𝓝 x)
      (atTop ×ˢ 𝓝 x) := fun x => (hψ.comp tendsto_fst).prodMk tendsto_snd
  refine ⟨fun α n => φ α (ψ n), fun i n => h1 i (ψ n), fun i => ?_,
    fun j x hx => ?_, fun j => ?_, fun j => ?_, fun α β hab x hx => ?_, fun α β hab => ?_⟩
  · exact hsub (f := fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inl i) n) (z : OnePoint ℂ)) (h2 i)
  · exact (hq x).eventually (p := fun q : ℕ × OnePoint ℂ => φ (Sum.inr j) q.1 • q.2 ∈ closedDisc)
      (h3 j x hx)
  · exact hsub (f := fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inr j) n) (z : OnePoint ℂ)) (h4 j)
  · exact hsub
      (f := fun n (z : ℂ) => reparametrise (u n) (φ (Sum.inr j) n) (sphereInv (z : OnePoint ℂ))) (h5 j)
  · have := Filter.Tendsto.comp (h6 α β hab x hx) (hq x)
    simp only [Function.comp_def] at this
    exact this
  obtain ⟨ε₀, hε₀, m, hm, hlim⟩ := h7 α β hab
  exact ⟨ε₀, hε₀, m, fun ε hε => (hm ε hε).comp hψ, hlim⟩

/-- A limit stays in every closed set that contains the images of the discs, on spheres too. -/
theorem limit_mem_of_isClosed {u : ℕ → ℂ → ℂ} {T : NodalDisc ℂ} (h : IsGromovLimit plane u T)
    {C : Set ℂ} (hC : IsClosed C) (hu : ∀ n, MapsTo (u n) (closedBall 0 1) C)
    (j : Fin T.numSpheres) (z : ℂ) (hz : (z : OnePoint ℂ) ∉ T.nodes (Sum.inr j)) :
    T.sphere j z ∈ C := by
  obtain ⟨φ, -, -, hin, hmap, -⟩ := h
  refine hC.mem_of_tendsto (Manifold.SmoothConvergenceSanity.tendsto_apply (hmap j) (z := z) hz) ?_
  have := (tendsto_id.prodMk (tendsto_const_nhds (x := (z : OnePoint ℂ)) (f := atTop))).eventually
    (hin j _ hz)
  filter_upwards [this] with n hn
  obtain ⟨w, hw, e⟩ := hn
  change u n ((φ (Sum.inr j) n • (z : OnePoint ℂ)).elim 0 id) ∈ C
  rw [show φ (Sum.inr j) n • (z : OnePoint ℂ) = (w : OnePoint ℂ) from e.symm]
  exact hu n hw

/-- Disc components of a limit, too, only see the values of the discs on the closed disc: they
stay in every closed set that contains those. -/
theorem limit_disc_mem_of_isClosed (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ) {u : ℕ → ℂ → ℂ}
    {T : NodalDisc ℂ} (h : IsGromovLimit σ u T) {C : Set ℂ} (hC : IsClosed C)
    (hu : ∀ n, MapsTo (u n) (closedBall 0 1) C) (i : Fin T.numDiscs) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) (hn : (z : OnePoint ℂ) ∉ T.nodes (Sum.inl i)) :
    T.disc i z ∈ C := by
  obtain ⟨φ, hauto, hmap, -⟩ := h
  refine hC.mem_of_tendsto
    (Manifold.SmoothConvergenceSanity.tendsto_apply (hmap i) (z := z) ⟨hz, hn⟩) ?_
  refine .of_forall fun n => ?_
  obtain ⟨w, hw, e⟩ := (hauto i n).subset ⟨(z : OnePoint ℂ), ⟨z, hz, rfl⟩, rfl⟩
  change u n ((φ (Sum.inl i) n • (z : OnePoint ℂ)).elim 0 id) ∈ C
  rw [show φ (Sum.inl i) n • (z : OnePoint ℂ) = (w : OnePoint ℂ) from e.symm]
  exact hu n hw

/-- **Stable limits are unique**, as in the source: discs that converge in `C^∞` to `v` on the
closed disc have only `v`, up to an automorphism of the disc, as a stable holomorphic limit. -/
theorem stable_limit_unique (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ) {u : ℕ → ℂ → ℂ} {v : ℂ → ℂ}
    {T : NodalDisc ℂ} (h : IsGromovLimit σ u T) (hT : T.IsStable) {L : Set ℂ}
    (hJ : T.IsHolomorphic (mulField I) L)
    (hu : Manifold.TendstoSmoothlyOn 𝓘(ℝ, ℂ) u v atTop (closedBall 0 1)) :
    ∃ a, (∀ β : Fin T.numDiscs ⊕ Fin T.numSpheres, β = Sum.inl a) ∧
      ∃ g, IsDiscAutomorphism g ∧ ∀ z ∈ closedBall (0 : ℂ) 1, T.disc a z = reparametrise v g z :=
  h.exists_eq_reparametrise hT hJ hu

/-- So the identical disc with a ghost is no stable limit of the identical disc, though
`isGromovLimit_bubble` holds. -/
theorem not_isStable_bubble : ¬ (bubble (fun z => z) rfl).IsStable := fun h => by
  have hJ : (bubble (fun z => z) rfl).IsHolomorphic (mulField I) (sphere (0 : ℂ) 1) := by
    refine ⟨fun i => ?_, fun j => j.elim0⟩
    fin_cases i
    · exact Sanity.isDisc_const (show (1 : ℂ) ∈ sphere (0 : ℂ) 1 by simp)
    · exact isHolomorphic_examples.1.1 (0 : Fin 1)
  obtain ⟨a, ha, -⟩ := stable_limit_unique plane isGromovLimit_bubble h hJ
    (Manifold.SmoothConvergenceSanity.tendstoSmoothlyOn_const contMDiffOn_id atTop)
  have := (ha (Sum.inl (0 : Fin 2))).trans (ha (Sum.inl (1 : Fin 2))).symm
  exact absurd (Sum.inl_injective this) (by decide)

end Gromov

section Energy

/-- A single disc has the energy and the class of its disc. -/
theorem energy_single (u : ℂ → ℂ) (L : Set ℂ) :
    (single u).energy plane = plane.area u (closedBall 0 1) ∧
      (single u).homologyClass L = discClass L u := by
  constructor
  · simp [NodalDisc.energy, Fintype.sum_sum_type, NodalDisc.componentEnergy]
  · simp [NodalDisc.homologyClass]

/-- A ghost does not count, two identical discs count twice. -/
theorem energy_twoDiscs :
    (bubble (fun z => z) rfl).energy plane = Real.pi ∧
      (bubble (fun z => z) rfl).homologyClass {0}ᶜ = discClass {0}ᶜ (fun z : ℂ => z) ∧
      (bubble (fun z => z) rfl).homologyClass {0}ᶜ ≠ 0 ∧
      (twoDiscs (fun z : ℂ => z) (fun z => z) 1 1 norm_one norm_one rfl).energy plane =
        2 * Real.pi ∧
      (twoDiscs (fun z : ℂ => z) (fun z => z) 1 1 norm_one norm_one rfl).homologyClass {0}ᶜ =
        (2 : ℤ) • discClass {0}ᶜ (fun z : ℂ => z) := by
  have hid : plane.area (fun z : ℂ => z) (closedBall 0 1) = Real.pi := by
    rw [area_id_eq_measure, measureReal_disc]
  have h0 : plane.area (fun _ : ℂ => (1 : ℂ)) (closedBall 0 1) = 0 :=
    SymplecticForm.TameSanity.area_const 1 one_ne_zero 1 _
  have hc : discClass ({0}ᶜ : Set ℂ) (fun _ : ℂ => (1 : ℂ)) = 0 :=
    Sanity.discClass_eq_zero fun z _ => by simp
  have e : (bubble (fun z => z) rfl).homologyClass {0}ᶜ =
      discClass {0}ᶜ (fun z : ℂ => z) := by
    simp [NodalDisc.homologyClass, Fin.sum_univ_two, hc]
  refine ⟨?_, e, e ▸ Sanity.discClass_id_ne_zero.1, ?_, ?_⟩
  · simp [NodalDisc.energy, Fintype.sum_sum_type, Fin.sum_univ_two, NodalDisc.componentEnergy,
      hid, h0]
  · simp [NodalDisc.energy, Fintype.sum_sum_type, Fin.sum_univ_two, NodalDisc.componentEnergy,
      hid]
    ring
  · simp [NodalDisc.homologyClass, Fin.sum_univ_two]
    exact (two_zsmul _).symm

/-- The area of a sphere is that of all its points: a sphere that is the identity on `|z| < 2`
and constant beyond adds `4π` to the `π` of the disc. -/
theorem energy_sphere (σ : SymplecticForm 𝓘(ℝ, ℂ) ℂ)
    (hσ : ∀ z v w : ℂ, σ.toFun z ![v, w] = v.re * w.im - w.re * v.im) :
    (discWithSpheres (fun z : ℂ => z)
      (fun (_ : Fin 1) (x : OnePoint ℂ) => x.elim 0 fun z => if ‖z‖ < 2 then z else 0)
      (fun _ => 0) (fun _ => by simp) (fun i j _ => Subsingleton.elim i j)
      (fun _ => OnePoint.infty) (fun _ => rfl)).energy σ = 5 * Real.pi := by
  let g : ℂ → ℂ := fun z => if ‖z‖ < 2 then z else 0
  have hid : σ.area (fun z : ℂ => z) (closedBall 0 1) = Real.pi := by
    rw [show σ.area (fun z : ℂ => z) (closedBall 0 1) = plane.area (fun z : ℂ => z) (closedBall 0 1)
      from integral_congr_ae (.of_forall fun z => by
        simp only [mfderiv_eq_fderiv, fderiv_fun_id]
        change σ.toFun z ![(1 : ℂ), Complex.I] = plane.toFun z ![(1 : ℂ), Complex.I]
        simp [hσ, plane, form_apply])]
    rw [area_id_eq_measure, measureReal_disc]
  have hsph : σ.area g univ = 4 * Real.pi := by
    have h1 : ∀ᵐ z : ℂ, σ.toFun (g z) ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z Complex.I] = (ball (0 : ℂ) 2).indicator (fun _ => 1) z := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1
        (Measure.addHaar_sphere (volume : Measure ℂ) 0 2)] with z hz
      rcases lt_or_gt_of_ne (show ‖z‖ ≠ 2 by simpa using hz) with h | h
      · have he : g =ᶠ[𝓝 z] fun w => w :=
          eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds h)
            fun w (hw : ‖w‖ < 2) => if_pos hw
        rw [he.mfderiv_eq, indicator_of_mem (mem_ball_zero_iff.2 h)]
        simp only [mfderiv_eq_fderiv, fderiv_fun_id]
        change σ.toFun (g z) ![(1 : ℂ), Complex.I] = 1
        simp [hσ]
      · have he : g =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
          eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds h)
            fun w (hw : 2 < ‖w‖) => if_neg hw.le.not_gt
        rw [he.mfderiv_eq, indicator_of_notMem (by simpa using h.le)]
        simp only [mfderiv_eq_fderiv, fderiv_fun_const, Pi.zero_apply]
        change σ.toFun (g z) ![(0 : ℂ), (0 : ℂ)] = 0
        simp [hσ]
    rw [SymplecticForm.area, setIntegral_univ, integral_congr_ae h1,
      integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Complex.volume_ball]
    simp
    norm_num
  simp only [g] at hsph
  simp [NodalDisc.energy, Fintype.sum_sum_type, NodalDisc.componentEnergy, hid,
    OnePoint.elim_some, hsph]
  ring

/-- The plane has such a form, so for it the energy is `5π`. -/
theorem energy_sphere_plane :
    (discWithSpheres (fun z : ℂ => z)
      (fun (_ : Fin 1) (x : OnePoint ℂ) => x.elim 0 fun z => if ‖z‖ < 2 then z else 0)
      (fun _ => 0) (fun _ => by simp) (fun i j _ => Subsingleton.elim i j)
      (fun _ => OnePoint.infty) (fun _ => rfl)).energy plane = 5 * Real.pi :=
  energy_sphere plane fun z v w => (form_apply 1 one_ne_zero z v w).trans (one_mul _)

/-- A sphere is counted through its class in `H₂(M, L)`: on a ghost disc at `∞` the identical
sphere has the class of the disc collapsed onto it. -/
theorem homologyClass_sphere :
    (discWithSpheres (fun _ : ℂ => (OnePoint.infty : OnePoint ℂ)) (fun (_ : Fin 1) x => x)
      (fun _ => 0) (fun _ => by simp) (fun i j _ => Subsingleton.elim i j)
      (fun _ => OnePoint.infty) (fun _ => rfl)).homologyClass {((0 : ℂ) : OnePoint ℂ)}ᶜ =
      discClass {((0 : ℂ) : OnePoint ℂ)}ᶜ discCollapse := by
  have h0 : discClass ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))
      (fun _ : ℂ => OnePoint.infty) = 0 := Sanity.discClass_eq_zero fun z _ => by simp
  have h1 := Sanity.map_sphereClass_eq_discClass (v := id) continuous_id
    (L := ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))) (by simp)
  simp [NodalDisc.homologyClass, h0]
  exact h1

/-- A sphere counts in the class: a ghost disc at `∞` with the identical sphere has a class
other than `0` relative to the complement of `0`. -/
theorem homologyClass_ne_zero_of_sphere (T : NodalDisc (OnePoint ℂ)) (h1 : T.numDiscs = 1)
    (h2 : T.numSpheres = 1) (hu : ∀ i z, T.disc i z = OnePoint.infty)
    (hv : ∀ j x, T.sphere j x = x) :
    T.homologyClass {((0 : ℂ) : OnePoint ℂ)}ᶜ ≠ 0 := by
  obtain ⟨d, s, u, v, t, h3, h4, nd, h5, h6, h7, h8⟩ := T
  dsimp only at h1 h2 hu hv
  subst h1 h2
  obtain rfl : u = fun _ _ => OnePoint.infty := funext₂ hu
  obtain rfl : v = fun _ x => x := funext₂ hv
  have h0 : discClass ({((0 : ℂ) : OnePoint ℂ)}ᶜ : Set (OnePoint ℂ))
      (fun _ : ℂ => OnePoint.infty) = 0 := Sanity.discClass_eq_zero fun z _ => by simp
  simp [NodalDisc.homologyClass, h0]
  exact Sanity.map_sphereClass_id_ne_zero

end Energy

end JHolomorphic.NodalDiscSanity

end
