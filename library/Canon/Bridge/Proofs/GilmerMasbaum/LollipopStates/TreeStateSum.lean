/-
The sum of the states of a lollipop tree is the vector of its tree of forks.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.TreeState
import Canon.Bridge.Proofs.GilmerMasbaum.TreeBasis
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SliceModel
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The sum of the states of a lollipop tree

Weight the states below the holes by the coefficients of the Jones–Wenzl idempotents in the
diagrams of the edges.  Their sum has the idempotent on every edge, at a loop on the left leg
alone.  Slid round its hole that idempotent is also on the right leg, so in the state space the sum
is the vector of the tree of forks on the sticks.

## Main definitions

* `Canon.EdgeTree.bodyWith`: the part of a tree above its root edge, with given stable tangles on
  its edges.

## Main results

* `Canon.BHMVPlanar.sum_smul_rowVector_rootState`
-/

noncomputable section

open Finset CategoryTheory
open Canon.PlanarMatching (petalSize)
open Canon.TL (truncatedCG)
open Canon.StrandShift (rowOffset)

namespace Canon

variable {K : Type*} [Field K] {δ : K} {nE g : ℕ}

/-! ### Linearity in each edge -/

namespace EdgeTree

variable (δ) (loop : Fin g → Fin nE) (σ : Fin nE → ℕ) in
/-- The part of a tree above its root edge, with given stable tangles on the edges. -/
def bodyWith (x : Fin nE → TL.StableTangle δ) : EdgeTree nE g → TL.StableTangle δ
  | .leaf h i => x (loop i) * forkState δ (σ (loop i)) (σ (loop i)) (σ h.1)
  | .node h l r => bodyWith x l * x l.label.1 *
      (TL.stableStrands δ).sh (σ l.label.1) (bodyWith x r * x r.label.1) *
      forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)

variable (loop : Fin g → Fin nE) (σ : Fin nE → ℕ)

theorem body_eq_bodyWith (D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e)) :
    ∀ T : EdgeTree nE g, body δ loop σ D T = bodyWith δ loop σ (edgeState δ σ D) T
  | .leaf _ _ => rfl
  | .node _ l r => by rw [body, bodyWith, body_eq_bodyWith D l, body_eq_bodyWith D r]

/-- The edges of the body: those of the tree but the one at the root, and the loops. -/
def bodyEdges (T : EdgeTree nE g) : List (Fin nE) :=
  T.edges.tail ++ T.leaves.map loop

theorem edges_eq_cons : ∀ T : EdgeTree nE g, T.edges = T.label.1 :: T.edges.tail
  | .leaf _ _ => rfl
  | .node _ _ _ => rfl

theorem count_bodyEdges_node (h : Fin nE × Bool) (l r : EdgeTree nE g) (e : Fin nE) :
    (bodyEdges loop (.node h l r)).count e =
      (if l.label.1 = e then 1 else 0) + (bodyEdges loop l).count e +
        ((if r.label.1 = e then 1 else 0) + (bodyEdges loop r).count e) := by
  simp only [bodyEdges, edges, leaves, List.tail_cons, List.map_append, List.count_append]
  rw [edges_eq_cons l, edges_eq_cons r]
  simp only [List.tail_cons, List.count_cons, beq_iff_eq]
  ring

/-- A body does not see an edge outside it and is linear in an edge that is in it once. -/
theorem bodyWith_update (x : Fin nE → TL.StableTangle δ) (e : Fin nE) :
    ∀ T : EdgeTree nE g,
      ((bodyEdges loop T).count e = 0 →
        ∀ u, bodyWith δ loop σ (Function.update x e u) T = bodyWith δ loop σ x T) ∧
      ((bodyEdges loop T).count e = 1 → ∃ Λ : TL.StableTangle δ →ₗ[K] TL.StableTangle δ,
        ∀ u, bodyWith δ loop σ (Function.update x e u) T = Λ u) := by
  intro T
  induction T with
  | leaf h i =>
    simp only [bodyEdges, edges, leaves, List.tail_cons, List.map_singleton, List.nil_append,
      List.count_singleton, beq_iff_eq]
    refine ⟨fun hc u => ?_, fun hc => ?_⟩
    · rw [bodyWith, bodyWith, Function.update_of_ne fun he => by simp [he] at hc]
    · obtain rfl : loop i = e := by by_contra hne; simp [hne] at hc
      exact ⟨LinearMap.mulRight K _, fun u => by rw [bodyWith, Function.update_self]; rfl⟩
  | node h l r ihl ihr =>
    rw [count_bodyEdges_node]
    refine ⟨fun hc u => ?_, fun hc => ?_⟩
    · by_cases hl : l.label.1 = e
      · simp [hl] at hc
      by_cases hr : r.label.1 = e
      · simp [hr] at hc
      simp only [hl, hr, if_false, zero_add, Nat.add_eq_zero_iff] at hc
      rw [bodyWith, bodyWith, ihl.1 hc.1, ihr.1 hc.2, Function.update_of_ne hl,
        Function.update_of_ne hr]
    · by_cases hl : l.label.1 = e <;> by_cases hr : r.label.1 = e
      · simp [hl, hr] at hc; omega
      · simp only [hl, hr, if_true, if_false, zero_add] at hc
        refine ⟨LinearMap.mulRight K (forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)) ∘ₗ
          LinearMap.mulRight K ((TL.stableStrands δ).sh (σ l.label.1)
            (bodyWith δ loop σ x r * x r.label.1)) ∘ₗ
          LinearMap.mulLeft K (bodyWith δ loop σ x l), fun u => ?_⟩
        rw [bodyWith, ihl.1 (by omega), ihr.1 (by omega), Function.update_of_ne hr]
        subst hl
        rw [Function.update_self]
        rfl
      · simp only [hl, hr, if_true, if_false, zero_add] at hc
        refine ⟨LinearMap.mulRight K (forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)) ∘ₗ
          LinearMap.mulLeft K (bodyWith δ loop σ x l * x l.label.1) ∘ₗ
          ((TL.stableStrands δ).sh (σ l.label.1)).toLinearMap ∘ₗ
          LinearMap.mulLeft K (bodyWith δ loop σ x r), fun u => ?_⟩
        rw [bodyWith, ihl.1 (by omega), ihr.1 (by omega), Function.update_of_ne hl]
        subst hr
        rw [Function.update_self]
        rfl
      · simp only [hl, hr, if_false, zero_add] at hc
        rcases Nat.eq_zero_or_pos ((bodyEdges loop l).count e) with hcl | hcl
        · obtain ⟨Λ, hΛ⟩ := ihr.2 (by omega)
          refine ⟨LinearMap.mulRight K (forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)) ∘ₗ
            LinearMap.mulLeft K (bodyWith δ loop σ x l * x l.label.1) ∘ₗ
            ((TL.stableStrands δ).sh (σ l.label.1)).toLinearMap ∘ₗ
            LinearMap.mulRight K (x r.label.1) ∘ₗ Λ, fun u => ?_⟩
          rw [bodyWith, ihl.1 hcl, hΛ, Function.update_of_ne hl, Function.update_of_ne hr]
          rfl
        · obtain ⟨Λ, hΛ⟩ := ihl.2 (by omega)
          refine ⟨LinearMap.mulRight K (forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)) ∘ₗ
            LinearMap.mulRight K ((TL.stableStrands δ).sh (σ l.label.1)
              (bodyWith δ loop σ x r * x r.label.1)) ∘ₗ
            LinearMap.mulRight K (x l.label.1) ∘ₗ Λ, fun u => ?_⟩
          rw [bodyWith, hΛ, ihr.1 (by omega), Function.update_of_ne hl, Function.update_of_ne hr]
          rfl

/-- The colours of the edges of an admissible tree are bounded by the level. -/
theorem colour_le {k : ℕ} {σ : Fin nE → ℕ} : ∀ {T : EdgeTree nE g},
    (T.colour σ).IsAdmissible k → ∀ e ∈ T.edges, σ e ≤ k
  | .leaf h _, hT, e, he => by
    rw [List.mem_singleton.1 he]
    exact hT
  | .node h l r, hT, e, he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact ColourTree.IsAdmissible.root_le hT
    · exact (List.mem_append.1 he).elim (colour_le hT.2.1 e) (colour_le hT.2.2 e)

end EdgeTree

/-! ### The idempotents of the loops slide round the holes -/

namespace TL

variable {q : Kˣ} {k : ℕ}

/-- The sticks of two rows side by side. -/
theorem stickForks_add (a s : ℕ → ℕ) (n : ℕ) : ∀ t : ℕ,
    (stableStrands δ).stickForks q a s (n + t) = (stableStrands δ).stickForks q a s n *
      (stableStrands δ).sh (∑ i ∈ range n, s i)
        ((stableStrands δ).stickForks q (fun i => a (n + i)) (fun i => s (n + i)) t)
  | 0 => by simp [StrandShift.stickForks]
  | t + 1 => by
    rw [← add_assoc, StrandShift.stickForks, StrandShift.stickForks, stickForks_add a s n t,
      map_mul, mul_assoc, StrandShift.sh_sh _ rfl, sum_range_add]

variable (hδ : δ = -qInt q 2) (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
include hδ hq

omit hδ hq in
/-- A tree of forks and a row of forks are morphisms. -/
theorem isHom_stickForks_mul_treeFork {T : ColourTree} (hT : T.IsAdmissible k) (b : ℕ → ℕ)
    (hb : ∀ t < T.shape.size, truncatedCG k (b t) (b t) (T.leafColour t) = 1) :
    (stableStrands δ).IsHom T.root (∑ t ∈ range T.shape.size, (b t + b t))
      ((stableStrands δ).stickForks q b T.leafColour T.shape.size *
        (stableStrands δ).treeFork q T) := by
  have hR : ∀ d : ℕ, d < k + 2 → qInt q d ∈ (⊤ : Subring K) ∧ (qInt q d)⁻¹ ∈ (⊤ : Subring K) :=
    fun _ _ => ⟨Subring.mem_top _, Subring.mem_top _⟩
  exact (isHom_of_mem_stableHoms (mem_stableHoms_of_mem_stableIntegralHoms
      (stickForks_mem_stableIntegralHoms (Subring.mem_top δ) hR le_rfl hb).1)).mul
    (isHom_of_mem_stableHoms (mem_stableHoms_of_mem_stableIntegralHoms
      (treeFork_mem_stableIntegralHoms (Subring.mem_top δ) hR le_rfl hT).1))

omit hδ hq in
/-- The forks of a tree split at its root into those of its two sides. -/
theorem stickForks_mul_treeFork_node {c : ℕ} {l r : ColourTree} (hl : l.IsAdmissible k)
    (b : ℕ → ℕ) :
    (stableStrands δ).stickForks q b (ColourTree.node c l r).leafColour
          (ColourTree.node c l r).shape.size *
        (stableStrands δ).treeFork q (.node c l r) =
      (stableStrands δ).stickForks q b l.leafColour l.shape.size *
          (stableStrands δ).treeFork q l *
        (stableStrands δ).sh l.root
          ((stableStrands δ).stickForks q (fun t => b (l.shape.size + t)) r.leafColour
              r.shape.size *
            (stableStrands δ).treeFork q r) *
        (stableStrands δ).forkOf q l.root r.root c := by
  have hR : ∀ d : ℕ, d < k + 2 → qInt q d ∈ (⊤ : Subring K) ∧ (qInt q d)⁻¹ ∈ (⊤ : Subring K) :=
    fun _ _ => ⟨Subring.mem_top _, Subring.mem_top _⟩
  have hhom := isHom_of_mem_stableHoms (mem_stableHoms_of_mem_stableIntegralHoms
    (treeFork_mem_stableIntegralHoms (Subring.mem_top δ) hR (q := q) le_rfl hl).1)
  have hlow : ∀ t < l.shape.size, (ColourTree.node c l r).leafColour t = l.leafColour t :=
    fun t ht => by rw [ColourTree.leafColour, if_pos ht]
  have hhigh : (fun t => (ColourTree.node c l r).leafColour (l.shape.size + t)) = r.leafColour :=
    funext fun t => by rw [ColourTree.leafColour, if_neg (by omega), Nat.add_sub_cancel_left]
  rw [show (ColourTree.node c l r).shape.size = l.shape.size + r.shape.size from rfl,
    stickForks_add, hhigh, (stickForks_congr hlow).1,
    sum_congr rfl fun t ht => hlow t (mem_range.1 ht), StrandShift.treeFork, map_mul]
  simp only [mul_assoc]
  rw [← mul_assoc ((stableStrands δ).sh _ ((stableStrands δ).stickForks q _ r.leafColour _))
    ((stableStrands δ).treeFork q l), show (∑ t ∈ range l.shape.size, l.leafColour t) = l.leafSum
    from rfl, ← hhom, mul_assoc]

variable {V : Type*} [AddCommGroup V] [Module K V] (φ : StableTangle δ →ₗ[K] V) (b : ℕ → ℕ)

omit hδ hq in
/-- A map of stable tangles into a row is blind to which leg of a petal carries an idempotent. -/
def IsBlindToLegs (q : Kˣ) (g : ℕ) : Prop :=
  ∀ j < g, ∀ x, (stableStrands δ).IsHom 0 (∑ i ∈ range g, (b i + b i)) x →
    φ ((stableStrands δ).sh (∑ i ∈ range j, (b i + b i) + b j)
        ((stableStrands δ).projection q (b j)) * x) =
      φ ((stableStrands δ).sh (∑ i ∈ range j, (b i + b i))
        ((stableStrands δ).projection q (b j)) * x)

variable (loop : Fin g → Fin nE) (σ : Fin nE → ℕ) (hφ : IsBlindToLegs φ b q g)

omit hδ hq in
/-- An arc at an admissible vertex is a morphism. -/
theorem isHom_forkState {l r c : ℕ} (hv : truncatedCG k l r c = 1) :
    (stableStrands δ).IsHom c (l + r) (EdgeTree.forkState δ l r c) := by
  obtain ⟨x, y, w, ha, hb, hc, -⟩ := exists_vertex hv
  rw [EdgeTree.forkState, show (l + c - r) / 2 = x by omega,
    show (l + r - c) / 2 = y by omega, ← ha, ← hb, ← hc]
  exact (stableStrands δ).isHom_arc_strands x y w

/-- The step at a vertex: what holds for the two sides holds for their fork. -/
theorem blind_node_step {Gl Gr Bl Br : StableTangle δ} {l r c Nl Nr o M : ℕ}
    (hv : truncatedCG k l r c = 1) (hhl : (stableStrands δ).IsHom l Nl Bl)
    (hGr : (stableStrands δ).IsHom r Nr Gr)
    (hl : ∀ z, (stableStrands δ).IsHom 0 (o + l + (Nr + M)) z →
      φ ((stableStrands δ).sh o Gl * z) =
        φ ((stableStrands δ).sh o (Bl * (stableStrands δ).projection q l) * z))
    (hr : ∀ z, (stableStrands δ).IsHom 0 (o + Nl + r + M) z →
      φ ((stableStrands δ).sh (o + Nl) Gr * z) =
        φ ((stableStrands δ).sh (o + Nl) (Br * (stableStrands δ).projection q r) * z))
    {z : StableTangle δ} (hz : (stableStrands δ).IsHom 0 (o + c + M) z) :
    φ ((stableStrands δ).sh o
          (Gl * (stableStrands δ).sh l Gr * (stableStrands δ).forkOf q l r c) * z) =
      φ ((stableStrands δ).sh o (Bl * (stableStrands δ).projection q l *
          (stableStrands δ).sh l (Br * (stableStrands δ).projection q r) *
          EdgeTree.forkState δ l r c * (stableStrands δ).projection q c) * z) := by
  obtain ⟨x, y, w, ha, hb, hc, hxyw⟩ := exists_vertex hv
  let S := stableStrands δ
  let P := fun n => S.projection q n
  have hP : ∀ n, S.IsHom n n (P n) := fun n => StrandShift.isHom_projection q S n
  have hF : S.IsHom c (l + r) (S.forkOf q l r c) := by
    rw [S.forkOf_eq q ha hb hc]
    exact S.isHom_fork ha hb hc
  have hBl : S.IsHom l Nl (Bl * P l) := hhl.mul (hP l)
  have hz₁ : S.IsHom 0 (o + l + (Nr + M)) (S.sh o (S.sh l Gr * S.forkOf q l r c) * z) := by
    have h := ((hGr.sh l).mul hF).sh o |>.stable M
    rw [show o + (l + Nr) + M = o + l + (Nr + M) by omega] at h
    exact h.mul hz
  have hz₂ : S.IsHom 0 (o + Nl + r + M)
      (S.sh o (Bl * P l) * (S.sh o (S.forkOf q l r c) * z)) := by
    have h := (hBl.sh o).stable (r + M)
    have h' := (hF.sh o).stable M
    rw [show o + (l + r) + M = o + l + (r + M) by omega] at h'
    rw [show o + Nl + (r + M) = o + Nl + r + M by omega] at h
    exact h.mul (h'.mul hz)
  have hswap : ∀ X, S.sh o (Bl * P l) * S.sh o (S.sh l X) =
      S.sh (o + Nl) X * S.sh o (Bl * P l) := fun X => by
    rw [← map_mul, hBl, map_mul, S.sh_sh rfl]
  calc φ (S.sh o (Gl * S.sh l Gr * S.forkOf q l r c) * z)
      = φ (S.sh o Gl * (S.sh o (S.sh l Gr * S.forkOf q l r c) * z)) := by
        rw [mul_assoc Gl, map_mul (S.sh o) Gl, mul_assoc]
    _ = φ (S.sh o (Bl * P l) * (S.sh o (S.sh l Gr * S.forkOf q l r c) * z)) := hl _ hz₁
    _ = φ (S.sh (o + Nl) Gr * (S.sh o (Bl * P l) * (S.sh o (S.forkOf q l r c) * z))) := by
        rw [map_mul (S.sh o) (S.sh l Gr), mul_assoc (S.sh o (S.sh l Gr)), ← mul_assoc, hswap,
          mul_assoc]
    _ = φ (S.sh (o + Nl) (Br * P r) *
          (S.sh o (Bl * P l) * (S.sh o (S.forkOf q l r c) * z))) := hr _ hz₂
    _ = φ (S.sh o (Bl * P l * S.sh l (Br * P r) * S.forkOf q l r c) * z) := by
        rw [← mul_assoc, ← hswap, map_mul (S.sh o) (Bl * P l * _), map_mul (S.sh o) (Bl * P l)]
        simp only [mul_assoc]
    _ = _ := by
        refine congrArg (fun u => φ (S.sh o u * z)) ?_
        show Bl * P l * S.sh l (Br * P r) * S.forkOf q l r c =
          Bl * P l * S.sh l (Br * P r) * EdgeTree.forkState δ l r c * P c
        rw [S.forkOf_eq q ha hb hc, S.fork_eq q ha hb hc, EdgeTree.forkState,
          show (l + c - r) / 2 = x by omega, show (l + r - c) / 2 = y by omega]
        have hl2 : P l * P l = P l := S.projection_mul_self hδ hq (show l < k + 2 by omega)
        have hr2 : P r * P r = P r := S.projection_mul_self hδ hq (show r < k + 2 by omega)
        simp only [← mul_assoc]
        rw [mul_assoc (Bl * P l) (S.sh l (Br * P r)) (P l), ← (hP l), mul_assoc Bl (P l),
          ← mul_assoc (P l), hl2, ← mul_assoc Bl, mul_assoc (Bl * P l) (S.sh l (Br * P r)),
          ← map_mul, mul_assoc Br (P r), hr2]

include hφ

/-- **In the vector the idempotent of a loop on one leg is on both.** -/
theorem blind_stickForks_mul_treeFork : ∀ (T : EdgeTree nE g) (k₀ : ℕ),
    (T.colour σ).IsAdmissible k → k₀ + T.leaves.length ≤ g →
    (∀ t (ht : t < T.leaves.length), b (k₀ + t) = σ (loop T.leaves[t])) →
    (∀ t < T.leaves.length,
      truncatedCG k (b (k₀ + t)) (b (k₀ + t)) ((T.colour σ).leafColour t) = 1) →
    (stableStrands δ).IsHom (σ T.label.1)
        (∑ t ∈ range T.leaves.length, (b (k₀ + t) + b (k₀ + t)))
        (T.bodyWith δ loop σ fun e => (stableStrands δ).projection q (σ e)) ∧
      ∀ (M : ℕ) (z : StableTangle δ),
        ∑ i ∈ range (k₀ + T.leaves.length), (b i + b i) + M = ∑ i ∈ range g, (b i + b i) →
        (stableStrands δ).IsHom 0 (∑ i ∈ range k₀, (b i + b i) + σ T.label.1 + M) z →
        φ ((stableStrands δ).sh (∑ i ∈ range k₀, (b i + b i))
            ((stableStrands δ).stickForks q (fun t => b (k₀ + t)) (T.colour σ).leafColour
                T.leaves.length *
              (stableStrands δ).treeFork q (T.colour σ)) * z) =
          φ ((stableStrands δ).sh (∑ i ∈ range k₀, (b i + b i))
            (T.bodyWith δ loop σ (fun e => (stableStrands δ).projection q (σ e)) *
              (stableStrands δ).projection q (σ T.label.1)) * z) := by
  intro T
  induction T with
  | leaf h i =>
    intro k₀ _ hk hb hs
    simp only [EdgeTree.leaves, List.length_singleton] at hk hb hs ⊢
    have hbi : b k₀ = σ (loop i) := by simpa using hb 0 Nat.one_pos
    have hv : truncatedCG k (b k₀) (b k₀) (σ h.1) = 1 := by
      simpa [EdgeTree.colour, ColourTree.leafColour] using hs 0 Nat.one_pos
    obtain ⟨x, y, w, ha, hb', hc, hxyw⟩ := exists_vertex hv
    set S := stableStrands δ
    set a := b k₀
    set s := σ h.1
    have harc : EdgeTree.forkState δ a a s = S.sh x (S.arcCup y) := by
      rw [EdgeTree.forkState, show (a + s - a) / 2 = x by omega,
        show (a + a - s) / 2 = y by omega]
    have hA : S.IsHom s (a + a) (S.sh x (S.arcCup y)) := by
      have := S.isHom_arc_strands x y w
      rwa [hc, ha, hb'] at this
    have hP : S.IsHom a a (S.projection q a) := StrandShift.isHom_projection q S a
    refine ⟨?_, fun M z hM hz => ?_⟩
    · simp only [EdgeTree.bodyWith, EdgeTree.label, sum_range_one, add_zero, ← hbi]
      rw [harc]
      exact (hP.stable a).mul hA
    · simp only [EdgeTree.bodyWith, EdgeTree.label, EdgeTree.colour, ← hbi, StrandShift.stickForks,
        StrandShift.treeFork, ColourTree.leafColour, if_true, sum_range_zero,
        StrandShift.sh_zero, one_mul, add_zero]
      rw [S.forkOf_eq q ha hb' hc, S.fork_eq q ha hb' hc, harc,
        mul_assoc (S.projection q a * S.sh a _ * S.sh x _),
        S.projection_mul_self hδ hq (show s < k + 2 by omega)]
      set o := ∑ i ∈ range k₀, (b i + b i)
      have hX : S.IsHom 0 (∑ i ∈ range g, (b i + b i))
          (S.sh o (S.projection q a * S.sh x (S.arcCup y) * S.projection q s) * z) := by
        have h' := (((hP.stable a).mul hA).mul
          (StrandShift.isHom_projection q S s)).sh o |>.stable M
        rw [sum_range_succ] at hM
        rw [show o + (a + a) + M = ∑ i ∈ range g, (b i + b i) from hM] at h'
        exact h'.mul hz
      have h' := hφ k₀ (by omega) _ hX
      have e₁ : S.projection q a * S.sh a (S.projection q a) * S.sh x (S.arcCup y) *
          S.projection q s =
            S.sh a (S.projection q a) * (S.projection q a * S.sh x (S.arcCup y) *
              S.projection q s) := by
        rw [hP]
        simp only [mul_assoc]
      have e₂ : S.projection q a * (S.projection q a * S.sh x (S.arcCup y) * S.projection q s) =
          S.projection q a * S.sh x (S.arcCup y) * S.projection q s := by
        simp only [← mul_assoc, S.projection_mul_self hδ hq (show a < k + 2 by omega)]
      rw [e₁, map_mul (S.sh o), S.sh_sh rfl, mul_assoc]
      refine h'.trans ?_
      rw [← mul_assoc, ← map_mul, e₂]
  | node h l r ihl ihr =>
    intro k₀ hadm hk hb hs
    obtain ⟨hv, hla, hra⟩ := hadm
    simp only [EdgeTree.leaves, List.length_append] at hk hb hs ⊢
    have hn : ∀ T : EdgeTree nE g, (T.colour σ).shape.size = T.leaves.length := fun T => by
      rw [EdgeTree.shape_colour, EdgeTree.size_shape]
    set nl := l.leaves.length with hnl
    set nr := r.leaves.length with hnr
    have hsl : ∀ t < nl,
        truncatedCG k (b (k₀ + t)) (b (k₀ + t)) ((l.colour σ).leafColour t) = 1 := fun t ht => by
      have := hs t (by omega)
      rwa [EdgeTree.colour, ColourTree.leafColour, if_pos (by rw [hn]; exact ht)] at this
    have hsr : ∀ t < nr, truncatedCG k (b (k₀ + nl + t)) (b (k₀ + nl + t))
        ((r.colour σ).leafColour t) = 1 := fun t ht => by
      have := hs (nl + t) (by omega)
      rwa [EdgeTree.colour, ColourTree.leafColour, if_neg (by rw [hn]; omega), hn,
        Nat.add_sub_cancel_left, ← add_assoc] at this
    obtain ⟨hBl, hl⟩ := ihl k₀ hla (by omega) (fun t ht => by
      rw [hb t (by omega), List.getElem_append_left]) hsl
    obtain ⟨hBr, hr⟩ := ihr (k₀ + nl) hra (by omega) (fun t ht => by
      rw [add_assoc, hb (nl + t) (by omega), List.getElem_append_right (by omega)]
      simp only [← hnl, Nat.add_sub_cancel_left]) hsr
    rw [EdgeTree.root_colour, EdgeTree.root_colour] at hv
    have hG := stickForks_mul_treeFork_node (δ := δ) (q := q) (c := σ h.1) (r := r.colour σ) hla
      fun t => b (k₀ + t)
    rw [show (ColourTree.node (σ h.1) (l.colour σ) (r.colour σ)).shape.size = nl + nr by
        simp only [ColourTree.shape, Bracketing.size, hn, hnl, hnr],
      EdgeTree.root_colour, EdgeTree.root_colour, hn, hn] at hG
    have hGr := isHom_stickForks_mul_treeFork (δ := δ) (q := q) hra (fun t => b (k₀ + nl + t))
      (by rw [hn]; exact hsr)
    rw [EdgeTree.root_colour, hn] at hGr
    have hsum : ∑ t ∈ range (nl + nr), (b (k₀ + t) + b (k₀ + t)) =
        ∑ t ∈ range nl, (b (k₀ + t) + b (k₀ + t)) +
          ∑ t ∈ range nr, (b (k₀ + nl + t) + b (k₀ + nl + t)) := by
      simp only [sum_range_add, add_assoc]
    refine ⟨?_, fun M z hM hz => ?_⟩
    · rw [EdgeTree.bodyWith, hsum]
      exact (((hBl.mul (StrandShift.isHom_projection q _ _)).stable _).mul
        ((hBr.mul (StrandShift.isHom_projection q _ _)).sh _)).mul (isHom_forkState hv)
    · rw [EdgeTree.colour, hG, EdgeTree.bodyWith, show (EdgeTree.node h l r).label = h from rfl]
      simp only [← hnl, ← hnr, ← add_assoc] at hM ⊢
      rw [sum_range_add (fun i => b i + b i) (k₀ + nl) nr] at hM
      refine blind_node_step hδ hq φ hv hBl hGr (fun z' hz' => hl _ z' ?_ hz')
        (fun z' hz' => ?_) hz
      · rw [← hnl, ← hM, add_assoc]
      · have := hr M z' (by rw [← hnr, sum_range_add (fun i => b i + b i) (k₀ + nl) nr]; exact hM)
          (by rwa [sum_range_add (fun i => b i + b i) k₀ nl])
        rwa [sum_range_add (fun i => b i + b i) k₀ nl] at this

end TL

/-! ### The sum of the states -/

namespace EdgeTree

variable {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}

/-- The states weighted edge by edge sum to the state of the combinations on the edges, when every
edge is in the two trees once. -/
theorem sum_smul_rootState (L R : EdgeTree nE g)
    (hcount : ∀ e, (if L.label.1 = e then 1 else 0) + (bodyEdges loop L).count e +
      (bodyEdges loop R).count e = 1)
    (c : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e) → K)
    (p : ∀ e, TLCat.of δ (σ e) ⟶ TLCat.of δ (σ e))
    (hp : ∀ e, ∑ D, c e D • TL.diagram δ (TemperleyLiebB.Diagram.toMatching D) = p e) :
    ∑ D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e), (∏ e, c e (D e)) • rootState δ loop σ D L R =
      L.bodyWith δ loop σ (fun e => TL.stableOf (p e)) *
        (TL.stableStrands δ).sh (σ L.label.1) (R.bodyWith δ loop σ fun e => TL.stableOf (p e)) *
        TL.stableOf (TL.reflectLin δ (σ L.label.1) (p L.label.1)) *
        (TL.stableStrands δ).arcCup (σ L.label.1) := by
  classical
  set r := L.label.1 with hr
  let S := TL.stableStrands δ
  let T := fun x : ∀ e, TLCat.of δ (σ e) ⟶ TLCat.of δ (σ e) =>
    L.bodyWith δ loop σ (fun e => TL.stableOf (x e)) *
      S.sh (σ r) (R.bodyWith δ loop σ fun e => TL.stableOf (x e)) *
      TL.stableOf (TL.reflectLin δ (σ r) (x r)) * S.arcCup (σ r)
  have hT : ∀ [DecidableEq (Fin nE)] (x : ∀ e, TLCat.of δ (σ e) ⟶ TLCat.of δ (σ e)) (e : Fin nE),
      ∃ Λ : (TLCat.of δ (σ e) ⟶ TLCat.of δ (σ e)) →ₗ[K] TL.StableTangle δ, ∀ u,
        T (Function.update x e u) = Λ u := by
    intro inst x e
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin nE)
    have hx : ∀ u, (fun e' => TL.stableOf (Function.update x e u e')) =
        Function.update (fun e' => TL.stableOf (x e')) e (TL.stableOf u) := fun u =>
      funext fun e' => Function.apply_update (fun _ => TL.stableOf) x e u e'
    set x' := fun e' => TL.stableOf (x e')
    obtain ⟨hL0, hL1⟩ := bodyWith_update (δ := δ) loop σ x' e L
    obtain ⟨hR0, hR1⟩ := bodyWith_update (δ := δ) loop σ x' e R
    have hc := hcount e
    by_cases he : r = e
    · subst he
      rw [if_pos rfl] at hc
      refine ⟨LinearMap.mulRight K (S.arcCup (σ r)) ∘ₗ LinearMap.mulLeft K
        (L.bodyWith δ loop σ x' * S.sh (σ r) (R.bodyWith δ loop σ x')) ∘ₗ
          TL.stableOf ∘ₗ TL.reflectLin δ (σ r), fun u => ?_⟩
      simp only [T, hx]
      rw [hL0 (by omega), hR0 (by omega), Function.update_self]
      rfl
    · rw [if_neg he] at hc
      rcases Nat.eq_zero_or_pos ((bodyEdges loop L).count e) with hcl | hcl
      · obtain ⟨Λ, hΛ⟩ := hR1 (by omega)
        refine ⟨LinearMap.mulRight K (S.arcCup (σ r)) ∘ₗ
          LinearMap.mulRight K (TL.stableOf (TL.reflectLin δ (σ r) (x r))) ∘ₗ
          LinearMap.mulLeft K (L.bodyWith δ loop σ x') ∘ₗ (S.sh (σ r)).toLinearMap ∘ₗ
          Λ ∘ₗ TL.stableOf, fun u => ?_⟩
        simp only [T, hx]
        rw [hL0 hcl, hΛ, Function.update_of_ne he]
        rfl
      · obtain ⟨Λ, hΛ⟩ := hL1 (by omega)
        refine ⟨LinearMap.mulRight K (S.arcCup (σ r)) ∘ₗ
          LinearMap.mulRight K (TL.stableOf (TL.reflectLin δ (σ r) (x r))) ∘ₗ
          LinearMap.mulRight K (S.sh (σ r) (R.bodyWith δ loop σ x')) ∘ₗ
          Λ ∘ₗ TL.stableOf, fun u => ?_⟩
        simp only [T, hx]
        rw [hΛ, hR0 (by omega), Function.update_of_ne he]
        rfl
  let F : MultilinearMap K (fun e => TLCat.of δ (σ e) ⟶ TLCat.of δ (σ e)) (TL.StableTangle δ) :=
    { toFun := T
      map_update_add' := fun x e u v => by
        obtain ⟨Λ, hΛ⟩ := hT x e
        simp only [hΛ, map_add]
      map_update_smul' := fun x e a u => by
        obtain ⟨Λ, hΛ⟩ := hT x e
        simp only [hΛ, map_smul] }
  have hstate : ∀ D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e), rootState δ loop σ D L R =
      F fun e => TL.diagram δ (TemperleyLiebB.Diagram.toMatching (D e)) := fun D => by
    simp only [rootState, body_eq_bodyWith, ← hr]
    show _ = _ * TL.stableOf (TL.reflectLin δ (σ r) _) * _
    rw [show TL.reflectLin δ (σ r) (TL.diagram δ (TemperleyLiebB.Diagram.toMatching (D r))) =
      TL.diagram δ (TemperleyLiebB.Diagram.toMatching (D r)).reflect from TL.reflectLin_diagram _]
    rfl
  have hlin := F.map_sum (g := fun e D =>
    c e D • TL.diagram δ (TemperleyLiebB.Diagram.toMatching D))
  simp only [hp] at hlin
  simp only [hstate, ← F.map_smul_univ]
  exact hlin.symm

/-- In two trees over their common edge every edge is once. -/
theorem count_bodyEdges_eq_one {nV : ℕ} {ends : Fin nE → Bool → Fin nV}
    {slot : Fin nE → Bool → Fin 3} (hI : LollipopIncidence ends loop slot) {L R : EdgeTree nE g}
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (e : Fin nE) :
    (if L.label.1 = e then 1 else 0) + (bodyEdges loop L).count e +
      (bodyEdges loop R).count e = 1 := by
  classical
  have hRr : R.label.1 = L.label.1 := by rw [hLR]
  have hRt : L.label.1 ∉ R.edges.tail := by
    have := (hI.nodup hR).1
    rw [edges_eq_cons R, hRr, List.nodup_cons] at this
    exact this.1
  have hnd : (L.edges ++ R.edges.tail ++ (L.leaves ++ R.leaves).map loop).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨(hI.nodup hL).1, (hI.nodup hR).1.tail,
      ?_⟩, (hI.leaves_nodup hL hR hLR).map hI.loop_injective, ?_⟩
    · intro x hx y hy hxy
      subst hxy
      exact hRt (hI.eq_of_mem_edges hL hR hLR hx (List.mem_of_mem_tail hy) ▸ hy)
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨i, -, hi⟩ := List.mem_map.1 hy
      refine (List.mem_append.1 hx).elim (fun h => ?_) (fun h => ?_)
      · exact LollipopIncidence.notMem_of_mem_edges hL h ⟨i, hi⟩
      · exact LollipopIncidence.notMem_of_mem_edges hR (List.mem_of_mem_tail h) ⟨i, hi⟩
  have hmem : e ∈ L.edges ++ R.edges.tail ++ (L.leaves ++ R.leaves).map loop := by
    by_cases he : e ∈ Set.range loop
    · obtain ⟨i, rfl⟩ := he
      exact List.mem_append_right _ (List.mem_map_of_mem (hI.mem_leaves hL hR hLR i))
    · refine List.mem_append_left _ (List.mem_append.2 ?_)
      rcases hI.mem_edges_or hL hR hLR he with h | h
      · exact .inl h
      · rw [edges_eq_cons R, List.mem_cons] at h
        exact h.imp (fun h => by rw [h, hRr]; exact L.label_mem_edges) id
  have := List.count_eq_one_of_mem hnd hmem
  rw [edges_eq_cons L] at this
  simp only [List.count_append, List.count_cons, List.map_append, beq_iff_eq] at this
  simp only [bodyEdges, List.count_append]
  omega

end EdgeTree

namespace BHMVPlanar

variable {m nV : ℕ} {A : ℂˣ} {δ : ℂ}

/-- The vector of a row is blind to which leg of a petal carries an idempotent. -/
theorem isBlindToLegs_rowVector {r : ℕ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
    (hδq : δ = -qInt (A ^ 2) 2) (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) (hδ0 : δ ≠ 0)
    (c : Fin g → ℕ) (hc : ∀ j, c j < r) {b : ℕ → ℕ} (hb : ∀ j : Fin g, b j = c j) :
    TL.IsBlindToLegs (rowVector A hδ0 c) b (A ^ 2) g := by
  have hbsum : ∀ j ≤ g, rowOffset c j = ∑ i ∈ range j, (b i + b i) := fun j hj => by
    rw [rowOffset]
    refine sum_nbij (fun t => (t : ℕ)) (fun t ht => mem_range.2 (mem_filter.1 ht).2)
      (fun t _ t' _ h => Fin.ext h) (fun i hi => ?_) fun t _ => ?_
    · have hi := mem_range.1 hi
      exact ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
    · rw [hb]; omega
  let P : (TL.stableStrands δ).PetalModel 0 g (bhmvStateSpace ℂ A [g]) :=
    { v := rowVector A hδ0
      slideLeft := fun a i c k x h hk _ => by
        simpa using rowVector_slide A hδA hδ0 h hk false x
      slideRight := fun a i c k x h hk _ => by
        simpa using rowVector_slide A hδA hδ0 h hk true x }
  intro j hj x hx
  have hbj : b j = c ⟨j, hj⟩ := hb ⟨j, hj⟩
  have hall := StrandShift.rowOffset_update_all c ⟨j, hj⟩ (c ⟨j, hj⟩)
  rw [Function.update_eq_self, hbsum g le_rfl] at hall
  have := (P.slide c ⟨j, hj⟩ (StrandShift.isTurn_projection hδq hq (hc ⟨j, hj⟩)) x (by
    rwa [show 0 + rowOffset (Function.update c ⟨j, hj⟩ 0) g + c ⟨j, hj⟩ + c ⟨j, hj⟩ =
      ∑ i ∈ range g, (b i + b i) by omega])).2
  rw [Function.update_eq_self, zero_add, hbsum j hj.le] at this
  rwa [hbj]

variable (hm : 1 ≤ m) (hord : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1)))
  (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2))
include hm hord hδ

/-- **The sum of the states of a lollipop tree is the vector of its tree of forks.** -/
theorem sum_smul_rowVector_rootState (hδ0 : δ ≠ 0) {ends : Fin nE → Bool → Fin nV}
    {loop : Fin g → Fin nE} {slot : Fin nE → Bool → Fin 3}
    (hI : LollipopIncidence ends loop slot) {L R : EdgeTree nE g}
    (hL : L.Hangs ends loop slot) (hR : R.Hangs ends loop slot)
    (hLR : R.label = (L.label.1, !L.label.2)) (π : Fin g → Fin g)
    (hπ : L.leaves ++ R.leaves = List.ofFn π) (σ : Fin nE → ℕ) (a : Fin g → Fin m)
    (ha : ∀ t, (a t : ℕ) = σ (loop (π t)))
    (hT : (ColourTree.node 0 (L.colour σ) (R.colour σ)).IsAdmissible (2 * m - 1))
    (hs : ∀ t : Fin g, truncatedCG (2 * m - 1) (a t : ℕ) (a t : ℕ)
      ((ColourTree.node 0 (L.colour σ) (R.colour σ)).leafColour t) = 1) :
    ∑ D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e),
        (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
          (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) •
        rowVector A hδ0 (fun t => (a t : ℕ)) (EdgeTree.rootState δ loop σ D L R) =
      treeVector A hδ0 a (ColourTree.node 0 (L.colour σ) (R.colour σ)) := by
  classical
  obtain ⟨hδq, hq, hu, -⟩ := qInt_chebyshevS_gramMatrix_ne_zero hm hord hδ
  obtain ⟨hv, hLa, hRa⟩ := hT
  have hRr : R.label.1 = L.label.1 := by rw [hLR]
  rw [EdgeTree.root_colour, EdgeTree.root_colour, hRr] at hv
  have hbound : ∀ e, σ e ≤ 2 * m - 1 := fun e => by
    by_cases he : e ∈ Set.range loop
    · obtain ⟨i, rfl⟩ := he
      have hi := hπ ▸ hI.mem_leaves hL hR hLR i
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hi
      have := (a t).isLt
      rw [← ha]
      omega
    · exact (hI.mem_edges_or hL hR hLR he).elim (EdgeTree.colour_le hLa e)
        (EdgeTree.colour_le hRa e)
  have hΔ : ∀ e, ∀ j, j < σ e → IsUnit ((Polynomial.Chebyshev.S ℂ j).eval δ) := by
    intro e j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact isUnit_iff_ne_zero.2 (hu j hj0 (by have := hbound e; omega))
  let S := TL.stableStrands δ
  -- the sum has the idempotent on every edge
  rw [← sum_congr rfl fun D _ => map_smul (rowVector A hδ0 fun t => (a t : ℕ))
      (∏ e, (TemperleyLiebB.TL.basis ℂ δ (σ e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (σ e)) (D e)) (EdgeTree.rootState δ loop σ D L R),
    ← map_sum, EdgeTree.sum_smul_rootState L R
      (EdgeTree.count_bodyEdges_eq_one hI hL hR hLR) _ _
      fun e => TemperleyLiebB.sum_repr_jonesWenzl (hΔ e),
    show TL.reflectLin δ (σ L.label.1) (TL.jonesWenzl δ (σ L.label.1)).asHom =
        (TL.jonesWenzl δ (σ L.label.1)).asHom from
      (TL.isJonesWenzl_jonesWenzl
        fun j _ hj => hΔ L.label.1 j hj).isInternalClasp.reflectLin_eq]
  simp only [← TL.projection_stableStrands (A ^ 2) hδq]
  -- the loops carry the idempotent on both legs
  set b := loopsExt a
  have hb : ∀ t : Fin g, b t = (a t : ℕ) := fun t => by simp [b, loopsExt]
  have hφ := isBlindToLegs_rowVector (g := g) (by rw [hδ]; ring) hδq hq hδ0
    (fun t => (a t : ℕ)) (fun t => by have := (a t).isLt; omega) hb
  have hlen : L.leaves.length + R.leaves.length = g := by
    simpa using congrArg List.length hπ
  have hsize : ∀ T : EdgeTree nE g, (T.colour σ).shape.size = T.leaves.length := fun T => by
    rw [EdgeTree.shape_colour, EdgeTree.size_shape]
  have hget : ∀ t (ht : t < g), b t = σ (loop ((L.leaves ++ R.leaves)[t]'(by simp [hlen, ht]))) :=
    fun t ht => by simp [hπ, hb ⟨t, ht⟩, ha]
  have hsticks : ∀ t < g, truncatedCG (2 * m - 1) (b t) (b t)
      ((ColourTree.node 0 (L.colour σ) (R.colour σ)).leafColour t) = 1 := fun t ht => by
    rw [hb ⟨t, ht⟩]; exact hs ⟨t, ht⟩
  have hsR : ∀ t < R.leaves.length, truncatedCG (2 * m - 1) (b (L.leaves.length + t))
      (b (L.leaves.length + t)) ((R.colour σ).leafColour t) = 1 := fun t ht => by
    have := hsticks (L.leaves.length + t) (by omega)
    rwa [ColourTree.leafColour, if_neg (by rw [hsize]; omega), hsize,
      Nat.add_sub_cancel_left] at this
  obtain ⟨hBL, hGL⟩ := TL.blind_stickForks_mul_treeFork hδq hq _ b loop σ hφ L 0 hLa (by omega)
    (fun t ht => by simp only [zero_add]; rw [hget t (by omega), List.getElem_append_left])
    (fun t ht => by
      have := hsticks t (by omega)
      simp only [zero_add]
      rwa [ColourTree.leafColour, if_pos (by rw [hsize]; exact ht)] at this)
  obtain ⟨hBR, hGR⟩ := TL.blind_stickForks_mul_treeFork hδq hq _ b loop σ hφ R L.leaves.length
    hRa (by omega) (fun t ht => by
      rw [hget _ (by omega), List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]) hsR
  have hgR := TL.isHom_stickForks_mul_treeFork (δ := δ) (q := A ^ 2) hRa
    (fun t => b (L.leaves.length + t)) (by rw [hsize]; exact hsR)
  simp only [hRr, zero_add, range_zero, sum_empty] at hGL hGR hBL hBR
  rw [EdgeTree.root_colour, hRr, hsize] at hgR
  have hstep := TL.blind_node_step hδq hq _ hv hBL hgR (o := 0) (M := 0)
    (fun z hz => hGL
      (∑ t ∈ range R.leaves.length, (b (L.leaves.length + t) + b (L.leaves.length + t)))
      z (by rw [← sum_range_add (fun i => b i + b i), hlen]) (by simpa using hz))
    (fun z hz => by
      simpa using hGR 0 z (by rw [hlen, add_zero]) (by simpa using hz))
    (z := 1) StrandShift.IsHom.one
  have hG := TL.stickForks_mul_treeFork_node (δ := δ) (q := A ^ 2) (c := 0) (r := R.colour σ)
    hLa b
  rw [show (ColourTree.node 0 (L.colour σ) (R.colour σ)).shape.size = g by
      simp only [ColourTree.shape, Bracketing.size, hsize, hlen],
    EdgeTree.root_colour, EdgeTree.root_colour, hRr, hsize, hsize] at hG
  simp only [mul_one, StrandShift.sh_zero] at hstep
  rw [← hG] at hstep
  refine Eq.trans ?_ hstep.symm
  refine congrArg _ ?_
  set r := L.label.1
  rw [StrandShift.projection_zero, mul_one, EdgeTree.forkState, Nat.sub_zero, add_zero,
    Nat.sub_self, Nat.zero_div, show (σ r + σ r) / 2 = σ r by omega, StrandShift.sh_zero]
  have hr : σ r < 2 * m - 1 + 2 := by have := hbound r; omega
  have hP : S.projection (A ^ 2) (σ r) * S.projection (A ^ 2) (σ r) = S.projection (A ^ 2) (σ r) :=
    S.projection_mul_self hδq hq hr
  simp only [mul_assoc]
  refine congrArg _ ?_
  rw [← mul_assoc (S.projection (A ^ 2) (σ r)) (S.sh (σ r) _),
    StrandShift.isHom_projection (A ^ 2) S (σ r), mul_assoc, map_mul, mul_assoc]
  refine congrArg _ ?_
  rw [← mul_assoc, ← StrandShift.isHom_projection (A ^ 2) S (σ r), mul_assoc,
    ← S.projection_mul_arcCup hδq hq hr, ← mul_assoc, hP]

end BHMVPlanar

end Canon

end
