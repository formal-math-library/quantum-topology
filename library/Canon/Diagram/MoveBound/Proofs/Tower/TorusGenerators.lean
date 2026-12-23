/-
Generators of a triangulated torus that are short under every map with short edges.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceWords

/-!
# Generators of a triangulated torus

The group of a triangulated torus has two free generators at every vertex that are short in every
presented group to which the torus maps with short edges: they are walks along boundedly many
edges, and the words of the edges make up the words of the walks.

## Main results

* `LowDimensionalTopology.Tower.exists_torus_generators`.
-/

open Set
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal faceSet labelPoint mem_faceSet)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Two loops closed up along the same path make up the loop of the composed path. -/
theorem closedLoop_mul {Y : Type*} [TopologicalSpace Y] {b x y z : Y} (A : Path b x) (B : Path b y)
    (C : Path b z) (P : Path x y) (Q : Path y z) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((B.trans Q).trans C.symm)) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((A.trans P).trans B.symm)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((A.trans (P.trans Q)).trans C.symm)) := by
  show Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk ((A.trans P).trans B.symm))
    (Path.Homotopic.Quotient.mk ((B.trans Q).trans C.symm)) = _
  simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.symm _),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The paths of a space closed up along chosen paths from a base point of the target. -/
def closedTransport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {b : Y}
    (p : ∀ x, Path b (f x)) : PathTransport X (FundamentalGroup Y b) where
  toFun {x y} γ := (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((p x).trans (γ.map f.continuous)).trans (p y).symm)))⁻¹
  map_trans {x y z} γ γ' := by
    rw [← _root_.mul_inv_rev, inv_inj, closedLoop_mul, Path.map_trans]
  map_homotopic {x y γ γ'} h := by
    rw [Path.Homotopic.Quotient.eq.2 (Path.Homotopic.hcomp (Path.Homotopic.hcomp
      (Path.Homotopic.refl _) (h.map f)) (Path.Homotopic.refl _))]

/-- **Short generators of a triangulated torus.** -/
theorem exists_torus_generators {T : Finset (Finset (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧
      AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩
      convexHull ℝ (u : Set _) ⊆ convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : U = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
    (g : U ≃ₜ Circle × Circle) {v : U} (hv : ∃ s ∈ T, v.1 ∈ s) :
    ∃ γ : Fin 2 → Path v v,
      (∀ x : FundamentalGroup U v, x ∈ Subgroup.closure
        ({FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 0)),
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 1))} : Set _)) ∧
      ∀ {Y : Type} [TopologicalSpace Y] (f : C(U, Y)) {b : Y} (p : ∀ x, Path b (f x)) {N L : ℕ}
        (φ : FreeGroup (Fin N) →* FundamentalGroup Y b),
        (∀ s ∈ T, ∀ x y : U, x.1 ∈ s → y.1 ∈ s → ∀ δ : Path x y,
          (∀ t, (δ t).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
          ∃ w, w.toWord.length ≤ L ∧ φ w = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (((p x).trans (δ.map f.continuous)).trans (p y).symm))) →
        ∀ i, ∃ w, w.toWord.length ≤ 2 ^ ((4 * T.card + 10) ^ 4) * L ∧
          φ w = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (((p v).trans ((γ i).map f.continuous)).trans
              (p v).symm)) := by
  classical
  subst hU
  obtain ⟨c, pt, hc1, hmem, hcov, -, e, he⟩ :=
    exists_listedComplex T (fun s hs => (hT s hs).2.2) hint
  have hn : c.1 ≤ 4 * T.card := by
    rw [hc1, mul_comm]
    convert Finset.card_biUnion_le_card_mul T id 4 fun s hs => (hT s hs).2.1 using 3
  have hle : ∀ m ∈ c.2, ∀ k ∈ m, k ≤ c.1 := fun m hm k hk => ((hmem m hm).1 k hk).le
  have hpt : ∀ (i : ℕ) (hi : SameMember c i i),
      (e (labelVertex hi) : EuclideanSpace ℝ (Fin 3)) = pt i := by
    intro i hi
    rw [he, Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi.1⟩ (fun j _ hj => by
      simp [coe_labelVertex, labelPoint, show (j : ℕ) ≠ i from fun h => hj (Fin.ext h)]) (by simp)]
    simp [coe_labelVertex, labelPoint]
  obtain ⟨s, hs, hvs⟩ := hv
  obtain ⟨m, hm, hsm⟩ := hcov s hs
  obtain ⟨k, hkm, hkv⟩ := (hsm _).1 hvs
  have hk : SameMember c k k := ⟨hle m hm k hkm, hle m hm k hkm, m, hm, hkm, hkm⟩
  obtain rfl : v = e (labelVertex hk) := Subtype.ext (by rw [hpt, hkv])
  obtain ⟨x, hxgen, -, hxwalk⟩ := exists_short_torus_loops hk (e.trans g)
  choose l η hl hlen hval hxη using hxwalk
  choose δ hδ using fun i => exists_walkPath (hl i)
  have hhom : ∀ i, (η i).Homotopic (δ i) := fun i => homotopic_iff_labelTransport.2
    ((hval i).trans (hδ i _ _ fun _ _ h => labelTransport_stepPath h).symm)
  let E : C(tetrahedraSpace c, ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) := e
  refine ⟨fun i => (δ i).map E.continuous, fun y => ?_, fun {Y} _ f {b} p {N L} φ hedge i => ?_⟩
  · obtain ⟨y, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective e (labelVertex hk)).2 y
    obtain ⟨a, b, rfl⟩ := hxgen y
    have hmap : ∀ i, FundamentalGroup.map (E : C(_, _)) (labelVertex hk) (x i) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((δ i).map E.continuous)) :=
      fun i => by
        rw [hxη i]
        exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ((hhom i).map E))
    rw [map_mul, map_zpow, map_zpow]
    refine Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) a)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure ?_) b)
    · exact Or.inl (hmap 0)
    · exact Or.inr (hmap 1)
  let F : C(tetrahedraSpace c, Y) := f.comp E
  let τ := closedTransport F fun z => p (E z)
  let val : ℕ → ℕ → FundamentalGroup Y b := fun i j =>
    if h : SameMember c i j then τ.toFun (stepPath h) else 1
  have hstep : ∀ i j, ∃ w, w.toWord.length ≤ L ∧ φ w = val i j := by
    intro i j
    simp only [val]
    split_ifs with h
    swap; · exact ⟨1, by simp, map_one φ⟩
    obtain ⟨hi, hj, m, hm, him, hjm⟩ := id h
    obtain ⟨s, hs, hsm⟩ := (hmem m hm).2
    obtain ⟨w, hw, hwφ⟩ := hedge s hs (E (labelVertex h.left)) (E (labelVertex h.right))
      ((hsm _).2 ⟨i, him, (hpt i h.left).symm⟩) ((hsm _).2 ⟨j, hjm, (hpt j h.right).symm⟩)
      ((stepPath h).map E.continuous) fun t => by
        rw [Path.map_coe, Function.comp_apply]
        show (e _ : EuclideanSpace ℝ (Fin 3)) ∈ _
        rw [he]
        simp only [coe_stepPath, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
          Finset.sum_add_distrib, ← Finset.smul_sum]
        have e1 := hpt i h.left
        have e2 := hpt j h.right
        rw [he] at e1 e2
        simp only [coe_labelVertex] at e1 e2
        rw [e1, e2]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ ((hsm _).2 ⟨i, him, rfl⟩))
          (subset_convexHull ℝ _ ((hsm _).2 ⟨j, hjm, rfl⟩)) (by linarith [t.2.2]) t.2.1 (by ring)
    refine ⟨w⁻¹, (FreeGroup.norm_inv_eq (x := w)).trans_le hw, ?_⟩
    rw [map_inv, hwφ]
    rfl
  have hwalk : ∀ l : List ℕ, ∃ w, w.toWord.length ≤ l.length * L ∧ φ w = walkVal val l := by
    intro l
    induction l with
    | nil => exact ⟨1, by simp, map_one φ⟩
    | cons i r ih =>
      cases r with
      | nil => exact ⟨1, by simp, map_one φ⟩
      | cons j r =>
        obtain ⟨w₁, h₁, e₁⟩ := hstep i j
        obtain ⟨w₂, h₂, e₂⟩ := ih
        refine ⟨w₁ * w₂, (FreeGroup.norm_mul_le w₁ w₂).trans ?_, ?_⟩
        · rw [List.length_cons, Nat.succ_mul]
          exact (Nat.add_le_add h₁ h₂).trans_eq (Nat.add_comm _ _)
        · rw [map_mul, e₁, e₂]
          rfl
  obtain ⟨w, hw, hwφ⟩ := hwalk (l i)
  refine ⟨w⁻¹, ?_, ?_⟩
  · refine (FreeGroup.norm_inv_eq (x := w)).trans_le ?_
    exact hw.trans (Nat.mul_le_mul_right L
      ((hlen i).trans (le_trans (by omega) (pieceBound_le hn).2)))
  · rw [map_inv, hwφ, ← hδ i τ val fun a b h => by simp only [val, dif_pos h]]
    exact inv_inv _

end LowDimensionalTopology.Tower

end
