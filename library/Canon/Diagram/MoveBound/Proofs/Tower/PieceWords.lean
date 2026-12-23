/-
Words for the edges and for the peripheral generators of a triangulated piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.TorusLoops
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorIso
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Words of a triangulated piece

The group of a connected finite complex in space has a presentation with generators and relators
bounded in the number of simplices, with paths from the base to all points along which every
edge is a short word; and on every subcomplex that is a torus two loops at any vertex generate
the group of the torus freely and are short words.

## Main results

* `LowDimensionalTopology.Tower.exists_piece_words`.
-/

open Set
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal faceSet labelPoint mem_faceSet labelPoint_mem
  convex_faceSet faceSet_subset mem_tetrahedraSpace exists_isStraight)
open LowDimensionalTopology.ListedGroup

noncomputable section

namespace LowDimensionalTopology.Tower

variable {c : ℕ × List (List ℕ)} {a : ℕ}

/-- A connected listed complex is path connected. -/
theorem pathConnectedSpace_tetrahedraSpace [ConnectedSpace (tetrahedraSpace c)] :
    PathConnectedSpace (tetrahedraSpace c) := by
  refine ⟨inferInstance, fun x₀ y => ?_⟩
  let F : List ℕ → Set (tetrahedraSpace c) := fun m => Subtype.val ⁻¹' faceSet c.1 m
  have hF : ∀ m, IsClosed (F m) := fun m => by
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [show faceSet c.1 m = stdSimplex ℝ (Fin (c.1 + 1)) ∩
        ⋂ (i : Fin (c.1 + 1)) (_ : (i : ℕ) ∉ m), {x | x i = 0} by
      ext x; simp [mem_faceSet]]
    exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)
  have hjoin : ∀ m ∈ c.2, ∀ u ∈ F m, ∀ w ∈ F m, Joined u w := fun m hm u hu w hw =>
    ⟨(exists_isStraight u w (((convex_faceSet c.1 m).segment_subset hu hw).trans
      (faceSet_subset hm (List.Subset.refl m)))).choose⟩
  have hcl : ∀ p : tetrahedraSpace c → Prop, (∀ u w, Joined u w → p u → p w) →
      IsClosed {u | p u} := fun p hp => by
    have e : {u | p u} = ⋃ m ∈ {m | m ∈ c.2 ∧ ∃ u ∈ F m, p u}, F m := by
      ext u
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      refine ⟨fun hu => ?_, fun ⟨m, ⟨hm, w, hw, hpw⟩, hu⟩ => hp w u (hjoin m hm w hw u hu) hpw⟩
      obtain ⟨m, hm, hs, hz⟩ := mem_tetrahedraSpace.1 u.2
      exact ⟨m, ⟨hm, u, mem_faceSet.2 ⟨hs, hz⟩, hu⟩, mem_faceSet.2 ⟨hs, hz⟩⟩
    rw [e]
    exact ((List.finite_toSet c.2).subset fun m hm => hm.1).isClosed_biUnion fun m _ => hF m
  have hclopen : IsClopen {u | Joined x₀ u} :=
    ⟨hcl _ fun u w h hu => hu.trans h, isClosed_compl_iff.1
      (hcl (fun u => ¬Joined x₀ u) fun u w h hu hw => hu (hw.trans h.symm))⟩
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨x₀, Joined.refl x₀⟩) y

/-- A label is determined by its point. -/
theorem eq_of_labelVertex_eq {i j : ℕ} (hi : SameMember c i i) (hj : SameMember c j j)
    (h : labelVertex hi = labelVertex hj) : i = j := by
  have := congrFun (congrArg Subtype.val h) ⟨i, Nat.lt_succ_of_le hi.1⟩
  simpa [coe_labelVertex, labelPoint] using this

/-- The bounds of the words of a piece fit under a single exponential. -/
theorem pieceBound_le {n t : ℕ} (h : n ≤ 4 * t) :
    (n + 1) * (n + 1) ≤ 2 ^ ((4 * t + 10) ^ 4) ∧
      torusWalkBound n + 2 * (n + 1) + 2 ≤ 2 ^ ((4 * t + 10) ^ 4) := by
  set X := 4 * t + 10 with hX
  have hX10 : 10 ≤ X := by omega
  have hn : n + 10 ≤ X := by omega
  have hX2 : X ≤ 2 ^ X := Nat.lt_two_pow_self.le
  set N := (n + 1) * (n + 1) with hNd
  have hN : N + 1 ≤ X ^ 2 := by nlinarith [Nat.pow_le_pow_left (show n + 2 ≤ X by omega) 2]
  have hC : cramerBound N (n + 3) + 1 ≤ 2 ^ (3 * X ^ 3 + 1) :=
    calc cramerBound N (n + 3) + 1 ≤ (X ^ 2) ^ N * X ^ N + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul (N.factorial_le_pow.trans
            (Nat.pow_le_pow_left (by omega) N)) (Nat.pow_le_pow_left (by omega) N)) 1
      _ = X ^ (3 * N) + 1 := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ (2 ^ X) ^ (3 * X ^ 2) + 1 := Nat.add_le_add_right ((Nat.pow_le_pow_left hX2 _).trans
          (Nat.pow_le_pow_right Nat.one_le_two_pow (by omega))) 1
      _ = 2 ^ (3 * X ^ 3) + 1 := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (3 * X ^ 3 + 1) := by
          rw [pow_succ 2]
          have := Nat.one_le_two_pow (n := 3 * X ^ 3)
          omega
  have hexp : 6 * X ^ 3 + 2 + (3 * X + 4) + 1 ≤ X ^ 4 := by
    have h4 : 10 * X ^ 3 ≤ X ^ 4 := by rw [pow_succ' X 3]; exact Nat.mul_le_mul_right _ hX10
    have h3 : 10 * 10 * X ≤ X ^ 3 := by rw [pow_succ, pow_two]; gcongr
    omega
  have h2X : N ≤ 2 ^ (2 * X) := by
    rw [mul_comm 2 X, pow_mul]
    exact (Nat.le_add_right N 1).trans (hN.trans (Nat.pow_le_pow_left hX2 2))
  refine ⟨h2X.trans (Nat.pow_le_pow_right two_pos (by omega)), ?_⟩
  have hS : shortBasisBound N (n + 3) * (2 * (n + 1)) ≤ 2 ^ (6 * X ^ 3 + 2 + (3 * X + 4)) :=
    calc shortBasisBound N (n + 3) * (2 * (n + 1))
        ≤ 4 * (2 ^ X) ^ 2 * (2 ^ (3 * X ^ 3 + 1)) ^ 2 * (2 * 2 ^ X) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
            (hN.trans (Nat.pow_le_pow_left hX2 2))) (Nat.pow_le_pow_left hC 2)) ?_
          exact Nat.mul_le_mul le_rfl (le_trans (by omega) hX2)
      _ = 2 ^ (6 * X ^ 3 + 2 + (3 * X + 3)) := by
          rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul, ← pow_succ' 2 X, ← pow_add,
            ← pow_add, ← pow_add]
          ring_nf
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  have hsmall : 2 * (n + 1) + 3 ≤ 2 ^ (6 * X ^ 3 + 2 + (3 * X + 4)) := by
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (show X + 1 ≤ _ by omega))
    rw [pow_succ 2]
    omega
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos hexp)
  rw [torusWalkBound, pow_succ 2, ← hNd]
  omega

/-- A walk between two labels, closed up along certified walks, is a word hardly longer. -/
theorem exists_word_of_walk {X : Type*} [TopologicalSpace X] {ha : SameMember c a a}
    {P : List (List ℕ)} (hP : treeTest c a P = true)
    (hlen : ∀ v, SameMember c v v → (P.getD v []).length ≤ c.1 + 1)
    (e : C(tetrahedraSpace c, X)) {G : Type*} [Group G]
    (φ : G →* FundamentalGroup X (e (labelVertex ha))) (len : G → ℕ)
    (hw : ∀ l, isWalk c a a l → ∀ γ : Path (labelVertex ha) (labelVertex ha),
      (labelTransport c).toFun γ = walkVal (stepVal c) l →
      ∃ w, len w ≤ l.length ∧
        φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map e.continuous)))
    {i j : ℕ} {hi : SameMember c i i} {hj : SameMember c j j} {l : List ℕ}
    (hl : isWalk c i j l) (πi : Path (labelVertex ha) (labelVertex hi))
    (πj : Path (labelVertex ha) (labelVertex hj)) (δ : Path (labelVertex hi) (labelVertex hj))
    (hπi : (labelTransport c).toFun πi = treePath c P i)
    (hπj : (labelTransport c).toFun πj = treePath c P j)
    (hδ : (labelTransport c).toFun δ = walkVal (stepVal c) l) :
    ∃ w, len w ≤ l.length + 2 * (c.1 + 1) ∧ φ w = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk
        (((πi.map e.continuous).trans (δ.map e.continuous)).trans
          (πj.map e.continuous).symm)) := by
  obtain ⟨h1, v1⟩ := isWalk_append ((treeTest_iff.1 hP).2.2 i hi) hl
  obtain ⟨h2, v2⟩ := isWalk_reverse ((treeTest_iff.1 hP).2.2 j hj)
  obtain ⟨h3, v3⟩ := isWalk_append h1 h2
  have hsymm : (labelTransport c).toFun πj.symm = ((labelTransport c).toFun πj)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by
      rw [← (labelTransport c).map_trans,
        (labelTransport c).map_homotopic ⟨(Path.Homotopy.reflSymmTrans πj).symm⟩,
        (labelTransport c).map_refl])
  obtain ⟨w, hwl, hwφ⟩ := hw _ h3 ((πi.trans δ).trans πj.symm) (by
    rw [(labelTransport c).map_trans, (labelTransport c).map_trans, hsymm, hπi, hπj, hδ, v3, v1,
      v2, treePath, treePath])
  refine ⟨w, hwl.trans ?_, by rw [hwφ, Path.map_trans, Path.map_trans, Path.map_symm]⟩
  simp only [List.length_append, List.length_tail, List.length_reverse]
  have := hlen i hi
  have := hlen j hj
  omega

/-- The space of the members over a subfamily is the subcomplex of that subfamily. -/
theorem exists_subcomplex_homeomorph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Set V} (p : ℕ → V) (e : tetrahedraSpace c ≃ₜ X)
    (he : ∀ x, (e x : V) = ∑ i : Fin (c.1 + 1), (x : Fin (c.1 + 1) → ℝ) i • p i)
    (T' : Set (Finset V)) (L : List (List ℕ)) (hL : ∀ m ∈ L, m ∈ c.2 ∧ ∀ k ∈ m, k ≤ c.1)
    (hLT : ∀ m ∈ L, ∃ s ∈ T', ∀ v, v ∈ s ↔ ∃ k ∈ m, p k = v)
    (hTL : ∀ s ∈ T', ∃ m ∈ L, ∀ v, v ∈ s ↔ ∃ k ∈ m, p k = v) :
    ∃ g : tetrahedraSpace (c.1, L) ≃ₜ ↥(⋃ s ∈ T', convexHull ℝ (s : Set V)),
      ∀ (x : tetrahedraSpace (c.1, L)) (hx : (x : Fin (c.1 + 1) → ℝ) ∈ tetrahedraSpace c),
        (g x : V) = e ⟨x.1, hx⟩ := by
  have hsub : tetrahedraSpace (c.1, L) ⊆ tetrahedraSpace c :=
    tetrahedraSpace_subset fun m hm => ⟨m, (hL m hm).1, List.Subset.refl m⟩
  set f : tetrahedraSpace (c.1, L) → V := fun x => e (inclusion hsub x) with hf
  have hemb : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (Topology.IsEmbedding.inclusion hsub))
  have hmem : ∀ m ∈ L, ∀ k ∈ m, labelPoint c.1 k ∈ faceSet c.1 m := fun m hm k hk =>
    labelPoint_mem ((hL m hm).2 k hk) hk
  set F : (Fin (c.1 + 1) → ℝ) → V := fun x => ∑ i, x i • p i with hFdef
  have hFv : ∀ k ≤ c.1, F (labelPoint c.1 k) = p k := fun k hk => by
    rw [hFdef]
    simp only
    rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hk⟩ (fun i _ hi => by
      simp [labelPoint, show (i : ℕ) ≠ k from fun h => hi (Fin.ext h)]) (by simp)]
    simp [labelPoint]
  have hrange : range f = ⋃ s ∈ T', convexHull ℝ (s : Set V) := by
    refine Subset.antisymm ?_ (iUnion₂_subset fun s hs => ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨m, hm, hx, h0⟩ := mem_tetrahedraSpace.1 x.2
      obtain ⟨s, hs, hsm⟩ := hLT m hm
      refine mem_iUnion₂.2 ⟨s, hs, ?_⟩
      rw [hf]
      simp only
      rw [he]
      show F x.1 ∈ _
      rw [hFdef]
      simp only
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.filter fun i : Fin (c.1 + 1) => (i : ℕ) ∈ m)) fun i _ hi => by
          rw [h0 i (by simpa using hi), zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i) ?_ fun i hi => ?_
      · exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          h0 i (by simpa using hi)).trans hx.2
      · exact subset_convexHull ℝ _ ((hsm _).2 ⟨i, (Finset.mem_filter.1 hi).2, rfl⟩)
    · obtain ⟨m, hm, hsm⟩ := hTL s hs
      have hconv : Convex ℝ (F '' faceSet c.1 m) := by
        refine (convex_faceSet c.1 m).is_linear_image ⟨fun x y => ?_, fun r x => ?_⟩
        · simp [hFdef, add_smul, Finset.sum_add_distrib]
        · simp [hFdef, mul_smul, Finset.smul_sum]
      refine (convexHull_min ?_ hconv).trans ?_
      · intro z hz
        obtain ⟨k, hk, rfl⟩ := (hsm z).1 hz
        exact ⟨_, hmem m hm k hk, hFv k ((hL m hm).2 k hk)⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨⟨x, faceSet_subset (c := (c.1, L)) hm (List.Subset.refl m) hx⟩, by
          rw [hf]; simp only; rw [he]⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange), fun x hx => rfl⟩

/-- A homeomorphism gives a bijection of the loops at the given base points. -/
theorem bijective_mapOfEq_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X ≃ₜ Y) {x : X} {y : Y} (h : g x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq (g : C(X, Y)) h) := by
  subst h
  have e : FundamentalGroup.mapOfEq (g : C(X, Y)) (rfl : g x = g x) =
      FundamentalGroup.map (g : C(X, Y)) x := MonoidHom.ext fun q => by
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [e]
  exact FundamentalGroup.map_homeomorph_bijective g x

open scoped Classical in
/-- **Words of a triangulated piece.** -/
theorem exists_piece_words {P : Set (EuclideanSpace ℝ (Fin 3))} {T : Finset (Finset
    (EuclideanSpace ℝ (Fin 3)))}
    (hT : ∀ s ∈ T, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s →
        (EuclideanSpace ℝ (Fin 3))) ∧
      ∀ u ⊆ s, u.Nonempty → u ∈ T)
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ∩ convexHull ℝ (u
        : Set (EuclideanSpace ℝ (Fin 3))) ⊆
      convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u))
    (hP : P = ⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) (hc : IsConnected P) :
    let K := 2 ^ ((4 * T.card + 10) ^ 4)
    ∃ (N : ℕ) (a : P) (φ : FreeGroup (Fin N) →* FundamentalGroup P a)
      (p : ∀ v : P, Path a v),
      N ≤ K ∧ Function.Surjective φ ∧
      (∃ R : Set (FreeGroup (Fin N)), φ.ker = Subgroup.normalClosure R ∧
        ∀ r ∈ R, r.toWord.length ≤ K) ∧
      (∀ s ∈ T, ∀ u v : P, u.1 ∈ s → v.1 ∈ s → ∀ γ : Path u v,
        (∀ x, (γ x).1 ∈ convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) →
        ∃ w, w.toWord.length ≤ K ∧ φ w = FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (((p u).trans γ).trans (p v).symm))) ∧
      ∀ T' ⊆ T, (∀ s ∈ T', ∀ u ⊆ s, u.Nonempty → u ∈ T') →
        Nonempty (↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) ≃ₜ Circle ×
            Circle) →
        ∀ v : P, (∃ s ∈ T', v.1 ∈ s) → ∀ hv : v.1 ∈ ⋃ s ∈ T',
            convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))),
        ∃ γ : Fin 2 → Path (⟨v.1, hv⟩ : ↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin
            3))))) ⟨v.1, hv⟩,
          (∀ x : FundamentalGroup ↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))
              ⟨v.1, hv⟩,
            ∃ m n : ℤ, x = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 0)) ^ m *
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 1)) ^ n) ∧
          (∀ m n : ℤ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 0)) ^ m *
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ 1)) ^ n = 1 →
            m = 0 ∧ n = 0) ∧
          ∀ i, ∀ δ : Path v v, (∀ x, (δ x).1 = (γ i x).1) →
            ∃ w, w.toWord.length ≤ K ∧ φ w = FundamentalGroup.fromPath
              (Path.Homotopic.Quotient.mk (((p v).trans δ).trans (p v).symm)) := by
  intro K
  subst hP
  obtain ⟨c, pt, hc1, hmem, hcov, hinj, e, he⟩ :=
    exists_listedComplex T (fun s hs => (hT s hs).2.2.1) hint
  have : ConnectedSpace ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :=
      isConnected_iff_connectedSpace.1 hc
  have : ConnectedSpace (tetrahedraSpace c) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have := pathConnectedSpace_tetrahedraSpace (c := c)
  have hPc : PathConnectedSpace ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :=
    e.surjective.pathConnectedSpace e.continuous
  have hn : c.1 ≤ 4 * T.card := by
    rw [hc1, mul_comm]
    convert Finset.card_biUnion_le_card_mul T id 4 fun s hs => (hT s hs).2.1 using 3
  obtain ⟨hNK, hTK⟩ := pieceBound_le hn
  have hle : ∀ m ∈ c.2, ∀ k ∈ m, k ≤ c.1 := fun m hm k hk => ((hmem m hm).1 k hk).le
  -- the points of the labels
  have hpt : ∀ (i : ℕ) (hi : SameMember c i i), (e (labelVertex hi) : (EuclideanSpace ℝ (Fin 3)))
      = pt i := by
    intro i hi
    rw [he, Finset.sum_eq_single ⟨i, Nat.lt_succ_of_le hi.1⟩ (fun j _ hj => by
      simp [coe_labelVertex, labelPoint, show (j : ℕ) ≠ i from fun h => hj (Fin.ext h)]) (by simp)]
    simp [coe_labelVertex, labelPoint]
  -- the base
  obtain ⟨z, hz⟩ := hc.nonempty
  obtain ⟨s₀, hs₀, -⟩ := mem_iUnion₂.1 hz
  obtain ⟨m₀, hm₀, hsm₀⟩ := hcov s₀ hs₀
  obtain ⟨v₀, hv₀⟩ := (hT s₀ hs₀).1
  obtain ⟨a, ha₀, -⟩ := (hsm₀ v₀).1 hv₀
  have ha : SameMember c a a := ⟨hle m₀ hm₀ a ha₀, hle m₀ hm₀ a ha₀, m₀, hm₀, ha₀, ha₀⟩
  obtain ⟨Q, hQ, hQlen⟩ := exists_treeTest_short ha
  obtain ⟨φ, hφ, ⟨R, hR, hRlen⟩, hw⟩ := exists_bounded_presentation_of_homeomorph e ha
  -- the paths
  have hpex : ∀ v : ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))),
      ∃ q : Path (e (labelVertex ha)) v,
      ∀ (i : ℕ) (hi : SameMember c i i) (h : e (labelVertex hi) = v),
        ∃ π : Path (labelVertex ha) (labelVertex hi),
          (labelTransport c).toFun π = treePath c Q i ∧
            q = (π.map e.continuous).cast rfl h.symm := by
    intro v
    by_cases hv : ∃ (i : ℕ) (hi : SameMember c i i), e (labelVertex hi) = v
    · obtain ⟨i, hi, rfl⟩ := hv
      obtain ⟨π, hπ⟩ := exists_path_of_walk ((treeTest_iff.1 hQ).2.2 i hi) ha hi
      refine ⟨π.map e.continuous, fun j hj h => ?_⟩
      obtain rfl := eq_of_labelVertex_eq hj hi (e.injective h)
      exact ⟨π, hπ, rfl⟩
    · exact ⟨PathConnectedSpace.somePath _ _, fun i hi h => absurd ⟨i, hi, h⟩ hv⟩
  choose p hp using hpex
  have hword : ∀ {i j : ℕ} {hi : SameMember c i i} {hj : SameMember c j j} {l : List ℕ},
      isWalk c i j l → ∀ δ : Path (labelVertex hi) (labelVertex hj),
      (labelTransport c).toFun δ = walkVal (stepVal c) l →
      ∃ w : FreeGroup (Fin (pairBound c)), w.toWord.length ≤ l.length + 2 * (c.1 + 1) ∧
        φ w = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((p (e (labelVertex hi))).trans (δ.map e.continuous)).trans
            (p (e (labelVertex hj))).symm)) := fun {i j hi hj l} hl δ hδ => by
    obtain ⟨πi, hπi, hqi⟩ := hp (e (labelVertex hi)) i hi rfl
    obtain ⟨πj, hπj, hqj⟩ := hp (e (labelVertex hj)) j hj rfl
    rw [hqi, hqj, Path.cast_rfl_rfl, Path.cast_rfl_rfl]
    let E : C(tetrahedraSpace c, ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) := e
    let ψ : FreeGroup (Fin (pairBound c)) →* FundamentalGroup
        ↥(⋃ s ∈ T, convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) (E (labelVertex ha)) := φ
    exact exists_word_of_walk hQ hQlen E ψ
      (fun w : FreeGroup (Fin (pairBound c)) => w.toWord.length) hw hl πi πj δ
      hπi hπj hδ
  refine ⟨pairBound c, e (labelVertex ha), φ, p, hNK, hφ,
    ⟨R, hR, fun r hr => (hRlen r hr).trans (le_trans (by simp [torusWalkBound]; omega) hTK)⟩,
    fun s hs u v hu hv γ hγ => ?_, fun T' hT' _ ⟨g₀⟩ v ⟨s, hs, hvs⟩ hv => ?_⟩
  · -- an edge
    obtain ⟨m, hm, hsm⟩ := hcov s hs
    obtain ⟨i, him, hiu⟩ := (hsm _).1 hu
    obtain ⟨j, hjm, hjv⟩ := (hsm _).1 hv
    have hi : SameMember c i i := ⟨hle m hm i him, hle m hm i him, m, hm, him, him⟩
    have hij : SameMember c i j := ⟨hle m hm i him, hle m hm j hjm, m, hm, him, hjm⟩
    obtain rfl : u = e (labelVertex hij.left) := Subtype.ext (by rw [hpt, hiu])
    obtain rfl : v = e (labelVertex hij.right) := Subtype.ext (by rw [hpt, hjv])
    obtain ⟨w, hwl, hwφ⟩ := hword (isWalk_cons_cons.2 ⟨rfl, hij,
      isWalk_singleton.2 ⟨rfl, rfl, hij.right⟩⟩) (stepPath hij)
      (by rw [labelTransport_stepPath]; simp [walkVal])
    refine ⟨w, hwl.trans (le_trans (by simp [torusWalkBound]; omega) hTK), hwφ.trans ?_⟩
    have hconv : Convex ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) :=
        convex_convexHull ℝ _
    have := hconv.contractibleSpace ((hT s hs).1.to_set.convexHull)
    have hstep : ∀ x, ((stepPath hij).map e.continuous x).1 ∈ convexHull ℝ (s : Set
        (EuclideanSpace ℝ (Fin 3))) := by
      intro x
      rw [Path.map_coe, Function.comp_apply, he]
      simp only [coe_stepPath, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      have e1 := hpt i hij.left
      have e2 := hpt j hij.right
      rw [he] at e1 e2
      simp only [coe_labelVertex] at e1 e2
      rw [e1, e2]
      exact hconv (subset_convexHull ℝ _ ((hsm _).2 ⟨i, him, rfl⟩))
        (subset_convexHull ℝ _ ((hsm _).2 ⟨j, hjm, rfl⟩)) (by linarith [x.2.2]) x.2.1 (by ring)
    let incl : C(convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))), ↥(⋃ s ∈ T,
        convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) :=
      ⟨inclusion (subset_iUnion₂ (s := fun (t : Finset (EuclideanSpace ℝ (Fin 3))) (_ : t ∈ T) =>
          convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin 3))))
        s hs), continuous_inclusion _⟩
    let A : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := ⟨_, subset_convexHull ℝ _ hu⟩
    let B : convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) := ⟨_, subset_convexHull ℝ _ hv⟩
    let γ₁ : Path A B :=
      { toFun := fun x => ⟨_, hstep x⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_subtype_val.comp ((stepPath hij).map e.continuous).continuous) _
        source' := Subtype.ext (by simp [A])
        target' := Subtype.ext (by simp [B]) }
    let γ₂ : Path A B :=
      { toFun := fun x => ⟨_, hγ x⟩
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp γ.continuous) _
        source' := Subtype.ext (by simp [A])
        target' := Subtype.ext (by simp [B]) }
    have hom : ((stepPath hij).map e.continuous).Homotopic γ :=
      (SimplyConnectedSpace.paths_homotopic γ₁ γ₂).map incl
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl _) hom)
        (Path.Homotopic.refl _))))
  · -- a torus
    set L := c.2.filter fun m => decide (∃ s ∈ T', ∀ v, v ∈ s ↔ ∃ k ∈ m, pt k = v)
    have hLc : ∀ m ∈ L, m ∈ c.2 ∧ ∀ k ∈ m, k ≤ c.1 := fun m hm =>
      ⟨(List.mem_filter.1 hm).1, hle m (List.mem_filter.1 hm).1⟩
    have hTL : ∀ s ∈ T', ∃ m ∈ L, ∀ v, v ∈ s ↔ ∃ k ∈ m, pt k = v := fun s hs =>
      let ⟨m, hm, hsm⟩ := hcov s (hT' hs)
      ⟨m, List.mem_filter.2 ⟨hm, decide_eq_true ⟨s, hs, hsm⟩⟩, hsm⟩
    obtain ⟨g, hg⟩ := exists_subcomplex_homeomorph pt e he (T' : Set (Finset (EuclideanSpace ℝ
        (Fin 3)))) L hLc
      (fun m hm => of_decide_eq_true (List.mem_filter.1 hm).2) hTL
    obtain ⟨m, hm, hsm⟩ := hTL s hs
    obtain ⟨k, hkm, hkv⟩ := (hsm _).1 hvs
    have hkL : SameMember (c.1, L) k k :=
      ⟨(hLc m hm).2 k hkm, (hLc m hm).2 k hkm, m, hm, hkm, hkm⟩
    have hk : SameMember c k k := ⟨hkL.1, hkL.1, m, (hLc m hm).1, hkm, hkm⟩
    obtain rfl : v = e (labelVertex hk) := Subtype.ext (by rw [hpt, hkv])
    obtain ⟨x, hxgen, hxind, hxwalk⟩ := exists_short_torus_loops hkL (g.trans g₀)
    choose l η hl hlen hval hxη using hxwalk
    have hgv : g (labelVertex hkL) = ⟨_, hv⟩ := Subtype.ext (hg _ (labelVertex hk).2)
    let γ : Fin 2 → Path (⟨_, hv⟩ : ↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin
        3))))) ⟨_, hv⟩ := fun i =>
      ((η i).map g.continuous).cast hgv.symm hgv.symm
    let G : C(tetrahedraSpace (c.1, L),
        ↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))))) := g
    let μ : FundamentalGroup (tetrahedraSpace (c.1, L)) (labelVertex hkL) →*
        FundamentalGroup ↥(⋃ s ∈ T', convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3)))) ⟨_, hv⟩ :=
      FundamentalGroup.mapOfEq G hgv
    have hμbij : Function.Bijective μ :=
      bijective_mapOfEq_homeomorph g hgv
    have hμx : ∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ i)) = μ (x i) :=
      fun i => by
        rw [hxη i]
        refine Eq.trans ?_ (FundamentalGroup.mapOfEq_apply G hgv _).symm
        simp only [γ]
        exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk_cast _ _ _)
    refine ⟨γ, fun y => ?_, fun a b hab => ?_, fun i δ hδ => ?_⟩
    · obtain ⟨y, rfl⟩ := hμbij.2 y
      obtain ⟨a, b, rfl⟩ := hxgen y
      exact ⟨a, b, by rw [map_mul, map_zpow, map_zpow, hμx, hμx]⟩
    · refine hxind a b (hμbij.1 ?_)
      rw [map_mul, map_zpow, map_zpow, map_one, ← hμx, ← hμx, hab]
    · have hsubL : ∀ m ∈ L, ∃ M ∈ c.2, m ⊆ M := fun m hm => ⟨m, (hLc m hm).1, List.Subset.refl m⟩
      let i' : C(tetrahedraSpace (c.1, L), tetrahedraSpace c) :=
        ⟨inclusion (tetrahedraSpace_subset hsubL), continuous_inclusion _⟩
      let η' : Path (labelVertex hk) (labelVertex hk) := (η i).map i'.continuous
      have hη' : (labelTransport c).toFun η' = walkVal (stepVal c) (l i) := by
        refine (labelTransport_inclusion hsubL (η i)).trans ?_
        rw [hval i, subHom_walkVal]
      have hlc : isWalk c k k (l i) := isWalk_of_sublist hsubL (hl i)
      obtain ⟨w, hwl, hwφ⟩ := hword hlc η' hη'
      refine ⟨w, hwl.trans (le_trans ?_ hTK), ?_⟩
      · have : (l i).length ≤ torusWalkBound c.1 := hlen i
        omega
      · have hδη : δ = η'.map e.continuous := Path.ext (funext fun t =>
          Subtype.ext ((hδ t).trans (hg _ _)))
        rw [hwφ, hδη]

end LowDimensionalTopology.Tower
