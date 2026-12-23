import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Summation
import Canon.Lemmas.ThreeDIndex.BasicWeights
import Canon.Lemmas.ThreeDIndex.OneEfficient

/-!
# Index structures

A triangulation with torus cusps has an index structure if and only if it is 1-efficient.  With one
cusp this is also equivalent to the existence of the 3D index, at zero or everywhere.
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra

namespace ComplementaryLemmas.IndexStructure

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- An index structure rules out an obstruction, and conversely. -/
theorem hasIndexStructure_iff (h : T.HasFlatLinks) :
    T.HasIndexStructure ↔ ¬ThreeDIndex.HasObstruction T.incidence := by
  constructor
  · rintro hT ⟨k, Q, ω, hω, hQ, ⟨t₀, ht₀⟩, hsum⟩
    obtain ⟨α, h1, h2, h3⟩ := hT Q
    have h4 : ∀ t, ∑ j, (ThreeDIndex.edgeSum T.incidence k t j : ℝ) * α t j =
        ω t + (ThreeDIndex.edgeSum T.incidence k t (Q t) - ω t) * α t (Q t) := fun t => by
      have h5 : ∑ j, ((ThreeDIndex.edgeSum T.incidence k t j : ℝ) - ω t) * α t j =
          (ThreeDIndex.edgeSum T.incidence k t (Q t) - ω t) * α t (Q t) :=
        sum_eq_single _ (fun j _ hj => by rw [hω t j hj, sub_self, zero_mul])
          fun h => absurd (mem_univ _) h
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, h1] at h5
      linarith
    have h6 : 2 * ∑ e, (k e : ℝ) =
        ∑ t, ∑ j, (ThreeDIndex.edgeSum T.incidence k t j : ℝ) * α t j := calc
      _ = ∑ e, ∑ t, ∑ j, (k e : ℝ) * ((T.edgeCount e t j : ℝ) * α t j) := by
        rw [mul_comm, sum_mul]
        exact sum_congr rfl fun e _ => by simp only [← mul_sum, h2]
      _ = ∑ t, ∑ j, ∑ e, (k e : ℝ) * ((T.edgeCount e t j : ℝ) * α t j) :=
        sum_comm.trans (sum_congr rfl fun t _ => sum_comm)
      _ = _ := by simp [ThreeDIndex.edgeSum, sum_mul, mul_assoc]
    have h7 : ∑ t, (ω t : ℝ) < ∑ t, (ω t + (ThreeDIndex.edgeSum T.incidence k t (Q t) - ω t) *
        α t (Q t)) := by
      refine sum_lt_sum (fun t _ => ?_) ⟨t₀, mem_univ _, ?_⟩
      · have : (ω t : ℝ) ≤ ThreeDIndex.edgeSum T.incidence k t (Q t) := by exact_mod_cast hQ t
        nlinarith [h3 t]
      · have : (ω t₀ : ℝ) < ThreeDIndex.edgeSum T.incidence k t₀ (Q t₀) := by exact_mod_cast ht₀
        nlinarith [h3 t₀]
    rw [← sum_congr rfl fun t _ => h4 t, ← h6] at h7
    exact absurd hsum (not_le.2 (by exact_mod_cast h7))
  · intro hobs Q
    obtain ⟨α, h1, h2, h3⟩ := ThreeDIndex.exists_angles_pos h.two_mul_sum_eq hobs Q
    refine ⟨fun t j => α t j, fun t => ?_, fun e => ?_, fun t => ?_⟩ <;> dsimp only
    · exact_mod_cast h1 t
    · exact_mod_cast h2 e
    · exact_mod_cast h3 t

/-- **1-efficiency.**  A triangulation with torus cusps has an index structure if and only if every
connected closed normal surface of non-negative Euler characteristic is a vertex link. -/
theorem hasIndexStructure_iff_isOneEfficient (hT : T.IsTorusCusped) :
    T.HasIndexStructure ↔ T.IsOneEfficient :=
  (hasIndexStructure_iff hT.hasFlatLinks).trans hT.isOneEfficient_iff.symm

/-- **Existence of the index.**  A triangulation with one cusp has an index structure if and only if
the index exists at zero, and then it exists everywhere. -/
theorem hasIndexStructure_iff_exists_isThreeDIndex (hT : T.IsOneCusped) :
    (T.HasIndexStructure ↔ ∃ I, T.IsThreeDIndex 0 I) ∧
      (T.HasIndexStructure → ∀ ω, ∃ I, T.IsThreeDIndex ω I) := by
  classical
  have hl := (FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped hT).hasFlatLinks
  obtain ⟨v, hv⟩ := hT.2.1
  have hsub : Subsingleton T.VertexClass := ⟨fun a b => by
    obtain ⟨x, rfl⟩ := Quot.mk_surjective a
    obtain ⟨y, rfl⟩ := Quot.mk_surjective b
    exact (Quot.eqvGen_sound (hv x)).symm.trans (Quot.eqvGen_sound (hv y))⟩
  let e₀ : T.Edge := T.edge v.1 ⟨{0, 1}, rfl⟩
  have hinj : ∀ k ∈ T.redundantWeights, (∀ e ∈ ({e₀} : Finset T.Edge), k e = 0) → k = 0 := by
    intro k hk h0
    obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff k).1 hk
    have h1 : ∀ e, k e = w (Quot.mk _ v) := fun e => by
      obtain ⟨t, a, b, hab, rfl⟩ := T.exists_joinEdge e
      have h := hw t a b hab
      rw [Subsingleton.elim (Quot.mk _ (t, a)) (Quot.mk _ v),
        Subsingleton.elim (Quot.mk _ (t, b)) (Quot.mk _ v)] at h
      omega
    exact funext fun e => (h1 e).trans ((h1 e₀).symm.trans (h0 e₀ (mem_singleton_self _)))
  have key : T.HasIndexStructure → ∀ ω, ∃ I, T.IsThreeDIndex ω I := fun h ω => by
    have hf := T.finite_basic_of_not_hasObstruction hl ((hasIndexStructure_iff hl).1 h) hinj ω
    obtain ⟨s, hs⟩ := ThreeDIndex.exists_family_of_finite
      (fun k : {k : T.Edge → ℤ // k e₀ = 0} => T.indexSummand ω k.1) fun n =>
        ((hf n).preimage Subtype.val_injective.injOn).subset fun k hk =>
          ⟨fun e he => mem_singleton.1 he ▸ k.2, hk⟩
    exact ⟨_, (T.isThreeDIndex_iff hT e₀ ω _).2 ⟨s, hs, rfl⟩⟩
  refine ⟨⟨fun h => key h 0, fun ⟨I, hI⟩ => (hasIndexStructure_iff hl).2 fun hobs => ?_⟩, key⟩
  obtain ⟨s, hs, -⟩ := (T.isThreeDIndex_iff hT e₀ 0 I).1 hI
  refine T.infinite_basic_of_hasObstruction hl hobs (X := {e₀}) ?_ hinj
    (((ThreeDIndex.finite_of_family s 0).image Subtype.val).subset fun k hk => ?_)
  · rw [card_singleton]
    exact (Fintype.card_eq_one_iff.2 ⟨Quot.mk _ v, fun y => Subsingleton.elim _ _⟩).symm
  · exact ⟨⟨k, hk.1 e₀ (mem_singleton_self _)⟩,
      by simpa only [Set.mem_ofPred_eq, hs] using hk.2, rfl⟩

end ComplementaryLemmas.IndexStructure

end
