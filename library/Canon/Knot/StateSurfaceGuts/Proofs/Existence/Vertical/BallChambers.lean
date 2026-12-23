/-
A ball cut along finitely many disjoint two-sided discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BallDisc
import Canon.Knot.StateSurfaceGuts.Proofs.Position.BandIsotopy
import Canon.Lemmas.SkeinStructure.Guts.BallSplit

/-!
# The chambers of a ball cut along discs

Finitely many disjoint two-sided discs cut a ball into balls, its chambers, any two of which meet
only in the discs.  A closed set that meets the ball and each disc in a connected set meets each
chamber in a connected set.

## Main results

* `SkeinStructure.Guts.exists_sides_of_disc`: one disc cuts a ball into two balls.
* `SkeinStructure.Guts.exists_chambers`: the chambers.
-/

open Set Metric Topology BallCut Canon Canon.DiscInBall

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X]

/-- Of two closed sets with connected union and intersection the first is connected. -/
theorem isPreconnected_left_of_union_inter {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hu : IsPreconnected (A ∪ B)) (hi : IsPreconnected (A ∩ B)) : IsPreconnected A := by
  rw [isPreconnected_closed_iff] at hi ⊢
  intro t t' ht ht' hcov hm hm'
  by_contra hne
  have key : ∀ t t' : Set X, IsClosed t → IsClosed t' → A ⊆ t ∪ t' → (A ∩ t).Nonempty →
      (A ∩ t').Nonempty → ¬(A ∩ (t ∩ t')).Nonempty → ¬(A ∩ B ∩ t').Nonempty → False := by
    intro t t' ht ht' hcov hm hm' hne hI
    obtain ⟨x, -, hx, hxA, hxt'⟩ := isPreconnected_closed_iff.1 hu ((A ∩ t) ∪ B) (A ∩ t')
      ((hA.inter ht).union hB) (hA.inter ht')
      (fun x hx => hx.elim (fun h => (hcov h).elim (fun h' => Or.inl (Or.inl ⟨h, h'⟩))
        fun h' => Or.inr ⟨h, h'⟩) fun h => Or.inl (Or.inr h))
      (hm.elim fun x hx => ⟨x, Or.inl hx.1, Or.inl hx⟩)
      (hm'.elim fun x hx => ⟨x, Or.inl hx.1, hx⟩)
    rcases hx with h | h
    · exact hne ⟨x, hxA, h.2, hxt'⟩
    · exact hI ⟨x, ⟨hxA, h⟩, hxt'⟩
  by_cases hI : (A ∩ B ∩ t').Nonempty
  · refine key t' t ht' ht (union_comm t t' ▸ hcov) hm' hm (by rwa [inter_comm t' t]) fun hI' => ?_
    obtain ⟨x, hx, hxt⟩ := hi t t' ht ht' (inter_subset_left.trans hcov) hI' hI
    exact hne ⟨x, hx.1, hxt⟩
  · exact key t t' ht ht' hcov hm hm' hne hI

/-- The sphere of a ball pair matters only inside the ball. -/
theorem isBallPair_of_forall_iff {E : Type*} [NormedAddCommGroup E] {A T T' : Set X}
    (h : IsBallPair E A T) (hT : ∀ x ∈ A, x ∈ T ↔ x ∈ T') : IsBallPair E A T' := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun x => (hT _ x.2).symm.trans (ha x)⟩

/-- A ball less a part of its sphere is connected. -/
theorem isPreconnected_ball_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A T D : Set X}
    (h : IsBallPair E A T) (hD : A ∩ D ⊆ T) : IsPreconnected (A \ D) := by
  obtain ⟨a, ha⟩ := h
  have hc : Continuous fun v : closedBall (0 : E) 1 => (a.symm v : X) :=
    continuous_subtype_val.comp a.symm.continuous
  have hb : IsPreconnected {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image,
      show Subtype.val '' {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} = ball (0 : E) 1 from ?_]
    · exact (convex_ball _ _).isPreconnected
    · ext v
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_ball_zero_iff.2 hw,
        fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  refine (hb.image _ hc.continuousOn).subset_closure ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨(a.symm v).2, fun hvD => ?_⟩
    have := (ha (a.symm v)).1 (hD ⟨(a.symm v).2, hvD⟩)
    rw [a.apply_symm_apply] at this
    exact (ne_of_lt hv) this
  · intro x hx
    have hd : (a ⟨x, hx.1⟩) ∈ closure {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, mem_preimage]
      have e : Subtype.val '' {v : closedBall (0 : E) 1 | ‖(v : E)‖ < 1} = ball (0 : E) 1 := by
        ext v
        exact ⟨fun ⟨w, hw, e⟩ => e ▸ mem_ball_zero_iff.2 hw,
          fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
      rw [e, closure_ball _ one_ne_zero]
      exact (a ⟨x, hx.1⟩).2
    have := image_closure_subset_closure_image hc ⟨_, hd, rfl⟩
    simpa using this

variable [T2Space X]

omit [T2Space X] in
/-- A two-sided disc cuts a ball into two balls. -/
theorem exists_sides_of_disc {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    {c : closedBall (0 : ℂ) 1 × ℝ → B} (hc : IsOpenEmbedding c)
    (hcn : ∀ p, (c p : X) ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) :
    ∃ A₁ A₂ : Set X, IsBallPair (ℂ × ℝ) A₁ (T ∪ range fun z => (c (z, 0) : X)) ∧
      IsBallPair (ℂ × ℝ) A₂ (T ∪ range fun z => (c (z, 0) : X)) ∧
      A₁ ∪ A₂ = B ∧ A₁ ∩ A₂ = range fun z => (c (z, 0) : X) := by
  obtain ⟨a, ha⟩ := hB
  obtain ⟨φ, hφ⟩ := Convex.exists_homeomorph_of_finrank_eq
    (E := ℂ × ℝ) (F := Space) (by simp [Complex.finrank_real_complex])
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ × ℝ) one_ne_zero])
    (convex_closedBall (0 : Space) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : Space) one_ne_zero])
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at hφ
  let ψ : B ≃ₜ closedBall (0 : Space) 1 := a.trans φ
  have hψ : ∀ x : B, (x : X) ∈ T ↔ ‖(ψ x : Space)‖ = 1 := fun x => (ha x).trans (hφ (a x))
  obtain ⟨eP, heP⟩ := exists_homeomorph_complexDisc
  obtain ⟨A, A', hcut, -, -⟩ := isGoodCut_of_disc (c := fun p => ψ (c (eP p.1, p.2)))
    (ψ.isOpenEmbedding.comp (hc.comp (eP.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
    fun p => by rw [← hψ, hcn, heP]
  have hD : (fun y => (ψ.symm y : X)) '' (range fun z => ψ (c (eP z, 0))) =
      range fun z => (c (z, 0) : X) := by
    rw [← range_comp]
    simp only [Function.comp_def, ψ.symm_apply_apply]
    exact eP.surjective.range_comp fun z => (c (z, 0) : X)
  have hinj : Function.Injective fun y => (ψ.symm y : X) :=
    Subtype.val_injective.comp ψ.symm.injective
  have hemb : IsEmbedding fun y => (ψ.symm y : X) :=
    IsEmbedding.subtypeVal.comp ψ.symm.isEmbedding
  have side : ∀ A : Set (closedBall (0 : Space) 1),
      IsBallPair Space A ({x | ‖(x : Space)‖ = 1} ∪ range fun z => ψ (c (eP z, 0))) →
      IsBallPair (ℂ × ℝ) ((fun y => (ψ.symm y : X)) '' A)
        (T ∪ range fun z => (c (z, 0) : X)) := by
    rintro A ⟨b, hb⟩
    let e : A ≃ₜ (fun y => (ψ.symm y : X)) '' A := hemb.homeomorphImage A
    refine ⟨e.symm.trans (b.trans φ.symm), fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    have h1 : (ψ.symm (y : closedBall (0 : Space) 1) : X) ∈ T ↔
        ‖((y : closedBall (0 : Space) 1) : Space)‖ = 1 := by
      rw [hψ, ψ.apply_symm_apply]
    have h2 : (ψ.symm (y : closedBall (0 : Space) 1) : X) ∈ range (fun z => (c (z, 0) : X)) ↔
        (y : closedBall (0 : Space) 1) ∈ range fun z => ψ (c (eP z, 0)) := by
      rw [← hD]
      exact hinj.mem_set_image
    show (ψ.symm (y : closedBall (0 : Space) 1) : X) ∈ T ∪ range (fun z => (c (z, 0) : X)) ↔ _
    rw [mem_union, h1, h2, Homeomorph.trans_apply, e.symm_apply_apply, Homeomorph.trans_apply]
    refine (hb y).trans ?_
    have := hφ (φ.symm (b y))
    rw [φ.apply_symm_apply] at this
    exact this.symm
  refine ⟨_, _, side A hcut.left, side A' hcut.right, ?_, ?_⟩
  · rw [← image_union, hcut.cover, image_univ, show (fun y => (ψ.symm y : X)) =
      Subtype.val ∘ ψ.symm from rfl, range_comp, ψ.symm.surjective.range_eq, image_univ,
      Subtype.range_coe]
  · rw [← image_inter hinj, hcut.inter, hD]

omit [T2Space X] in
/-- A closed set off the middle of a product over the disc misses a thinner product. -/
theorem exists_pos_of_disjoint {c : closedBall (0 : ℂ) 1 × ℝ → X} (hc : Continuous c) {A : Set X}
    (hA : IsClosed A) (h : ∀ z, c (z, 0) ∉ A) :
    ∃ ε > 0, ∀ z t, |t| < ε → c (z, t) ∉ A := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_univ (X := closedBall (0 : ℂ) 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hA.isOpen_compl.preimage hc) (fun p hp => by
      obtain ⟨z, t⟩ := p
      obtain rfl : t = 0 := hp.2
      exact h z)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
  exact ⟨ε, hε, fun z t ht => huv ⟨hu (mem_univ z), hball (by simpa using ht)⟩⟩

/-- **Disjoint two-sided discs cut a ball into balls.** -/
theorem exists_chambers {ι : Type*} [Finite ι] {B T : Set X} (hB : IsBallPair (ℂ × ℝ) B T)
    (c : ι → closedBall (0 : ℂ) 1 × ℝ → X) (hc : ∀ i, IsEmbedding (c i))
    (hcB : ∀ i, range (c i) ⊆ B) (hopen : ∀ i, IsOpen (Subtype.val ⁻¹' range (c i) : Set B))
    (hcn : ∀ i p, c i p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1)
    (hd : Pairwise fun i j => Disjoint (range fun z => c i (z, 0)) (range fun z => c j (z, 0))) :
    ∃ 𝒦 : Finset (Set X),
      (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (T ∪ ⋃ i, range fun z => c i (z, 0))) ∧
      (⋃ K ∈ 𝒦, K) = B ∧
      (∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → K ∩ L ⊆ ⋃ i, range fun z => c i (z, 0)) ∧
      ∀ F : Set X, IsClosed F → IsPreconnected (F ∩ B) →
        (∀ i, IsPreconnected (F ∩ range fun z => c i (z, 0))) →
        ∀ K ∈ 𝒦, IsPreconnected (F ∩ K) := by
  classical
  have := Fintype.ofFinite ι
  let D : (ι → closedBall (0 : ℂ) 1 × ℝ → X) → ι → Set X := fun c i => range fun z => c i (z, 0)
  suffices key : ∀ (s : Finset ι) (B T : Set X) (c : ι → closedBall (0 : ℂ) 1 × ℝ → X),
      IsBallPair (ℂ × ℝ) B T → (∀ i ∈ s, IsEmbedding (c i)) → (∀ i ∈ s, range (c i) ⊆ B) →
      (∀ i ∈ s, IsOpen (Subtype.val ⁻¹' range (c i) : Set B)) →
      (∀ i ∈ s, ∀ p, c i p ∈ T ↔ ‖(p.1 : ℂ)‖ = 1) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D c i) (D c j)) →
      ∃ 𝒦 : Finset (Set X), (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (T ∪ ⋃ i ∈ s, D c i)) ∧
        (⋃ K ∈ 𝒦, K) = B ∧ (∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → K ∩ L ⊆ ⋃ i ∈ s, D c i) ∧
        ∀ F : Set X, IsClosed F → IsPreconnected (F ∩ B) →
          (∀ i ∈ s, IsPreconnected (F ∩ D c i)) → ∀ K ∈ 𝒦, IsPreconnected (F ∩ K) by
    obtain ⟨𝒦, h1, h2, h3, h4⟩ := key Finset.univ B T c hB (fun i _ => hc i) (fun i _ => hcB i)
      (fun i _ => hopen i) (fun i _ => hcn i) fun i _ j _ hij => hd hij
    simp only [Finset.mem_univ, iUnion_true, D] at h1 h3 h4
    exact ⟨𝒦, h1, h2, h3, fun F hF hFB hFD => h4 F hF hFB fun i _ => hFD i⟩
  intro s
  induction s using Finset.strongInduction with | H s ih => ?_
  intro B T c hB hc hcB hopen hcn hd
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨{B}, fun K hK => by simpa [Finset.mem_singleton.1 hK] using hB, by simp,
      fun K hK L hL h =>
        absurd ((Finset.mem_singleton.1 hK).trans (Finset.mem_singleton.1 hL).symm) h,
      fun F _ hFB _ K hK => by rw [Finset.mem_singleton.1 hK]; exact hFB⟩
  let cB : closedBall (0 : ℂ) 1 × ℝ → B := fun p => ⟨c i p, hcB i hi (mem_range_self p)⟩
  have hcBo : IsOpenEmbedding cB := by
    refine ⟨(hc i hi).codRestrict B _, ?_⟩
    convert hopen i hi using 1
    ext ⟨x, hx⟩
    simp [cB]
  obtain ⟨A₁, A₂, h₁, h₂, hU, hI⟩ := exists_sides_of_disc hB hcBo (hcn i hi)
  change A₁ ∩ A₂ = D c i at hI
  change IsBallPair (ℂ × ℝ) A₁ (T ∪ D c i) at h₁
  change IsBallPair (ℂ × ℝ) A₂ (T ∪ D c i) at h₂
  have hne : (D c i).Nonempty := ⟨_, ⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hside : ∀ j ∈ s, j ≠ i → D c j ⊆ A₁ \ D c i ∨ D c j ⊆ A₂ \ D c i := by
    intro j hj hji
    have hdj := hd j hj i hi hji
    have hcon : IsPreconnected (D c j) := by
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_range ((hc j hj).continuous.comp (by fun_prop))
    have hsub : D c j ⊆ A₁ ∪ A₂ := by
      rw [hU]
      rintro _ ⟨z, rfl⟩
      exact hcB j hj (mem_range_self _)
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hcon A₁ A₂ h₁.isClosed h₂.isClosed
      hsub (by rw [hI]; exact hdj.inter_eq)).imp ?_ ?_ <;>
      exact fun h x hx => ⟨h hx, fun hx' => disjoint_left.1 hdj hx hx'⟩
  -- the recursion on one side
  have hrec : ∀ A A', (∀ A₀, A₀ = A₁ ∨ A₀ = A₂ → A₀ = A ∨ A₀ = A') →
      IsBallPair (ℂ × ℝ) A (T ∪ D c i) → IsClosed A' → A ∪ A' = B →
      A ∩ A' = D c i → ∃ 𝒦 : Finset (Set X),
        (∀ K ∈ 𝒦, IsBallPair (ℂ × ℝ) K (T ∪ ⋃ j ∈ s, D c j)) ∧ (⋃ K ∈ 𝒦, K) = A ∧
        (∀ K ∈ 𝒦, ∀ L ∈ 𝒦, K ≠ L → K ∩ L ⊆ ⋃ j ∈ s, D c j) ∧
        ∀ F : Set X, IsClosed F → IsPreconnected (F ∩ A) →
          (∀ j ∈ s, IsPreconnected (F ∩ D c j)) → ∀ K ∈ 𝒦, IsPreconnected (F ∩ K) := by
    intro A A' hcases hA hA' hAU hAI
    have hAB : A ⊆ B := hAU ▸ subset_union_left
    let t := s.filter fun j => D c j ⊆ A \ D c i
    have hts : t ⊂ s := Finset.filter_ssubset.2 ⟨i, hi, fun h => (h hne.some_mem).2 hne.some_mem⟩
    have hpos : ∀ j, ∃ ε > 0, j ∈ t → ∀ z r, |r| < ε → c j (z, r) ∉ A' := fun j => by
      by_cases hj : j ∈ t
      · obtain ⟨hjs, hjA⟩ := Finset.mem_filter.1 hj
        obtain ⟨ε, hε, h⟩ := exists_pos_of_disjoint (hc j hjs).continuous hA'
          fun z hz => (hjA ⟨z, rfl⟩).2 (hAI ▸ ⟨(hjA ⟨z, rfl⟩).1, hz⟩)
        exact ⟨ε, hε, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hj⟩
    choose ε hε hεA using hpos
    let c' : ι → closedBall (0 : ℂ) 1 × ℝ → X := fun j p =>
      c j (p.1, ε j / 4 * squeeze 2 p.2)
    have hr : ∀ j r, |ε j / 4 * squeeze 2 r| < ε j := fun j r => by
      rw [abs_mul, abs_of_pos (by linarith [hε j] : 0 < ε j / 4)]
      nlinarith [abs_squeeze_lt one_lt_two r, hε j, abs_nonneg (squeeze 2 r)]
    have hD' : ∀ j, D c' j = D c j := fun j => by
      simp [D, c', squeeze_of_abs_le (show |(0 : ℝ)| ≤ 1 by simp)]
    have hAd : ∀ j ∈ t, range (c' j) ⊆ A \ A' := by
      rintro j hj _ ⟨p, rfl⟩
      have h := hεA j hj p.1 _ (hr j p.2)
      have hB' : c' j p ∈ A ∪ A' := hAU ▸ hcB j (Finset.mem_filter.1 hj).1 (mem_range_self _)
      exact ⟨hB'.resolve_right h, h⟩
    have hemb : ∀ j, IsOpenEmbedding fun p : closedBall (0 : ℂ) 1 × ℝ =>
        (p.1, ε j / 4 * squeeze 2 p.2) := fun j =>
      IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ (ε j / 4) (by linarith [hε j])
        ).isOpenEmbedding.comp (isOpenEmbedding_squeeze one_lt_two))
    obtain ⟨𝒦, h1, h2, h3, h4⟩ := ih t hts A (T ∪ D c i) c' hA
      (fun j hj => (hc j (Finset.mem_filter.1 hj).1).comp (hemb j).isEmbedding)
      (fun j hj => (hAd j hj).trans sdiff_subset)
      (fun j hj => by
        have hjs := (Finset.mem_filter.1 hj).1
        let cj : closedBall (0 : ℂ) 1 × ℝ → B := fun p => ⟨c j p, hcB j hjs (mem_range_self p)⟩
        have hcj : IsOpenEmbedding cj := by
          refine ⟨(hc j hjs).codRestrict B _, ?_⟩
          convert hopen j hjs using 1
          ext ⟨x, hx⟩
          simp [cj]
        have := (hcj.comp (hemb j)).isOpen_range.preimage (continuous_inclusion hAB)
        convert this using 1
        ext ⟨x, hx⟩
        simp [c', cj, Set.inclusion, Function.comp_def])
      (fun j hj p => by
        refine (or_iff_left ?_).trans (hcn j (Finset.mem_filter.1 hj).1 _)
        exact fun h => (hAd j hj (mem_range_self p)).2 (hAI.symm.subset h).2)
      (fun j hj k hk hjk => by
        simp only [hD']
        exact hd j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1 hjk)
    simp only [hD'] at h1 h3 h4
    have hti : (⋃ j ∈ t, D c j) ⊆ ⋃ j ∈ s, D c j :=
      biUnion_subset_biUnion_left fun j hj => (Finset.mem_filter.1 hj).1
    refine ⟨𝒦, fun K hK => ?_, h2, fun K hK L hL hne => (h3 K hK L hL hne).trans hti,
      fun F hF hFA hFD => h4 F hF hFA fun j hj => hFD j (Finset.mem_filter.1 hj).1⟩
    refine isBallPair_of_forall_iff (h1 K hK) fun x hx => ?_
    have hxA : x ∈ A := h2 ▸ mem_biUnion hK hx
    simp only [mem_union, mem_iUnion, exists_prop]
    refine ⟨?_, fun h => ?_⟩
    · rintro ((h | h) | ⟨j, hj, h⟩)
      exacts [Or.inl h, Or.inr ⟨i, hi, h⟩, Or.inr ⟨j, (Finset.mem_filter.1 hj).1, h⟩]
    · rcases h with h | ⟨j, hj, h⟩
      · exact Or.inl (Or.inl h)
      rcases eq_or_ne j i with rfl | hji
      · exact Or.inl (Or.inr h)
      refine Or.inr ⟨j, Finset.mem_filter.2 ⟨hj, ?_⟩, h⟩
      have hdj := hd j hj i hi hji
      have hxi : x ∉ D c i := disjoint_left.1 hdj h
      have hxA' : x ∉ A' := fun h' => hxi (hAI ▸ ⟨hxA, h'⟩)
      have hsub : ∀ A₀, D c j ⊆ A₀ \ D c i → A₀ = A ∨ A₀ = A' → D c j ⊆ A \ D c i := by
        rintro A₀ h0 (rfl | rfl)
        exacts [h0, absurd (h0 h).1 hxA']
      rcases hside j hj hji with h0 | h0
      · exact hsub A₁ h0 (hcases A₁ (Or.inl rfl))
      · exact hsub A₂ h0 (hcases A₂ (Or.inr rfl))
  obtain ⟨𝒦₁, a1, b1, e1, f1⟩ := hrec A₁ A₂ (fun _ h => h) h₁ h₂.isClosed hU hI
  obtain ⟨𝒦₂, a2, b2, e2, f2⟩ := hrec A₂ A₁ (fun _ h => h.symm) h₂ h₁.isClosed
    (union_comm A₁ A₂ ▸ hU)
    (inter_comm A₁ A₂ ▸ hI)
  refine ⟨𝒦₁ ∪ 𝒦₂, fun K hK => (Finset.mem_union.1 hK).elim (a1 K) (a2 K), ?_, ?_, ?_⟩
  · rw [Finset.set_biUnion_union, b1, b2, hU]
  · intro K hK L hL hne
    have hI' : A₁ ∩ A₂ ⊆ ⋃ j ∈ s, D c j := hI ▸ subset_biUnion_of_mem (u := D c) hi
    rcases Finset.mem_union.1 hK with hK | hK <;> rcases Finset.mem_union.1 hL with hL | hL
    · exact e1 K hK L hL hne
    · exact fun x hx => hI' ⟨b1 ▸ mem_biUnion hK hx.1, b2 ▸ mem_biUnion hL hx.2⟩
    · exact fun x hx => hI' ⟨b1 ▸ mem_biUnion hL hx.2, b2 ▸ mem_biUnion hK hx.1⟩
    · exact e2 K hK L hL hne
  · intro F hF hFB hFD K hK
    have hu : F ∩ A₁ ∪ F ∩ A₂ = F ∩ B := by rw [← inter_union_distrib_left, hU]
    have hi' : IsPreconnected (F ∩ A₁ ∩ (F ∩ A₂)) := by
      rw [← inter_inter_distrib_left, hI]
      exact hFD i hi
    rcases Finset.mem_union.1 hK with hK | hK
    · exact f1 F hF (isPreconnected_left_of_union_inter (hF.inter h₁.isClosed)
        (hF.inter h₂.isClosed) (hu ▸ hFB) hi') hFD K hK
    · exact f2 F hF (isPreconnected_left_of_union_inter (hF.inter h₂.isClosed)
        (hF.inter h₁.isClosed) ((union_comm _ _).trans hu ▸ hFB)
        (inter_comm (F ∩ A₁) (F ∩ A₂) ▸ hi')) hFD K hK

end SkeinStructure.Guts

end
