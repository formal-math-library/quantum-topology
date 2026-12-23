/-
The free ends of the ribbons of a graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTubes
import Canon.Lemmas.DGGPR.Operations.Basic

/-!
# Free ends

Near a free base a ribbon is vertical, and the domain of the chart of a graph in a bordism holds
short vertical tubes there.

## Main results

* `SkeinStructure.GraphBasis.exists_verticalEnd`: a ribbon is vertical near a free base.
* `SkeinStructure.GraphBasis.exists_endTube`: short vertical tubes at the ends.
* `SkeinStructure.GraphBasis.exists_support_subset`: an open set round the whole diagram.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set Filter
open TangleB (revParam revParam_revParam)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- The end of a ribbon in the parameter of its direction. -/
theorem orientedStrand_level (r : Fin D.graph.ribbons) (e : Bool) :
    orientedStrand D r (level (e == D.graph.dir r)) = D.strand r (level e) := by
  rw [orientedStrand, ← revParam_level, revParam_revParam]

/-- **Near a free base a ribbon is vertical**, in the parameter of its direction. -/
theorem exists_verticalEnd {b : Fin D.graph.ribbons × Bool} (hb : D.graph.IsFree b) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, ∃ θ > (0 : ℝ),
      orientedStrand D b.1 (level (b.2 == D.graph.dir b.1)) = (a.1.1, a.1.2, level top) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, |s - level (b.2 == D.graph.dir b.1)| ≤ θ →
        (orientedStrand D b.1 s).1 = a.1.1 ∧ (orientedStrand D b.1 s).2.1 = a.1.2 ∧
        orientedFraming D b.1 s = (a.2.1.1, a.2.1.2, 0) ∧
        (deriv (orientedStrand D b.1) s).1 = 0 ∧ (deriv (orientedStrand D b.1) s).2.1 = 0 ∧
        (deriv (orientedStrand D b.1) s).2.2 ≠ 0 := by
  obtain ⟨top, a, ha, -, -, h1, h2, h3⟩ := D.free_end b hb
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h3
  set e₀ := level (b.2 == D.graph.dir b.1) with he₀
  have he : revParam (!D.graph.dir b.1) e₀ = level b.2 := by
    rw [he₀, ← revParam_level, revParam_revParam]
  refine ⟨top, a, ha, min (ε / 2) (1 / 2), by positivity, by rw [orientedStrand, he, h1],
    fun s hs hse => ?_⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, |s - e₀| ≤ min (ε / 2) (1 / 2) →
      (orientedStrand D b.1 s).1 = a.1.1 ∧ (orientedStrand D b.1 s).2.1 = a.1.2 ∧
      orientedFraming D b.1 s = (a.2.1.1, a.2.1.2, 0) := by
    intro s hs hse
    have hd : revParam (!D.graph.dir b.1) s ∈ Metric.ball (level b.2) ε ∩ Icc 0 1 := by
      refine ⟨?_, revParam_mem_Icc_iff.2 hs⟩
      rw [Metric.mem_ball, Real.dist_eq, ← he]
      have : |revParam (!D.graph.dir b.1) s - revParam (!D.graph.dir b.1) e₀| = |s - e₀| := by
        cases D.graph.dir b.1
        · simp only [revParam, Bool.not_false, if_true]
          rw [show 1 - s - (1 - e₀) = -(s - e₀) by ring, abs_neg]
        · simp [revParam]
      rw [this]
      linarith [min_le_left (ε / 2) (1 / 2)]
    obtain ⟨k1, k2, k3⟩ := hball hd
    exact ⟨k1, k2, k3.trans h2⟩
  obtain ⟨k1, k2, k3⟩ := key s hs hse
  -- the velocity
  set I : Set ℝ := Icc (max 0 (e₀ - min (ε / 2) (1 / 2))) (min 1 (e₀ + min (ε / 2) (1 / 2))) with hI
  have hθ : 0 < min (ε / 2) (1 / 2) := by positivity
  have hsI : s ∈ I := by
    obtain ⟨u1, u2⟩ := abs_le.1 hse
    exact ⟨max_le hs.1 (by linarith), le_min hs.2 (by linarith)⟩
  have he₀I : e₀ = 0 ∨ e₀ = 1 := by
    rw [he₀]
    cases b.2 == D.graph.dir b.1 <;> simp [level]
  have hdiff : UniqueDiffWithinAt ℝ I s := by
    refine uniqueDiffOn_Icc (max_lt (lt_min one_pos ?_) (lt_min ?_ (by linarith))) s hsI <;>
      rcases he₀I with h | h <;> rw [h] <;> linarith [min_le_right (ε / 2) (1 / 2)]
  have hmem : ∀ t ∈ I, t ∈ Icc (0 : ℝ) 1 ∧ |t - e₀| ≤ min (ε / 2) (1 / 2) := fun t ht => by
    obtain ⟨u1, u2⟩ := ht
    rw [max_le_iff] at u1
    rw [le_min_iff] at u2
    exact ⟨⟨u1.1, u2.1⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hd := ((contDiff_orientedStrand (D := D) (r := b.1)).differentiable (by simp) s).hasDerivAt
  have d1 : (deriv (orientedStrand D b.1) s).1 = 0 :=
    hdiff.eq_deriv _ ((hasFDerivAt_fst.comp_hasDerivAt s hd).hasDerivWithinAt)
      ((hasDerivWithinAt_const s I a.1.1).congr (fun t ht => (key t (hmem t ht).1 (hmem t ht).2).1)
        k1)
  have d2 : (deriv (orientedStrand D b.1) s).2.1 = 0 :=
    hdiff.eq_deriv _ (((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt s
        hd).hasDerivWithinAt)
      ((hasDerivWithinAt_const s I a.1.2).congr
        (fun t ht => (key t (hmem t ht).1 (hmem t ht).2).2.1) k2)
  refine ⟨k1, k2, k3, d1, d2, fun d3 => ?_⟩
  have hli := linearIndependent_oriented (D := D) (r := b.1) (Or.inr hs)
  exact hli.ne_zero 0 (Prod.ext d1 (Prod.ext d2 d3))

/-- The domain of the chart of a graph holds short vertical tubes at the ends. -/
theorem exists_endTube {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph (S := S) (S' := S') W) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then T.top else T.bottom).pts) :
    ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧ ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε →
      ((q.1, q.2, t) : ℝ × ℝ × ℝ) ∈ T.nhd := by
  obtain ⟨k, Q, δ, hQ, haQ, hδ, hk, hk1, hlim, hin⟩ : ∃ (k : ℝ → ℝ) (Q : Set (ℝ × ℝ)) (δ : ℝ),
      IsOpen Q ∧ a.1 ∈ Q ∧ 0 < δ ∧ ContinuousOn k (Ioo 0 δ) ∧
      (∀ u ∈ Ioo (0 : ℝ) δ, k u ∈ Ioo (0 : ℝ) 1) ∧ Tendsto k (𝓝[>] 0) (𝓝 (level top)) ∧
      ∀ q ∈ Q, ∀ u ∈ Ioo (0 : ℝ) δ, (q.1, q.2, k u) ∈ T.nhd := by
    cases top
    · obtain ⟨p, -, h, -, -, g, k, U, δ, hU, haU, hδ, hk, hk1, hlim, -, -, hp⟩ := T.bottom_end a ha
      exact ⟨k, U, δ, hU, haU, hδ, hk, hk1, hlim, fun q hq u hu => (hp q hq u hu).1⟩
    · obtain ⟨p, -, h, -, -, g, k, U, δ, hU, haU, hδ, hk, hk1, hlim, -, -, hp⟩ := T.top_end a ha
      exact ⟨k, U, δ, hU, haU, hδ, hk, hk1, hlim, fun q hq u hu => (hp q hq u hu).1⟩
  have hu : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < |t - level top| := fun t ht => by
    refine abs_pos.2 (sub_ne_zero.2 ?_)
    cases top
    exacts [ht.1.ne', ht.2.ne]
  refine ⟨Q, |k (δ / 2) - level top|, hQ, haQ, hne _ (hk1 _ hu), fun q hq t ht hte => ?_⟩
  obtain ⟨u, hu', hku⟩ := ((eventually_mem_set.2 (Ioo_mem_nhdsGT hu.1)).and
    (((hlim.sub_const (level top)).abs).eventually_lt_const
      (by rw [sub_self, abs_zero]; exact hne t ht))).exists
  have hsub : uIcc u (δ / 2) ⊆ Ioo 0 δ := fun x hx => by
    rw [uIcc_of_le hu'.2.le] at hx
    exact ⟨hu'.1.trans_le hx.1, hx.2.trans_lt hu.2⟩
  obtain ⟨x, hx, rfl⟩ := intermediate_value_uIcc (hk.mono hsub) (show t ∈ uIcc _ _ by
    have h1 := hk1 u (hsub left_mem_uIcc)
    have h2 := hk1 _ hu
    cases top
    · simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_pos ht.1, abs_of_pos h1.1,
        abs_of_pos h2.1] at hku hte
      exact mem_uIcc.2 (Or.inl ⟨hku.le, hte.le⟩)
    · simp only [level, if_true, abs_of_neg (sub_neg.2 ht.2), abs_of_neg (sub_neg.2 h1.2),
        abs_of_neg (sub_neg.2 h2.2)] at hku hte
      exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩))
  exact hin q hq x (hsub hx)

/-- An open set round the diagram that is in `N` inside the cube. -/
theorem exists_support_subset {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hD : D.support ∩ openCube ⊆ N)
    (hend : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧
      ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → ((q.1, q.2, t) : ℝ × ℝ × ℝ) ∈ N) :
    ∃ O, IsOpen O ∧ O ∩ openCube ⊆ N ∧ D.support ⊆ O := by
  choose Q ε hQ haQ hε hin using hend
  refine ⟨N ∪ ⋃ top, ⋃ a, ⋃ ha, {p : ℝ × ℝ × ℝ | (p.1, p.2.1) ∈ Q top a ha ∧
      |p.2.2 - level top| < ε top a ha},
    hN.union (isOpen_iUnion fun top => isOpen_iUnion fun a => isOpen_iUnion fun ha =>
      ((hQ top a ha).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
        (isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const)), ?_,
    fun p hp => ?_⟩
  · rintro p ⟨hp | hp, hcube⟩
    · exact hp
    · obtain ⟨top, hp⟩ := mem_iUnion.1 hp
      obtain ⟨a, ha, h1, h2⟩ := mem_iUnion₂.1 hp
      exact hin top a ha (p.1, p.2.1) h1 p.2.2 hcube.2 h2
  · rcases mem_openCube_or_face D hp with h | ⟨top, a, ha, rfl⟩
    · exact Or.inl (hD ⟨hp, h⟩)
    · exact Or.inr (mem_iUnion.2 ⟨top, mem_iUnion₂.2 ⟨a, ha, haQ top a ha, by
        rw [sub_self, abs_zero]
        exact hε top a ha⟩⟩)

end SkeinStructure.GraphBasis

end
