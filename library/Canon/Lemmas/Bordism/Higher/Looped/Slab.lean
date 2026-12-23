import Canon.Lemmas.Bordism.Higher.BoxImage

/-!
# Families that avoid the intervals of the earlier directions

Where a family of bordisms lies over a closed interval in the direction `i` it also has a point
over the open interval, as its projection to the coordinates `≥ i` and the parameter is open
there. The points of the boxes that lie between the first and the last interval in the earlier
directions and over a compact set of the later coordinates form a compact set.

## Main results

* `HigherBord.PBordSimplex.exists_strictly_between`: a point over a closed interval gives one over
  the open interval.
* `HigherBord.exists_isCompact_of_between`: compact sets of boxes between intervals.
-/

open Filter Topology

namespace HigherBord

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The coordinates `≥ i` of the family of boxes. -/
def upperBox (I : ∀ a : Fin d, IntSimplex (k a) l) (i : Fin d) :
    Set (({a : Fin d // i ≤ a} → ℝ) × ExtSimplex l) :=
  {q | ∀ a : {a : Fin d // i ≤ a},
    (I a.1).a 0 q.2 < q.1 a ∧ q.1 a < (I a.1).b (Fin.last (k a.1)) q.2}

/-- A point over a closed interval in a direction gives a point over the open interval. -/
theorem PBordSimplex.exists_strictly_between (σ : PBordSimplex r n d k l) (i : Fin d)
    (j : Fin (k i + 1)) {x : Total r d l} (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) :
    ∃ y ∈ σ.M, y.2.2 = x.2.2 ∧ (σ.I i).a j x.2.2 < y.2.1 i ∧ y.2.1 i < (σ.I i).b j x.2.2 := by
  classical
  let g : ℝ → ({a : Fin d // i ≤ a} → ℝ) × ExtSimplex l :=
    fun t => (Function.update (upperCoords i x.2).1 ⟨i, le_rfl⟩ t, x.2.2)
  have hg : Continuous g :=
    ((continuous_const (y := (upperCoords i x.2).1)).update _ continuous_id).prodMk
      continuous_const
  have hgx : g (x.2.1 i) = upperCoords i x.2 :=
    Prod.ext (Function.update_eq_self _ _) rfl
  have hN : g ⁻¹' ((fun x : Total r d l => upperCoords i x.2) '' σ.M) ∈ 𝓝 (x.2.1 i) :=
    hg.continuousAt.preimage_mem_nhds
      (by rw [hgx]; exact σ.image_upperCoords_mem_nhds i j hx h1 h2)
  have hcl : x.2.1 i ∈ closure (Set.Ioo ((σ.I i).a j x.2.2) ((σ.I i).b j x.2.2)) := by
    rw [closure_Ioo ((σ.I i).lt j x.2.2).ne]
    exact ⟨h1, h2⟩
  obtain ⟨t, ⟨y, hy, hty⟩, ht⟩ := mem_closure_iff_nhds.1 hcl _ hN
  refine ⟨y, hy, (congrArg Prod.snd hty :), ?_⟩
  have h : y.2.1 i = t := (congrFun (congrArg Prod.fst hty) ⟨i, le_rfl⟩).trans
    (Function.update_self _ _ _)
  rw [h]
  exact ht

/-- The points of the family of boxes that lie between the first and the last interval in the
directions before `i` and over a compact set of the upper coordinates form a compact set. -/
theorem exists_isCompact_of_between (I : ∀ a : Fin d, IntSimplex (k a) l) (i : Fin d)
    {Q : Set (({a : Fin d // i ≤ a} → ℝ) × ExtSimplex l)} (hQ : Q ⊆ upperBox I i)
    (hQc : IsCompact Q) :
    ∃ K ⊆ boxFamily I, IsCompact K ∧ ∀ q, upperCoords i q ∈ Q →
      (∀ a < i, (I a).b 0 q.2 ≤ q.1 a ∧ q.1 a ≤ (I a).a (Fin.last (k a)) q.2) → q ∈ K := by
  refine ⟨{q | upperCoords i q ∈ Q ∧
      ∀ a < i, (I a).b 0 q.2 ≤ q.1 a ∧ q.1 a ≤ (I a).a (Fin.last (k a)) q.2}, ?_, ?_,
    fun q h h' => ⟨h, h'⟩⟩
  · rintro q ⟨hq, hq'⟩ a
    by_cases h : i ≤ a
    · exact hQ hq ⟨a, h⟩
    · obtain ⟨h1, h2⟩ := hq' a (not_le.1 h)
      exact ⟨((I a).lt 0 q.2).trans_le h1, h2.trans_lt ((I a).lt _ q.2)⟩
  · let P : Set (Fin d → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1
    let φ : (({a : Fin d // i ≤ a} → ℝ) × ExtSimplex l) × (Fin d → ℝ) →
        (Fin d → ℝ) × ExtSimplex l := fun p =>
      (fun a => if h : i ≤ a then p.1.1 ⟨a, h⟩
        else (I a).b 0 p.1.2 + p.2 a * ((I a).a (Fin.last (k a)) p.1.2 - (I a).b 0 p.1.2), p.1.2)
    have hφ : Continuous φ := by
      refine (continuous_pi fun a => ?_).prodMk (continuous_snd.comp continuous_fst)
      by_cases h : i ≤ a
      · simp only [dif_pos h]
        exact (continuous_apply (⟨a, h⟩ : {a : Fin d // i ≤ a})).comp
          (continuous_fst.comp continuous_fst)
      · simp only [dif_neg h]
        exact (((I a).continuous_b 0).comp (continuous_snd.comp continuous_fst)).add
          (((continuous_apply a).comp continuous_snd).mul
            ((((I a).continuous_a _).comp (continuous_snd.comp continuous_fst)).sub
              (((I a).continuous_b 0).comp (continuous_snd.comp continuous_fst))))
    refine ((hQc.prod (isCompact_univ_pi fun _ : Fin d =>
        isCompact_Icc (a := (0 : ℝ)) (b := 1))).image hφ
      ).of_isClosed_subset ?_ ?_
    · refine (hQc.isClosed.preimage (continuous_upperCoords i)).inter ?_
      show IsClosed {q : (Fin d → ℝ) × ExtSimplex l |
        ∀ a < i, (I a).b 0 q.2 ≤ q.1 a ∧ q.1 a ≤ (I a).a (Fin.last (k a)) q.2}
      simp only [Set.ofPred_forall, Set.ofPred_and]
      refine isClosed_iInter fun a => isClosed_iInter fun _ => ?_
      exact (isClosed_le (((I a).continuous_b 0).comp continuous_snd)
        ((continuous_apply a).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply a).comp continuous_fst)
            (((I a).continuous_a _).comp continuous_snd))
    · rintro q ⟨hq, hq'⟩
      let e : Fin d → ℝ := fun a =>
        (q.1 a - (I a).b 0 q.2) / ((I a).a (Fin.last (k a)) q.2 - (I a).b 0 q.2)
      refine ⟨(upperCoords i q, fun a => if i ≤ a then 0 else e a),
        ⟨hq, fun a _ => ?_⟩, Prod.ext (funext fun a => ?_) rfl⟩
      · by_cases h : i ≤ a
        · simp only [if_pos h]
          exact ⟨le_rfl, zero_le_one⟩
        · simp only [if_neg h]
          obtain ⟨h1, h2⟩ := hq' a (not_le.1 h)
          exact ⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans h2)),
            div_le_one_of_le₀ (sub_le_sub_right h2 _) (sub_nonneg.2 (h1.trans h2))⟩
      · by_cases h : i ≤ a
        · simp only [φ, dif_pos h]
          rfl
        · simp only [φ, dif_neg h, if_neg h]
          obtain ⟨h1, h2⟩ := hq' a (not_le.1 h)
          change (I a).b 0 q.2 + e a * ((I a).a (Fin.last (k a)) q.2 - (I a).b 0 q.2) = q.1 a
          rcases eq_or_ne ((I a).a (Fin.last (k a)) q.2 - (I a).b 0 q.2) 0 with h0 | h0
          · have h3 : q.1 a = (I a).b 0 q.2 :=
              le_antisymm (h2.trans (sub_eq_zero.1 h0).le) h1
            rw [h0, mul_zero, add_zero, h3]
          · simp only [e, div_mul_cancel₀ _ h0]
            ring

end HigherBord
