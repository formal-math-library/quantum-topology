/-
Discs with constant strands are limits of discs whose curves are clean.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.AllStrands
import Canon.Lemmas.FloerAnalysis.GenericCurves.RemovableStrand

/-!
# Clean discs are dense

Let the holomorphic discs of all subfamilies of two families of circles that have no constant
strands be limits of discs with clean curves.  Then this holds for all holomorphic discs: a constant
strand that the rest of the disc does not meet does no harm, and one that it meets makes the space
of discs larger, so that it can be removed.

## Main result

* `FloerAnalysis.GenericCurves.mem_closure_isCleanAt`
-/

open Complex.HadamardThreeLines Filter HeegaardFloer Metric Set SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

section Strands

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The constant strands of a disc of tuples. -/
def strands (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Set S :=
  {e | ∀ q ∈ strip, e ∈ points (stripForm u q)}

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

theorem finite_strands : (strands u).Finite :=
  (Multiset.finite_toSet (points (stripForm u (0, 0)))).subset fun _ he =>
    he _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩

/-- A constant strand that is appended is one more. -/
theorem ncard_strands_appendDisc {e : S} (he : ∀ z, e ∉ points (u z)) :
    (strands u).ncard < (strands (BP.appendDisc u e)).ncard := by
  have h (q : ℝ × ℝ) : points (stripForm (BP.appendDisc u e) q) = e ::ₘ points (stripForm u q) :=
    BP.points_diskExtension_appendDisc u e _
  refine ncard_lt_ncard (LE.le.ssubset_of_mem_notMem (a := e) (fun p hp q hq => ?_)
    (fun q _ => ?_) fun he' => ?_) finite_strands
  · exact h q ▸ Multiset.mem_cons_of_mem (hp q hq)
  · exact h q ▸ Multiset.mem_cons_self _ _
  · have := he' (0, 0) ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
    unfold stripForm diskExtension at this
    split_ifs at this
    · exact he _ this
    · exact he _ this

variable [T1Space S]

/-- **Constant strands are upper semicontinuous**: discs near a given one have no others. -/
theorem eventually_strands_subset {A B : Set (SymmetricProductSpace S d)}
    {x y : SymmetricProductSpace S d} : ∀ᶠ v in 𝓝 u, IsWhitneyDisk A B x y v →
      strands v ⊆ strands u := by
  classical
  have h : ∀ᶠ v in 𝓝 u, ∀ e ∈ (points x).toFinset, e ∈ strands v → e ∈ strands u := by
    refine (eventually_all_finset _).2 fun e _ => ?_
    by_cases he : e ∈ strands u
    · exact .of_forall fun _ _ => he
    obtain ⟨q, hq, he⟩ : ∃ q ∈ strip, e ∉ points (stripForm u q) := by simpa [strands] using he
    have hc : Continuous fun v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
        stripForm v q := by
      refine (continuous_eval_const ⟨_, StripDisc.stripMap_mem_closedBall
        (w := q.1 + q.2 * Complex.I) ?_⟩).congr fun u => (StripDisc.diskExtension_apply _).symm
      simpa using hq.1
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((isClosed_setOf_mem_points e).isOpen_compl.mem_nhds he)] with v hv hv'
    exact absurd (hv' q hq) hv
  filter_upwards [h] with v hv hv' e he
  have h₁ : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  exact hv e (Multiset.mem_toFinset.2 (hv'.1 ⟨_, h₁⟩ rfl ▸ mem_points_of_forall_strip he _)) he

end Strands

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {d : ℕ}

/-- **Clean discs are dense** if they are for the discs of the subfamilies without constant
strands. -/
theorem mem_closure_isCleanAt {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {z : S}
    (hz : z ∉ Manifold3.circleSet a ∪ Manifold3.circleSet b)
    (hchart : ∀ m > 0, ∀ (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : holomorphicDiscs (a ∘ ι) (b ∘ κ) x y), (∃ z z', u.1 z ≠ u.1 z') → ∀ μ,
        HasMaslovIndex SymmetricProductSpace.mk (range ∘ a ∘ ι) (range ∘ b ∘ κ) x y u.1 μ →
          ∃ n : ℕ, n = μ ∧ ∃ f : OpenPartialHomeomorph (holomorphicDiscs (a ∘ ι) (b ∘ κ) x y)
            (EuclideanSpace ℝ (Fin n)), u ∈ f.source)
    (hclean : ∀ m > 0, ∀ (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : holomorphicDiscs (a ∘ ι) (b ∘ κ) x y),
      (∀ e ∈ points x, ∃ q ∈ strip, e ∉ points (stripForm u.1 q)) →
        u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
          IsCleanAt z (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ})
    {x y : SymmetricProductSpace S d} (u : holomorphicDiscs a b x y) :
    u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
      IsCleanAt z (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ} := by
  have h (N : ℕ) : ∀ (m : ℕ) (ι κ : Fin m ↪ Fin d) (x y : SymmetricProductSpace S m)
      (u : holomorphicDiscs (a ∘ ι) (b ∘ κ) x y), (strands u.1).ncard = N →
      u ∈ closure {v | ∀ ζ ∈ verticalStrip 0 1,
        IsCleanAt z (fun ζ => stripForm v.1 (ζ.re, ζ.im)) ζ} := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
    rintro (_ | m) ι κ x y u rfl
    · refine subset_closure fun ζ _ p hp => ?_
      rw [Multiset.card_eq_zero.1 (card_points _)] at hp
      exact absurd hp (Multiset.notMem_zero p)
    have ha' := isCurveFamily_subfamily ha ι.injective
    have hb' := isCurveFamily_subfamily hb κ.injective
    by_cases h : ∀ e ∈ points x, ∃ q ∈ strip, e ∉ points (stripForm u.1 q)
    · exact hclean _ m.succ_pos ι κ x y u h
    push Not at h
    obtain ⟨e, -, he⟩ := h
    obtain ⟨i, j, hi, hj, x, y, u', hu, rfl, rfl, hu', hhol'⟩ :=
      exists_eq_appendDisc ha' hb' u.2.1 u.2.2 he
    let w : holomorphicDiscs ((a ∘ ι) ∘ i.succAbove) ((b ∘ κ) ∘ j.succAbove) x y :=
      ⟨u', hu', hhol'⟩
    by_cases he' : ∀ z, e ∉ points (u' z)
    · -- the rest of the disc does not meet the strand
      have h₁ := ih _ (hu ▸ ncard_strands_appendDisc he') m ((Fin.succAboveEmb i).trans ι)
        ((Fin.succAboveEmb j).trans κ) x y w rfl
      have h₂ : IsOpen {v : holomorphicDiscs ((a ∘ ι) ∘ i.succAbove) ((b ∘ κ) ∘ j.succAbove) x y |
          ∀ z, e ∉ points (v.1 z)} := by
        simpa [MapsTo] using (ContinuousMap.isOpen_setOfPred_mapsTo
          (isCompact_univ (X := closedBall (0 : ℂ) 1))
          (isClosed_setOf_mem_points (d := m) e).isOpen_compl).preimage continuous_subtype_val
      have h₃ : Continuous fun v : holomorphicDiscs ((a ∘ ι) ∘ i.succAbove)
          ((b ∘ κ) ∘ j.succAbove) x y => (⟨_, appendDisc_mem_holomorphicDiscs hi hj v.2⟩ :
            holomorphicDiscs (a ∘ ι) (b ∘ κ) (appendPoint (x, e)) (appendPoint (y, e))) :=
        ((ContinuousMap.continuous_postcomp ⟨_, (isClosedEmbedding_appendPoint e).continuous⟩).comp
          continuous_subtype_val).subtype_mk _
      obtain rfl : u = ⟨_, appendDisc_mem_holomorphicDiscs hi hj w.2⟩ := Subtype.ext hu
      refine map_mem_closure h₃ (h₂.inter_closure ⟨(he' : w ∈ {v | ∀ z, e ∉ points (v.1 z)}), h₁⟩)
        fun v hv ζ hζ => (hv.2 ζ hζ).appendDisc hζ hv.1 ?_
      rintro rfl
      exact hz (Or.inl (mem_iUnion.2 ⟨ι i, hi⟩))
    · -- the strand can be removed
      have : IsManifold 𝓘(ℂ, Fin (m + 1) → ℂ) 1 (SymmetricProductSpace S (m + 1)) :=
        IsManifold.of_le (n := ω) le_top
      obtain ⟨μ', hμ', -⟩ := ClassMaslov.exists_maslovIndex_family
        SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
        (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha' hb'
        (ContinuousMap.HomotopicWith.refl u.1 u.2.1)
      obtain ⟨μ, -, hμ, h₁⟩ := exists_maslovIndex_le_appendDisc ha' hb' hi hj hu'
        (fun _ _ => hab _ _) hhol' (hu ▸ hμ')
      have h₂ : μ + 2 ≤ μ' := not_lt.1 fun h => he' (h₁ h).2
      obtain ⟨z₀, hz₀⟩ := not_forall.1 he'
      have h₃ : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      have h₄ : u' z₀ ≠ u' ⟨1, h₃⟩ := fun h => notMem_points_of_norm_eq_one ha' hb' hi hj hu'
        (z := ⟨1, h₃⟩) (by simp) (h ▸ not_not.1 hz₀)
      have hm : m > 0 := Nat.pos_of_ne_zero fun h => by
        subst h
        rw [Multiset.card_eq_zero.1 (card_points (u' z₀))] at hz₀
        exact hz₀ (Multiset.notMem_zero e)
      obtain ⟨n, hn, f, hf⟩ := hchart m hm ((Fin.succAboveEmb i).trans ι)
        ((Fin.succAboveEmb j).trans κ) x y w ⟨z₀, _, h₄⟩ μ hμ
      obtain ⟨n', hn', g, hg⟩ := hchart _ m.succ_pos ι κ _ _ u ⟨z₀, ⟨1, h₃⟩, fun h => h₄ (by
        rw [hu] at h
        exact (isClosedEmbedding_appendPoint e).injective h)⟩ μ' hμ'
      have h₅ := appendDisc_mem_closure ha' hb' hi hj (u := w) (v := u) hu (m := n) (n := n')
        (by omega) hf hg
      have h₆ : ∀ᶠ v in 𝓝 u, strands v.1 ⊆ strands u.1 :=
        (continuous_subtype_val.continuousAt.eventually eventually_strands_subset).mono
          fun v h => h v.2.1
      rw [← closure_closure, mem_closure_iff_frequently]
      exact ((mem_closure_iff_frequently.1 h₅).and_eventually h₆).mono fun v ⟨⟨q, hq, hv⟩, hv'⟩ =>
        ih _ (ncard_lt_ncard (LE.le.ssubset_of_mem_notMem hv' he fun h => hv (h q hq))
          finite_strands) _ ι κ _ _ v rfl
  exact h _ d (Function.Embedding.refl _) (Function.Embedding.refl _) x y u rfl

end FloerAnalysis.GenericCurves
