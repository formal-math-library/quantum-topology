/-
A normal square is a product in thin slabs about the middle discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface

/-!
# The crossings of a normal square in thin slabs

A normal square meets thin slabs about the middle discs only beside its crossings, where it is
the product of their chords, and these places are apart from each other and from its two ends.

## Main definitions

* `SkeinStructure.Guts.SquareCrossings`: the crossings with their chords, for a width of the slabs.

## Main results

* `SkeinStructure.Guts.IsNormalSquare.exists_squareCrossings`.
-/

open Set Topology Metric Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ}

/-- The crossings of a square with the middle discs: parameters, discs, chords and signs, such
that in the slabs of half width `η` the square is the product of its chords. -/
structure SquareCrossings (D : DiscSystem P m) (c : C(I × I, X)) (η : ℝ) where
  /-- The parameters of the crossings. -/
  times : Set I
  /-- The disc of a crossing. -/
  disc : times → Fin m
  /-- The chord of a crossing. -/
  chord : times → C(I, closedBall (0 : ℂ) 1)
  /-- The direction of a crossing. -/
  sign : times → ℝ
  finite : times.Finite
  width_pos : 0 < η
  sign_eq : ∀ w, sign w = 1 ∨ sign w = -1
  notMem_component : ∀ w, chord w 1 ∉ connectedComponentIn (D.edges (disc w)) (chord w 0)
  width_lt : ∀ w : times, η < ((w : I) : ℝ) ∧ ((w : I) : ℝ) + η < 1
  gap : ∀ w w' : times, ((w : I) : ℝ) < (w' : I) → ((w : I) : ℝ) + η < (w' : I) - η
  eq_slab : ∀ (w : times) (a : I), |(a : ℝ) - (w : I)| ≤ η → ∀ s,
    c (a, s) = D.slab (disc w) (chord w s, sign w * ((a : ℝ) - (w : I)))
  eq_of_slab : ∀ i z (t : ℝ), |t| ≤ η → ∀ p, c p = D.slab i (z, t) →
    ∃ w, disc w = i ∧ chord w p.2 = z ∧ (p.1 : ℝ) = (w : I) + sign w * t

/-- A thinner slab will do. -/
def SquareCrossings.shrink {D : DiscSystem P m} {c : C(I × I, X)} {η η' : ℝ}
    (K : SquareCrossings D c η) (h0 : 0 < η') (hle : η' ≤ η) : SquareCrossings D c η' :=
  { K with
    width_pos := h0
    width_lt := fun w => ⟨hle.trans_lt (K.width_lt w).1, by linarith [(K.width_lt w).2]⟩
    gap := fun w w' h => by linarith [K.gap w w' h]
    eq_slab := fun w a ha => K.eq_slab w a (ha.trans hle)
    eq_of_slab := fun i z t ht => K.eq_of_slab i z t (ht.trans hle) }

variable [T2Space X] {D : DiscSystem P m} {c : C(I × I, X)}

/-- **A normal square has crossings in thin enough slabs.** -/
theorem IsNormalSquare.exists_squareCrossings (h : IsNormalSquare D c) :
    ∃ η, Nonempty (SquareCrossings D c η) := by
  classical
  obtain ⟨T, hT, hT0, hT1, ⟨hmid, hcross⟩, -⟩ := h
  choose di q sg ε hsg hε hne hstr using hcross
  have := hT.to_subtype
  -- a width at which the places are apart
  obtain ⟨η, ⟨hη1, hη2⟩, hη⟩ : ∃ η : ℝ, ((∀ w : T, η < ((w : I) : ℝ) ∧ ((w : I) : ℝ) + η < 1 ∧
      η ≤ ε _ w.2) ∧ ∀ w w' : T, ((w : I) : ℝ) < (w' : I) → ((w : I) : ℝ) + η < (w' : I) - η) ∧
      η ∈ Ioi (0 : ℝ) := by
    refine ((Eventually.filter_mono nhdsWithin_le_nhds ?_).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    refine (eventually_all.2 fun w => ?_).and
      (eventually_all.2 fun w => eventually_all.2 fun w' => ?_)
    · have h0 : (0 : ℝ) < (w : I) :=
        lt_of_le_of_ne (w : I).2.1 fun e => hT0 <| by
          rw [show (0 : I) = w from Subtype.ext e]
          exact w.2
      have h1 : ((w : I) : ℝ) < 1 :=
        lt_of_le_of_ne (w : I).2.2 fun e => hT1 <| by
          rw [show (1 : I) = w from Subtype.ext e.symm]
          exact w.2
      exact (eventually_lt_nhds h0).and (((Continuous.tendsto' (continuous_const.add continuous_id)
        0 _ (add_zero _)).eventually (eventually_lt_nhds h1)).and (eventually_le_nhds (hε _ w.2)))
    · by_cases hlt : ((w : I) : ℝ) < (w' : I)
      · filter_upwards [eventually_lt_nhds
          (half_pos (sub_pos.2 hlt) : (0 : ℝ) < ((w' : I) - (w : I)) / 2)] with η hη _
        linarith
      · exact Eventually.of_forall fun η h => absurd h hlt
  replace hη : 0 < η := hη
  have hstr' : ∀ w (hw : w ∈ T) (a : I), |(a : ℝ) - w| ≤ η → ∀ s,
      c (a, s) = D.slab (di w hw) (q w hw s, sg w hw * ((a : ℝ) - w)) := by
    intro w hw a ha s
    have := hstr w hw _ (ha.trans (hη1 ⟨w, hw⟩).2.2) s
    simp only [add_sub_cancel, projIcc_val] at this
    exact this
  -- away from the places the square keeps a distance from the middles
  let F : Set X := c '' ((⋂ w ∈ T, {a : I | η ≤ |(a : ℝ) - (w : ℝ)|}) ×ˢ univ)
  have hF : IsCompact F :=
    (((isClosed_biInter fun w _ => isClosed_le continuous_const (by fun_prop)).isCompact).prod
      isCompact_univ).image c.continuous
  have hFm : ∀ x ∈ F, x ∉ D.middle := by
    rintro _ ⟨p, hp, rfl⟩ hm
    have : η ≤ |(p.1 : ℝ) - p.1| := mem_iInter₂.1 hp.1 p.1 ((hmid p).1 hm)
    simp only [sub_self, abs_zero] at this
    linarith
  have hoff : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, D.slab i (z, t) ∉ F := fun i => by
    have hS : IsClosed (Prod.snd '' (D.slab i ⁻¹' F)) :=
      isClosedMap_snd_of_compactSpace _ (hF.isClosed.preimage (D.isOpenEmbedding_slab i).continuous)
    refine mem_of_superset (hS.isOpen_compl.mem_nhds ?_) fun t ht z hz => ht ⟨(z, t), hz, rfl⟩
    rintro ⟨⟨z, t⟩, hz, rfl⟩
    exact hFm _ hz (mem_iUnion.2 ⟨i, _, rfl, rfl⟩)
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hoff)
  set η' := min η (η₀ / 2)
  refine ⟨η', ⟨{
    times := T
    disc := fun w => di w.1 w.2
    chord := fun w => q w.1 w.2
    sign := fun w => sg w.1 w.2
    finite := hT
    width_pos := lt_min hη (half_pos hη₀)
    sign_eq := fun w => hsg w.1 w.2
    notMem_component := fun w => hne w.1 w.2
    width_lt := fun w => ⟨(min_le_left _ _).trans_lt (hη1 w).1,
      by linarith [(hη1 w).2.1, min_le_left η (η₀ / 2)]⟩
    gap := fun w w' h => by linarith [hη2 w w' h, min_le_left η (η₀ / 2)]
    eq_slab := fun w a ha s => hstr' w.1 w.2 a (ha.trans (min_le_left _ _)) s
    eq_of_slab := ?_ }⟩⟩
  intro i z t ht p hp
  by_cases hw : ∃ w, ∃ _ : w ∈ T, |(p.1 : ℝ) - w| < η
  · obtain ⟨w, hw, hlt⟩ := hw
    have h1 := hstr' w hw p.1 hlt.le p.2
    rw [Prod.mk.eta, hp] at h1
    have hi : di w hw = i := by
      by_contra hne'
      exact disjoint_left.1 (D.disjoint_range hne') ⟨_, rfl⟩ ⟨_, h1⟩
    subst hi
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 ((D.isOpenEmbedding_slab _).injective h1)
    simp only at h2 h3
    refine ⟨⟨w, hw⟩, rfl, h2.symm, ?_⟩
    rcases hsg w hw with e | e <;> simp [e] at h3 ⊢ <;> linarith
  · push Not at hw
    have hd : dist t 0 < η₀ := by
      rw [Real.dist_eq, sub_zero]
      linarith [ht.trans (min_le_right η (η₀ / 2))]
    exact absurd ⟨p, ⟨mem_iInter₂.2 fun w hw' => hw w hw', mem_univ _⟩, hp⟩ (hball hd i z)

end SkeinStructure.Guts

end
