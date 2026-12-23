import Canon.CobordismSingularities.Proofs.Excision.CollarSegment
import Canon.CobordismSingularities.Proofs.Excision.Locality

/-!
# One width above the walls of the top stratum

Let open sets, one for each label of the top stratum, contain the points with vanishing top radial
over top points of their label.  Over a compact set of times and parameters the points with small
top radial then all lie over top points and in the set of their label: as a point nears the wall
the top point below it nears the one below the limit, so has its label.

## Main results

* `CobordismSingularities.Excision.eventually_label_eq`: the label of the point below is locally
  constant.
* `CobordismSingularities.Excision.exists_topWidth`: one width.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Generic (InLevel)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

variable {n k m : ℕ} {X : SingularityShape n (k + 1)} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- The configuration coordinates of the top point below a point, with the stand-in of a top
point. -/
def belowCoord (n k : ℕ) (z y : ℕ → ℝ) (q : ℕ) : ℝ :=
  if q < n + 2 then z q
  else if InLevel (k + 1) (k + 1) (q - (n + 2)) then y q else 0

/-- The coordinates of the point below vary continuously with the point. -/
theorem continuous_belowCoord (z : ℕ → ℝ) : Continuous (belowCoord n k z) := by
  refine continuous_pi fun q ↦ ?_
  unfold belowCoord
  split_ifs
  exacts [continuous_const, continuous_apply q, continuous_const]

/-- **The label below is locally constant.** Near a point over a top point all top points below
have the label of that one. -/
theorem eventually_label_eq (hσ : IsConfig σ) (hk : k + 1 ≤ n) {p q : σ.family.total}
    (hq : LiesBelow σ q p) :
    ∀ᶠ p' in 𝓝 p, ∀ q', LiesBelow σ q' p' →
      (value σ q').1.ofTopology = (value σ q).1.ofTopology := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 q.2
  let g : σ.family.total → Point n a.len := fun p' ↦
    ((belowCoord n k q.1.1.1 p'.1.1.1, p'.1.1.2), p'.1.2)
  have hg : Continuous g :=
    (((continuous_belowCoord _).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (continuous_snd.comp continuous_subtype_val)
  have hvalid : ∀ {p' q' : σ.family.total}, LiesBelow σ q' p' →
      ∃ h : g p' ∈ σ.family.total, value σ ⟨g p', h⟩ = value σ q' := fun {p' q'} hq' ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 q'.2
    have hcoord : coordPart n (belowCoord n k q.1.1.1 p'.1.1.1) = coordPart n q'.1.1.1 := by
      funext r
      unfold coordPart belowCoord
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      split_ifs with hr
      · exact (hq'.coord_eq r hr).symm
      · exact ((hσ γ).support q' hγ r fun h ↦ hr (by
          rw [hq'.codim_eq] at h
          exact mem_stratumCoords_iff_inLevel.1 h)).symm
    have hstand : IsStandIn n (codim (value σ q')) (belowCoord n k q.1.1.1 p'.1.1.1) := by
      have h := (hσ β).standIn q hβ
      rw [hq.codim_eq] at h
      rw [hq'.codim_eq]
      have e : ∀ r, r < n + 2 → belowCoord n k q.1.1.1 p'.1.1.1 r = q.1.1.1 r := fun r hr ↦
        if_pos hr
      refine ⟨(e 0 (by omega)).trans h.tag, ?_, fun r hr hr' ↦ (e r hr').trans (h.rest r hr hr')⟩
      rw [← h.sphere]
      exact Finset.sum_congr rfl fun r hr ↦ by
        rw [e (r + 1) (by have := Finset.mem_range.1 hr; omega)]
    obtain ⟨h, hv⟩ := (hσ γ).invariant q' hγ (belowCoord n k q.1.1.1 p'.1.1.1) hstand
      (by unfold foldedCoord; rw [hcoord])
    have e : ((belowCoord n k q.1.1.1 p'.1.1.1, q'.1.1.2), q'.1.2) = g p' :=
      Prod.ext (Prod.ext rfl (congrArg Prod.fst hq'.timeParam_eq :))
        (congrArg Prod.snd hq'.timeParam_eq :)
    refine ⟨σ.family.mem_total_of_mem_part (e ▸ h), ?_⟩
    exact (congrArg (value σ) (Subtype.ext e.symm)).trans hv
  -- the points of the member with the label of the top point
  have hopen : IsOpen {r : σ.family.total | (value σ r).1.ofTopology = (value σ q).1.ofTopology} :=
    ((isOpen_discrete {v : WithDiscreteTopology (Σ j, X.Label j) |
      v.ofTopology = (value σ q).1.ofTopology}).preimage
        (continuous_fst.comp
          (σ.str : TangentField (configType X) σ.family.total).continuous_value) :)
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.1 hopen
  obtain ⟨h₀, hv₀⟩ := hvalid hq
  have hmem : g p ∈ O := by
    have h : (⟨g p, h₀⟩ : σ.family.total) ∈ Subtype.val ⁻¹' O := by
      rw [hOeq]
      exact congrArg (fun v ↦ v.1.ofTopology) hv₀
    exact h
  filter_upwards [hg.continuousAt.eventually_mem (hO.mem_nhds hmem)] with p' hp' q' hq'
  obtain ⟨h', hv'⟩ := hvalid hq'
  have h : (⟨g p', h'⟩ : σ.family.total) ∈
      {r : σ.family.total | (value σ r).1.ofTopology = (value σ q).1.ofTopology} := by
    rw [← hOeq]
    exact hp'
  rw [← hv']
  exact h

/-- **One width.** Over compact times and parameters the points with small top radial lie over
top points, and in the open set of the label of these. -/
theorem exists_topWidth (hσ : IsConfig σ) (hk : k + 1 ≤ n)
    {T : Set ((Fin n → ℝ) × Canon.TopologicalSimplex a.len)} (hT : IsCompact T)
    (hbox : T ⊆ σ.family.intervals.box)
    {W : X.Label (Fin.last (k + 1)) → Set σ.family.total} (hW : ∀ x, IsOpen (W x))
    (hwall : ∀ p q, coordPart n p.1.1.1 0 = 0 → LiesBelow σ q p →
      ∀ x, (value σ q).1.ofTopology = ⟨Fin.last (k + 1), x⟩ → p ∈ W x) :
    ∃ δ, 0 < δ ∧ ∀ p : σ.family.total, timeParam p.1 ∈ T → coordPart n p.1.1.1 0 ^ 2 ≤ δ →
      (∃ q, LiesBelow σ q p) ∧ ∀ q, LiesBelow σ q p →
        ∀ x, (value σ q).1.ofTopology = ⟨Fin.last (k + 1), x⟩ → p ∈ W x := by
  have hwidth : ∀ β, ∃ c, 0 < c ∧ ∀ p : σ.family.total, p.1 ∈ σ.family.part β →
      timeParam p.1 ∈ T → |coordPart n p.1.1.1 0| < c → ∃ q, LiesBelow σ q p := fun β ↦ by
    obtain ⟨c, hc, h⟩ := (hσ β).exists_collarWidth hT hbox
    refine ⟨c, hc, fun p hp hpT hr ↦ ?_⟩
    by_cases hcod : codim (value σ p) ≤ k
    · exact exists_liesBelow_of_collar hp hcod (fun z hz hzi hzc hzs ↦
        (h (Fin.last k) z (hz ▸ hpT) hzi (by simpa [radialCoord] using hzc)).1 hzs) hr
    · have hlt : codim (value σ p) < k + 2 := ((value σ p).1.ofTopology.1).isLt
      exact ⟨p, by omega, rfl, fun _ _ ↦ rfl⟩
  choose c hc hbelow using hwidth
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀, 0 < c₀ ∧ ∀ β, c₀ ≤ c β := by
    refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) ↦ o.elim 1 c),
      (Finset.lt_inf'_iff _).2 fun o _ ↦ o.rec one_pos hc, fun β ↦ ?_⟩
    exact Finset.inf'_le (fun o : Option (Fin m) ↦ o.elim 1 c) (Finset.mem_univ (some β))
  have hex : ∀ p : σ.family.total, timeParam p.1 ∈ T → coordPart n p.1.1.1 0 ^ 2 < c₀ ^ 2 →
      ∃ q, LiesBelow σ q p := fun p hpT hr ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact hbelow β p hβ hpT ((abs_lt_of_sq_lt_sq hr hc₀.le).trans_le (hc₀le β))
  have hcont : Continuous fun p : σ.family.total ↦ coordPart n p.1.1.1 0 ^ 2 :=
    ((continuous_apply (n + 2 + 0)).comp
      (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).pow 2
  -- the points over the compact set form a compact set
  have hcpt : IsCompact {p : σ.family.total | timeParam p.1 ∈ T} := by
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' {p : σ.family.total | timeParam p.1 ∈ T} =
        ⋃ β, σ.family.part β ∩ timeParam ⁻¹' T := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
        exact mem_iUnion.2 ⟨β, hβ, hp⟩
      · intro hz
        obtain ⟨β, hβ, hzT⟩ := mem_iUnion.1 hz
        exact ⟨⟨z, σ.family.mem_total_of_mem_part hβ⟩, hzT, rfl⟩
    rw [e]
    exact isCompact_iUnion fun β ↦ (σ.family.isBordismFamily β).proper _ hT hbox
  obtain ⟨δ, hδ, h⟩ := hcpt.induction_on
    (p := fun S ↦ ∃ δ, 0 < δ ∧ ∀ p ∈ S, timeParam p.1 ∈ T → coordPart n p.1.1.1 0 ^ 2 ≤ δ →
      ∀ q, LiesBelow σ q p → ∀ x, (value σ q).1.ofTopology = ⟨Fin.last (k + 1), x⟩ → p ∈ W x)
    ⟨1, one_pos, fun _ h ↦ absurd h (notMem_empty _)⟩
    (fun S S' hSS' ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun p hp ↦ h p (hSS' hp)⟩)
    (fun S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ ↦ ⟨min δ δ', lt_min hδ hδ', fun p hp hpT hr ↦
      hp.elim (fun hS ↦ h p hS hpT (hr.trans (min_le_left _ _)))
        fun hS' ↦ h' p hS' hpT (hr.trans (min_le_right _ _))⟩)
    fun p₀ hp₀ ↦ by
      by_cases h0 : coordPart n p₀.1.1.1 0 = 0
      · obtain ⟨q₀, hq₀⟩ := hex p₀ hp₀ (by rw [h0]; simpa using pow_pos hc₀ 2)
        obtain ⟨⟨j, x₀⟩, hx₀⟩ : ∃ v, (value σ q₀).1.ofTopology = v := ⟨_, rfl⟩
        obtain rfl : j = Fin.last (k + 1) := Fin.ext <| by
          have h := hq₀.codim_eq
          simp only [codim, hx₀] at h
          exact h
        refine ⟨_, nhdsWithin_le_nhds ((eventually_label_eq hσ hk hq₀).and
          ((hW x₀).mem_nhds (hwall p₀ q₀ h0 hq₀ x₀ hx₀))), 1, one_pos,
          fun p hp _ _ q hq x hx ↦ ?_⟩
        have e := (hp.1 q hq).symm.trans hx
        rw [hx₀] at e
        obtain rfl : x₀ = x := eq_of_heq (Sigma.ext_iff.1 e).2
        exact hp.2
      · have hpos : coordPart n p₀.1.1.1 0 ^ 2 / 2 < coordPart n p₀.1.1.1 0 ^ 2 :=
          half_lt_self (by positivity)
        exact ⟨_, nhdsWithin_le_nhds ((isOpen_lt continuous_const hcont).mem_nhds hpos),
          coordPart n p₀.1.1.1 0 ^ 2 / 2, by positivity,
          fun p hp _ hr ↦ absurd hr (not_le.2 hp)⟩
  refine ⟨min δ (c₀ ^ 2 / 2), lt_min hδ (by positivity), fun p hpT hr ↦
    ⟨hex p hpT ((hr.trans (min_le_right _ _)).trans_lt (half_lt_self (by positivity))),
      h p hpT hpT (hr.trans (min_le_left _ _))⟩⟩

end CobordismSingularities.Excision
