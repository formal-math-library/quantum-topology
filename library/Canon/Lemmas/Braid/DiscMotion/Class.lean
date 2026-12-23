import Canon.Lemmas.Braid.DiscMotion.Follow
import Canon.Lemmas.Topology.AlexanderTrick
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The mapping class of a motion of the punctures

A path of configurations that starts and ends at labellings of the punctures `P` of the disc
has a *mapping class*: the isotopy class, in the braid group of the punctured disc, of the end
of any isotopy of the disc that follows the path.

## Main definitions

* `Braid.motionClass ha hb γ`: the mapping class of the path `γ`.

## Main results

* `Braid.motionClass_eq_of_follows`: it is the class of the end of every isotopy that follows
  the path.
* `Braid.motionClass_eq_of_homotopic`: homotopic paths have the same mapping class.
* `Braid.motionClass_trans`, `Braid.motionClass_refl`: the mapping class of a composite path
  is the product of the mapping classes, the later path on the left, and the mapping class of
  a constant path is `1`.
* `Braid.exists_path_motionClass_eq`: every class of the braid group of the punctured disc is
  the mapping class of a path (the Alexander trick).
* `Braid.motionClass_rotPath`: the mapping class of a rotation path is the class of a half
  twist, or its inverse.
-/

open Metric

namespace Braid

variable {n : ℕ} {P : Finset (ball (0 : ℂ) 1)} {a b c : DiscConf n}

/-- The mapping class of a path `γ` of configurations from a labelling of the punctures `P` of
the disc to a labelling of `P`: the class, in the group of isotopy classes of the
homeomorphisms of the punctured disc, of the end of an isotopy of the disc that follows `γ`. -/
noncomputable def motionClass (ha : Set.range a.1 = punctures P)
    (hb : Set.range b.1 = punctures P) (γ : Path a b) :
    ↥(discHomeoGroup P) ⧸ Homeomorph.isotopicToOne (discHomeoGroup P) :=
  QuotientGroup.mk ⟨(exists_follows γ).choose 1,
    (exists_follows γ).choose_spec.mem_discHomeoGroup ha hb⟩

/-- The mapping class of a path is the class of the end of every isotopy that follows it. -/
theorem motionClass_eq_of_follows (ha : Set.range a.1 = punctures P)
    (hb : Set.range b.1 = punctures P) {γ : Path a b}
    {φ : unitInterval → closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1} (hφ : Follows φ γ) :
    motionClass ha hb γ = QuotientGroup.mk ⟨φ 1, hφ.mem_discHomeoGroup ha hb⟩ :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough.2
    ((exists_follows γ).choose_spec.isotopicThrough hφ ha hb fun _ => rfl)

/-- Two paths of configurations with the same set of points at every time have the same
mapping class: the labels do not matter. -/
theorem motionClass_eq_of_range_eq {a' b' : DiscConf n} (ha : Set.range a.1 = punctures P)
    (hb : Set.range b.1 = punctures P) (ha' : Set.range a'.1 = punctures P)
    (hb' : Set.range b'.1 = punctures P) {γ : Path a b} {γ' : Path a' b'}
    (h : ∀ t, Set.range (γ t).1 = Set.range (γ' t).1) :
    motionClass ha hb γ = motionClass ha' hb' γ' :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough.2
    ((exists_follows γ).choose_spec.isotopicThrough (exists_follows γ').choose_spec ha hb h)

/-- Homotopic paths of configurations have the same mapping class. -/
theorem motionClass_eq_of_homotopic (ha : Set.range a.1 = punctures P)
    (hb : Set.range b.1 = punctures P) {γ γ' : Path a b} (h : γ.Homotopic γ') :
    motionClass ha hb γ = motionClass ha hb γ' := by
  obtain ⟨F⟩ := h
  have hloc : IsLocallyConstant fun s : unitInterval => motionClass ha hb (F.eval s) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    obtain ⟨ε, hε, hsep, hin⟩ := exists_safe_radius (c := fun t => ((F.eval s₀) t).1)
      (continuous_subtype_val.comp (F.eval s₀).continuous) (fun t => ((F.eval s₀) t).2.1)
      (fun t => ((F.eval s₀) t).2.2)
    obtain ⟨η, hη, hη'⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous
        (f := fun q : unitInterval × unitInterval => (F q).1)
        (continuous_subtype_val.comp F.continuous)) ε hε
    filter_upwards [Metric.ball_mem_nhds s₀ hη] with s hs
    obtain ⟨φ, hφ⟩ := exists_follows (F.eval s₀)
    obtain ⟨φ', hφ', h1⟩ := hφ.exists_of_close (γ' := F.eval s) hε hsep hin (fun t k => by
      have h2 : dist ((s, t) : unitInterval × unitInterval) (s₀, t) < η := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hs
      have h3 := (dist_pi_lt_iff hε).1 (hη' h2) k
      rwa [dist_eq_norm] at h3)
    rw [motionClass_eq_of_follows ha hb hφ', motionClass_eq_of_follows ha hb hφ]
    exact congrArg _ (Subtype.ext h1)
  have h01 := hloc.apply_eq_of_preconnectedSpace 0 1
  simpa only [F.eval_zero, F.eval_one] using h01

/-- The mapping class of a constant path is trivial. -/
theorem motionClass_refl (ha : Set.range a.1 = punctures P) :
    motionClass ha ha (Path.refl a) = 1 := by
  have hφ : Follows (fun _ => Homeomorph.refl (closedBall (0 : ℂ) 1)) (Path.refl a) :=
    ⟨⟨continuous_snd, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ hz => hz⟩
  rw [motionClass_eq_of_follows ha ha hφ]
  rfl

/-- The mapping class of a composite path is the product of the mapping classes of the two
paths, that of the second path on the left: the homeomorphisms are composed in the order in
which the paths are run through. -/
theorem motionClass_trans (ha : Set.range a.1 = punctures P) (hb : Set.range b.1 = punctures P)
    (hc : Set.range c.1 = punctures P) (γ : Path a b) (γ' : Path b c) :
    motionClass ha hc (γ.trans γ') = motionClass hb hc γ' * motionClass ha hb γ := by
  obtain ⟨φ, hφ⟩ := exists_follows γ
  obtain ⟨φ', hφ'⟩ := exists_follows γ'
  have hp1 : Continuous fun t : unitInterval =>
      Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) :=
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hp2 : Continuous fun t : unitInterval =>
      Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) :=
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  have hψ : Follows (fun t : unitInterval =>
      (φ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)))).trans
        (φ' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)))) (γ.trans γ') := by
    refine ⟨⟨?_, fun z => ?_, fun t z hz => ?_⟩, fun t k z hz => ?_⟩
    · exact hφ'.1.continuous.comp ((hp2.comp continuous_fst).prodMk
        (hφ.1.continuous.comp ((hp1.comp continuous_fst).prodMk continuous_snd)))
    · show φ' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ) - 1))
        (φ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) z) = z
      rw [Set.projIcc_of_le_left _ (by norm_num), Set.projIcc_of_le_left _ (by norm_num)]
      exact (hφ'.1.zero _).trans (hφ.1.zero z)
    · show φ' _ (φ _ z) = z
      rw [hφ.1.boundary _ z hz, hφ'.1.boundary _ z hz]
    · show (φ' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1))
        (φ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))) z) : ℂ) = ((γ.trans γ') t).1 k
      rw [Path.trans_apply]
      split_ifs with ht
      · have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 :=
          Set.projIcc_of_le_left _ (by linarith)
        have e2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) =
            ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ :=
          Set.projIcc_of_mem _ _
        rw [e1, e2]
        exact (congrArg Subtype.val (hφ'.1.zero _)).trans (hφ.2 _ k z hz)
      · have e1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 :=
          Set.projIcc_of_right_le _ (by linarith [not_le.1 ht])
        have e2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) =
            ⟨2 * (t : ℝ) - 1,
              unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩ :=
          Set.projIcc_of_mem _ _
        rw [e1, e2]
        refine hφ'.2 _ k _ ?_
        have h1 := hφ.2 1 k z hz
        rwa [γ.target] at h1
  have hend : (φ (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ)))).trans
      (φ' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1))) =
      φ' 1 * φ 1 := by
    rw [Set.projIcc_of_right_le _ (by norm_num), Set.projIcc_of_right_le _ (by norm_num)]
    rfl
  rw [motionClass_eq_of_follows ha hc hψ, motionClass_eq_of_follows hb hc hφ',
    motionClass_eq_of_follows ha hb hφ, ← QuotientGroup.mk_mul]
  exact congrArg _ (Subtype.ext hend)

/-- **The Alexander trick for the punctured disc.**  Every member `h` of the group of the disc
with the punctures `P` is the end of an isotopy of the disc; following the punctures along it
gives a path of configurations, from any labelling `a` of the punctures to the labelling
`h ∘ a`, whose mapping class is the class of `h`. -/
theorem exists_path_motionClass_eq (h : discHomeoGroup P) (ha : Set.range a.1 = punctures P) :
    ∃ (b : DiscConf n) (hb : Set.range b.1 = punctures P) (γ : Path a b),
      (∀ (k : Fin n) (z : closedBall (0 : ℂ) 1), (z : ℂ) = a.1 k → b.1 k = h.1 z) ∧
        motionClass ha hb γ = QuotientGroup.mk h := by
  obtain ⟨F, hF0, hF1, hFh, hFb⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one h.1 h.2.1
  have hmem : ∀ k, a.1 k ∈ closedBall (0 : ℂ) 1 := fun k =>
    mem_closedBall_zero_iff.2 (a.2.2 k).le
  have hlt : ∀ (t : unitInterval) (z : closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 →
      ‖(F (t, z) : ℂ)‖ < 1 := by
    intro t z hz
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (F (t, z)).2) fun h1 => ?_
    have h2 := (hFh t).injective (hFb t (F (t, z)) h1)
    rw [h2] at h1
    exact hz.ne h1
  let γ : unitInterval → DiscConf n := fun t =>
    ⟨fun k => (F (t, ⟨a.1 k, hmem k⟩) : ℂ),
      fun j k hjk => a.2.1 (congrArg Subtype.val ((hFh t).injective (Subtype.ext hjk))),
      fun k => hlt t _ (a.2.2 k)⟩
  have hγc : Continuous γ := Continuous.subtype_mk (continuous_pi fun k =>
    continuous_subtype_val.comp (F.continuous.comp (Continuous.prodMk_left _))) _
  have hγ0 : γ 0 = a := Subtype.ext (funext fun k => by
    show (F (0, ⟨a.1 k, hmem k⟩) : ℂ) = a.1 k
    rw [hF0])
  have hb : Set.range (γ 1).1 = punctures P := by
    ext w
    constructor
    · rintro ⟨k, rfl⟩
      show (F (1, ⟨a.1 k, hmem k⟩) : ℂ) ∈ punctures P
      rw [hF1, h.2.2, ← ha]
      exact ⟨k, rfl⟩
    · intro hw
      obtain ⟨p, hp, rfl⟩ := hw
      have hp1 : (p : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall p.2
      have h1 : ((h.1.symm ⟨p, hp1⟩ : closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P := by
        rw [← h.2.2, Homeomorph.apply_symm_apply]
        exact ⟨p, hp, rfl⟩
      rw [← ha] at h1
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ?_⟩
      show (F (1, ⟨a.1 k, hmem k⟩) : ℂ) = p
      have h2 : (⟨a.1 k, hmem k⟩ : closedBall (0 : ℂ) 1) = h.1.symm ⟨p, hp1⟩ := Subtype.ext hk
      rw [hF1, h2, Homeomorph.apply_symm_apply]
  have hφ : Follows (fun t => (hFh t).homeomorph) (⟨⟨γ, hγc⟩, hγ0, rfl⟩ : Path a (γ 1)) := by
    refine ⟨⟨F.continuous, fun z => hF0 z, fun t z hz => hFb t z hz⟩, fun t k z hz => ?_⟩
    show (F (t, z) : ℂ) = (F (t, ⟨a.1 k, hmem k⟩) : ℂ)
    rw [show z = ⟨a.1 k, hmem k⟩ from Subtype.ext hz]
  refine ⟨γ 1, hb, ⟨⟨γ, hγc⟩, hγ0, rfl⟩, fun k z hz => ?_, ?_⟩
  · show (F (1, ⟨a.1 k, hmem k⟩) : ℂ) = h.1 z
    rw [hF1, show z = ⟨a.1 k, hmem k⟩ from Subtype.ext hz]
  · rw [motionClass_eq_of_follows ha hb hφ]
    exact congrArg _ (Subtype.ext (Homeomorph.ext fun z => hF1 z))

/-- The points of a standard configuration are the standard punctures. -/
theorem range_stdConf (n : ℕ) (α : Equiv.Perm (Fin n)) :
    Set.range (stdConf n α).1 = punctures (standardPunctures n) := by
  ext w
  rw [mem_punctures_standardPunctures]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨α k, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨α.symm j, by rw [stdConf_apply, Equiv.apply_symm_apply]⟩

/-- The mapping class of a rotation path: the class of the half twist `σ_i` for the
counterclockwise rotation, and its inverse for the clockwise one. -/
theorem motionClass_rotPath (n : ℕ) (i : Fin (n - 1)) (b : Bool) (α : Equiv.Perm (Fin n)) :
    motionClass (range_stdConf n α) (range_stdConf n _) (rotPath n i b α) =
      bif b then (QuotientGroup.mk (halfTwist n i) :
          ↥(discHomeoGroup (standardPunctures n)) ⧸
            Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n)))
        else (QuotientGroup.mk (halfTwist n i))⁻¹ := by
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hc := norm_standardMid_add_le i.isLt (two_div_le_three_div n)
  have hφ : Follows (fun s : unitInterval => DiscTwist.homeo (standardMid n i)
      (2 / ((n : ℝ) + 1)) hρ hc ((bif b then Real.pi else -Real.pi) * (s : ℝ)))
      (rotPath n i b α) := by
    refine ⟨⟨?_, fun z => Subtype.ext ?_, fun t z hz => Subtype.ext ?_⟩, fun t k z hz => ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact DiscTwist.continuous_rotate_comp _ continuous_const
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd) fun _ => hρ.ne'
    · show DiscTwist.rotate _ _ _ (z : ℂ) = z
      rw [Set.Icc.coe_zero, mul_zero, DiscTwist.rotate_zero]
    · exact DiscTwist.rotate_of_norm_eq_one hρ hc _ hz
    · show DiscTwist.rotate _ _ _ (z : ℂ) = rotPoint n i b (α k) t
      rw [hz]
      rfl
  rw [motionClass_eq_of_follows _ _ hφ]
  cases b
  · show _ = (QuotientGroup.mk (halfTwist n i))⁻¹
    rw [← QuotientGroup.mk_inv]
    refine congrArg _ (Subtype.ext (Homeomorph.ext fun z => Subtype.ext ?_))
    show DiscTwist.rotate _ _ (-Real.pi * ((1 : unitInterval) : ℝ)) (z : ℂ) =
      DiscTwist.rotate _ _ (-Real.pi) (z : ℂ)
    rw [Set.Icc.coe_one, mul_one]
  · show _ = QuotientGroup.mk (halfTwist n i)
    refine congrArg _ (Subtype.ext (Homeomorph.ext fun z => Subtype.ext ?_))
    show DiscTwist.rotate _ _ (Real.pi * ((1 : unitInterval) : ℝ)) (z : ℂ) =
      DiscTwist.rotate _ _ Real.pi (z : ℂ)
    rw [Set.Icc.coe_one, mul_one]

end Braid
