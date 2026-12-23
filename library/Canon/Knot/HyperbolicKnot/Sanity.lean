/-
Tests for hyperbolic knots in the 3-sphere and their hyperbolic volume.
-/
import Canon.Knot.HyperbolicKnot
import Canon.Knot.Hyperbolic.Sanity
import Canon.Hyperbolic.FiniteVolume.Sanity
import Canon.Hyperbolic.Volume.Sanity
import Canon.Lemmas.Checks.ChernSimonsMetric.FiniteVolume
import Canon.Lemmas.Hyperbolic.Rigidity.ConjVolume
import Canon.Lemmas.Knot.BorromeanVolume
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Rigidity

/-!
# Tests for hyperbolic knots in the 3-sphere

* Links with the other notions of the library: a link of the 3-sphere is hyperbolic exactly when
  it is hyperbolic in the sense of `Knot.Link.IsHyperbolic`, and exactly when its complement
  carries a complete hyperbolic structure of finite volume in the sense of
  `Hyperbolic.CarriesFiniteVolumeStructure`; the hyperbolic volume of a hyperbolic link is
  finite.
* Properties: both notions depend only on the homeomorphism type of the complement; the
  complement of a hyperbolic knot is path connected; the hyperbolic volume is at most the volume
  of each complete hyperbolic structure on the complement, and equal to it when this volume is
  finite.
* Example: the figure-eight knot is hyperbolic, of volume `4 Λ(π/6) = 2.0298…`.
* Example: the Borromean rings are hyperbolic; every complete hyperbolic structure on their
  complement has volume `16 Λ(π/4) = 7.327…`, which is therefore their hyperbolic volume.
* Link: the hyperbolic volume of a link is `Hyperbolic.volume` of the complement.
* Non-examples: the unknot, whose complement has cyclic fundamental group, and the empty link,
  whose complement is the 3-sphere, are not hyperbolic, and their hyperbolic volume is `⊤`.
-/

namespace Knot

namespace Link

open scoped Manifold ENNReal Real

variable {n : ℕ}

/-! ### Hyperbolic knots -/

/-- Link. A link of the 3-sphere is hyperbolic exactly when it is a hyperbolic link in the sense
of `Knot.Link.IsHyperbolic`, the notion for links in any Hausdorff manifold. -/
theorem isHyperbolicKnot_iff_isHyperbolic
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.IsHyperbolicKnot ↔ K.IsHyperbolic :=
  Iff.rfl

/-- Link. A link of the 3-sphere is hyperbolic exactly when its complement carries a complete
hyperbolic structure of finite volume, given by a discrete torsion-free group of
orientation-preserving isometries. -/
theorem isHyperbolicKnot_iff_carriesFiniteVolumeStructure
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.IsHyperbolicKnot ↔ Hyperbolic.CarriesFiniteVolumeStructure ↥K.complement :=
  K.isHyperbolic_iff_carriesFiniteVolumeStructure

/-- Property. The hyperbolic volume of a hyperbolic link of the 3-sphere is finite. -/
theorem IsHyperbolicKnot.hyperbolicVolume_lt_top
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : K.IsHyperbolicKnot) :
    K.hyperbolicVolume < ⊤ := by
  obtain ⟨S, -, hS⟩ := h
  exact iInf_lt_top.2 ⟨S, hS⟩

/-- Property. A link of the 3-sphere is hyperbolic exactly when its complement is homeomorphic
to the orbit space of hyperbolic 3-space by a discrete subgroup of `SL(2, ℂ)`, acting by Möbius
transformations, that has no elliptic element and has finite covolume. -/
theorem isHyperbolicKnot_iff_exists_discrete_subgroup
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.IsHyperbolicKnot ↔ ∃ G : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ),
      DiscreteTopology G ∧
      (∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2)) ∧
      Nonempty (↥K.complement ≃ₜ
        MulAction.orbitRel.Quotient (G.map Hyperbolic.moebius) Hyperbolic.UpperHalfSpace) ∧
      MeasureTheory.covolume (G.map Hyperbolic.moebius) Hyperbolic.UpperHalfSpace < ⊤ :=
  K.isHyperbolic_iff_exists_discrete_subgroup

/-- Property. Whether a link of the 3-sphere is hyperbolic depends only on the homeomorphism type
of its complement. -/
theorem IsHyperbolicKnot.of_homeomorph {m : ℕ}
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : K.IsHyperbolicKnot) (e : ↥K.complement ≃ₜ ↥K'.complement) : K'.IsHyperbolicKnot := by
  obtain ⟨S, hΓ, hS⟩ := h
  obtain ⟨T, hT, -, hTv⟩ := S.exists_of_homeomorph e
  exact ⟨T, hT ▸ hΓ, hTv ▸ hS⟩

/-- Property. The complement of a hyperbolic knot is path connected, Hausdorff and second
countable. -/
theorem IsHyperbolicKnot.pathConnectedSpace_complement
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.IsHyperbolicKnot) :
    PathConnectedSpace ↥K.complement ∧ SecondCountableTopology ↥K.complement := by
  obtain ⟨S, -⟩ := h
  exact ⟨S.pathConnectedSpace, S.secondCountableTopology⟩

/-- Property. The complement of a hyperbolic knot is not simply connected, and its fundamental
group is not cyclic: a complete hyperbolic structure with cyclic group has infinite volume. -/
theorem IsHyperbolicKnot.not_isCyclic_fundamentalGroup
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : K.IsHyperbolicKnot) (x : ↥K.complement) :
    ¬ IsCyclic (FundamentalGroup ↥K.complement x) := fun _ => by
  obtain ⟨S, -, hS⟩ := h
  rw [K.volume_eq_top_of_isCyclic_fundamentalGroup x S] at hS
  exact lt_irrefl _ hS

/-- Example. The figure-eight knot `4₁` is hyperbolic. -/
theorem isHyperbolicKnot_figureEight : figureEight.toSphere.IsHyperbolicKnot :=
  FurtherTheorems.FigureEight.isHyperbolicKnot (.refl _)

/-- Example. The Borromean rings, a link with three components in the 3-sphere, are hyperbolic:
their complement is the orbit space of hyperbolic 3-space by a group of index eight in the group
generated by the reflections in the faces of a right-angled polyhedron with three cusps; the
elements of this group are products of an even number of reflections, Möbius transformations of
matrices of the Picard group. -/
theorem isHyperbolicKnot_borromeanRings : borromeanRings.IsHyperbolicKnot := by
  obtain ⟨S, hΓ, hS⟩ := exists_completeStructure_complement_borromeanRings
  exact ⟨S, hΓ ▸ Hyperbolic.Borromean.group_le_orientationPreserving, hS⟩

/-- Non-example. The unknot in the 3-sphere is not hyperbolic: the fundamental group of its
complement is infinite cyclic. -/
theorem not_isHyperbolicKnot_unknot : ¬ unknot.toSphere.IsHyperbolicKnot := by
  rintro ⟨S, -, hS⟩
  rw [volume_eq_top_toSphere_unknot S] at hS
  exact lt_irrefl _ hS

/-- Non-example. The empty link of the 3-sphere is not hyperbolic: the 3-sphere, a compact simply
connected space, has no complete hyperbolic structure. -/
theorem not_isHyperbolicKnot_unlink_zero : ¬ (unlink 0).toSphere.IsHyperbolicKnot := by
  have := simplyConnectedSpace_complement_toSphere_unlink_zero
  rintro ⟨S, -, hS⟩
  rw [S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace] at hS
  exact lt_irrefl _ hS

/-! ### The hyperbolic volume -/

/-- Property. The hyperbolic volume of a knot is at most the volume of each complete hyperbolic
structure on its complement. -/
theorem hyperbolicVolume_le
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Hyperbolic.CompleteStructure ↥K.complement) : K.hyperbolicVolume ≤ S.volume :=
  iInf_le _ S

/-- Property. The hyperbolic volume of a link of the 3-sphere is finite exactly when the
complement has a complete hyperbolic structure of finite volume. -/
theorem hyperbolicVolume_lt_top_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.hyperbolicVolume < ⊤ ↔ ∃ S : Hyperbolic.CompleteStructure ↥K.complement, S.volume < ⊤ :=
  iInf_lt_top

/-- Property. **The infimum is the volume of every structure of finite volume**, by the rigidity
theorem of Mostow and Prasad. -/
theorem hyperbolicVolume_eq_of_lt_top
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (S : Hyperbolic.CompleteStructure ↥K.complement) (hS : S.volume < ⊤) :
    K.hyperbolicVolume = S.volume := by
  refine le_antisymm (iInf_le _ S) (le_iInf fun S' => ?_)
  rcases eq_or_ne S'.volume ⊤ with h | h
  · exact h ▸ le_top
  obtain ⟨θ⟩ := Hyperbolic.CompleteStructure.nonempty_mulEquiv_Γ S S'
  obtain ⟨g, hg⟩ := Checks.ChernSimonsMetric.exists_isometry_conj hS.ne h θ
  refine (Hyperbolic.CompleteStructure.volume_eq_of_Γ_eq_map_conj S S' g ?_).ge
  ext γ
  constructor
  · intro hγ
    obtain ⟨δ, hδ⟩ := θ.surjective ⟨γ, hγ⟩
    exact ⟨δ, δ.2, (hg δ).symm.trans (congrArg Subtype.val hδ)⟩
  · rintro ⟨δ, hδ, rfl⟩
    exact (congrArg (· ∈ S'.Γ) (hg ⟨δ, hδ⟩)).mp (θ ⟨δ, hδ⟩).2

/-- Property. The hyperbolic volume is a topological invariant of the complement: links of the
3-sphere with homeomorphic complements have the same hyperbolic volume. -/
theorem hyperbolicVolume_congr {m : ℕ}
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (K' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (e : ↥K.complement ≃ₜ ↥K'.complement) : K.hyperbolicVolume = K'.hyperbolicVolume := by
  refine le_antisymm (le_iInf fun T => ?_) (le_iInf fun S => ?_)
  · obtain ⟨S, -, -, hS⟩ := T.exists_of_homeomorph e.symm
    exact hS ▸ iInf_le _ S
  · obtain ⟨T, -, -, hT⟩ := S.exists_of_homeomorph e
    exact hT ▸ iInf_le _ T

/-- Value. The figure-eight knot has the hyperbolic volume `4 Λ(π/6) = 2.0298…`. -/
theorem hyperbolicVolume_figureEight :
    figureEight.toSphere.hyperbolicVolume = ENNReal.ofReal (4 * Hyperbolic.lobachevsky (π / 6)) ∧
      2.02986 < 4 * Hyperbolic.lobachevsky (π / 6) ∧
      4 * Hyperbolic.lobachevsky (π / 6) < 2.02992 := by
  have h : 4 * Hyperbolic.lobachevsky (π / 6) = 6 * Hyperbolic.lobachevsky (π / 3) := by
    rw [Hyperbolic.lobachevsky_pi_div_six]
    ring
  rw [h]
  exact ⟨FurtherTheorems.FigureEight.hyperbolicVolume_eq (.refl _),
    Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds⟩

/-- Value. The Borromean rings: their complement has a complete hyperbolic structure of volume
`16 Λ(π/4)`, a number between `7.326` and `7.332`, so their hyperbolic volume is at most this
number; and it is at least `π/32`, since the group of every complete hyperbolic structure on
the complement contains two independent commuting elements. -/
theorem hyperbolicVolume_borromeanRings :
    ENNReal.ofReal (π / 32) ≤ borromeanRings.hyperbolicVolume ∧
      borromeanRings.hyperbolicVolume ≤ ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) ∧
      (∃ S : Hyperbolic.CompleteStructure ↥borromeanRings.complement,
        S.volume = ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4))) ∧
      7.326 < 16 * Hyperbolic.lobachevsky (π / 4) ∧
      16 * Hyperbolic.lobachevsky (π / 4) < 7.332 := by
  obtain ⟨S, hΓ, hS, h1, h2⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  refine ⟨le_iInf fun T => ?_, hS ▸ hyperbolicVolume_le _ S, ⟨S, hS⟩, h1, h2⟩
  refine Hyperbolic.CompleteStructure.le_volume_of_commute S T
    (hΓ ▸ Hyperbolic.Borromean.translation_two_mem_group)
    (hΓ ▸ Hyperbolic.Borromean.translation_four_I_mem_group)
    (Hyperbolic.translation_mul_comm _ _) fun m n h => ?_
  have h3 := Hyperbolic.translation_zpow_mul_zpow_eq_one h
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp at hre him
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

/-- Value. The hyperbolic volume of the Borromean rings is `16 Λ(π/4)`: every complete hyperbolic
structure on their complement has this volume. -/
theorem hyperbolicVolume_borromeanRings_eq :
    borromeanRings.hyperbolicVolume = ENNReal.ofReal (16 * Hyperbolic.lobachevsky (π / 4)) := by
  obtain ⟨S, -, hS, -⟩ := exists_completeStructure_complement_borromeanRings_volume_eq
  exact (hyperbolicVolume_eq_of_lt_top _ S (hS ▸ ENNReal.ofReal_lt_top)).trans hS

/-- Link. The hyperbolic volume of a link of the 3-sphere is the hyperbolic volume
`Hyperbolic.volume` of its complement. -/
theorem hyperbolicVolume_eq_volume_complement
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    K.hyperbolicVolume = Hyperbolic.volume ↥K.complement :=
  rfl

/-- Value. The hyperbolic volume of the unknot is `⊤`: every complete hyperbolic structure on its
complement, whose fundamental group is infinite cyclic, has infinite volume. -/
theorem hyperbolicVolume_unknot : unknot.toSphere.hyperbolicVolume = ⊤ :=
  iInf_eq_top.2 fun S => volume_eq_top_toSphere_unknot S

/-- Value. The hyperbolic volume of the empty link of the 3-sphere is `⊤`: the 3-sphere has no
complete hyperbolic structure. -/
theorem hyperbolicVolume_unlink_zero : (unlink 0).toSphere.hyperbolicVolume = ⊤ := by
  have := simplyConnectedSpace_complement_toSphere_unlink_zero
  refine iInf_eq_top.2 fun S => ?_
  exact S.volume_eq_top_of_Γ_eq_bot S.Γ_eq_bot_of_simplyConnectedSpace

end Link

end Knot
