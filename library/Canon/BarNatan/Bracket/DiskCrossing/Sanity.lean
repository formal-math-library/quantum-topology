/-
Tests of the smoothings of a crossing, as curves in the disc, and of the saddle between them.
-/
import Canon.BarNatan.Bracket.DiskCrossing
import Canon.Lemmas.BarNatan.DiskCob3.CrossingEnds
import Canon.Lemmas.BarNatan.DiskCob3.SaddleDisc

namespace BarNatan.DiskCrossingSanity

open Set Metric CategoryTheory DiskCob3

/-- The dart number `p` of a crossing: the point of the unit circle of argument `(2p + 1)π/4`. -/
noncomputable def dart (p : Fin 4) : ℂ := Complex.exp ((2 * p + 1) * Real.pi / 4 * Complex.I)

theorem dart_eq (p : Fin 4) : dart p = Circle.exp (markAngle 4 p) := by
  rw [Circle.coe_exp, markAngle, dart]
  push_cast
  ring_nf

/-- The strand of a smoothing of a crossing through the dart number `p`. -/
noncomputable def strand (oddOver b : Bool) (p : Fin 4) : Set ℂ :=
  connectedComponentIn (crossing oddOver b).curve (dart p)

/-! ### The two smoothings -/

/-- **The link with the abstract smoothings**: two darts lie on one strand iff the smoothing of
`BarNatan.crossingSmoothing` joins them. -/
theorem dart_mem_strand_iff (oddOver b : Bool) (p q : Fin 4) :
    dart q ∈ strand oddOver b p ↔ q = p ∨ q = (crossingSmoothing oddOver b).pair p := by
  rw [strand, dart_eq, dart_eq]
  exact mem_connectedComponentIn_crossing_iff oddOver b p q

/-- The `0`-smoothing, in the words of the source: one enters on the lower level and turns right.
On entering at a dart the next dart counterclockwise lies to the right. -/
theorem enter_lower_turn_right (oddOver : Bool) {p : Fin 4} (hp : ¬((p = 1 ∨ p = 3) ↔ oddOver)) :
    dart (p + 1) ∈ strand oddOver false p := by
  rw [dart_mem_strand_iff]
  revert hp
  revert oddOver p
  decide

/-- The `1`-smoothing: one enters on the upper level and turns right. -/
theorem enter_upper_turn_right (oddOver : Bool) {p : Fin 4} (hp : (p = 1 ∨ p = 3) ↔ oddOver) :
    dart (p + 1) ∈ strand oddOver true p := by
  rw [dart_mem_strand_iff]
  revert hp
  revert oddOver p
  decide

/-- The smoothings have no closed curves: every point lies on a strand through a dart. -/
theorem exists_mem_strand (oddOver b : Bool) {z : ℂ} (hz : z ∈ (crossing oddOver b).curve) :
    ∃ p, z ∈ strand oddOver b p := by
  obtain ⟨q, h1, h2, h3⟩ : ∃ q : Fin 4, (-1 : ℝ) ^ (q : ℕ) = crossingLevel oddOver b ∧
      arcNumber oddOver b q = q ∧ arcNumber oddOver b (q + 2) = q + 2 := by
    cases oddOver <;> cases b
    exacts [⟨0, by simp [crossingLevel], rfl, rfl⟩, ⟨1, by simp [crossingLevel], rfl, rfl⟩,
      ⟨1, by simp [crossingLevel], rfl, rfl⟩, ⟨0, by simp [crossingLevel], rfl, rfl⟩]
  rw [curve_crossing oddOver b q h1] at hz
  rcases hz with hz | hz
  · exact ⟨q, by rwa [strand, dart_eq, connectedComponentIn_crossing, h2]⟩
  · exact ⟨q + 2, by rwa [strand, dart_eq, connectedComponentIn_crossing, h3]⟩

/-- A strand is a simple arc between two darts. -/
theorem exists_path (oddOver b : Bool) (p : Fin 4) :
    ∃ γ : Path (dart p) (dart ((crossingSmoothing oddOver b).pair p)),
      Function.Injective γ ∧ range γ = strand oddOver b p := by
  have key : ∀ (oddOver b : Bool) (p : Fin 4),
      p = arcNumber oddOver b p ∧ (crossingSmoothing oddOver b).pair p = arcNumber oddOver b p - 1 ∨
      p = arcNumber oddOver b p - 1 ∧ (crossingSmoothing oddOver b).pair p = arcNumber oddOver b p
    := by decide
  have h : Jordan.IsArc (strand oddOver b p) (dart p)
      (dart ((crossingSmoothing oddOver b).pair p)) := by
    rw [strand, dart_eq, dart_eq, connectedComponentIn_crossing]
    have h1 := isArc_turnedArc (arcNumber oddOver b p)
    rcases key oddOver b p with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3, ← h2]
      rw [← h2] at h1
      exact h1.symm
    · rw [h3]
      rwa [← h2] at h1
  obtain ⟨γ, hγ, hinj, himg, h0, h1⟩ := h
  exact ⟨⟨⟨(Icc 0 1).domRestrict γ, hγ.domRestrict⟩, h0, h1⟩, hinj.injective,
    (range_domRestrict γ _).trans himg⟩

/-! ### The saddle -/

/-- **The saddle is a single disc** with its rim on the boundary of the cylinder, whatever surface
stands for it. -/
theorem exists_homeomorph_disc (oddOver : Bool) {b b' : Bool} (h : b ≠ b') {C : Set (ℂ × ℝ)}
    (hC : IsCobordism (crossing oddOver b) (crossing oddOver b') C)
    (hCe : crossingCob oddOver b b' = homMk C hC) :
    ∃ e : C ≃ₜ closedBall (0 : ℂ) 1,
      ∀ p : C, (p : ℂ × ℝ) ∉ interior CylinderCobordism.solidCylinder ↔ ‖(e p : ℂ)‖ = 1 := by
  have ha : crossingLevel oddOver b' ^ 2 = 1 := by
    unfold crossingLevel
    split_ifs <;> norm_num
  have hb : crossingLevel oddOver b = -crossingLevel oddOver b' := by
    revert h
    unfold crossingLevel
    cases oddOver <;> cases b <;> cases b' <;> simp
  obtain ⟨h, hfix, himg⟩ := isotopic_iff.1 (homMk_eq_homMk.1 hCe)
  rw [hb] at himg
  change h '' saddle _ = C at himg
  obtain ⟨e, he⟩ := isBallPair_saddle ha
  subst himg
  refine ⟨(h.image (saddle _)).symm.trans e, fun ⟨_, p, hp, hp'⟩ => ?_⟩
  subst hp'
  rw [Homeomorph.trans_apply]
  have h1 : (h.image (saddle _)).symm ⟨h p, p, hp, rfl⟩ = ⟨p, hp⟩ := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  rw [h1, ← he ⟨p, hp⟩]
  have h2 : h p ∉ openCylinder ↔ p ∉ openCylinder :=
    ⟨fun h3 h4 => h3 (apply_mem_openCylinder hfix h4), fun h3 => by rwa [hfix p h3]⟩
  obtain ⟨h3, h4, h5⟩ := EmbeddedCob3.mem_solidCylinder.1 hp.1
  change h p ∉ openCylinder ↔ ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1
  rw [h2, mem_openCylinder, not_and_or, not_and_or, not_lt, not_lt, not_lt, h3.ge_iff_eq,
    h4.ge_iff_eq', h5.ge_iff_eq]

/-- Between equal smoothings of a crossing nothing happens. -/
theorem crossingCob_eq_id (oddOver b : Bool) : crossingCob oddOver b b = 𝟙 _ :=
  crossingCob_self oddOver b

/-- A saddle followed by the saddle back is not the identity: its surface is connected. -/
theorem crossingCob_comp_ne (oddOver : Bool) {b b' : Bool} (h : b ≠ b') :
    crossingCob oddOver b b' ≫ crossingCob oddOver b' b ≠ 𝟙 _ := by
  intro heq
  have hconn : ∀ {b b' : Bool}, b ≠ b' → ∃ C hC, crossingCob oddOver b b' = homMk C hC ∧
      IsConnected C := fun {b b'} h => by
    have h1 : BallCut.IsBallPair ℂ _ openCylinderᶜ :=
      exists_homeomorph_disc oddOver h (isCobordism_crossing oddOver b b') rfl
    exact ⟨_, _, rfl, h1.isConnected⟩
  obtain ⟨C, hC, hC1, hC2⟩ := hconn h
  obtain ⟨D, hD, hD1, hD2⟩ := hconn h.symm
  rw [hC1, hD1, homMk_comp_homMk, id_eq_homMk, homMk_eq_homMk, isotopic_iff] at heq
  obtain ⟨g, -, hg⟩ := heq
  obtain ⟨ε, hε, h1⟩ := hC.exists_bottom
  obtain ⟨ε', hε', h2⟩ := hD.exists_top
  have h0 : dart 0 ∈ (crossing oddOver b').curve :=
    connectedComponentIn_subset _ _ ((dart_mem_strand_iff oddOver b' 0 0).2 (Or.inl rfl))
  have h3 : IsPreconnected (EmbeddedCob3.stack C D) := by
    rw [EmbeddedCob3.stack_eq_union]
    refine IsPreconnected.union (dart 0, 1 / 2) ⟨(dart 0, 1), ?_, ?_⟩ ⟨(dart 0, 0), ?_, ?_⟩
      (hD2.isPreconnected.image _ (by fun_prop)) (hC2.isPreconnected.image _ (by fun_prop))
    · exact (h2 _ _ (by linarith) le_rfl).2 h0
    · rfl
    · exact (h1 _ _ le_rfl hε).2 h0
    · norm_num
  have h4 : IsPreconnected (Prod.fst '' EmbeddedCob3.curtain (crossing oddOver b).curve) :=
    hg ▸ (h3.image _ g.continuous.continuousOn).image _ continuous_fst.continuousOn
  rw [EmbeddedCob3.curtain, fst_image_prod _ (nonempty_Icc.2 zero_le_one)] at h4
  have h5 : ∀ p, dart p ∈ (crossing oddOver b).curve := fun p =>
    connectedComponentIn_subset _ _ ((dart_mem_strand_iff oddOver b p p).2 (Or.inl rfl))
  have h6 : ∀ oddOver b, ¬((2 : Fin 4) = 0 ∨ 2 = (crossingSmoothing oddOver b).pair 0) := by decide
  exact h6 oddOver b ((dart_mem_strand_iff oddOver b 0 2).1
    (h4.subset_connectedComponentIn (h5 0) Subset.rfl (h5 2)))

end BarNatan.DiskCrossingSanity
