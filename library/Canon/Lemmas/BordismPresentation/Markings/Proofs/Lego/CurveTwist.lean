/-
Twists about the circles of the charts of pieces.
-/
import Canon.BordismPresentation.GenusZero.Proofs.Twist.Model
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BordismPresentation.Markings.InteriorCollar
import Canon.Lemmas.BordismPresentation.Markings.Lego.Joined
import Canon.Lemmas.MarkedSurface.Moves.Swap
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.HalfTwistModel
import Canon.Lemmas.Surface.Primitive
import Canon.Surface.Primitive

/-!
# Twists about curves and in collars

A turn of an annulus read in the surface is a left-handed Dehn twist about any of its circles,
whatever continuous angle it uses, when the angle is a whole turn on one end and none on the other.
So the turn in a collar of a circle
of a chart of a piece is the twist about the curve under this circle, or about a parallel of the
boundary circle under it.  Such twists keep the component of every standard marking with this
curve.

## Main results

* `BordismPresentation.Markings.exists_isLeftDehnTwist_carry`: any profile gives the twist.
* `BordismPresentation.Markings.exists_collarTwist`: the turn in a collar of a piece chart;
  `BordismPresentation.Markings.exists_mem_joinGroup_collarTwist`: it keeps the component.
* `BordismPresentation.Markings.mem_joinGroup_of_isLeftDehnTwist`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter Surface

noncomputable section

namespace BordismPresentation.Markings

open Twist (annulus rotate carry band isCompact_annulus rotate_mem_annulus rotate_profile
  rotate_rotate rotate_eq_self carry_apply carry_of_notMem carryHomeo continuous_carry_family
  carry_zero carry_carry notMem_boundary)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- A twist about a curve of a standard marking, or about a parallel of a boundary circle, keeps
its component. -/
theorem mem_joinGroup_of_isLeftDehnTwist {M : Marking X} (hM : M.IsStandard) {c : Set S}
    {t : homeoGroup X.orientation (∅ : Set S)}
    (hc : c ∈ M.curves ∨ ∃ d, IsBoundaryCircle I d ∧ CoboundAnnulus c d)
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) : t ∈ joinGroup hM :=
  IsJoined.of_move hM (isStandard_imageMarking t hM)
    (Or.inl ⟨c, t, hc, ht, isImage_imageMarking t M⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- A point off the boundary is interior. -/
theorem isInteriorPoint_of_notMem_boundary {x : S} (hx : x ∉ I.boundary S) :
    I.IsInteriorPoint x :=
  (I.isInteriorPoint_or_isBoundaryPoint x).resolve_right hx

/-- An open annulus of the plane is connected. -/
theorem isPreconnected_openAnnulus (a : ℂ) {r s : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z - a‖ ∧ ‖z - a‖ < s} := by
  have h : {z : ℂ | r < ‖z - a‖ ∧ ‖z - a‖ < s} =
      (fun p : Circle × ℝ => a + p.2 • (p.1 : ℂ)) '' univ ×ˢ Ioo r s := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(Jordan.dir (z - a), ‖z - a‖), ⟨mem_univ _, h1, h2⟩, by
        simp [Jordan.norm_mul_dir (norm_pos_iff.1 (hr.trans_lt h1))]⟩
    · rintro ⟨p, ⟨-, h1, h2⟩, rfl⟩
      have : ‖a + p.2 • (p.1 : ℂ) - a‖ = p.2 := by
        simp [Circle.norm_coe, abs_of_pos (hr.trans_lt h1)]
      exact ⟨this.symm ▸ h1, this.symm ▸ h2⟩
  rw [h]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image _
    (by fun_prop : Continuous fun p : Circle × ℝ => a + p.2 • (p.1 : ℂ)).continuousOn

/-- An open annulus of the plane is open. -/
theorem isOpen_openAnnulus (a : ℂ) (r s : ℝ) : IsOpen {z : ℂ | r < ‖z - a‖ ∧ ‖z - a‖ < s} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)

/-- **Any profile gives the twist.**  Let `ψ` read a closed annulus in the surface, the open one
in the interior and keeping orientation, and let the angle `f` be `-2π` on the inner circle and
`0` on the outer one.  The turn by `f`, and the identity elsewhere, is a left-handed Dehn twist
about each circle of the open annulus. -/
theorem exists_isLeftDehnTwist_carry (X : ESurface I S) (a : ℂ) {r s m : ℝ} (hr : 0 < r)
    (hrm : r < m) (hms : m < s) {ψ : ℂ → S} (hψ : ContinuousOn ψ (annulus a r s))
    (hi : InjOn ψ (annulus a r s))
    (hint : ∀ z, r < ‖z - a‖ → ‖z - a‖ < s → I.IsInteriorPoint (ψ z))
    (ho : ∀ z, r < ‖z - a‖ → ‖z - a‖ < s → PreservesOrientationAt X.orientation ψ z)
    {f : ℝ → ℝ} (hf : Continuous f) (hfr : f r = -2 * Real.pi) (hfs : f s = 0) :
    ∃ t : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation (ψ '' sphere a m) (HomeoMod.mk t) ∧
      (∀ z ∈ annulus a r s, (t : S ≃ₜ S) (ψ z) = ψ (rotate a f z)) ∧
      ∀ x, x ∉ ψ '' annulus a r s → (t : S ≃ₜ S) x = x := by
  have : CompactSpace S := X.compactSpace
  set δ := min (m - r) (s - m) / 2 with hδdef
  have hδ : 0 < δ := by
    have := lt_min (sub_pos.2 hrm) (sub_pos.2 hms)
    positivity
  have h1 : δ ≤ (m - r) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
  have h2 : δ ≤ (s - m) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
  have hsub : annulus a (m - δ) (m + δ) ⊆ {z | r < ‖z - a‖ ∧ ‖z - a‖ < s} := fun z hz =>
    ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hopK : {z | r < ‖z - a‖ ∧ ‖z - a‖ < s} ⊆ annulus a r s := fun z hz => ⟨hz.1.le, hz.2.le⟩
  obtain ⟨h₀, htw, hval, hid⟩ := Twist.exists_isLeftDehnTwist_turn X a (r := m - δ) (s := m + δ)
    (by linarith) (by linarith) (isOpen_openAnnulus a r s) hsub (hψ.mono hopK) (hi.mono hopK)
    (fun z hz => hint z hz.1 hz.2) fun z hz => ho z hz.1 hz.2
  rw [show (m - δ + (m + δ)) / 2 = m by ring] at htw
  have hopen : IsOpen (ψ '' {z | r < ‖z - a‖ ∧ ‖z - a‖ < s}) :=
    Twist.isOpen_image X.finrank_eq_two (isOpen_openAnnulus a r s) (hψ.mono hopK) (hi.mono hopK)
      fun z hz => hint z hz.1 hz.2
  -- the difference of the two angles vanishes at both ends
  set f₁ : ℝ → ℝ := fun ρ => -2 * Real.pi * Planar.profile (m - δ) (m + δ) ρ with hf₁
  have hf₁c : Continuous f₁ := continuous_const.mul (Planar.continuous_profile _ _)
  have hf₁r : ∀ ρ ≤ m - δ, f₁ ρ = -2 * Real.pi := fun ρ hρ => by
    simp only [hf₁, Planar.profile_eq_one (show m - δ < m + δ by linarith) hρ, mul_one]
  have hf₁s : ∀ ρ, m + δ ≤ ρ → f₁ ρ = 0 := fun ρ hρ => by
    simp only [hf₁, Planar.profile_eq_zero (show m - δ < m + δ by linarith) hρ, mul_zero]
  set d : ℝ → ℝ := f - f₁ with hddef
  have hdc : Continuous d := hf.sub hf₁c
  have hdr : d r = 0 := by rw [hddef, Pi.sub_apply, hfr, hf₁r r (by linarith), sub_self]
  have hds : d s = 0 := by rw [hddef, Pi.sub_apply, hfs, hf₁s s (by linarith), sub_self]
  have hur : ∀ u : unitInterval, Circle.exp (((u : ℝ) • d) r) = 1 := fun u => by
    rw [Pi.smul_apply, hdr, smul_zero, Circle.exp_zero]
  have hus : ∀ u : unitInterval, Circle.exp (((u : ℝ) • d) s) = 1 := fun u => by
    rw [Pi.smul_apply, hds, smul_zero, Circle.exp_zero]
  let D : unitInterval → S ≃ₜ S := fun u =>
    carryHomeo hψ hi hopen ((u : ℝ) • d) (hdc.const_smul (u : ℝ)) (hur u) (hus u)
  have hDc : Continuous fun p : unitInterval × S => D p.1 p.2 :=
    continuous_carry_family hψ hi hopen (fun u : unitInterval => (u : ℝ) • d)
      ((continuous_subtype_val.comp continuous_fst).smul (hdc.comp continuous_snd)) hur hus
  have hD0 : D 0 = 1 := Homeomorph.ext fun x => by
    show carry ψ a r s (((0 : unitInterval) : ℝ) • d) x = x
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_smul, carry_zero hi]
  have hfix : ∀ u, ∀ x ∈ I.boundary S, D u x = x := by
    intro u x hx
    show carry ψ a r s _ x = x
    by_cases hxK : x ∈ ψ '' annulus a r s
    · obtain ⟨z, hz, rfl⟩ := hxK
      rw [carry_apply hi _ hz, rotate_eq_self]
      rcases hz.1.lt_or_eq with hr' | hr'
      · rcases hz.2.lt_or_eq with hs' | hs'
        · exact absurd hx (notMem_boundary (hint z hr' hs'))
        · rw [hs']
          exact hus u
      · rw [← hr']
        exact hur u
    · exact carry_of_notMem _ hxK
  have hDm := Surface.mem_homeoGroup_of_isotopy (o := X.orientation) hDc hD0 hfix
  let d₁ : homeoGroup X.orientation (∅ : Set S) := ⟨D 1, hDm 1⟩
  have hd₁ : (HomeoMod.mk d₁ : HomeoMod X.orientation (∅ : Set S)) = 1 := by
    refine (HomeoMod.mk_eq_mk_iff (f := 1).2 ?_).symm.trans (QuotientGroup.mk_one _)
    exact Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => D p.1 p.2, hDc⟩,
      fun x => DFunLike.congr_fun hD0 x, fun x => rfl, fun u => ⟨D u, hDm u, fun x => rfl⟩⟩
  -- the model twist as a rotation of the larger annulus
  have hh₀ : ∀ z ∈ annulus a r s, (h₀ : S ≃ₜ S) (ψ z) = ψ (rotate a f₁ z) := by
    intro z hz
    by_cases hz₁ : z ∈ annulus a (m - δ) (m + δ)
    · rw [hval z hz₁, ← rotate_profile]
    · rw [hid _ fun ⟨w, hw, e⟩ => hz₁ (hi (hopK (hsub hw)) hz e ▸ hw), rotate_eq_self]
      by_cases h : ‖z - a‖ ≤ m - δ
      · rw [hf₁r _ h, show -2 * Real.pi = -(2 * Real.pi) by ring, Circle.exp_neg,
          Circle.exp_two_pi, inv_one]
      · rw [hf₁s _ (le_of_not_ge fun h' => hz₁ ⟨(not_le.1 h).le, h'⟩), Circle.exp_zero]
  refine ⟨d₁ * h₀, ?_, fun z hz => ?_, fun x hx => ?_⟩
  · convert htw using 1
    show (QuotientGroup.mk (d₁ * h₀) : HomeoMod X.orientation (∅ : Set S)) = HomeoMod.mk h₀
    rw [QuotientGroup.mk_mul]
    exact (congrArg (· * HomeoMod.mk h₀) hd₁).trans (one_mul _)
  · show carry ψ a r s (((1 : unitInterval) : ℝ) • d) ((h₀ : S ≃ₜ S) (ψ z)) = _
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul, hh₀ z hz,
      carry_apply hi _ (rotate_mem_annulus _ hz), rotate_rotate, hddef, sub_add_cancel]
  · show carry ψ a r s (((1 : unitInterval) : ℝ) • d) ((h₀ : S ≃ₜ S) x) = x
    rw [hid x fun hx' => hx (image_mono (hsub.trans hopK) hx'), carry_of_notMem _ hx]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A point of a circle of a piece chart does not go into the piece. -/
theorem apply_notMem_of_mem_circle {D : Set (Set S)} {V : Set S} {R : ℝ} {b : Finset ℂ}
    {φ : ℂ → S} (hφ : IsPieceChart X D V R b φ) {C : Set ℂ} (hC : C ∈ Planar.circles R b) {z : ℂ}
    (hz : z ∈ C) : φ z ∉ φ '' Planar.openHoledDisc R b := fun h => by
  obtain ⟨-, -, hU, -, hcirc, -⟩ := hφ
  obtain ⟨h1, h2⟩ := mem_region.1 (subset_region hU h)
  rcases (hcirc C hC).2 with hD | ⟨y, -, hy⟩
  · exact h2 _ hD (mem_image_of_mem φ hz)
  · exact h1 (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hz))

/-- A point of a holed disc is in the open one or on one of the circles. -/
theorem exists_circle_of_notMem_openHoledDisc {R : ℝ} {b : Finset ℂ} {z : ℂ}
    (hz : z ∈ Planar.holedDisc R b) (hzO : z ∉ Planar.openHoledDisc R b) :
    ∃ C ∈ Planar.circles R b, z ∈ C := by
  by_cases h : z ∈ ball (0 : ℂ) R
  · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 (not_not.1 fun h' => hzO ⟨h, h'⟩)
    refine ⟨sphere c (1 / 2), mem_insert_of_mem _ (mem_image_of_mem _ hc), ?_⟩
    exact le_antisymm (mem_closedBall.1 hzc)
      (not_lt.1 fun hlt => hz.2 (mem_iUnion₂.2 ⟨c, hc, mem_ball.2 hlt⟩))
  · exact ⟨sphere 0 R, mem_insert _ _,
      le_antisymm (mem_closedBall.1 hz.1) (not_lt.1 fun hlt => h (mem_ball.2 hlt))⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A chart of a piece is injective on a collar of one of its circles. -/
theorem injOn_collar {D : Set (Set S)} {V : Set S} {R : ℝ} {b : Finset ℂ} {φ : ℂ → S}
    (hφ : IsPieceChart X D V R b φ) {a : ℂ} {r s ρ : ℝ}
    (hC : sphere a ρ ∈ Planar.circles R b)
    (hO : annulus a r s \ sphere a ρ ⊆ Planar.openHoledDisc R b) : InjOn φ (annulus a r s) := by
  intro z hz w hw h
  by_cases hz' : z ∈ sphere a ρ <;> by_cases hw' : w ∈ sphere a ρ
  · exact (hφ.2.2.2.2.1 _ hC).1 hz' hw' h
  · exact absurd ⟨w, hO ⟨hw, hw'⟩, h.symm⟩ (apply_notMem_of_mem_circle hφ hC hz')
  · exact absurd ⟨z, hO ⟨hz, hz'⟩, h⟩ (apply_notMem_of_mem_circle hφ hC hw')
  · exact hφ.2.1 (hO ⟨hz, hz'⟩) (hO ⟨hw, hw'⟩) h

/-- A point of the open annulus is on neither end circle. -/
theorem notMem_sphere_end {a : ℂ} {r s ρ : ℝ} (hρ : ρ = r ∨ ρ = s) {z : ℂ}
    (h₁ : r < ‖z - a‖) (h₂ : ‖z - a‖ < s) : z ∉ sphere a ρ := fun h => by
  rw [mem_sphere_iff_norm] at h
  rcases hρ with rfl | rfl <;> linarith

/-- A collar of a circle which goes onto a curve of the interior extends to an annulus around
that curve. -/
theorem exists_extension {D : Set (Set S)} {V : Set S} {R : ℝ} {b : Finset ℂ} {φ : ℂ → S}
    (hφ : IsPieceChart X D V R b φ) {a : ℂ} {r s ρ : ℝ} (hr : 0 < r) (hrs : r < s)
    (hρ : ρ = r ∨ ρ = s) (hC : sphere a ρ ∈ Planar.circles R b)
    (hO : annulus a r s \ sphere a ρ ⊆ Planar.openHoledDisc R b)
    (hKd : annulus a r s ⊆ Planar.holedDisc R b)
    (hcb : Disjoint (φ '' sphere a ρ) (I.boundary S)) :
    ∃ (r' s' : ℝ) (ψ : ℂ → S), 0 < r' ∧ r' ≤ r ∧ s ≤ s' ∧ r' < ρ ∧ ρ < s' ∧
      ContinuousOn ψ (annulus a r' s') ∧ InjOn ψ (annulus a r' s') ∧
      (∀ z, r' < ‖z - a‖ → ‖z - a‖ < s' → I.IsInteriorPoint (ψ z)) ∧
      (∀ z, r' < ‖z - a‖ → ‖z - a‖ < s' → PreservesOrientationAt X.orientation ψ z) ∧
      EqOn ψ φ (annulus a r s) := by
  classical
  have hρ0 : 0 < ρ := by rcases hρ with rfl | rfl <;> linarith
  have hCK : sphere a ρ ⊆ annulus a r s := fun z hz => by
    rw [mem_sphere_iff_norm] at hz
    rcases hρ with h | h <;> constructor <;> linarith
  set K := annulus a r s with hKdef
  have hK : IsCompact K := isCompact_annulus a r s
  have hφK : ContinuousOn φ K := hφ.1.mono hKd
  have hiK := injOn_collar hφ hC hO
  set g : ℂ → ℝ := fun z => |‖z - a‖ - ρ| with hgdef
  have hg : Continuous g := by fun_prop
  have hg0 : ∀ {z}, g z = 0 → z ∈ sphere a ρ := fun h =>
    mem_sphere_iff_norm.2 (sub_eq_zero.1 (abs_eq_zero.1 h))
  -- the circle and a collar of it
  let γ : Circle → S := fun u => φ (a + ρ • (u : ℂ))
  have hγs : ∀ u : Circle, a + ρ • (u : ℂ) ∈ sphere a ρ := fun u => by
    simp [Circle.norm_coe, abs_of_pos hρ0]
  have hdir : ∀ z, z ≠ a → a + ‖z - a‖ • (Jordan.dir (z - a) : ℂ) = z := fun z hz => by
    rw [Complex.real_smul, Jordan.norm_mul_dir (sub_ne_zero.2 hz), add_sub_cancel]
  have hγemb : Topology.IsEmbedding γ := by
    refine (Continuous.isClosedEmbedding ?_ fun u v h => ?_).isEmbedding
    · exact hφK.comp_continuous (by fun_prop) fun u => hCK (hγs u)
    · have := hiK (hCK (hγs u)) (hCK (hγs v)) h
      exact Subtype.ext (smul_right_injective ℂ hρ0.ne' (add_left_cancel this))
  have hγr : range γ = φ '' sphere a ρ := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact mem_image_of_mem φ (hγs u)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Jordan.dir (z - a), congrArg φ ?_⟩
      have hn := mem_sphere_iff_norm.1 hz
      have h := hdir z fun h => by subst h; simp at hn; linarith
      rwa [hn] at h
  set W₀ : Set S := (I.boundary S)ᶜ
  have hW₀ : IsOpen W₀ :=
    (ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).isOpen_compl
  obtain ⟨κ, hκc, hκi, hκo, hκW, hκ0⟩ := exists_interior_collar X hγemb hW₀
    (hγr ▸ hcb.subset_compl_right) disjoint_compl_left
  -- a thin collar of the chart lies in it
  set N := κ '' ((univ : Set Circle) ×ˢ Ioo (-1 : ℝ) 1) with hN
  have hcN : ∀ z ∈ sphere a ρ, φ z ∈ N := fun z hz => by
    obtain ⟨u, hu⟩ : φ z ∈ range γ := hγr ▸ mem_image_of_mem φ hz
    exact ⟨(u, 0), ⟨mem_univ _, by norm_num⟩, (hκ0 u).trans hu⟩
  have hfarN : IsCompact (K ∩ φ ⁻¹' Nᶜ) :=
    hK.of_isClosed_subset (hφK.preimage_isClosed_of_isClosed hK.isClosed hκo.isClosed_compl)
      inter_subset_left
  obtain ⟨ε, hε, hεN⟩ := hfarN.exists_forall_le' hg.continuousOn (a := 0) fun z hz =>
    (abs_nonneg _).lt_of_ne fun h => hz.2 (hcN z (hg0 h.symm))
  -- on one side
  set A := φ '' {z ∈ K | 0 < g z ∧ g z < ε} with hAdef
  have hAc : IsPreconnected A := by
    have hnorm : ∀ z ∈ {z ∈ K | 0 < g z ∧ g z < ε}, z ≠ a := fun z hz h => by
      have := hz.1.1
      simp [h] at this
      linarith
    refine IsPreconnected.image ?_ φ (hφK.mono fun z hz => hz.1)
    obtain ⟨J, hJ, hJeq⟩ : ∃ J : Set ℝ, IsPreconnected J ∧
        ∀ x, x ∈ J ↔ r ≤ x ∧ x ≤ s ∧ 0 < |x - ρ| ∧ |x - ρ| < ε := by
      refine ⟨{x | r ≤ x ∧ x ≤ s ∧ 0 < |x - ρ| ∧ |x - ρ| < ε}, Set.OrdConnected.isPreconnected ?_,
        fun x => Iff.rfl⟩
      refine ⟨fun x hx y hy w hw => ?_⟩
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
      obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
      refine ⟨hx1.trans hw.1, hw.2.trans hy2, abs_pos.2 fun h => ?_, abs_lt.2 ⟨?_, ?_⟩⟩
      · rcases hρ with h' | h'
        · exact hx3.ne' (abs_eq_zero.2 (by linarith [hw.1]))
        · exact hy3.ne' (abs_eq_zero.2 (by linarith [hw.2]))
      · linarith [(abs_lt.1 hx4).1, hw.1]
      · linarith [(abs_lt.1 hy4).2, hw.2]
    have : {z ∈ K | 0 < g z ∧ g z < ε} =
        (fun p : Circle × ℝ => a + p.2 • (p.1 : ℂ)) '' univ ×ˢ J := by
      ext z
      constructor
      · intro hz
        exact ⟨(Jordan.dir (z - a), ‖z - a‖),
          ⟨mem_univ _, (hJeq _).2 ⟨hz.1.1, hz.1.2, hz.2⟩⟩, hdir z (hnorm z hz)⟩
      · rintro ⟨p, ⟨-, hp⟩, rfl⟩
        obtain ⟨hp1, hp2, hp3⟩ := (hJeq _).1 hp
        have : ‖a + p.2 • (p.1 : ℂ) - a‖ = p.2 := by
          simp [Circle.norm_coe, abs_of_pos (hr.trans_le hp1)]
        refine ⟨⟨this.symm ▸ hp1, this.symm ▸ hp2⟩, ?_⟩
        simpa only [hgdef, this] using hp3
    rw [this]
    exact (isPreconnected_univ.prod hJ).image _
      (by fun_prop : Continuous fun p : Circle × ℝ => a + p.2 • (p.1 : ℂ)).continuousOn
  have hhalf : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      IsOpen (κ '' {p | σ * p.2 ∈ Ioo (0 : ℝ) 1}) := by
    intro σ hσ
    have hsub : ∀ p : Circle × ℝ, σ * p.2 ∈ Icc (-1 : ℝ) 1 →
        p ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
      ⟨mem_univ _, by rcases hσ with rfl | rfl <;> constructor <;> linarith [hp.1, hp.2]⟩
    have : κ '' {p | σ * p.2 ∈ Ioo (0 : ℝ) 1} =
        N \ κ '' ((univ : Set Circle) ×ˢ Icc (-1) 1 ∩ {p | σ * p.2 ≤ 0}) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨⟨p, ⟨mem_univ _, ?_⟩, rfl⟩, ?_⟩
        · rcases hσ with rfl | rfl <;> constructor <;> linarith [hp.1, hp.2]
        · rintro ⟨q, ⟨hq, hq'⟩, e⟩
          obtain rfl := hκi hq (hsub p ⟨by linarith [hp.1], hp.2.le⟩) e
          exact absurd hp.1 (not_lt.2 hq')
      · rintro ⟨⟨p, hp, rfl⟩, hx⟩
        refine ⟨p, ⟨lt_of_not_ge fun h => hx ⟨p, ⟨⟨mem_univ _, hp.2.1.le, hp.2.2.le⟩, h⟩, rfl⟩,
          ?_⟩, rfl⟩
        rcases hσ with rfl | rfl <;> linarith [hp.2.1, hp.2.2]
    rw [this]
    refine hκo.sdiff ((IsCompact.image_of_continuousOn ?_
      (hκc.mono inter_subset_left)).isClosed)
    exact (isCompact_univ.prod isCompact_Icc).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨σ, hσ, hAσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      A ⊆ κ '' {p | σ * p.2 ∈ Ioo (0 : ℝ) 1} := by
    have hdis : Disjoint (κ '' {p | (1 : ℝ) * p.2 ∈ Ioo (0 : ℝ) 1})
        (κ '' {p | (-1 : ℝ) * p.2 ∈ Ioo (0 : ℝ) 1}) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      obtain rfl := hκi ⟨mem_univ _, by linarith [hq.2], by linarith [hq.1]⟩
        ⟨mem_univ _, by linarith [hp.1], by linarith [hp.2]⟩ e
      linarith [hp.1, hq.1]
    have hcov : A ⊆ κ '' {p | (1 : ℝ) * p.2 ∈ Ioo (0 : ℝ) 1} ∪
        κ '' {p | (-1 : ℝ) * p.2 ∈ Ioo (0 : ℝ) 1} := by
      rintro _ ⟨z, ⟨hzK, hz0, hzε⟩, rfl⟩
      obtain ⟨p, hp, hpz⟩ : φ z ∈ N := by_contra fun h => (hεN z ⟨hzK, h⟩).not_gt hzε
      rcases lt_trichotomy p.2 0 with h | h | h
      · exact Or.inr ⟨p, ⟨by linarith, by linarith [hp.2.1]⟩, hpz⟩
      · obtain ⟨w, hw, e⟩ : φ z ∈ φ '' sphere a ρ := by
          rw [← hγr, ← hpz, show p = (p.1, 0) from Prod.ext rfl h, hκ0]
          exact mem_range_self _
        have hzw := hiK (hCK hw) hzK e
        simp only [hgdef, ← hzw, mem_sphere_iff_norm.1 hw, sub_self, abs_zero] at hz0
        exact absurd hz0 (lt_irrefl _)
      · exact Or.inl ⟨p, ⟨by linarith, by linarith [hp.2.2]⟩, hpz⟩
    rcases hAc.subset_or_subset (hhalf 1 (Or.inl rfl)) (hhalf (-1) (Or.inr rfl)) hdis hcov
      with h | h
    exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  -- a width off the rest of the chart
  set F := φ '' (K ∩ {z | ε ≤ g z}) with hFdef
  have hF : IsCompact F := (hK.inter_right (isClosed_le continuous_const hg)).image_of_continuousOn
    (hφK.mono inter_subset_left)
  have hfarF : IsCompact ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 ∩ κ ⁻¹' F) :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (hκc.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) hF.isClosed)
      inter_subset_left
  obtain ⟨η, hη, hηF⟩ := hfarF.exists_forall_le' (f := fun p : Circle × ℝ => |p.2|)
    (by fun_prop) (a := 0) fun p hp => by
      refine (abs_nonneg _).lt_of_ne fun h => ?_
      obtain ⟨w, ⟨hwK, hwε⟩, hw⟩ := hp.2
      obtain ⟨z, hz, e⟩ : κ p ∈ φ '' sphere a ρ := by
        rw [← hγr, show p = (p.1, 0) from Prod.ext rfl (abs_eq_zero.1 h.symm), hκ0]
        exact mem_range_self _
      obtain rfl := hiK (hCK hz) hwK (e.trans hw.symm)
      simp only [mem_ofPred_eq, hgdef, mem_sphere_iff_norm.1 hz, sub_self, abs_zero] at hwε
      linarith
  set δ := min (η / 2) (min (ρ / 2) (1 / 2)) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδρ : δ < ρ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ1 : δ < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  -- the other side
  obtain ⟨r', s', e₁, e₂, hr', hr'r, hss', hr'ρ, hρs', hunion, hinter, hgδ, hgi⟩ :
      ∃ r' s' e₁ e₂ : ℝ, 0 < r' ∧ r' ≤ r ∧ s ≤ s' ∧ r' < ρ ∧ ρ < s' ∧
        annulus a r' s' ⊆ K ∪ annulus a e₁ e₂ ∧
        (∀ z ∈ annulus a e₁ e₂, z ∈ K → z ∈ sphere a ρ) ∧
        (∀ z ∈ annulus a e₁ e₂, g z ≤ δ ∧ z ≠ a) ∧
        ∀ z ∈ annulus a e₁ e₂, ∀ w ∈ annulus a e₁ e₂, g z = g w → ‖z - a‖ = ‖w - a‖ := by
    rcases hρ with rfl | rfl
    · refine ⟨ρ - δ, s, ρ - δ, ρ, by linarith, by linarith, le_rfl, by linarith, hrs,
        fun z hz => ?_, fun z hz hzK => mem_sphere_iff_norm.2 (le_antisymm hz.2 hzK.1),
        fun z hz => ⟨?_, fun h => ?_⟩, fun z hz w hw h => ?_⟩
      · rcases le_total ρ ‖z - a‖ with h | h
        exacts [Or.inl ⟨h, hz.2⟩, Or.inr ⟨hz.1, h⟩]
      · simp only [hgdef]
        rw [abs_le]
        constructor <;> linarith [hz.1, hz.2]
      · have := hz.1
        simp [h] at this
        linarith
      · simp only [hgdef, abs_of_nonpos (sub_nonpos.2 hz.2),
          abs_of_nonpos (sub_nonpos.2 hw.2)] at h
        linarith
    · refine ⟨r, ρ + δ, ρ, ρ + δ, hr, le_rfl, by linarith, hrs, by linarith,
        fun z hz => ?_, fun z hz hzK => mem_sphere_iff_norm.2 (le_antisymm hzK.2 hz.1),
        fun z hz => ⟨?_, fun h => ?_⟩, fun z hz w hw h => ?_⟩
      · rcases le_total ‖z - a‖ ρ with h | h
        exacts [Or.inl ⟨hz.1, h⟩, Or.inr ⟨h, hz.2⟩]
      · simp only [hgdef]
        rw [abs_le]
        constructor <;> linarith [hz.1, hz.2]
      · have := hz.1
        simp [h] at this
        linarith
      · simp only [hgdef, abs_of_nonneg (sub_nonneg.2 hz.1),
          abs_of_nonneg (sub_nonneg.2 hw.1)] at h
        linarith
  set T := annulus a e₁ e₂ with hTdef
  let q : ℂ → Circle × ℝ := fun z => (Jordan.dir (z - a), -σ * g z)
  have habs : ∀ z, |(q z).2| = g z := fun z => by
    rcases hσ with rfl | rfl <;> simp [q, hgdef]
  have hqmem : ∀ z ∈ T, q z ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨mem_univ _, abs_le.1 ((habs z).trans_le ((hgδ z hz).1.trans hδ1.le))⟩
  let ψ : ℂ → S := K.piecewise φ (κ ∘ q)
  have hψT : ∀ z ∈ T, ψ z = κ (q z) := by
    intro z hz
    by_cases hzK : z ∈ K
    · have hzC := hinter z hz hzK
      have hzn := mem_sphere_iff_norm.1 hzC
      rw [show ψ z = φ z from piecewise_eq_of_mem _ _ _ hzK,
        show q z = (Jordan.dir (z - a), 0) by simp [q, hgdef, hzn], hκ0]
      show φ z = φ (a + ρ • (Jordan.dir (z - a) : ℂ))
      have h := hdir z (hgδ z hz).2
      rw [hzn] at h
      rw [h]
    · exact piecewise_eq_of_notMem _ _ _ hzK
  have hψK : EqOn ψ φ K := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hψc : ContinuousOn ψ (annulus a r' s') := by
    refine ContinuousOn.mono ?_ hunion
    refine ContinuousOn.union_of_isClosed (hφK.congr hψK) ?_ hK.isClosed
      (isCompact_annulus a e₁ e₂).isClosed
    refine (hκc.comp ?_ hqmem).congr hψT
    refine ContinuousOn.prodMk (Jordan.continuousOn_dir.comp (by fun_prop) fun z hz => ?_)
      (by fun_prop)
    simpa [sub_eq_zero] using (hgδ z hz).2
  have hmix : ∀ z ∈ K, ∀ w ∈ T, φ z = κ (q w) → z = w := by
    intro z hz w hw h
    rcases eq_or_ne (g w) 0 with h0 | h0
    · have hwK : w ∈ K := hCK (hg0 h0)
      exact hiK hz hwK (h.trans ((hψT w hw).symm.trans (hψK hwK)))
    · exfalso
      have hw0 : 0 < g w := (abs_nonneg _).lt_of_ne h0.symm
      rcases eq_or_ne (g z) 0 with hz0 | hz0
      · obtain ⟨u, hu⟩ : φ z ∈ range γ := hγr ▸ mem_image_of_mem φ (hg0 hz0)
        rw [← hu, ← hκ0] at h
        have := hκi ⟨mem_univ _, by norm_num⟩ (hqmem w hw) h
        rw [← habs, ← this] at hw0
        simp at hw0
      have hzp : 0 < g z := (abs_nonneg _).lt_of_ne hz0.symm
      rcases lt_or_ge (g z) ε with hzε | hzε
      · obtain ⟨p, hp, hpz⟩ := hAσ ⟨z, ⟨hz, hzp, hzε⟩, rfl⟩
        have := hκi ⟨mem_univ _, by rcases hσ with rfl | rfl <;>
          constructor <;> linarith [hp.1, hp.2]⟩ (hqmem w hw) (hpz.trans h)
        rw [this] at hp
        have hs : σ * (q w).2 = -g w := by rcases hσ with rfl | rfl <;> simp [q]
        linarith [hp.1]
      · have := hηF (q w) ⟨hqmem w hw, z, ⟨hz, hzε⟩, h⟩
        linarith [habs w, (hgδ w hw).1]
  have hψi : InjOn ψ (annulus a r' s') := by
    intro z hz w hw h
    rcases hunion hz with hz' | hz' <;> rcases hunion hw with hw' | hw'
    · exact hiK hz' hw' (by rwa [hψK hz', hψK hw'] at h)
    · exact hmix z hz' w hw' (by rwa [hψK hz', hψT w hw'] at h)
    · exact (hmix w hw' z hz' (by rw [hψT z hz', hψK hw'] at h; exact h.symm)).symm
    · rw [hψT z hz', hψT w hw'] at h
      have h' := hκi (hqmem z hz') (hqmem w hw') h
      have hn := hgi z hz' w hw' (by rw [← habs z, ← habs w, h'])
      have hd : Jordan.dir (z - a) = Jordan.dir (w - a) := congrArg Prod.fst h'
      rw [← hdir z (hgδ z hz').2, ← hdir w (hgδ w hw').2, hn, hd]
  have hint : ∀ z, r' < ‖z - a‖ → ‖z - a‖ < s' → I.IsInteriorPoint (ψ z) := by
    intro z h1 h2
    refine isInteriorPoint_of_notMem_boundary ?_
    rcases hunion ⟨h1.le, h2.le⟩ with h | h
    · rw [hψK h]
      by_cases hzC : z ∈ sphere a ρ
      · exact disjoint_left.1 hcb (mem_image_of_mem φ hzC)
      · exact (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem φ (hO ⟨h, hzC⟩)))).1
    · rw [hψT z h]
      exact hκW (mem_image_of_mem κ (hqmem z h))
  refine ⟨r', s', ψ, hr', hr'r, hss', hr'ρ, hρs', hψc, hψi, hint, fun z h1 h2 => ?_, hψK⟩
  -- orientation is that of the chart
  have hOA : {z : ℂ | r' < ‖z - a‖ ∧ ‖z - a‖ < s'} ⊆ annulus a r' s' := fun z hz =>
    ⟨hz.1.le, hz.2.le⟩
  obtain ⟨p, hp⟩ : ∃ p, r < ‖p - a‖ ∧ ‖p - a‖ < s := ⟨a + ((r + s) / 2 : ℝ), by
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith⟩
  refine preservesOrientationAt_of_isPreconnected X.finrank_eq_two (isOpen_openAnnulus a r' s')
    (hψc.mono hOA) (hψi.mono hOA) (isPreconnected_openAnnulus a hr'.le) subset_rfl
    (show p ∈ {z : ℂ | r' < ‖z - a‖ ∧ ‖z - a‖ < s'} from ⟨by linarith, by linarith⟩) ?_ ⟨h1, h2⟩
  refine (hφ.2.2.2.1 p (hO ⟨⟨hp.1.le, hp.2.le⟩, notMem_sphere_end hρ hp.1 hp.2⟩)).congr ?_
  filter_upwards [(isOpen_openAnnulus a r s).mem_nhds hp] with w hw
  exact (hψK ⟨hw.1.le, hw.2.le⟩).symm

/-- Two circles of a round band cobound an annulus in the surface. -/
theorem coboundAnnulus_of_injOn {φ : ℂ → S} {a : ℂ} {r s : ℝ} (hr : 0 < r) (hrs : r < s)
    (hc : ContinuousOn φ (annulus a r s)) (hi : InjOn φ (annulus a r s)) :
    CoboundAnnulus (φ '' sphere a s) (φ '' sphere a r) := by
  have hsub : ∀ p, band a r s p ∈ annulus a r s := fun p =>
    (Twist.range_band a hr hrs).subset (mem_range_self p)
  have hside : ∀ (t : unitInterval) (ρ : ℝ), s - (s - r) * t = ρ →
      band a r s '' {p | p.2 = t} = sphere a ρ := by
    intro t ρ hρ
    ext z
    constructor
    · rintro ⟨p, rfl, rfl⟩
      rw [mem_sphere_iff_norm, Twist.norm_band_sub a hr hrs, hρ]
    · intro hz
      rw [mem_sphere_iff_norm] at hz
      obtain ⟨p, hp⟩ : z ∈ range (band a r s) := by
        rw [Twist.range_band a hr hrs]
        constructor <;> nlinarith [t.2.1, t.2.2]
      refine ⟨p, Subtype.ext ?_, hp⟩
      have h := Twist.norm_band_sub a hr hrs p
      rw [hp, hz, ← hρ] at h
      exact mul_left_cancel₀ (sub_ne_zero.2 hrs.ne') (by linarith)
  refine ⟨φ ∘ band a r s, ((hc.comp_continuous (Twist.contMDiff_band a r s).continuous hsub
    ).isClosedEmbedding fun p q h => Twist.injective_band a hr hrs (hi (hsub p) (hsub q) h)
    ).isEmbedding, ?_, ?_⟩
  · rw [image_comp, hside 0 s (by norm_num)]
  · rw [image_comp, hside 1 r (by norm_num)]

/-- Off the annulus of its profile a full turn is the identity. -/
theorem turn_eq_self {a : ℂ} {θ r s : ℝ} (hrs : r < s) (hθ : Circle.exp θ = 1) {z : ℂ}
    (hz : ‖z - a‖ ≤ r ∨ s ≤ ‖z - a‖) : Planar.turn a θ r s z = z := by
  rcases hz with h | h
  · rw [← rotate_profile]
    exact rotate_eq_self (by rwa [Planar.profile_eq_one hrs h, mul_one])
  · exact Planar.turn_of_ge hrs h

/-- Full turns of a collar inside a holed disc keep the holed disc. -/
theorem turn_mem_holedDisc {R : ℝ} {b : Finset ℂ} {a : ℂ} {θ r s : ℝ} (hrs : r < s)
    (hθ : Circle.exp θ = 1) (hK : annulus a r s ⊆ Planar.holedDisc R b) {z : ℂ}
    (hz : z ∈ Planar.holedDisc R b) : Planar.turn a θ r s z ∈ Planar.holedDisc R b := by
  by_cases hzK : z ∈ annulus a r s
  · rw [← rotate_profile]
    exact hK (rotate_mem_annulus _ hzK)
  · rwa [turn_eq_self hrs hθ]
    by_contra h
    push Not at h
    exact hzK ⟨h.1.le, h.2.le⟩

/-- **The turn in a collar of a piece chart.**  Let an annulus of a holed disc have one end on a
circle and the rest in the open disc.  The turn of this collar by a whole turn, read through a
chart of a piece, is a left-handed Dehn twist about the curve under that circle, or about a
parallel of the boundary circle under it. -/
theorem exists_collarTwist {D : Set (Set S)} {V : Set S} {R : ℝ} {b : Finset ℂ} {φ : ℂ → S}
    (hφ : IsPieceChart X D V R b φ) {a : ℂ} {r s ρ : ℝ} (hr : 0 < r) (hrs : r < s)
    (hρ : ρ = r ∨ ρ = s) (hC : sphere a ρ ∈ Planar.circles R b)
    (hO : annulus a r s \ sphere a ρ ⊆ Planar.openHoledDisc R b)
    (hc : Disjoint (φ '' sphere a ρ) (I.boundary S) ∨ IsBoundaryCircle I (φ '' sphere a ρ)) :
    ∃ t : homeoGroup X.orientation (∅ : Set S),
      (∀ z ∈ Planar.holedDisc R b, (t : S ≃ₜ S) (φ z) =
        φ (Planar.turn a (-2 * Real.pi) r s z)) ∧
      (∀ z ∈ Planar.holedDisc R b, ((t⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) (φ z) =
        φ (Planar.turn a (2 * Real.pi) r s z)) ∧
      (∀ x, x ∉ φ '' (annulus a r s \ sphere a ρ) → (t : S ≃ₜ S) x = x) ∧
      ∃ c, IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧
        ((c = φ '' sphere a ρ ∧ Disjoint c (I.boundary S)) ∨
          IsBoundaryCircle I (φ '' sphere a ρ) ∧ CoboundAnnulus c (φ '' sphere a ρ)) := by
  set K := annulus a r s with hKdef
  have hKd : K ⊆ Planar.holedDisc R b := fun z hz => by
    have hclo : z ∈ closure {z : ℂ | r < ‖z - a‖ ∧ ‖z - a‖ < s} := by
      have hne : z - a ≠ 0 := norm_pos_iff.1 (hr.trans_le hz.1)
      let w : ℝ → ℂ := fun x => a + x • (Jordan.dir (z - a) : ℂ)
      have hw : MapsTo w (Ioo r s) {z : ℂ | r < ‖z - a‖ ∧ ‖z - a‖ < s} := fun x hx => by
        have : ‖w x - a‖ = x := by
          simp [w, Circle.norm_coe, abs_of_pos (hr.trans hx.1)]
        exact ⟨this.symm ▸ hx.1, this.symm ▸ hx.2⟩
      have h := hw.closure (show Continuous w by fun_prop) (x := ‖z - a‖)
        (by rw [closure_Ioo hrs.ne]; exact hz)
      simpa [w, Jordan.norm_mul_dir hne] using h
    refine (?_ : IsClosed (Planar.holedDisc R b)).closure_subset_iff.2 (fun w hw => ?_) hclo
    · exact isClosed_closedBall.sdiff (isOpen_biUnion fun _ _ => isOpen_ball)
    · exact openHoledDisc_subset R b (hO ⟨⟨hw.1.le, hw.2.le⟩, notMem_sphere_end hρ hw.1 hw.2⟩)
  set f : ℝ → ℝ := fun x => -2 * Real.pi * Planar.profile r s x with hf
  have hfc : Continuous f := continuous_const.mul (Planar.continuous_profile _ _)
  have hfr : ∀ x ≤ r, f x = -2 * Real.pi := fun x hx => by
    simp only [hf, Planar.profile_eq_one hrs hx, mul_one]
  have hfs : ∀ x, s ≤ x → f x = 0 := fun x hx => by
    simp only [hf, Planar.profile_eq_zero hrs hx, mul_zero]
  have hexp : Circle.exp (-2 * Real.pi) = 1 := by
    rw [show -2 * Real.pi = -(2 * Real.pi) by ring, Circle.exp_neg, Circle.exp_two_pi, inv_one]
  -- the twist on an annulus containing the collar
  obtain ⟨r', s', ψ, c, hr', hr'r, hss', hψc, hψi, heq, ⟨t, ht, hval, hid⟩, hcase⟩ :
      ∃ (r' s' : ℝ) (ψ : ℂ → S) (c : Set S), 0 < r' ∧ r' ≤ r ∧ s ≤ s' ∧
        ContinuousOn ψ (annulus a r' s') ∧ InjOn ψ (annulus a r' s') ∧ EqOn ψ φ K ∧
        (∃ t : homeoGroup X.orientation (∅ : Set S),
          IsLeftDehnTwist X.orientation c (HomeoMod.mk t) ∧
          (∀ z ∈ annulus a r' s', (t : S ≃ₜ S) (ψ z) = ψ (rotate a f z)) ∧
          ∀ x, x ∉ ψ '' annulus a r' s' → (t : S ≃ₜ S) x = x) ∧
        ((c = φ '' sphere a ρ ∧ Disjoint c (I.boundary S)) ∨
          IsBoundaryCircle I (φ '' sphere a ρ) ∧ CoboundAnnulus c (φ '' sphere a ρ)) := by
    rcases hc with hb | hb
    · obtain ⟨r', s', ψ, hr', hr'r, hss', hr'ρ, hρs', hψc, hψi, hint, hor, heq⟩ :=
        exists_extension hφ hr hrs hρ hC hO hKd hb
      have he : ψ '' sphere a ρ = φ '' sphere a ρ := image_congr fun z hz => heq (by
        rw [mem_sphere_iff_norm] at hz
        rcases hρ with h | h <;> constructor <;> linarith)
      exact ⟨r', s', ψ, _, hr', hr'r, hss', hψc, hψi, heq,
        exists_isLeftDehnTwist_carry X a hr' hr'ρ hρs' hψc hψi hint hor hfc (hfr r' hr'r)
          (hfs s' hss'), Or.inl ⟨he, he.symm ▸ hb⟩⟩
    · have hiK := injOn_collar hφ hC hO
      have hin : ∀ z, r < ‖z - a‖ → ‖z - a‖ < s → z ∈ Planar.openHoledDisc R b := fun z h1 h2 =>
        hO ⟨⟨h1.le, h2.le⟩, notMem_sphere_end hρ h1 h2⟩
      set m := (r + s) / 2 with hm
      refine ⟨r, s, φ, φ '' sphere a m, hr, le_rfl, le_rfl, hφ.1.mono hKd, hiK, fun z _ => rfl,
        exists_isLeftDehnTwist_carry X a hr (by linarith) (by linarith) (hφ.1.mono hKd) hiK
          (fun z h1 h2 => isInteriorPoint_of_notMem_boundary (mem_region.1
            (subset_region hφ.2.2.1 (mem_image_of_mem φ (hin z h1 h2)))).1)
          (fun z h1 h2 => hφ.2.2.2.1 z (hin z h1 h2)) hfc (hfr r le_rfl) (hfs s le_rfl),
        Or.inr ⟨hb, ?_⟩⟩
      rcases hρ with rfl | rfl
      · have hsub : annulus a ρ m ⊆ K := fun z hz => ⟨hz.1, by linarith [hz.2]⟩
        exact coboundAnnulus_of_injOn hr (by linarith) ((hφ.1.mono hKd).mono hsub) (hiK.mono hsub)
      · have hsub : annulus a m ρ ⊆ K := fun z hz => ⟨by linarith [hz.1], hz.2⟩
        exact (coboundAnnulus_of_injOn (by linarith) (by linarith)
          ((hφ.1.mono hKd).mono hsub) (hiK.mono hsub)).symm
  have hfix : ∀ x, x ∉ φ '' (K \ sphere a ρ) → (t : S ≃ₜ S) x = x := by
    intro x hx
    by_cases hxψ : x ∈ ψ '' annulus a r' s'
    · obtain ⟨w, hw, rfl⟩ := hxψ
      rw [hval w hw, rotate_eq_self]
      by_cases hwK : w ∈ K
      · have hwC : w ∈ sphere a ρ := by_contra fun h => hx ⟨w, ⟨hwK, h⟩, (heq hwK).symm⟩
        rw [mem_sphere_iff_norm.1 hwC]
        rcases hρ with h | h
        · rw [hfr _ h.le, hexp]
        · rw [hfs _ h.ge, Circle.exp_zero]
      · rcases le_or_gt ‖w - a‖ r with h | h
        · rw [hfr _ h, hexp]
        · rw [hfs _ (le_of_not_ge fun h' => hwK ⟨h.le, h'⟩), Circle.exp_zero]
    · exact hid x hxψ
  have hfor : ∀ z ∈ Planar.holedDisc R b,
      (t : S ≃ₜ S) (φ z) = φ (Planar.turn a (-2 * Real.pi) r s z) := by
    intro z hz
    by_cases hzK : z ∈ K
    · rw [← heq hzK, hval z ⟨hr'r.trans hzK.1, hzK.2.trans hss'⟩,
        ← rotate_profile, heq (rotate_mem_annulus _ hzK)]
    · rw [turn_eq_self hrs hexp, hfix]
      · rintro ⟨w, hw, e⟩
        by_cases hzO : z ∈ Planar.openHoledDisc R b
        · exact hzK (hφ.2.1 (hO hw) hzO e ▸ hw.1)
        · obtain ⟨C, hC', hzC⟩ := exists_circle_of_notMem_openHoledDisc hz hzO
          exact apply_notMem_of_mem_circle hφ hC' hzC ⟨w, hO hw, e⟩
      · by_contra h
        push Not at h
        exact hzK ⟨h.1.le, h.2.le⟩
  refine ⟨t, hfor, fun z hz => ?_, hfix, c, ht, hcase⟩
  show (t : S ≃ₜ S).symm (φ z) = _
  rw [Homeomorph.symm_apply_eq,
    hfor _ (turn_mem_holedDisc hrs Circle.exp_two_pi hKd hz), ← rotate_profile, ← rotate_profile,
    rotate_rotate, rotate_eq_self]
  simp [Pi.add_apply]

/-- **The turns of a collar keep the component** of every standard marking which has the curve
under the circle of the collar. -/
theorem exists_mem_joinGroup_collarTwist {D : Set (Set S)} {V : Set S} {R : ℝ} {b : Finset ℂ}
    {φ : ℂ → S} (hφ : IsPieceChart X D V R b φ) {a : ℂ} {r s ρ : ℝ} (hr : 0 < r) (hrs : r < s)
    (hρ : ρ = r ∨ ρ = s) (hC : sphere a ρ ∈ Planar.circles R b)
    (hO : annulus a r s \ sphere a ρ ⊆ Planar.openHoledDisc R b) {M : Marking X}
    (hM : M.IsStandard)
    (hc : φ '' sphere a ρ ∈ M.curves ∨ IsBoundaryCircle I (φ '' sphere a ρ)) :
    ∃ t ∈ joinGroup hM,
      (∀ z ∈ Planar.holedDisc R b, (t : S ≃ₜ S) (φ z) =
        φ (Planar.turn a (-2 * Real.pi) r s z)) ∧
      (∀ z ∈ Planar.holedDisc R b, ((t⁻¹ : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) (φ z) =
        φ (Planar.turn a (2 * Real.pi) r s z)) ∧
      ∀ x, x ∉ φ '' (annulus a r s \ sphere a ρ) → (t : S ≃ₜ S) x = x := by
  obtain ⟨t, h1, h2, h3, c, ht, hcase⟩ := exists_collarTwist hφ hr hrs hρ hC hO
    (hc.imp_left (M.disjoint_boundary _))
  refine ⟨t, mem_joinGroup_of_isLeftDehnTwist hM (hcase.elim ?_ fun h => .inr ⟨_, h⟩) ht, h1, h2, h3⟩
  rintro ⟨rfl, hdis⟩
  refine Or.inl (hc.resolve_right fun ⟨x, hx, he⟩ => ?_)
  exact disjoint_right.1 hdis hx (he ▸ mem_connectedComponentIn hx)

end BordismPresentation.Markings
