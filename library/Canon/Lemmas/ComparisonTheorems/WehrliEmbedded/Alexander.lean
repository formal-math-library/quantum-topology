/-
The Alexander trick in the solid cylinder.
-/
import Canon.BarNatan.CylinderCobordism
import Canon.Lemmas.Topology.AlexanderTrick

/-!
# The Alexander trick in the solid cylinder

A homeomorphism of the solid cylinder over the closed unit disc that fixes each point of the
boundary is the end of a continuous family of such homeomorphisms, which starts at the identity.
So one homeomorphism is enough to show that two subsets of the cylinder are isotopic relative to
the boundary.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_family_of_bijOn`: the family.
-/

open Set Metric BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- The solid cylinder is compact. -/
theorem isCompact_solidCylinder : IsCompact solidCylinder :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- The closed unit ball of `ℂ × ℝ`, for the maximum norm, is mapped onto the solid cylinder by
halving the distance of the last coordinate from `-1`. -/
theorem mem_solidCylinder_iff_norm_le {p : ℂ × ℝ} :
    p ∈ solidCylinder ↔ ‖((p.1, 2 * p.2 - 1) : ℂ × ℝ)‖ ≤ 1 := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, solidCylinder, mem_prod,
    mem_closedBall_zero_iff, mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by dsimp only; linarith, by dsimp only; linarith⟩
  · rintro ⟨h1, h2, h3⟩
    dsimp only at h2 h3
    exact ⟨h1, by linarith, by linarith⟩

/-- **The Alexander trick in the solid cylinder.**  A continuous bijection `h` of the solid cylinder
onto itself that fixes each point of the side wall, of the bottom disc and of the top disc is joined
to the identity by a continuous family of such bijections. -/
theorem exists_family_of_bijOn {h : ℂ × ℝ → ℂ × ℝ} (hc : ContinuousOn h solidCylinder)
    (hb : BijOn h solidCylinder solidCylinder)
    (hfix : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → h p = p) :
    ∃ H : ℝ → ℂ × ℝ → ℂ × ℝ,
      ContinuousOn (fun x : ℝ × ℂ × ℝ => H x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ solidCylinder) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, BijOn (H s) solidCylinder solidCylinder ∧
        ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → H s p = p) ∧
      (∀ p ∈ solidCylinder, H 0 p = p) ∧ ∀ p ∈ solidCylinder, H 1 p = h p := by
  -- the cylinder as a ball
  let a : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, 2 * p.2 - 1)
  let b : ℂ × ℝ → ℂ × ℝ := fun p => (p.1, (p.2 + 1) / 2)
  have ac : Continuous a := by fun_prop
  have bc : Continuous b := by fun_prop
  have ab : ∀ p, a (b p) = p := fun p => Prod.ext rfl (by
    show 2 * ((p.2 + 1) / 2) - 1 = p.2
    ring)
  have ba : ∀ p, b (a p) = p := fun p => Prod.ext rfl (by
    show (2 * p.2 - 1 + 1) / 2 = p.2
    ring)
  have ha : ∀ p, p ∈ solidCylinder ↔ a p ∈ closedBall (0 : ℂ × ℝ) 1 := fun p =>
    mem_solidCylinder_iff_norm_le.trans mem_closedBall_zero_iff.symm
  have hb' : ∀ p, p ∈ closedBall (0 : ℂ × ℝ) 1 ↔ b p ∈ solidCylinder := fun p => by rw [ha, ab]
  have hbd : ∀ p ∈ solidCylinder, ‖a p‖ = 1 → ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 := fun p hp h1 => by
    rw [Prod.norm_def] at h1
    rcases max_choice ‖(a p).1‖ ‖(a p).2‖ with h2 | h2
    · exact Or.inl (h2.symm.trans h1)
    · have h3 : |2 * p.2 - 1| = 1 := h2.symm.trans h1
      rcases (abs_eq zero_le_one).1 h3 with h3 | h3
      · exact Or.inr (Or.inr (by linarith))
      · exact Or.inr (Or.inl (by linarith))
  have hbd' : ∀ p ∈ solidCylinder, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → ‖a p‖ = 1 := fun p hp h1 => by
    refine le_antisymm (mem_closedBall_zero_iff.1 ((ha p).1 hp)) ?_
    rw [Prod.norm_def]
    rcases h1 with h1 | h1 | h1
    · exact le_max_of_le_left h1.ge
    · refine le_max_of_le_right (le_of_eq ?_)
      show 1 = |2 * p.2 - 1|
      rw [h1]; norm_num
    · refine le_max_of_le_right (le_of_eq ?_)
      show 1 = |2 * p.2 - 1|
      rw [h1]; norm_num
  -- the homeomorphism of the ball
  let k : closedBall (0 : ℂ × ℝ) 1 → closedBall (0 : ℂ × ℝ) 1 := fun x =>
    ⟨a (h (b x)), (ha _).1 (hb.mapsTo ((hb' x).1 x.2))⟩
  have kc : Continuous k := by
    refine Continuous.subtype_mk (ac.comp ?_) _
    exact hc.comp_continuous (bc.comp continuous_subtype_val) fun x => (hb' x).1 x.2
  have kb : Function.Bijective k := by
    constructor
    · intro x y hxy
      have h1 : h (b x) = h (b y) := by
        rw [← ba (h (b x)), ← ba (h (b y))]
        exact congrArg b (congrArg Subtype.val hxy)
      have h2 := hb.injOn ((hb' x).1 x.2) ((hb' y).1 y.2) h1
      exact Subtype.ext (by rw [← ab x, ← ab y, h2])
    · intro y
      obtain ⟨x, hx, hxy⟩ := hb.surjOn ((hb' y).1 y.2)
      refine ⟨⟨a x, (ha x).1 hx⟩, Subtype.ext ?_⟩
      show a (h (b (a x))) = y
      rw [ba, hxy, ab]
  have : CompactSpace (closedBall (0 : ℂ × ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let K : closedBall (0 : ℂ × ℝ) 1 ≃ₜ closedBall (0 : ℂ × ℝ) 1 :=
    kc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k kb)
  obtain ⟨F, F0, F1, Fh, Ff⟩ := K.exists_isotopy_of_forall_norm_eq_one fun x hx =>
    Subtype.ext (by
      have h1 : b x ∈ solidCylinder := (hb' x).1 x.2
      show a (h (b x)) = x
      rw [hfix _ h1 (hbd _ h1 (by rwa [ab])), ab])
  -- the family of the cylinder
  let pr : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one s
  classical
  let H : ℝ → ℂ × ℝ → ℂ × ℝ := fun s p =>
    if hp : p ∈ solidCylinder then b (F (pr s, ⟨a p, (ha p).1 hp⟩)) else p
  have Heq : ∀ s p (hp : p ∈ solidCylinder), H s p = b (F (pr s, ⟨a p, (ha p).1 hp⟩)) :=
    fun s p hp => dif_pos hp
  refine ⟨H, ?_, fun s _ => ⟨⟨fun p hp => ?_, fun p hp q hq hpq => ?_, fun q hq => ?_⟩,
    fun p hp h1 => ?_⟩, fun p hp => ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Icc (0 : ℝ) 1 ×ˢ solidCylinder).domRestrict (fun x : ℝ × ℂ × ℝ => H x.1 x.2) =
        fun x => b (F (pr x.1.1, ⟨a x.1.2, (ha _).1 x.2.2⟩)) :=
      funext fun x => Heq _ _ x.2.2
    rw [e]
    refine bc.comp (continuous_subtype_val.comp (F.continuous.comp ?_))
    refine Continuous.prodMk (continuous_projIcc.comp (by fun_prop)) ?_
    exact Continuous.subtype_mk (ac.comp (by fun_prop)) _
  · rw [Heq s p hp]
    exact (hb' _).1 (F _).2
  · rw [Heq s p hp, Heq s q hq] at hpq
    have h1 : F (pr s, ⟨a p, (ha p).1 hp⟩) = F (pr s, ⟨a q, (ha q).1 hq⟩) :=
      Subtype.ext (by rw [← ab (F _), ← ab (F (pr s, ⟨a q, _⟩)), hpq])
    have h2 := congrArg Subtype.val ((Fh (pr s)).injective h1)
    rw [← ba p, ← ba q]
    exact congrArg b h2
  · obtain ⟨x, hx⟩ := (Fh (pr s)).surjective ⟨a q, (ha q).1 hq⟩
    refine ⟨b x, (hb' x).1 x.2, ?_⟩
    have e : (⟨a (b x), (ha _).1 ((hb' x).1 x.2)⟩ : closedBall (0 : ℂ × ℝ) 1) = x :=
      Subtype.ext (ab x)
    rw [Heq s _ ((hb' x).1 x.2), e]
    dsimp only at hx
    rw [hx, ba]
  · rw [Heq s p hp, Ff _ _ (hbd' p hp h1), ba]
  · have e : pr 0 = 0 := projIcc_left _
    rw [Heq 0 p hp, e, F0, ba]
  · have e : pr 1 = 1 := projIcc_right _
    rw [Heq 1 p hp, e, F1]
    show b (a (h (b (a p)))) = h p
    rw [ba, ba]

end ComparisonTheorems.WehrliEmbedded
